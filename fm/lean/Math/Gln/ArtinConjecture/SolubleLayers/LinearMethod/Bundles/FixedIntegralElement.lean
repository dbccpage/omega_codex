import Mathlib
namespace ArtinSoluble.L.LagrangianBundles
open Function

variable {R K : Type} [CommRing R] [Field K] [IsAlgClosed K] [CharZero K] {j : R →+* K} (hj : Injective j) {x : K}
  (hx : j.IsIntegralElem x) (h : ∀ σ : K ≃+* K, (∀ a, σ (j a) = j a) → σ x = x)
include hj hx h

theorem exists_frac_of_fixed : ∃ a b, b ≠ 0 ∧ j b * x = j a := by
  let := j.toAlgebra
  have : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).2 hj
  have := hj.isDomain j
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis R K
  let A := Algebra.adjoin R (Set.range (Subtype.val : s → K))
  let F := Subfield.closure (A.toSubring : Set K)
  have : Algebra.IsAlgebraic F K := ⟨fun y => (hs.isAlgebraic.1 y).ringHom_of_comp_eq
    (A.val.toRingHom.codRestrict F fun a => Subfield.subset_closure a.2) (RingHom.id K) (fun a b e => Subtype.ext congr(($e).1)) rfl⟩
  have : IsAlgClosure F K := ⟨‹_›, ‹_›⟩
  obtain ⟨⟨y, hy⟩, (rfl : y = x)⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) x).2 fun σ =>
    h σ.toRingEquiv fun a => σ.commutes ⟨_, Subfield.subset_closure (A.algebraMap_mem a)⟩
  obtain ⟨a, ha, b, hb, e⟩ := Subfield.mem_closure_iff.1 hy
  rw [Subring.closure_eq] at ha hb
  obtain rfl | n := eq_or_ne b 0
  · exact ⟨0, 1, one_ne_zero, by simp [← e]⟩
  rw [div_eq_iff n] at e
  obtain ⟨a, rfl⟩ := (Algebra.adjoin_range_eq_range_aeval R _).le ha
  obtain ⟨b, rfl⟩ := (Algebra.adjoin_range_eq_range_aeval R _).le hb
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.1 (show b ≠ 0 by rintro rfl; simp at n)
  have : a.map (algebraMap R (integralClosure R K)) = MvPolynomial.C (⟨y, hx⟩ : integralClosure R K) * b.map (algebraMap R _) :=
    hs.1.integralClosure (by simp only [map_mul, MvPolynomial.aeval_map_algebraMap, MvPolynomial.aeval_C]; exact e)
  have := congr((($this).coeff m).1)
  simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map] at this
  exact ⟨a.coeff m, _, hm, (mul_comm _ _).trans this.symm⟩

theorem mem_range_of_fixed [IsIntegrallyClosed R] : x ∈ Set.range j := by
  have := hj.isDomain j
  obtain ⟨a, b, n, e⟩ := exists_frac_of_fixed hj hx h
  let f : FractionRing R →+* K := IsFractionRing.lift hj
  have hf : f.comp (algebraMap R _) = j := by ext; simp [f]
  obtain ⟨z, rfl⟩ : ∃ z, f z = x := ⟨algebraMap _ _ a / algebraMap _ _ b, by simp [f, ← e, (map_ne_zero_iff j hj).2 n]⟩
  obtain ⟨P, m, z⟩ := hx
  rw [← hf, ← Polynomial.hom_eval₂, map_eq_zero] at z
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 ⟨P, m, z⟩
  exact ⟨y, by simp [f]⟩

end ArtinSoluble.L.LagrangianBundles
