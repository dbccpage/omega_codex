import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Gln.ForMathlib.Compatibility.MemLp
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.ChowForm.PointSubstitution

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.ChowForm
open MvPolynomial
noncomputable section

theorem coeff_quotient_mem_subfield {L : Type} [Field L] (K : Subfield L) {σ : Type} (A B Rr : MvPolynomial σ L)
    (hA : ∀ m, coeff m A ∈ K) (hB : ∀ m, coeff m B ∈ K) (hB0 : B ≠ 0) (h : A = B * Rr) :
    ∀ m, coeff m Rr ∈ K := by
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap K L) (by
    rw [LinearMap.ker_eq_bot]; exact (algebraMap K L).injective)
  have hfix : ∀ x ∈ K, ((π x : K) : L) = x := fun x hx => by
    have := LinearMap.congr_fun hπ ⟨x, hx⟩
    simp only [LinearMap.coe_comp, Function.comp_apply, Algebra.linearMap_apply,
      LinearMap.id_coe, id_eq] at this
    rw [show x = algebraMap K L ⟨x, hx⟩ from rfl, this]; rfl
  classical
  let R' : MvPolynomial σ L := ∑ m ∈ Rr.support, monomial m ((π (coeff m Rr) : K) : L)
  have hc : ∀ m, coeff m R' = ((π (coeff m Rr) : K) : L) := fun m => by
    simp only [R', coeff_sum, coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hm
    · rfl
    · rw [show coeff m Rr = 0 from notMem_support_iff.mp hm, map_zero]; rfl
  have hsm : ∀ (b r : L), b ∈ K → b * ((π r : K) : L) = ((π (b * r) : K) : L) := by
    intro b r hb
    have : b * r = (⟨b, hb⟩ : K) • r := by rw [Algebra.smul_def]; rfl
    rw [this, map_smul]; rfl
  have hBR : B * R' = A := by
    ext m
    have hcm : ∀ p q : MvPolynomial σ L, coeff m (p * q) =
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal m, coeff x.1 p * coeff x.2 q :=
      fun p q => coeff_mul p q m
    rw [h, hcm, hcm]
    simp only [hc]
    rw [Finset.sum_congr rfl fun x _ => hsm _ _ (hB x.1)]
    rw [show ∑ x ∈ Finset.HasAntidiagonal.antidiagonal m, ((π (coeff x.1 B * coeff x.2 Rr) : K) : L) =
        ((π (∑ x ∈ Finset.HasAntidiagonal.antidiagonal m, coeff x.1 B * coeff x.2 Rr) : K) : L) by
      rw [map_sum]; push_cast; rfl]
    rw [← hcm, ← h, hfix _ (hA m)]
  have hR : R' = Rr := mul_left_cancel₀ hB0 (hBR.trans h)
  intro m
  rw [← hR, hc]; exact (π (coeff m Rr)).2

theorem exists_common_denominator_aeval {R L : Type} [Field R] [Field L] [Algebra R L] {n : ℕ} (θ : Fin n → L) {ι : Type}
    [DecidableEq ι] (s : Finset ι) (x : ι → L)
    (hx : ∀ i ∈ s, x i ∈ IntermediateField.adjoin R (Set.range θ)) :
    ∃ d : MvPolynomial (Fin n) R, aeval θ d ≠ 0 ∧
      ∀ i ∈ s, ∃ a : MvPolynomial (Fin n) R, aeval θ d * x i = aeval θ a := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | insert i s hi ih =>
    obtain ⟨d, hd, hs⟩ := ih (fun j hj => hx j (Finset.mem_insert_of_mem hj))
    obtain ⟨r, b, hrb⟩ := (IntermediateField.mem_adjoin_range_iff R θ (x i)).mp (hx i (Finset.mem_insert_self i s))
    by_cases hb : aeval θ b = 0
    · refine ⟨d, hd, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨0, by rw [hrb, hb, div_zero, mul_zero, map_zero]⟩
      · exact hs j hj
    · refine ⟨d * b, by rw [map_mul]; exact mul_ne_zero hd hb, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨d * r, by rw [hrb, map_mul, map_mul]; field_simp⟩
      · obtain ⟨a, ha⟩ := hs j hj
        exact ⟨b * a, by rw [map_mul, map_mul, ← ha]; ring⟩

theorem exists_denominator_mul_eq_substFirstVars {R L : Type} [Field R] [Field L] [Algebra R L] {n : ℕ} (θ : Fin n → L)
    (Rr : MvPolynomial (Fin n) L)
    (hR : ∀ m, coeff m Rr ∈ IntermediateField.adjoin R (Set.range θ)) :
    ∃ d : MvPolynomial (Fin n) R, aeval θ d ≠ 0 ∧
      ∃ H : MvPolynomial (Fin n ⊕ Fin n) R, C (aeval θ d) * Rr = substFirstVars H θ := by
  classical
  obtain ⟨d, hd, hs⟩ := exists_common_denominator_aeval θ Rr.support (fun m => coeff m Rr) (fun m _ => hR m)
  choose! a ha using hs
  refine ⟨d, hd, ∑ m ∈ Rr.support, rename Sum.inl (a m) * rename Sum.inr (monomial m 1), ?_⟩
  have e1 : substFirstVars (∑ m ∈ Rr.support, rename Sum.inl (a m) * rename Sum.inr (monomial m (1 : R))) θ =
      ∑ m ∈ Rr.support, substFirstVars (rename Sum.inl (a m)) θ * substFirstVars (rename Sum.inr (monomial m (1 : R))) θ := by
    simp [substFirstVars]
  rw [e1]
  conv_lhs => rw [Rr.as_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [at_rename_inl, at_rename_inr, map_monomial, map_one, ← ha m hm]
  simp only [C_mul_monomial, mul_one]

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.ChowForm
