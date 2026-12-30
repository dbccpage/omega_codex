import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GoodReduction.Integrality.PolynomialExpansion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.ReducedBasis.LocalRoots

namespace AbsoluteGrothendieck.ReductionOfPlaces
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial
open AbsoluteGrothendieck.CurvePicardCorrespondences (Cv)
open AbsoluteGrothendieck.GoodReductionLogForms (Val)
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {κ : Type} [Field κ] [IsAlgClosed κ] {X : Cv k} {Y : Cv κ}
  (R : ReductionValuationRing X Y)

theorem transcendental_and_coeff_mem_of_aeval_mem (hC : Crd_Cut R) {s : R.O} (hs : R.KeepsDegree s) : Transcendental k (s : X.F) ∧
    ∀ q : k[X], aeval (s : X.F) q ∈ R.O → ∀ j : ℕ, algebraMap k X.F (q.coeff j) ∈ R.O := by
  obtain ⟨h1, h2⟩ := hC.2 ℕ (fun n : ℕ => s ^ n) (by simpa only [map_pow] using linearIndependent_pow_of_transcendental₁₁ hs.1)
  simp only [SubmonoidClass.coe_pow] at h1 h2
  refine ⟨transcendental_iff.2 fun p hp => ?_, fun q hq j => ?_⟩
  · rw [aeval_eq_sum_range] at hp
    have h3 := linearIndependent_iff'.1 h1 _ _ hp p.natDegree (Finset.self_mem_range_succ _)
    exact leadingCoeff_eq_zero.1 h3
  · rw [aeval_eq_sum_range] at hq
    by_cases hj : j < q.natDegree + 1
    · exact h2 _ _ hq j (Finset.mem_range.2 hj)
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
      exact zero_mem _

theorem monic_integrality (hC : Crd_Cut R) (hB : ExistsBasisWithReducedBasis R) : Mon_Cut R := by
  intro s φ hs hφ
  obtain ⟨ht, hc⟩ := transcendental_and_coeff_mem_of_aeval_mem R hC hs
  obtain ⟨N, u, hu, hb⟩ := hB s hs
  obtain ⟨-, h2⟩ := hC.2 (ℕ × Fin N) (fun p : ℕ × Fin N => s ^ p.1 * u p.2) hu
  let _ : Algebra k[X] X.F := (aeval (s : X.F) : k[X] →ₐ[k] X.F).toRingHom.toAlgebra
  have hinj : Function.Injective (aeval (s : X.F) : k[X] →ₐ[k] X.F).toRingHom :=
    transcendental_iff_injective.1 ht
  let l : FractionRing k[X] →+* X.F := IsFractionRing.lift hinj
  have hl : ∀ q : k[X], l (algebraMap k[X] (FractionRing k[X]) q) = aeval (s : X.F) q := fun q =>
    IsFractionRing.lift_algebraMap hinj q
  let _ : Algebra (FractionRing k[X]) X.F := l.toAlgebra
  have : IsScalarTower k[X] (FractionRing k[X]) X.F := IsScalarTower.of_algebraMap_eq fun q => (hl q).symm
  have hi : IsIntegral k[X] (φ : X.F) := ClassGroupPTorsion.integral_of_forall_place_mem hφ
  refine ⟨minpoly k[X] (φ : X.F), minpoly.monic hi, fun i => hc _ ?_, minpoly.aeval k[X] (φ : X.F)⟩
  refine minpoly_coeff_mem_valuationSubring (A := k[X]) (K := FractionRing k[X]) R.O (fun i : Fin N => (u i : X.F)) (fun i => (u i).2)
    (fun f hf => ?_) φ.2 hi i
  obtain ⟨d, hd, q, h0, he⟩ := hb f
  obtain ⟨M, hM, hq⟩ := sum_aeval_mul_eq_sum_coeff_smul_pow_mul (s : X.F) (fun i : Fin N => (u i : X.F)) q
  have h3 := h2 (Finset.range M ×ˢ Finset.univ) (fun p : ℕ × Fin N => (q p.2).coeff p.1) (by
    have h4 := mul_mem hd hf
    rw [he, hq] at h4
    simpa using h4)
  have h5 : ∀ i : Fin N, aeval (s : X.F) (q i) ∈ R.O := fun i => aeval_mem_valuationSubring_of_coeff_mem R.O s.2 fun j => by
    by_cases hj : j < M
    · exact h3 (j, i) (Finset.mem_product.2 ⟨Finset.mem_range.2 hj, Finset.mem_univ i⟩)
    · rw [coeff_eq_zero_of_natDegree_lt (by have := hM i; omega), map_zero]
      exact zero_mem _
  have hd0 : aeval (s : X.F) d ≠ 0 := fun e => h0 (by
    have e' : (⟨_, hd⟩ : R.O) = 0 := Subtype.ext e
    rw [e', map_zero])
  have h6 : ∀ i : Fin N, algebraMap (FractionRing k[X]) X.F (algebraMap k[X] (FractionRing k[X]) (q i) *
      (algebraMap k[X] (FractionRing k[X]) d)⁻¹) = aeval (s : X.F) (q i) * (aeval (s : X.F) d)⁻¹ := fun i => by
    rw [← hl, ← hl, map_mul, map_inv₀]
    rfl
  refine ⟨fun i => _, fun i => (h6 i).symm ▸ mul_mem (h5 i) (hC.1 _ h0), ?_⟩
  apply mul_left_cancel₀ hd0
  rw [he, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h6]
  field_simp

end
end AbsoluteGrothendieck.ReductionOfPlaces
