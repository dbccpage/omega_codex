import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.DimensionCount.Monomials
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.DimensionCount.IndependentFamily
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.DimensionCount.FrobeniusPowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.DimensionCount.Scaling
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.DimensionCount.Finiteness

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.DimensionCount₂

open AbsoluteGrothendieck.GaussFieldAbelConverse

theorem orbitCountBound_of_separableExtensionCount (hW : WeightedDegreeRules) (hS : SeparableExtensionCount) : OrbitCountBound := by
  intro k L _ _ _ g φ f hφ hdep
  classical
  letI : Algebra (FractionRing (MvPolynomial (Fin g) k)) L := (IsFractionRing.lift hφ).toAlgebra
  have hcomp : ∀ x, algebraMap (FractionRing (MvPolynomial (Fin g) k)) L
      (algebraMap (MvPolynomial (Fin g) k) _ x) = φ x := IsFractionRing.lift_algebraMap hφ
  obtain ⟨hfd, hf'⟩ := finiteDimensional_finrank_le_of_not_linearIndependent (K := FractionRing (MvPolynomial (Fin g) k)) (L := L) f
    (fun b hb => by
      obtain ⟨P, hP0, hP⟩ := hdep b
      have h1 := Fintype.linearIndependent_iff.mp hb
        (fun i => algebraMap (MvPolynomial (Fin g) k) (FractionRing _) (P i)) (by
          refine Eq.trans ?_ hP
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Algebra.smul_def, hcomp])
      exact hP0 (funext fun i => IsFractionRing.injective (MvPolynomial (Fin g) k)
        (FractionRing _) ((h1 i).trans (map_zero _).symm)))
  haveI := hfd
  obtain ⟨p, hp⟩ := ExpChar.exists k
  haveI : ExpChar L p := expChar_of_injective_ringHom (f := φ.comp MvPolynomial.C)
    (hφ.comp (MvPolynomial.C_injective _ _)) p
  haveI : ExpChar (FractionRing (MvPolynomial (Fin g) k)) p :=
    expChar_of_injective_algebraMap (IsFractionRing.injective (MvPolynomial (Fin g) k)
      (FractionRing (MvPolynomial (Fin g) k))) p
  obtain ⟨e, he⟩ := exists_pow_expChar_pow_mem_separableClosure (K := FractionRing (MvPolynomial (Fin g) k)) (L := L) p
  obtain ⟨m, u, hu, hfi, hcnt⟩ := exists_frobeniusIndependent_finrank_mul_card_le p e (separableClosure _ L) (ι := Fin g → Fin (p ^ e))
    (fun a => algebraMap (MvPolynomial (Fin g) k) (FractionRing (MvPolynomial (Fin g) k))
      (MvPolynomial.monomial (finExponentVector a) 1)) (fun r hr => mono_indep_frac e r hr)
  obtain ⟨cu, u', hu', hfi', hdu⟩ := exists_frobeniusIndependent_hasDegreeAtMost hW φ hφ hcomp p e _ u hu hfi
  obtain ⟨cs, hcs⟩ := hS k (separableClosure (FractionRing (MvPolynomial (Fin g) k)) L) g
  refine ⟨cu + cs, fun d N z hz hdz => ?_⟩
  let ψ := (algebraMap (FractionRing (MvPolynomial (Fin g) k))
      (separableClosure (FractionRing (MvPolynomial (Fin g) k)) L)).comp
    (algebraMap (MvPolynomial (Fin g) k) (FractionRing (MvPolynomial (Fin g) k)))
  have hι : (separableClosure _ L).val.toRingHom.comp ψ = φ :=
    RingHom.ext fun x => hcomp x
  let Z : Fin (N * m) → separableClosure (FractionRing (MvPolynomial (Fin g) k)) L :=
    fun i => ⟨z (finProdFinEquiv.symm i).1 ^ p ^ e * u' (finProdFinEquiv.symm i).2,
      (separableClosure _ L).mul_mem (he _) (hu' _)⟩
  have hind : ∀ a : Fin (N * m) → k, ∑ i, ψ (MvPolynomial.C (a i)) * Z i = 0 → a = 0 := by
    intro a ha
    have h2 := congrArg (separableClosure _ L).val ha
    rw [map_sum, map_zero] at h2
    have h1 : ∑ x : Fin N × Fin m, φ (MvPolynomial.C (a (finProdFinEquiv x))) *
        (z x.1 ^ p ^ e * u' x.2) = 0 := by
      refine Eq.trans ?_ h2
      rw [← Equiv.sum_comp finProdFinEquiv]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_mul, ← hι]
      simp only [Z, Equiv.symm_apply_apply]
      try rfl
    have h3 := eq_zero_of_sum_frobenius_pow_mul_eq_zero φ p e z hz u' hfi' _ h1
    funext i
    have := congrFun h3 (finProdFinEquiv.symm i)
    simpa only [Equiv.apply_symm_apply, Pi.zero_apply] using this
  have hdeg : ∀ i, HasDegreeAtMost ψ (p ^ e * d + cu) (Z i) := fun i =>
    hasDegreeAtMost_of_map φ ψ _ hι _ _ ((hW k L g φ hφ).2.1 _ _ _ _ (hasDegreeAtMost_pow_expChar_pow φ p e d _ (hdz _)) (hdu _))
  have hN := hcs (p ^ e * d + cu) (N * m) Z hind hdeg
  have hq1 : 0 < p ^ e := pow_pos (expChar_pos k p) e
  have hcard : Fintype.card (Fin g → Fin (p ^ e)) = (p ^ e) ^ g := by simp
  rw [hcard] at hcnt
  have hX : (p ^ e * d + cu + cs) ^ g ≤ (p ^ e) ^ g * (d + (cu + cs)) ^ g := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by nlinarith) g
  have hfs : 0 < Module.finrank (FractionRing (MvPolynomial (Fin g) k))
      (separableClosure (FractionRing (MvPolynomial (Fin g) k)) L) := Module.finrank_pos
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, zero_mul] at hcnt
      exact absurd hcnt (not_le.mpr (Nat.mul_pos hfs (pow_pos hq1 g)))
    · exact h
  have key : m * N ≤ m * (Module.finrank (FractionRing (MvPolynomial (Fin g) k)) L *
      (d + (cu + cs)) ^ g) := by
    calc m * N = N * m := mul_comm _ _
      _ ≤ _ := hN
      _ ≤ _ * ((p ^ e) ^ g * (d + (cu + cs)) ^ g) := Nat.mul_le_mul_left _ hX
      _ = (_ * (p ^ e) ^ g) * (d + (cu + cs)) ^ g := (mul_assoc _ _ _).symm
      _ ≤ (m * Module.finrank (FractionRing (MvPolynomial (Fin g) k)) L) *
          (d + (cu + cs)) ^ g := Nat.mul_le_mul_right _ hcnt
      _ = _ := mul_assoc _ _ _
  exact (Nat.le_of_mul_le_mul_left key hm).trans (Nat.mul_le_mul_right _ hf')

end AbsoluteGrothendieck.GaussFieldAbelConverse.DimensionCount₂

end
