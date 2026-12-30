import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactFormsSpecialization.MaximalMinor
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.Part03
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.CoefficientMatrix
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.ValueOfPower
import Gln.AnabelianGeometry.Foundations.Curves.RegularDifferentials.DivisorReduction
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTheorem.CanonicalDegree

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv Matrix

theorem frobeniusBasisCoeff_sum_pow_smul {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω}
    (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) {ι : Type} [Fintype ι] (τ : C.F) (hτ : Δ.dr τ ≠ 0) (l : ι → C.F)
    (c : ι → Ω) (j : Fin p) :
    FrobeniusBasisCoeff p τ (∑ m, (c m ^ p) • l m) j = ∑ m, algebraMap Ω C.F (c m) * FrobeniusBasisCoeff p τ (l m) j := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := hU.1
  have : CharP C.F p := charP_of_injective_algebraMap (algebraMap K C.F).injective p
  have hDe2 := PadicSections.G.Mv.derivationStatementTwo_holds p K k Ω hp hU C hC Δ
  have hspec : ∀ f : C.F, τ ^ p * f = ∑ i, FrobeniusBasisCoeff p τ f i ^ p * τ ^ (i : ℕ) := by
    intro f
    have hex : ∃ a : Fin p → C.F, τ ^ p * f = ∑ i, a i ^ p * τ ^ (i : ℕ) :=
      (hDe2.2.1 τ hτ (τ ^ p * f)).exists
    unfold FrobeniusBasisCoeff; rw [dif_pos hex]; exact Classical.choose_spec hex
  set h := ∑ m, (c m ^ p) • l m
  set a : Fin p → C.F := fun i => ∑ m, algebraMap Ω C.F (c m) * FrobeniusBasisCoeff p τ (l m) i with ha
  have hdec : τ ^ p * h = ∑ i, a i ^ p * τ ^ (i : ℕ) := by
    simp only [a, sum_pow_char, mul_pow, ← map_pow, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [h, Finset.mul_sum, Algebra.smul_def]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_pow, mul_left_comm, hspec (l m), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have huniq := (hDe2.2.1 τ hτ (τ ^ p * h)).unique (hspec h) hdec
  rw [huniq]

theorem finrank_riemannRochSpace_prime_smul {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω}
    (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (Q : Fin C.g → C.CurvePlace₂) :
    Module.finrank Ω (B.LSp (p • C.PlaceSumDivisor₂ Q)) = 1 + C.g * (p - 1) := by
  set X : C.Dv := p • C.PlaceSumDivisor₂ Q with hX
  have hdp : ∀ V : C.CurvePlace₂, B.degHom Ω C.F (Finsupp.single V 1) = 1 :=
    fun V => PadicSections.G.Mv.PointDivisorDegreeEll.deg_pointDivisor hU hC V
  have hdegX : B.HDiv.deg X = (p : ℤ) * C.g := by
    have : B.degHom Ω C.F X = (p : ℤ) * C.g := by
      simp only [hX, Cv.PlaceSumDivisor₂, map_nsmul, map_sum, hdp]
      simp
    exact this
  obtain ⟨hRR, hdK⟩ := PadicSections.G.Mv.riemannRoch_and_deg_canonical hU hC Δ
  have hg1 : 1 ≤ C.g := hC.2.2.1
  have hp2 : 2 ≤ p := hp.two_le
  have hℓK : C.ℓ (Δ.K₀ - X) = 0 := by
    apply PadicSections.G.Mv.PointDivisorDegreeEll.ell_zero_of_neg hC
    have : B.HDiv.deg (Δ.K₀ - X) = B.HDiv.deg Δ.K₀ - B.HDiv.deg X := map_sub (B.degHom Ω C.F) Δ.K₀ X
    rw [this, hdK, hdegX]
    have : (2 : ℤ) * C.g ≤ (p : ℤ) * C.g :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hp2) (by positivity)
    omega
  have h := hRR X
  rw [hℓK, hdegX] at h
  have : (C.ℓ X : ℤ) = 1 + C.g * ((p - 1 : ℕ) : ℤ) := by
    push_cast [Nat.one_le_iff_ne_zero.mpr hp.ne_zero] at h ⊢; linear_combination h
  unfold Cv.ℓ at this
  exact_mod_cast this

end PadicSections.G
