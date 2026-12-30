import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.LevelZeroComparison
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientRings.ImageRing
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.IntegralFiniteModelComparison
open ArtinGalois.Fam
open DworkFamily.St (Ql)

set_option maxHeartbeats 800000 in
theorem range_finite_quotients_and_complete {B : Base} {D : Datum B} {c : Coef B} (χ : Arith D) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p)
    (hμ : IsOfFinOrder χ.μ) (hev : EvS χ 0 f0) :
    (∀ a : f0.range, ‖(a : Ql B.p)‖ ≤ 1) ∧ (∀ a : f0.range, ‖(a : Ql B.p)‖ = 1 → IsUnit a) ∧
    ∃ I : ℕ → Ideal f0.range, (∀ (m : ℕ) (a : f0.range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m) ∧
      (∀ m, Finite (f0.range ⧸ I m)) ∧
      (∀ s : ℕ → f0.range, (∀ m, s (m + 1) - s m ∈ I m) → ∃ a, ∀ m, a - s m ∈ I m) := by
  obtain ⟨E, hE, hin⟩ := ArtinGaloisProofs.CoefficientImageRing.in_ext hev hμ
  have h1 : ∀ a : f0.range, ‖(a : Ql B.p)‖ ≤ 1 := by
    rintro ⟨_, x, rfl⟩
    exact ArtinGaloisProofs.F8E_7a.norm_levelEvaluation_le_one hev hμ x
  have hz : ∀ z : ℚ_[B.p], ‖z‖ ≤ 1 → algebraMap ℚ_[B.p] (Ql B.p) z ∈ f0.range := by
    intro z hz
    have hv : (Valued.v : Valuation (Ql B.p) NNReal) (algebraMap ℚ_[B.p] (Ql B.p) z) ≤ 1 := by
      rw [PadicAlgCl.valuation_def, ← NNReal.coe_le_coe, coe_nnnorm, PadicAlgCl.norm_extends]
      exact hz
    exact ⟨algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c 0) (algebraMap c.O (WeightIwasawaAlgebra D c) ⟨_, c.Ep.algebraMap_mem z, hv⟩),
      hev.1.1 _⟩
  have hA : IsCompact (f0.range : Set (Ql B.p)) :=
    ArtinGaloisProofs.CoefficientImageRing.compact_ring _ E (fun a ⟨x, hx⟩ => hx ▸ hin x) (fun a ha => h1 ⟨a, ha⟩) hz
  have hp0 : (0 : ℝ) < ‖((B.p : ℕ) : Ql B.p)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : B.p.Prime).ne_zero)
  have hp1 : ‖((B.p : ℕ) : Ql B.p)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[B.p] (Ql B.p)), PadicAlgCl.norm_extends, Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : B.p.Prime).one_lt)
  exact ⟨h1, ArtinGaloisProofs.CoefficientImageRing.unit_of_norm_one _ hA, ArtinGaloisProofs.CoefficientImageRing.filt _ hA h1 _ hp0 hp1⟩

end ArtinGaloisProofs.IntegralFiniteModelComparison
