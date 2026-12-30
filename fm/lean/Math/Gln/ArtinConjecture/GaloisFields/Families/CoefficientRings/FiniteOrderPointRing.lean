import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.FiniteModelHecke
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientRings.ImageRing
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FiniteOrderPointRing
open ArtinGalois.Fam ArtinGaloisProofs.CoefficientImageRing
open DworkFamily.St (Ql)

theorem _root_.ArtinGalois.Fam.aIntS_holds : ArtinGalois.Fam.AIntS := by
  unfold ArtinGalois.Fam.AIntS
  intro B D c n χ f hμ _ _ hev
  obtain ⟨E, hE, hin⟩ := in_ext hev hμ
  have h1 : ∀ a : (chS f).range, ‖(a : Ql B.p)‖ ≤ 1 := by
    rintro ⟨_, x, rfl⟩
    exact ArtinGaloisProofs.F8E_7a.norm_levelEvaluation_le_one hev hμ x
  have hz : ∀ z : ℚ_[B.p], ‖z‖ ≤ 1 → algebraMap ℚ_[B.p] (Ql B.p) z ∈ (chS f).range := by
    intro z hz
    have hv : (Valued.v : Valuation (Ql B.p) NNReal) (algebraMap ℚ_[B.p] (Ql B.p) z) ≤ 1 := by
      rw [PadicAlgCl.valuation_def, ← NNReal.coe_le_coe, coe_nnnorm, PadicAlgCl.norm_extends]
      exact hz
    exact ⟨algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) (algebraMap c.O (WeightIwasawaAlgebra D c) ⟨_, c.Ep.algebraMap_mem z, hv⟩),
      hev.1.1 _⟩
  have hA : IsCompact ((chS f).range : Set (Ql B.p)) :=
    compact_ring _ E (fun a ⟨x, hx⟩ => hx ▸ hin x) (fun a ha => h1 ⟨a, ha⟩) hz
  have hp0 : (0 : ℝ) < ‖((B.p : ℕ) : Ql B.p)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : B.p.Prime).ne_zero)
  have hp1 : ‖((B.p : ℕ) : Ql B.p)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[B.p] (Ql B.p)), PadicAlgCl.norm_extends, Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : B.p.Prime).one_lt)
  exact ⟨h1, unit_of_norm_one _ hA, filt _ hA h1 _ hp0 hp1⟩

end ArtinGaloisProofs.FiniteOrderPointRing
