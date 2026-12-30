import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LiftingChoices.Defs
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.HenselNormLifting.LiftingFromCount

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem genus_nonneg_of_isAlgClosed {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
    (hK : IsFunField k K) {g : ℤ} (hg : IsGenus k K g) : 0 ≤ g := by
  have h1 := (hg.1 0).2
  have h2 := (CBaseT_base k K hK).2.2.2.1
  rw [h2] at h1
  simp [HDiv.deg] at h1
  omega

theorem liftingChoices_of_residue_of_base (hK : ResidueFieldLiftingChoices) (hL : LiftingChoicesFromResidueData) : NormLiftingChoices := by
  intro E _ O F _ _ Fb _ _ hset hall G hnd h l hl hlk D hD hDb
  obtain ⟨gb, hgb, hgbD⟩ := hDb
  have hk : IsAlgClosed (IsLocalRing.ResidueField O) := hset.2.2.1
  have hg0 := genus_nonneg_of_isAlgClosed G.isFunField_reduction G.isGenus_reduction
  obtain ⟨γ, hγ⟩ : ∃ γ : ℕ, (γ : ℤ) = G.genus := ⟨G.genus.toNat, Int.toNat_of_nonneg hg0⟩
  have hγG : IsGenus (IsLocalRing.ResidueField O) Fb γ := hγ ▸ G.isGenus_reduction
  obtain ⟨m, N, s, W', tb, Zt, W, ta, Bb, ψb, fb, hKD⟩ :=
    hK _ Fb G.isFunField_reduction γ hγG l hl.two_le hlk gb (G.redDiv2 h D) hgb hgbD
  obtain ⟨t, G0, ph, Q, hrest⟩ := hL E O F Fb hset hall G hnd h l hl hlk D hD gb hgb hgbD γ hγG
    m N s W' tb Zt W ta Bb ψb fb hKD
  exact ⟨t, γ, s, W, ta, G0, ph, Q, hrest⟩

theorem lifting_of_choices_of_norm_of_jacobian (hRU : Api_RedUnit5G.{0}) (hK : ResidueFieldLiftingChoices) (hL : LiftingChoicesFromResidueData)
    (hTh : NormPolynomialReduction) (hJac : HasseJacobianNonvanishing) : DivisibleDivisorFunctionLifting :=
  equalChar_lifting_of_choices_normPoly_jacobian hRU (liftingChoices_of_residue_of_base hK hL) hTh hJac

end G
end PadicSections
