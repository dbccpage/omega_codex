import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.PRank.Towers
import Gln.AnabelianGeometry.Foundations.Statements.PRank.CompatibleRootsOfUnity
import Gln.AnabelianGeometry.Foundations.Statements.PRank.ClassNumberTransfer
import Gln.AnabelianGeometry.Foundations.Curves.PRank.PTorsionFromClassNumbers

namespace PadicSections
namespace G
open PadicSections.K AbsoluteGrothendieck.ClassGroupPTorsion

theorem bBlock7_of (hT : OpenLevelAbstractSetting) (hR : ExistsLthRootInTower) (hS : StabilizerOpen) (hB : PicTorsionTransferRootsOfUnity)
    (hC : ClassNumbersEqOfBijection) (hK : ClassNumberNormPowMultiple) (hP : PTorsionCardPrimePow) : VariantCharTwoThirdStep := by
  intro l ka₁ ka₂ K₁ K₂ _ _ _ _ _ _ _ _ _ _ al z z' be hH hk ha H hHo f f' apply_eq_root_pow_mul t BB Df t' BB'
    Df' h1 h2 h3 h4 h5
  have pic2 : ∀ r : M ka₂ K₂ l,
      valuationPicZeroTorsionCard (FixedFieldInfDelta (stabIn H r)) 2 = valuationPicZeroTorsionCard (FixedFieldInfDelta (partner al (stabIn H r))) 2 := by
    intro r
    obtain ⟨X, X', τ, τ', P0, P0', Pr, Pr', Q, g, a1, a2, ⟨e, he⟩, f1, f2, f1', f2', c1, c2⟩ :=
      hT l ka₁ ka₂ K₁ K₂ al z z' be hH ha H hHo r
    rw [c1, c2]
    exact bPTors_of hK hP X X' τ τ' P0 P0' Pr Pr' Q g a1 a2 2 Nat.prime_two f1 f2 f1' f2'
      (hC X X' τ τ' P0 P0' Pr Pr' Q g a1 a2 e he)
  have hf : f ≠ 0 := fun h0 => apply_eq_root_pow_mul.1 (by simp [h0])
  obtain ⟨r, hr⟩ := hR l ka₁ ka₂ K₁ K₂ al hH H hHo f hf
  obtain ⟨hSo, hS1⟩ := hS l ka₁ ka₂ K₁ K₂ al hH H hHo
  have base2 := pic2 1
  rw [hS1] at base2
  exact hB l ka₁ ka₂ K₁ K₂ al z z' hH hk.1 hk.2.1 H hHo f f' apply_eq_root_pow_mul r hr (ha.2.2.2.1 H hHo)
    (ha.2.2.2.1 _ (hSo r)) base2 (pic2 r) t BB Df t' BB' Df' h1 h2 h3 h4 h5

end G
end PadicSections
