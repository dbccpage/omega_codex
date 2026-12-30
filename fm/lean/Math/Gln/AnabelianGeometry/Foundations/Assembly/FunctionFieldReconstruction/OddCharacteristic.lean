import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.OddCharacteristic
import Gln.AnabelianGeometry.Foundations.Assembly.FunctionFieldReconstruction.Part04
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeometricTower.RingMapFamily

namespace PadicSections
namespace G

def PreservesPrincipalDivisorsOddChar : Prop :=
  ∀ (p l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [CharP ka₁ p] [Field ka₂]
    [Finite ka₂] [CharP ka₂ p] [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (z z' be), p.Prime → p ≠ 2 →
    ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al → ConjKummerRelationProps al z z' → LevelwisePlaceMatchingProps al z z' be → KeepsPrincipalDivisors al be

theorem prime_cast_ne_zero_of_ne_char (F : Type) [Field F] (p l : ℕ) [CharP F p] (hp : p.Prime) (hl : l.Prime)
    (hlp : l ≠ p) : (l : F) ≠ 0 := by
  intro h
  have h' : p ∣ l := (CharP.cast_eq_zero_iff F p l).1 h
  exact hlp ((Nat.prime_dvd_prime_iff_eq hp hl).1 h').symm

end G

theorem proLAnabelianOddChar_of_blocks (hK : G.VariantFirstStep) (hA : G.VariantSecondStep) (hL : G.PreservesPrincipalDivisorsOddChar) (Lv : G.GTopLeaves)
    (hE : G.VariantFinalStep) : ProLAnabelianOddChar := by
  intro p l hp hp2 hl hlp ka₁ ka₂ K₁ K₂ _ _ _ _ _ _ _ _ _ _ hq hF₁ hF₂ al hal
  have hH : G.ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al :=
    ⟨hl, G.prime_cast_ne_zero_of_ne_char ka₁ p l hp hl hlp, G.prime_cast_ne_zero_of_ne_char ka₂ p l hp hl hlp, hq, hF₁, hF₂,
      hal⟩
  obtain ⟨z, z', hk⟩ := hK l ka₁ ka₂ K₁ K₂ al hH
  obtain ⟨be, ha⟩ := hA l ka₁ ka₂ K₁ K₂ al z z' hH hk
  have hll := hL p l ka₁ ka₂ K₁ K₂ al z z' be hp hp2 hH hk ha
  have hg := G.gTop_main Lv l ka₁ ka₂ K₁ K₂ al z z' be hH hk ha hll
  exact hE l ka₁ ka₂ K₁ K₂ al z z' be hH ha hg

end PadicSections
