import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.FunctionFieldReconstruction.ConstantField
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldTower.PicardTorsion
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.Main

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.K

theorem BTr3Pt_open {ka₁ ka₂ K₁ K₂ : Type} [Finite ka₁] [Finite ka₂] [Field K₁] [Field K₂] {l : ℕ}
    (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (H : Subgroup (Gal ka₂ K₂ l)) (hH : IsOpenSub H) :
    IsOpenSub (partner al H) := by
  unfold IsOpenSub partner
  rw [Subgroup.coe_map]
  exact al.toHomeomorph.isOpenMap _ hH

variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K] {l : ℕ}

theorem BTr3Pt_side (hK : IsFunField ka K) (H : Subgroup (Gal ka K l)) (hH : IsOpenSub H)
    (p : ℕ) [CharP ka p] :
    IsAlgClosed (towerFieldConstants (FixedFieldInfDelta H)) ∧ PadicSections.V.IsAlgebraicOverFiniteField (towerFieldConstants (FixedFieldInfDelta H)) ∧
      CharP (towerFieldConstants (FixedFieldInfDelta H)) p ∧ IsFunField (towerFieldConstants (FixedFieldInfDelta H)) (FixedFieldInfDelta H) ∧
      ∀ n : ℕ, valuationPicZeroTorsionCard (FixedFieldInfDelta H) n = Nat.card {x : PicardZero (towerFieldConstants (FixedFieldInfDelta H)) (FixedFieldInfDelta H) | n • x = 0} := by
  have hk := tIsConst_towerFieldConstants tLeaves H
  obtain ⟨h1, h2, h3, h4⟩ := tLeaves.kk ka K l H _ hk
  have hF := tLeaves.fn ka K l hK H hH _ hk
  have hc : CharP (towerFieldConstants (FixedFieldInfDelta H)) p := by
    rw [ringChar.eq ka p] at h3
    exact ringChar.of_eq h3
  exact ⟨h1, h2, hc, hF, fun n => tPicLeaf_holds _ _ h1 hF h4 n⟩

theorem BTr3Pt_genus (hK : IsFunField ka K) (H : Subgroup (Gal ka K l)) (hH : IsOpenSub H)
    (hl : l.Prime) [CharP ka 2] (hl0 : (l : ka) ≠ 0) (g : ℕ)
    (hg : IsGenus (towerFieldConstants (FixedFieldInfDelta H)) (FixedFieldInfDelta H) g) : valuationPicZeroTorsionCard (FixedFieldInfDelta H) l = l ^ (2 * g) := by
  obtain ⟨h1, h2, hc, hF, hP⟩ := BTr3Pt_side hK H hH 2
  have hl2 : l ≠ 2 := by
    rintro rfl; exact hl0 (by exact_mod_cast CharP.cast_eq_zero ka 2)
  have hlk : (l : towerFieldConstants (FixedFieldInfDelta H)) ≠ 0 := by
    intro h
    have h' : 2 ∣ l := (CharP.cast_eq_zero_iff (towerFieldConstants (FixedFieldInfDelta H)) 2 l).1 h
    exact hl2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hl).1 h').symm
  rw [hP l]
  exact (picZero_torsion_card_finiteField_closure _ _ h2 hF g hg l hl.one_lt.le hlk).2

end G
end PadicSections

end
