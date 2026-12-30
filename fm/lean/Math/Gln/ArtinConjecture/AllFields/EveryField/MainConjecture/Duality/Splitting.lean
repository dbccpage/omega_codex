import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Duality.Face
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Splitting
noncomputable section
namespace ArtinAllFields.EF.MC
open ArtinSoluble.CA RankInduction₂ RankInduction₂.Fr
open Pat (OO)
variable {p n : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {W R : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (ArtinSoluble.L.Op.Witt p) W]
  [CommRing R] [IsCNL R] [ArtinSoluble.PComplete p R] [Algebra (OO W) R] {S : F.Lev} {𝔣 : Frame W n S} {𝔫 : Sh.Num F} {θ : 𝔣.Ops 𝔫 → R} {B : ArtinSoluble.L.Base p} {𝔨 : GlobalChoices₂ B}

theorem MainConjecturePropagation.IsEis.splits_dual {P : Gal.GPt F n R} {𝔯} (h : MainConjecturePropagation.IsEis P θ 𝔯 𝔣.Λ) (𝔬 : FieldChoices 𝔨 𝔫) (large : S.Large) (dp : S.IsDeep) :
    ∃ κ, IsUnit κ ∧ 𝔬.Splits 𝔣 κ 𝔯 (fun i g => P.χ i g⁻¹) fun Z => θ (OperatorDuality.ops Z) := by
  obtain ⟨e, y, φ, g, sm, l, sc, ch, val⟩ := h
  obtain ⟨κ, s, u, v, H⟩ := (MainConjecturePropagation.ThetaPropagation.eis_dual (𝔬 := 𝔬) (W := W)).exists_value (θ := θ) e large dp sm φ
  exact ⟨κ, u, (H 𝔯 g (fun i g => P.χ i g) l sc ch fun c k => val _ _ (𝔬.central_dual k) (v c k)).dual⟩

end ArtinAllFields.EF.MC
