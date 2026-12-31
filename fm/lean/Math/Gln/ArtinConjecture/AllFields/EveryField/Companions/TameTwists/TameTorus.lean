import Gln.ArtinConjecture.AllFields.EveryField.Companions.GlobalTwistDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Annihilation
noncomputable section
namespace ArtinAllFields.EF.Companions₂.TameTwists
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter MC
open Gal (wildLev)
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K} {X Q S T : F.Lev}

theorem eventually_tameKer_ne_top (l : X ⊔ Q ≤ S) : ∀ᶠ T in mods X S Q, tameKer (wildLev F).set (wildLev F).set T ≠ ⊤ := fun S' d => by
  obtain ⟨T₀, d', v, ne⟩ := exists_deepLE_vis_tameKer_ne_top (l.trans d.le) (.refl S')
  refine ⟨T₀, Annihilation.deep_trans d d', v, fun T v => mt Annihilation.tameKer_top.1 (ne_bot_of_le_ne_bot (mt Annihilation.tameKer_top.2 ne) ((Annihilation.tm_le_tm_of_le (Annihilation.deepLE_of_isVisibleExtension v).le).trans ?_))⟩
  exact fun γ h => ⟨h.1, fun w m => h.2.1 w (X.isLevel.pPlaces_subset m), fun w m => h.2.2 w (Q.isLevel.pPlaces_subset m)⟩

end ArtinAllFields.EF.Companions₂.TameTwists
