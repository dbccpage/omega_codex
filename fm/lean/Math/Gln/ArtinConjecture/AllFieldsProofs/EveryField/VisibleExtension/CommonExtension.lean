import Gln.ArtinConjecture.AllFields.EveryField.Companions.GlobalTwistDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Annihilation
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CommonVisibleExtension
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.MC
open ArtinSoluble ArtinSoluble.L

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E}

theorem deepLE_refl (S : F.Lev) : S.DeepLE S := ⟨le_rfl, fun _ a b => absurd a b⟩

theorem wild_le (S : F.Lev) : Gal.wildLev F ⊔ Gal.wildLev F ≤ S :=
  sup_le (fun _ h => S.isLevel.pPlaces_subset h) (fun _ h => S.isLevel.pPlaces_subset h)

theorem deepLE_sup {Z A B : F.Lev} (d : Z.DeepLE A) (l : Z ≤ B) : B.DeepLE (A ⊔ B) :=
  ⟨le_sup_right, fun w m n => d.deep w (Or.resolve_right m n) (mt (l ·) n)⟩

theorem exists_common_visible_extension_wild {Z S₁ S₂ : F.Lev} (d₁ : Z.DeepLE S₁) (d₂ : Z.DeepLE S₂) :
    ∃ T, Z.DeepLE T ∧ IsVisibleExtension (Gal.wildLev F).set (Gal.wildLev F).set S₁ T ∧
      IsVisibleExtension (Gal.wildLev F).set (Gal.wildLev F).set S₂ T := by
  obtain ⟨S₁', e₁, v₁, ne₁⟩ := exists_deepLE_vis_tameKer_ne_top (wild_le S₁) (deepLE_refl S₁)
  have e₁' : Z.DeepLE S₁' := Annihilation.deep_trans d₁ e₁
  obtain ⟨T₂, e₂, v₂, -⟩ := exists_deepLE_vis_tameKer_ne_top (wild_le S₂) (deepLE_sup e₁' d₂.le)
  have f : S₁'.DeepLE T₂ := Annihilation.deep_trans ⟨le_sup_left, fun w m n => d₂.deep w (Or.resolve_left m n) (mt (e₁'.le ·) n)⟩ e₂
  obtain ⟨T, a, b⟩ := Annihilation.exists_both (wild_le S₁') (mt Annihilation.tameKer_top.2 ne₁) f
  exact ⟨T, Annihilation.deep_trans e₁' (Annihilation.deepLE_of_isVisibleExtension a), v₁.trans a, v₂.trans b⟩

end ArtinAllFieldsProofs.CommonVisibleExtension
