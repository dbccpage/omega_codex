import Gln.ArtinConjecture.AllFields.EveryField.Companions.GlobalTwistDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Descent.Character
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Annihilation
import Gln.ArtinConjecture.AllFields.GaloisPoints.LocalGenerators
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.WildCharacterExtension.WildPlaceExtension
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂ ArtinAllFields.EF.MC
open ArtinSoluble Filter
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E}

theorem mem_pPlaces_of_prime {v w : Place p} (hv : v ∈ pPlaces p) (m : w ∈ v.prime F.G) : w ∈ pPlaces p := by
  obtain ⟨k, -, rfl⟩ := m
  exact Place.smul_mem_pPlaces.2 hv

theorem main [Fact (7 ≤ p)] (S : F.Lev) : ∀ᶠ T in mods (Gal.wildLev F) S, S.DeepLE T ∧ ∀ w ∈ pPlaces p, ∀ f : ↥(w.D ⊓ F.G) →ₜ* Multiplicative ℤ_[p],
    ∃ δ : F.G → ℤ_[p], ArtinSoluble.C.Lev.IsHom (K := F.K) T.set δ ∧ (∀ (g : F.G) (hg : ↑g ∈ w.D), δ g = (f ⟨g, hg, g.2⟩).toAdd) ∧
      ∀ v ∈ pPlaces p, v ∉ w.prime F.G → ArtinSoluble.C.Lev.Zero (K := F.K) δ v.D := fun S' d => by
  obtain ⟨R, a, dR, o⟩ := Aux.exists_onto (K := F.K) F.odd (E.complex.mono F.le) (isLevel_pPlaces _)
    (Aux.Generates.of_dense (N := F.G ⊓ epsKer p) (𝒜 := Set.univ) fun g h => subset_closure ⟨trivial, h⟩)
  let T₁ : F.Lev := Annihilation.plus S' a.primeSet
  have d₁ : S'.DeepLE T₁ := ⟨fun _ => .inl, fun w m n => dR w (Or.resolve_left m n)⟩
  have l : Gal.wildLev F ⊔ Gal.wildLev F ≤ S' := sup_le S'.isLevel.pPlaces_subset S'.isLevel.pPlaces_subset
  obtain ⟨T', d', v, -⟩ := exists_deepLE_vis_tameKer_ne_top (X := Gal.wildLev F) (Q := Gal.wildLev F) l d₁
  refine ⟨T', Annihilation.deep_trans d (Annihilation.deepLE_of_isVisibleExtension v), v, fun T z => ⟨Annihilation.deep_trans (Annihilation.deep_trans d (Annihilation.deepLE_of_isVisibleExtension v)) (Annihilation.deepLE_of_isVisibleExtension z), ?_⟩⟩
  have hR : R ⊆ T.set := fun x hx => (Annihilation.deepLE_of_isVisibleExtension z).le (d'.le (.inr hx))
  have le : pPlaces p ⊆ T.set := T.isLevel.pPlaces_subset
  intro w hw f
  obtain ⟨G, a₁, b₁, c₁⟩ := Aux.Onto.exists_char (K := F.K) o (fun _ : Unit => w) (fun _ => hw) (fun _ _ _ _ _ => rfl) fun _ => f
  exact ⟨fun g => (G g).toAdd, ⟨map_mul G, G.continuous, fun u hu => c₁ u (fun m => hu (hR m)) fun _ m => hu (le (mem_pPlaces_of_prime hw m))⟩,
    a₁ (), fun u hu n g hg => congrArg Multiplicative.toAdd (b₁ u hu (fun _ => n) g hg)⟩

end ArtinAllFieldsProofs.WildCharacterExtension.WildPlaceExtension
