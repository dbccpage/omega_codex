import Gln.ArtinConjecture.AllFields.GammaSpaces.AdamsTower.Existence
open CategoryTheory Limits ZeroObject
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.AdamsTower

variable {p : ℕ} [Fact p.Prime] {I : Type} [SmallCategory I]

theorem hom_eq {X Y : I ⥤ GSp} (h : Van ((chD (ZMod p) I).obj X) ((chD (ZMod p) I).obj Y) 0)
    (f g : (toHo p I).obj X ⟶ (toHo p I).obj Y) : f = g := by
  obtain ⟨S⟩ := nonempty_stab p I
  obtain ⟨e, -⟩ := exists_chIso S
  have := (frame S).eq_zero (isLE_ι S X) (isLE_ι S Y) ((h.iso (e Y).symm).iso_left (e X).symm)
  exact S.ι.map_injective ((this _).trans (this _).symm)

theorem spherical {X Y : I ⥤ GSp} (h : Van ((chD (ZMod p) I).obj X) ((chD (ZMod p) I).obj Y) 1)
    (φ : (chD (ZMod p) I).obj X ⟶ (chD (ZMod p) I).obj Y) : Spherical X Y φ := by
  obtain ⟨S⟩ := nonempty_stab p I
  obtain ⟨e, he⟩ := exists_chIso S
  have z := S.ch.map_isZero (isZero_zero S.T)
  obtain ⟨f, hf⟩ := (frame S).exists_map (s := 0) (DerivedCategory.TStructure.t.isLE_of_isZero z 0) (isLE_ι S X) (isLE_ι S Y) 0
    (fun _ _ _ => ⟨0, z.eq_of_src _ _⟩) (fun n hn φ _ => (h.iso (e Y).symm).iso_left (e X).symm n hn φ)
    ((e X).hom ≫ φ ≫ (e Y).inv) 0 (z.eq_of_src _ _)
  obtain ⟨f, rfl⟩ := S.ι.map_surjective f
  exact (spherical_iff φ).2 ⟨f, (cancel_epi (e X).hom).1 (by rw [← he, hf]; simp)⟩

theorem spherical_of_comp {A X Y : I ⥤ GSp} {α : (chD (ZMod p) I).obj A ⟶ (chD (ZMod p) I).obj X} (hα : Spherical A X α)
    (surj : ∀ n : ℤ, 0 ≤ n → ∀ ψ : _ ⟶ ((chD (ZMod p) I).obj Y)⟦n⟧, ∃ φ, α ≫ φ = ψ)
    (inj : ∀ n : ℤ, 1 ≤ n → ∀ φ : _ ⟶ ((chD (ZMod p) I).obj Y)⟦n⟧, α ≫ φ = 0 → φ = 0)
    {φ : (chD (ZMod p) I).obj X ⟶ (chD (ZMod p) I).obj Y} (h : Spherical A Y (α ≫ φ)) : Spherical X Y φ := by
  obtain ⟨S⟩ := nonempty_stab p I
  obtain ⟨e, he⟩ := exists_chIso S
  have he' {X Y} (f : (toHo p I).obj X ⟶ (toHo p I).obj Y) := (Iso.eq_comp_inv _).2 (he f)
  obtain ⟨a, ha⟩ := (spherical_iff _).1 hα
  obtain ⟨g, hg⟩ := (spherical_iff _).1 h
  obtain ⟨f, hf⟩ := (frame S).exists_map (isLE_ι S A) (isLE_ι S X) (isLE_ι S Y) (S.ι.map a)
    (fun n hn ψ => by
      have y := (shiftFunctor _ n).mapIso (e Y)
      obtain ⟨φ, hφ⟩ := surj n hn ((e A).inv ≫ ψ ≫ y.hom)
      exact ⟨(e X).hom ≫ φ ≫ y.inv, by rw [he', ha]; simp [reassoc_of% hφ]⟩)
    (fun n hn φ hφ => by
      have y := (shiftFunctor _ n).mapIso (e Y)
      rw [he', ha, Category.assoc, Category.assoc] at hφ
      exact zero_of_comp_mono y.hom (zero_of_epi_comp (e X).inv (inj n hn _ (zero_of_epi_comp (e A).hom (by
        rw [reassoc_of% hφ, zero_comp])))))
    ((e X).hom ≫ φ ≫ (e Y).inv) (S.ι.map g) (by rw [he', he', ha, hg]; simp)
  obtain ⟨f, rfl⟩ := S.ι.map_surjective f
  exact (spherical_iff φ).2 ⟨f, (cancel_epi (e X).hom).1 (by rw [← he, hf]; simp)⟩

theorem exists_obj (M : D (ZMod p) I) [M.IsLE 0] (h : Van M M 2) : ∃ X : I ⥤ GSp, Nonempty ((chD (ZMod p) I).obj X ≅ M) := by
  obtain ⟨S⟩ := nonempty_stab p I
  obtain ⟨e, -⟩ := exists_chIso S
  obtain ⟨P, ⟨u⟩⟩ := (frame S).exists_obj M inferInstance h
  obtain ⟨X, ⟨v⟩⟩ := (S.connective P).1 (DerivedCategory.TStructure.t.isLE_of_iso u.symm 0)
  exact ⟨X, ⟨(e X).symm ≪≫ S.ch.mapIso v ≪≫ u⟩⟩

end ArtinAllFields.GammaSpaceModel.AdamsTower
