import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.HomologyTheory.DeformationRetraction
namespace ArtinAllFields.Tr.HomologyTheory
open CategoryTheory Limits Simplicial

variable {p : ℕ} [Fact p.Prime] (h : HomologyTheory p) {X Y X' Y' : SSet.{0}}

theorem exists_finite (i : ℤ) (x : (h.H i).obj X) : ∃ A : X.Subcomplex, SSet.Finite A.toSSet ∧ ∃ y, (h.H i).map A.ι y = x :=
  let ⟨A, e⟩ := CellularHomologyTheory.union_surj h CellularHomologyTheory.finiteSubcomplexes_monotone CellularHomologyTheory.exists_finiteSubcomplex_mem x; ⟨A.1, A.2, e⟩

theorem exists_finite_zero [X.Finite] (f : X ⟶ Y) (i : ℤ) (x : (h.H i).obj X) (hx : (h.H i).map f x = 0) :
    ∃ (A : Y.Subcomplex) (g : X ⟶ A.toSSet), SSet.Finite A.toSSet ∧ g ≫ A.ι = f ∧ (h.H i).map g x = 0 := by
  obtain ⟨A, l, e⟩ := CellularHomologyTheory.union_zero h CellularHomologyTheory.finiteSubcomplexes_monotone CellularHomologyTheory.exists_finiteSubcomplex_mem ⟨SSet.Subcomplex.range f, inferInstance⟩
    ((h.H i).map (SSet.Subcomplex.toRange f) x) ((CellularHomologyTheory.mm h _ _ _).trans hx)
  exact ⟨A.1, SSet.Subcomplex.toRange f ≫ SSet.Subcomplex.homOfLE l, A.2, rfl, (CellularHomologyTheory.mm h _ _ _).symm.trans e⟩

theorem map_homotopy {f g : X ⟶ Y} (H : SSet.Homotopy f g) (i : ℤ) : (h.H i).map f = (h.H i).map g := by
  simpa only [← Functor.map_comp, H.h₀, H.h₁] using CellularHomologyTheory.map_ι₀ h =≫ (h.H i).map H.h

theorem surj_range (f : X ⟶ Y) (d : ℕ) (hf : ∀ j ≤ d + 2, IsIso (SSet.homologyMap f (ModuleCat.of (ZMod p) (ZMod p)) j))
    [Y'.HasDimensionLT d] (v : Y' ⟶ Y) (i : ℤ) (y : (h.H i).obj Y') : ∃ x, (h.H i).map f x = (h.H i).map v y := by
  obtain ⟨Z, g, r, _, hr, rfl⟩ := CellularHomologyTheory.factor f
  obtain ⟨s, e, -⟩ := id hr
  obtain ⟨x, k⟩ := CellularHomologyTheory.surj_mono h g (n := d) (fun j l => hr.cancel (hf j (by omega))) (v ≫ s) (le_sup_of_le_right (CellularHomologyTheory.range_le_sk _ d)) y
  exact ⟨x, by rw [← CellularHomologyTheory.mm, k, CellularHomologyTheory.mm, Category.assoc, e, Category.comp_id]⟩

theorem inj_range (f : X ⟶ Y) (d : ℕ) (hf : ∀ j ≤ d + 2, IsIso (SSet.homologyMap f (ModuleCat.of (ZMod p) (ZMod p)) j))
    [X'.HasDimensionLT d] [Y'.HasDimensionLT d] (f' : X' ⟶ Y') (u : X' ⟶ X) (v : Y' ⟶ Y) (hc : u ≫ f = f' ≫ v) (i : ℤ)
    (x : (h.H i).obj X') (hx : (h.H i).map f' x = 0) : (h.H i).map u x = 0 := by
  obtain ⟨Z, g, r, _, hr, rfl⟩ := CellularHomologyTheory.factor f
  obtain ⟨s, -, ⟨H⟩⟩ := id hr
  refine CellularHomologyTheory.inj_mono h g (n := d + 2) (fun j l => hr.cancel (hf j l.le)) _ ?_
  have := SSet.hasDimensionLT_prod X' Δ[1] d 2 (d + 2)
  let L {W : SSet.{0}} [W.HasDimensionLT (d + 2)] (a : W ⟶ Z) :=
    SSet.Subcomplex.lift a (B := CellularHomologyTheory.fil (SSet.Subcomplex.range g) (d + 2)) (le_sup_of_le_right (CellularHomologyTheory.range_le_sk _ _))
  have e0 : u ≫ SSet.Subcomplex.lift g le_sup_left = SSet.ι₀ ≫ L (MonoidalCategory.whiskerRight (u ≫ g) Δ[1] ≫ H.h) :=
    (cancel_mono (SSet.Subcomplex.ι _)).1 ((u ≫ g) ≫= H.h₀).symm
  have e1 : SSet.ι₁ ≫ L (MonoidalCategory.whiskerRight (u ≫ g) Δ[1] ≫ H.h) = f' ≫ L (v ≫ s) :=
    (cancel_mono (SSet.Subcomplex.ι _)).1 (((u ≫ g) ≫= H.h₁).trans (hc =≫ s))
  rw [CellularHomologyTheory.mm, e0, Functor.map_comp, CellularHomologyTheory.map_ι₀, ← Functor.map_comp, e1, ← CellularHomologyTheory.mm, hx, map_zero]

theorem isIso_map (f : X ⟶ Y) (hf : ∀ j, IsIso (SSet.homologyMap f (ModuleCat.of (ZMod p) (ZMod p)) j)) (i : ℤ) :
    IsIso ((h.H i).map f) := by
  obtain ⟨Z, g, r, _, hr, rfl⟩ := CellularHomologyTheory.factor f
  rw [Functor.map_comp]
  exact IsIso.comp_isIso' (CellularHomologyTheory.iso_mono h g fun j => hr.cancel (hf j)) (hr.isIso h i)

end ArtinAllFields.Tr.HomologyTheory
