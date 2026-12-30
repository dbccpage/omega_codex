import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
open CategoryTheory Limits Opposite GrothendieckTopology
noncomputable section
namespace EtaleCohomologyTheory
universe u
variable {Λ : Type} [CommRing Λ] {C : Type u} [Category.{0} C] {K : GrothendieckTopology C} (Φ : K.Point.{0})
  {J : Type} [SmallCategory J] [IsFiltered J] {F : J ⥤ Sheaf K (ModuleCat.{0} Λ)} {c : Cocone F}

lemma lc_germ_eq {P : Cᵒᵖ ⥤ ModuleCat.{0} Λ} {V W : C} (v : Φ.fiber.obj V) (w : Φ.fiber.obj W)
    (a : P.obj (op V)) (b : P.obj (op W)) (h : Φ.toPresheafFiber V v P a = Φ.toPresheafFiber W w P b) :
    ∃ (Y : C) (f : Y ⟶ V) (g : Y ⟶ W) (y : Φ.fiber.obj Y), Φ.fiber.map f y = v ∧ Φ.fiber.map g y = w ∧
      P.map f.op a = P.map g.op b := by
  obtain ⟨⟨mm⟩, ⟨l, hl⟩, ⟨r, hr⟩, -⟩ := IsCofilteredOrEmpty.cone_objs (C := Φ.fiber.Elements) ⟨v⟩ ⟨w⟩
  rename_i M
  have hl : Φ.fiber.map (show M ⟶ V from l) mm = v := hl
  have hr : Φ.fiber.map (show M ⟶ W from r) mm = w := hr
  rw [← hl, ← hr, ← Φ.toPresheafFiber_w_apply, ← Φ.toPresheafFiber_w_apply, Φ.toPresheafFiber_eq_iff'] at h
  obtain ⟨Y, f, y, hy, h⟩ := h
  refine ⟨Y, f ≫ (show M ⟶ V from l), f ≫ (show M ⟶ W from r), y, by rw [Functor.map_comp_apply, hy, hl],
    by rw [Functor.map_comp_apply, hy, hr], ?_⟩
  simpa only [op_comp, Functor.map_comp, ModuleCat.comp_apply] using h

theorem exists_section_lift_at_point (hc : IsColimit c) (W : C) (w : Φ.fiber.obj W) (s : c.pt.obj.obj (op W)) :
    ∃ (W' : C) (p : W' ⟶ W) (w' : Φ.fiber.obj W') (j : J) (t : (F.obj j).obj.obj (op W')),
      Φ.fiber.map p w' = w ∧ (c.ι.app j).hom.app (op W') t = c.pt.obj.map p.op s := by
  have h1 := isColimitOfPreserves Φ.sheafFiber hc
  obtain ⟨j, q, hq⟩ := Concrete.isColimit_exists_rep _ h1 (Φ.toPresheafFiber W w c.pt.obj s)
  obtain ⟨V, v, t, rfl⟩ := Φ.toPresheafFiber_jointly_surjective (P := (F.obj j).obj) q
  change Φ.presheafFiber.map (c.ι.app j).hom (Φ.toPresheafFiber V v (F.obj j).obj t) = _ at hq
  rw [Φ.toPresheafFiber_naturality_apply] at hq
  obtain ⟨Y, f, g, y, hf, hg, h⟩ := lc_germ_eq Φ v w _ _ hq
  refine ⟨Y, g, y, j, (F.obj j).obj.map f.op t, hg, ?_⟩
  exact (NatTrans.naturality_apply (c.ι.app j).hom f.op t).trans h

theorem exists_map_eq_zero_at_point (hc : IsColimit c) (W : C) (w : Φ.fiber.obj W) (j : J) (s : (F.obj j).obj.obj (op W))
    (h : (c.ι.app j).hom.app (op W) s = 0) :
    ∃ (W' : C) (p : W' ⟶ W) (w' : Φ.fiber.obj W') (k : J) (a : j ⟶ k),
      Φ.fiber.map p w' = w ∧ (F.map a).hom.app (op W') ((F.obj j).obj.map p.op s) = 0 := by
  have h1 := isColimitOfPreserves Φ.sheafFiber hc
  have h2 : (Φ.sheafFiber.mapCocone c).ι.app j (Φ.toPresheafFiber W w (F.obj j).obj s) =
      (Φ.sheafFiber.mapCocone c).ι.app j 0 := by
    rw [map_zero]
    change Φ.presheafFiber.map (c.ι.app j).hom (Φ.toPresheafFiber W w (F.obj j).obj s) = 0
    rw [Φ.toPresheafFiber_naturality_apply, h, map_zero]
  obtain ⟨k, f, g, hfg⟩ := Concrete.isColimit_exists_of_rep_eq _ h1 _ _ h2
  rw [map_zero] at hfg
  change Φ.presheafFiber.map (F.map f).hom (Φ.toPresheafFiber W w (F.obj j).obj s) = 0 at hfg
  have h0 : (ConcreteCategory.hom (Φ.toPresheafFiber W w (F.obj k).obj)) 0 = 0 := map_zero _
  rw [Φ.toPresheafFiber_naturality_apply, ← h0, Φ.toPresheafFiber_eq_iff'] at hfg
  obtain ⟨Y, p, y, hy, h3⟩ := hfg
  refine ⟨Y, p, y, k, f, hy, ?_⟩
  rw [map_zero] at h3
  exact (NatTrans.naturality_apply (F.map f).hom p.op s).trans h3

end EtaleCohomologyTheory
