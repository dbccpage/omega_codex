import Mathlib
import Gln.AlgebraicGeometry.Resolution.Resolution.LocalData
import Gln.AlgebraicGeometry.Resolution.Resolution.StrongResolution
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Hironaka

namespace LocalData

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
  [LocallyOfFiniteType f] {s : BlowupSeq X}

private theorem comp_base_apply {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C) (z : ↥A) :
    (a ≫ b).base z = b.base (a.base z) := by
  simp

private theorem iso_base_inv_hom {A B : Scheme.{u}} (e : A ≅ B) (z : ↥B) :
    e.hom.base (e.inv.base z) = z := by
  rw [← comp_base_apply, e.inv_hom_id]
  simp

private theorem mem_support_comap {Z W : Scheme.{u}} (g : Z ⟶ W) (I : W.IdealSheafData)
    (z : ↥Z) (hz : g.base z ∈ I.support) : z ∈ (I.comap g).support := by
  rw [Scheme.IdealSheafData.support_comap]
  exact hz

theorem centersOver_singularLocus (d : LocalData k f s) :
    s.CentersOver ((singularLocus f : TopologicalSpace.Closeds ↥X) : Set ↥X) := by
  intro i hi x hx
  obtain ⟨i₀, u, hu⟩ : ∃ (i₀ : d.cover.I₀) (u : ↥(d.cover.X i₀)),
      (d.cover.f i₀).base u = (s.structMap i).base x := by
    obtain ⟨u, hu⟩ := d.cover.covers ((s.structMap i).base x)
    exact ⟨d.cover.idx ((s.structMap i).base x), u, hu⟩
  obtain ⟨w, hw1, hw2⟩ := Scheme.Pullback.exists_preimage_pullback u x hu
  have hw1' : (pullback.fst (d.cover.f i₀) (s.structMap i)).base w = u := hw1
  have hw2' : (pullback.snd (d.cover.f i₀) (s.structMap i)).base w = x := hw2
  have hws : w ∈ ((s.center i).comap (pullback.snd (d.cover.f i₀) (s.structMap i))).support := by
    refine mem_support_comap _ _ _ ?_
    rw [hw2']
    exact hx
  obtain ⟨l, hl, hr⟩ := (d.reindex_retention i₀ i hi).2 ⟨w, hws⟩
  subst hr
  have ht : ((d.chartIso i₀ l hl.le).inv.base w) ∈ ((d.seq i₀).center l).support := by
    rw [d.center_chartIso i₀ l hl]
    refine mem_support_comap _ _ _ ?_
    rw [comp_base_apply, iso_base_inv_hom, hw2']
    exact hx
  have key : ((d.seq i₀).structMap l).base ((d.chartIso i₀ l hl.le).inv.base w)
      = (pullback.fst (d.cover.f i₀) (s.structMap (d.reindex i₀ l))).base w := by
    rw [← d.chartIso_hom_fst i₀ l hl.le, comp_base_apply, iso_base_inv_hom]
  have hres := d.isResolution i₀
  unfold Hironaka.IsStrongResolution at hres
  obtain ⟨-, -, -, -, hC, -⟩ := hres
  have hCt : ((d.seq i₀).structMap l).base ((d.chartIso i₀ l hl.le).inv.base w) ∈
      ((singularLocus (d.cover.f i₀ ≫ f) : TopologicalSpace.Closeds ↥(d.cover.X i₀)) :
        Set ↥(d.cover.X i₀)) := hC l hl _ ht
  rw [← d.singularLocus_chart i₀] at hCt
  have hfin : (d.cover.f i₀).base
      (((d.seq i₀).structMap l).base ((d.chartIso i₀ l hl.le).inv.base w)) ∈
      ((singularLocus f : TopologicalSpace.Closeds ↥X) : Set ↥X) := hCt
  show (s.structMap (d.reindex i₀ l)).base x ∈
    ((singularLocus f : TopologicalSpace.Closeds ↥X) : Set ↥X)
  rw [← hu, ← hw1', ← key]
  exact hfin

end LocalData

end Hironaka
