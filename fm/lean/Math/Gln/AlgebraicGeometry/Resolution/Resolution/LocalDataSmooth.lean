import Mathlib
import Gln.AlgebraicGeometry.Resolution.Resolution.LocalData
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

namespace LocalData

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
  [LocallyOfFiniteType f] {s : BlowupSeq X}

theorem chartEmbedding_comp_structMap (d : LocalData k f s) (j : d.cover.I₀) :
    d.chartEmbedding j ≫ (s.topMap ≫ f) = (d.seq j).topMap ≫ (d.cover.f j ≫ f) := by
  rw [← Category.assoc, d.chartEmbedding_comp_topMap j, Category.assoc]

private theorem ringHom_smooth_of_smooth {A B : Scheme.{u}} [AlgebraicGeometry.IsAffine B]
    (g : A ⟶ B) (𝒲 : Scheme.OpenCover.{u, u} A)
    [∀ i, AlgebraicGeometry.IsAffine (𝒲.X i)]
    (hg : AlgebraicGeometry.Smooth g) (i : 𝒲.I₀) :
    RingHom.Smooth ((𝒲.f i ≫ g).appTop.hom) :=
  (AlgebraicGeometry.HasRingHomProperty.iff_of_source_openCover 𝒲).mp hg i

private theorem smooth_of_ringHom_smooth {A B : Scheme.{u}} [AlgebraicGeometry.IsAffine B]
    (g : A ⟶ B) (𝒲 : Scheme.OpenCover.{u, u} A)
    [∀ i, AlgebraicGeometry.IsAffine (𝒲.X i)]
    (h : ∀ i : 𝒲.I₀, RingHom.Smooth ((𝒲.f i ≫ g).appTop.hom)) :
    AlgebraicGeometry.Smooth g :=
  (AlgebraicGeometry.HasRingHomProperty.iff_of_source_openCover 𝒲).mpr h

private theorem chart_smooth (d : LocalData k f s) (j : d.cover.I₀) :
    AlgebraicGeometry.Smooth (d.chartEmbedding j ≫ (s.topMap ≫ f)) := by
  rw [d.chartEmbedding_comp_structMap j]
  exact (d.isResolution j).1

private theorem chart_affine_smooth (d : LocalData k f s) (j : d.cover.I₀)
    (a : ((d.seq j).top.affineCover).I₀) :
    RingHom.Smooth (((((d.seq j).top.affineCover).f a ≫ d.chartEmbedding j)
      ≫ (s.topMap ≫ f)).appTop.hom) := by
  have h := ringHom_smooth_of_smooth (d.chartEmbedding j ≫ (s.topMap ≫ f))
    ((d.seq j).top.affineCover) (chart_smooth d j) a
  rw [Category.assoc]
  exact h

theorem smooth_topMap_comp (d : LocalData k f s) :
    AlgebraicGeometry.Smooth (s.topMap ≫ f) := by
  have hAff : ∀ i : (d.topCover.bind fun j => (d.topCover.X j).affineCover).I₀,
      AlgebraicGeometry.IsAffine
        ((d.topCover.bind fun j => (d.topCover.X j).affineCover).X i) := by
    rintro ⟨j, a⟩
    exact inferInstanceAs (AlgebraicGeometry.IsAffine (((d.topCover.X j).affineCover).X a))
  refine smooth_of_ringHom_smooth (s.topMap ≫ f)
    (d.topCover.bind fun j => (d.topCover.X j).affineCover) ?_
  rintro ⟨j, a⟩
  exact chart_affine_smooth d j a

end LocalData

end Hironaka

end
