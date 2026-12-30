import Gln.GaussianModel.FormsAsCovers.Boundary.FormalLimit.Defs

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Boundary.Tower
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes FormsAsCovers.Tests FormsAsCovers.Tests.Mods FormsAsCovers.Tests.Limit FormsAsCovers.Boundary.Big
open RamanujanBound.Descent (cone toCone tri_cone ext_cone coneCongr coneMap ext_comp)
open Real Pretriangulated
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {y : Form 𝒜} {σ : Slicing (𝔸.Mod R)} {θ : ℝ} {M N : 𝔸.Mod R} {E F F' V V' : 𝔸.Large R}

theorem upper_of_above (h : σ.above θ M) : σ.Upper θ M.obj := fun _ b => FinPart.perp_iff.1 (b.perp h)

theorem perp_one (b : σ.below (θ + π) M) (u : σ.Upper θ E) : Perp (M.obj⟦(1 : ℤ)⟧) E :=
  (u _ (b.shift 1)).retract_left (FinPart.shiftIso M 1).symm.retract

theorem perp_two (b : σ.below (θ + π) M) (u : σ.Upper θ E) : Perp (M.obj⟦(1 : ℤ)⟧⟦(1 : ℤ)⟧) E :=
  (perp_one (b.shift 1) u).retract_left ((shiftFunctor _ 1).mapIso (FinPart.shiftIso M 1)).symm.retract

theorem perp_shift (h : Perp E F) : Perp (E⟦(1 : ℤ)⟧) (F⟦(1 : ℤ)⟧) := fun f => by
  obtain ⟨f, rfl⟩ := (shiftFunctor _ (1 : ℤ)).map_surjective f
  simp [h f]

namespace Ladder
variable (A : Ladder y σ θ) (k : ℕ)

theorem comm_hom : (A.q k).hom ≫ (A.e k).hom ≫ (𝔸.twist R y.g).map (A.ι k).hom = (A.Q (k + 1)).obj.times y.cen y.g := congr($(A.comm k).hom)

theorem comm_left : (A.ι k).hom ≫ (A.q k).hom ≫ (A.e k).hom = (A.Q k).obj.times y.cen y.g :=
  congrArg InducedCategory.Hom.hom <| ((tri_cone (A.ι k)).map (tw y.g)).cancel_left ((A.below k).perp ((A.above_ι k).shift (θ := θ + π) (-1)))
    (u := A.ι k ≫ A.q k ≫ A.e k) (v := mulBy y _) (by simp only [Category.assoc, A.comm]; exact ObjectProperty.hom_ext _ (comp_times _))

variable {A k} {g' : _ ⟶ F'} {δ' : F' ⟶ (A.Q (k + 1)).obj⟦(1 : ℤ)⟧} (t' : Triangle.mk ((A.Q (k + 1)).obj.times y.cen y.g) g' δ' ∈ distTriang _)
include t'

theorem upper {w : (A.Q 0).obj⟦(1 : ℤ)⟧ ⟶ F'} {β : F' ⟶ V} (t : IsTri w β) (e : w ≫ δ' = (A.j (k + 1)).hom⟦1⟧') : σ.Upper θ V := by
  have rot {E F V : 𝔸.Large R} {f : E ⟶ F} {g : F ⟶ V} {δ} (t : Triangle.mk f g δ ∈ distTriang _) : IsTri δ (f⟦(1 : ℤ)⟧') := by
    simpa using (isTri_of_mem (rot_of_distTriang _ (rot_of_distTriang _ t))).neg_right
  obtain ⟨u, v, s, -, c⟩ := t.exists_octahedron (rot t') (e ▸ (FinPart.isTri_iff.1 (A.tri k)).shift 1)
  obtain rfl : v = (A.e k ≫ (tw y.g).map (A.ι k)).hom⟦1⟧' :=
    ((FinPart.isTri_iff.1 (A.tri k)).shift 1).cancel_right (perp_shift (perp_one (A.below 0) (upper_of_above (A.above (k + 1)))))
      (c.trans (A.comm_hom k ▸ Functor.map_comp ..))
  obtain ⟨_, m⟩ := FinPart.isTri_iff.1 (tri_cone (A.e k ≫ (tw y.g).map (A.ι k)))
  exact (upper_of_above ((ext_comp rfl).above₂ (A.above_e k) ((A.above_ι k).of_iso (coneMap ..).symm))).retract (s.cocone_unique (rot m)).choose.retract

theorem factors {g : _ ⟶ F} {f : F ⟶ F'} {w : (A.Q 0).obj⟦(1 : ℤ)⟧ ⟶ F} {β : F ⟶ V} {β' : F' ⟶ V'} {b : V ⟶ V'}
    (t : IsTri ((A.Q k).obj.times y.cen y.g) g) (comm : g ≫ f = (𝔸.twist R y.g).map (A.ι k).hom ≫ g') (s : IsTri w β) (s' : IsTri (w ≫ f) β')
    (e : (w ≫ f) ≫ δ' = (A.j (k + 1)).hom⟦1⟧') (next : β ≫ b = f ≫ β') : ∃ (u : V ⟶ (cone (A.e k)).obj) (v : _), u ≫ v = b := by
  have up := upper t' s' e
  have c := FinPart.isTri_iff.1 (tri_cone (A.e k))
  obtain ⟨c₁, e₁⟩ := t.desc (toCone (A.e k)).hom (by simp only [← A.comm_left, Category.assoc, c.zero, comp_zero])
  obtain ⟨u, rfl⟩ := s.desc c₁ (perp_one (A.below 0) (upper_of_above (A.above_e k)) _)
  obtain ⟨v, e₂⟩ := c.desc ((𝔸.twist R y.g).map (A.ι k).hom ≫ g' ≫ β') <| (FinPart.isTri_iff.1 (A.tri k)).cancel_right (perp_one (A.below 0) up) <| by
    rw [comp_zero, reassoc_of% A.comm_hom k]; exact ((isTri_of_mem t').zero_assoc _).trans zero_comp
  refine ⟨u, v, s.cancel_right (perp_two (A.below 0) up) (t.cancel_right (perp_one (A.below k) up) ?_)⟩
  rw [reassoc_of% e₁, e₂, next, reassoc_of% comm]

end Ladder
end FormsAsCovers.Boundary.Tower
