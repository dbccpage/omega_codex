import Gln.GaussianModel.FiniteCovers.Algebraicity.Flags.Basic

noncomputable section
namespace FiniteCoverTheory.Flags
open GaussianFoundations MeasureTheory Filter Topology Set

variable {L M N : Type*} [CompleteLattice L] [RankLattice L] [CompleteSpace L] [CompleteLattice M] [RankLattice M] [CompleteSpace M]
  [CompleteLattice N] [RankLattice N] [CompleteSpace N] {f : Flag.Map L M} {g : Flag.Map M N} {a b : ℝ}

theorem integrableOn_call (y z : GaussianFoundations.Flag L) (a : ℝ) : IntegrableOn (Flag.excess z y) (Ioi a) := by
  have i := (Flag.integral_posPart_sq (P := Flag.joint z y) (X := fun p => p.1 - p.2) (by fun_prop) (Flag.memLp_sub z y)).1
  have j : IntegrableOn (Flag.excess z y) (Icc a 0) := ((Flag.antitone_excess z y).antitoneOn _).integrableOn_isCompact isCompact_Icc
  exact (j.union i).mono_set fun t l => (le_or_gt t 0).imp (fun k => ⟨le_of_lt l, k⟩) id

theorem dist_sq_eq_calls (y z : GaussianFoundations.Flag L) : dist y z ^ 2 = 2 * ∫ s in Ioi 0, Flag.excess z y s + Flag.excess y z s := by
  have i := (Flag.integral_sq_eq (P := Flag.joint z y) (X := fun p => p.1 - p.2) (by fun_prop) (Flag.memLp_sub z y)).2
  rw [dist_comm, dist_eq_d2, Flag.d2_sq_eq_integral, i]
  simp only [Flag.excess, neg_sub, Flag.integral_swap z y]

theorem map_clip (f : Flag.Map L M) (y : GaussianFoundations.Flag L) (a b : ℝ) : (clip y a b).map f = clip (y.map f) a b :=
  GaussianFoundations.Flag.ext fun t => by
    simp only [Flag.map_apply, clip_apply_eq_ite, apply_ite f, Flag.Map.top, Flag.Map.bot]
theorem _root_.GaussianFoundations.Flag.Map.IsSpec.displ_of (h : f.IsSpec) {y z : GaussianFoundations.Flag L} (e : ∀ s t, f (y s ⊓ z t) = f (y s) ⊓ f (z t)) :
    differenceLaw (y.map f) (z.map f) = differenceLaw y z := by
  rw [differenceLaw, h.joint_eq e, differenceLaw]
theorem _root_.GaussianFoundations.Flag.Map.IsEmb.differenceLaw_map (h : f.IsEmb) (y z : GaussianFoundations.Flag L) : FiniteCoverTheory.Flags.differenceLaw (y.map f) (z.map f) = FiniteCoverTheory.Flags.differenceLaw y z :=
  h.toIsSpec.displ_of fun _ _ => h.2 _ _

section
variable {L M : Type*} [Lattice L] [BoundedOrder L] [RankLattice L] [Lattice M] [BoundedOrder M] [RankLattice M] (f : Flag.Map L M)

theorem _root_.GaussianFoundations.Flag.Map.monotone : Monotone f := f.mono'
theorem inCap_map {y : GaussianFoundations.Flag L} (k : y ∈ Set.Icc (Flag.const a) (Flag.const b)) : y.map f ∈ Set.Icc (Flag.const a) (Flag.const b) :=
  ⟨by simpa using Flag.map_mono f k.1, by simpa using Flag.map_mono f k.2⟩
theorem map_congr {f f' : Flag.Map L M} (e : ∀ X, f X = f' X) (y : GaussianFoundations.Flag L) : y.map f = y.map f' :=
  GaussianFoundations.Flag.ext fun t => by simp only [Flag.map_apply, e]
end

end FiniteCoverTheory.Flags

namespace GaussianFoundations.Flag.Map
open FiniteCoverTheory.Flags MeasureTheory Set

variable {L M N : Type*} [Lattice L] [BoundedOrder L] [RankLattice L] [Lattice M] [BoundedOrder M] [RankLattice M]
  [Lattice N] [BoundedOrder N] [RankLattice N] {f : Map L M} {g : Map M N}

def copy (g : Map L M) (f : L → M) (e : ⇑g = f) : Map L M := ⟨f, e ▸ g.mono', e ▸ g.bot', e ▸ g.top', e ▸ g.bound'⟩
theorem copy_eq (g : Map L M) (f e) : g.copy f e = g := DFunLike.coe_injective e.symm
theorem isSpec_ofRk (f : L → M) (a b c) : (ofRk f a b c).IsSpec := ⟨c⟩
theorem isEmb_ofRk (f : L → M) (a b c) (inf : ∀ X Y, f (X ⊓ Y) = f X ⊓ f Y) : (ofRk f a b c).IsEmb := ⟨⟨c⟩, inf⟩

namespace IsSpec
theorem comp (k : g.IsSpec) (h : f.IsSpec) : (g.comp f).IsSpec :=
  ⟨fun a => (k.1 (f a)).trans (h.1 a)⟩

variable (h : f.IsSpec) (y z : Flag L)
include h

theorem rk_top : rk (⊤ : M) = rk (⊤ : L) := by
  rw [← h.1, f.top]
theorem exc_map_map_le (X Y : L) : exc (f X) (f Y) ≤ exc X Y := by
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, h.1, ← h.1 (X ⊓ Y)]
  exact sub_le_sub_left (rk_mono (f.inf_le X Y)) _
theorem dist_map_le : Dist.dist (y.map f) (z.map f) ≤ Dist.dist y z := h.d2_le y z
theorem continuous_map : Continuous (Flag.map · f) :=
  (LipschitzWith.mk_one fun y z => h.dist_map_le y z).continuous
end IsSpec

namespace IsEmb
protected theorem id : (Map.id : Map L L).IsEmb := ⟨⟨fun _ => rfl⟩, fun _ _ => rfl⟩
theorem comp (k : g.IsEmb) (h : f.IsEmb) : (g.comp f).IsEmb :=
  ⟨k.toIsSpec.comp h.toIsSpec, fun a b => by rw [comp_apply, comp_apply, comp_apply, h.2, k.2]⟩

variable (h : f.IsEmb) (y z : Flag L)
include h

theorem excess_map₃ (X Y : L) : exc (f X) (f Y) = exc X Y := by
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← h.2, h.1.1, h.1.1]
theorem le_iff {X Y : L} : f X ≤ f Y ↔ X ≤ Y := by rw [← excess_eq_zero₂, h.excess_map₃, excess_eq_zero₂]
theorem injective : Function.Injective f := by
  intro X Y e
  rw [← dist_eq_zero, dist_eq_excess_add_excess, ← h.excess_map₃, ← h.excess_map₃ Y, e, excess_self₃, add_zero]
theorem map_inf : (y ⊓ z).map f = y.map f ⊓ z.map f :=
  GaussianFoundations.Flag.ext fun t => by simp only [map_apply, Flag.inf_apply, h.2]
theorem map_sup : (y ⊔ z).map f = y.map f ⊔ z.map f :=
  GaussianFoundations.Flag.ext fun t => by simp only [map_apply, Flag.sup_apply, h.sup]
theorem excess (s : ℝ) : Flag.excess (y.map f) (z.map f) s = Flag.excess y z s := by
  rw [Flag.excess, h.joint, Flag.excess]
theorem dist_map : Dist.dist (y.map f) (z.map f) = Dist.dist y z := h.d2 y z
theorem map_le {y z : Flag L} : y.map f ≤ z.map f ↔ y ≤ z := by
  simp only [Flag.le_def, map_apply, h.le_iff]
theorem map_injective : Function.Injective (Flag.map · f) := fun _ _ => h.map_inj.1
end IsEmb

end GaussianFoundations.Flag.Map
