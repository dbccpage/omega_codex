import Gln.GaussianModel.FiniteCovers.Algebraicity.Flags.DifferenceLaw
import Gln.GaussianModel.Foundations.Motives.FlagGeometry.TensorFactors

noncomputable section
namespace FiniteCoverTheory.Flags
open GaussianFoundations MeasureTheory Filter Topology Set

variable {L M : Type*} [CompleteLattice L] [RankLattice L] [CompleteSpace L] [CompleteLattice M] [RankLattice M] [CompleteSpace M]
  {f : Flag.Map L M} {y z : GaussianFoundations.Flag L} {w : GaussianFoundations.Flag M}

theorem _root_.GaussianFoundations.Flag.Map.IsEmb.isClosed_range (h : f.IsEmb) : IsClosed (range f) := by
  have iso : Isometry f := .of_dist_eq fun X Y => by rw [dist_eq_excess_add_excess, dist_eq_excess_add_excess, h.excess_map₃, h.excess_map₃]
  exact iso.isClosedEmbedding.isClosed_range

theorem _root_.GaussianFoundations.Flag.Map.IsEmb.isLat_range (h : f.IsEmb) : Flag.IsLat (· ∈ range f) := by
  refine ⟨⟨⊥, f.bot⟩, ⟨⊤, f.top⟩, ?_, ?_⟩ <;> rintro _ _ ⟨X, rfl⟩ ⟨Y, rfl⟩
  exacts [⟨X ⊓ Y, h.2 X Y⟩, ⟨X ⊔ Y, h.sup X Y⟩]

theorem dist_map_add_independent (hf : f.IsEmb) (h : ∀ X t, rk (f X ⊓ w t) = rk X * rk (w t)) :
    dist (y.map f + w) (z.map f + w) = dist y z := by
  have F : Flag.Factors (· ∈ range f) (· ∈ closure (range w)) := by
    refine ⟨hf.isLat_range, ⟨?_, ?_, fun a b => ?_, fun a b => ?_⟩, hf.isClosed_range, isClosed_closure, ?_⟩
    · exact mem_closure_of_tendsto w.tendsto_atTop (.of_forall fun t => ⟨t, rfl⟩)
    · exact mem_closure_of_tendsto w.tendsto_atBot (.of_forall fun t => ⟨t, rfl⟩)
    · refine map_mem_closure₂ (f := (· ⊓ ·)) continuous_inf a b ?_
      rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
      exact ⟨s ⊔ t, w.antitone.map_sup s t⟩
    · refine map_mem_closure₂ (f := (· ⊔ ·)) continuous_sup a b ?_
      rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
      exact ⟨s ⊓ t, w.antitone.map_inf s t⟩
    · rintro _ B ⟨X, rfl⟩ m
      have c : IsClosed {B : M | rk (f X ⊓ B) = rk (f X) * rk B} :=
        isClosed_eq (continuous_rk.comp (continuous_const.inf continuous_id)) (continuous_const.mul continuous_rk)
      refine closure_minimal ?_ c m
      rintro _ ⟨t, rfl⟩
      exact (h X t).trans (by rw [hf.1.1])
  rw [dist_eq_d2, dist_eq_d2, ← hf.d2]
  exact F.d2_add_right (fun t => ⟨y t, rfl⟩) (fun t => ⟨z t, rfl⟩) fun t => subset_closure ⟨t, rfl⟩

theorem excess_map_add_independent (hf : f.IsEmb) (h : ∀ X t, rk (f X ⊓ w t) = rk X * rk (w t)) (s : ℝ) :
    Flag.excess (z.map f + w) (y.map f + w) s = Flag.excess z y s := by
  have le (u v : GaussianFoundations.Flag L) (r : ℝ) : Flag.excess (u.map f + w) (v.map f + w) r ≤ Flag.excess u v r := by
    have := Flag.excess_add_le (y := u.map f) (z := v.map f) (y' := w) (z' := w) (a := r) (b := 0)
    rwa [add_zero, gap_self, add_zero, hf.excess] at this
  have one (u : GaussianFoundations.Flag L) : Flag.excess (z.map f + w) (u.map f + w) 1 = Flag.excess z u 1 := by
    have d := dist_sq_eq_calls (u.map f + w) (z.map f + w)
    rw [dist_map_add_independent hf h, dist_sq_eq_calls, mul_right_inj' two_ne_zero] at d
    have ae := (integral_eq_iff_of_ae_le ((integrableOn_call ..).add (integrableOn_call ..))
      ((integrableOn_call ..).add (integrableOn_call ..)) (.of_forall fun r => add_le_add (le z u r) (le u z r))).1 d.symm
    have c {K : Type _} [CompleteLattice K] [RankLattice K] [CompleteSpace K] (p q : GaussianFoundations.Flag K) : Continuous (Flag.excess p q) :=
      continuous_const.call continuous_const continuous_id
    have c' {K : Type _} [CompleteLattice K] [RankLattice K] [CompleteSpace K] (p q : GaussianFoundations.Flag K) : Continuous (Flag.excess p q) :=
      continuous_const.call continuous_const continuous_id
    have e := Measure.eqOn_open_of_ae_eq ae isOpen_Ioi ((c ..).add (c ..)).continuousOn ((c' ..).add (c' ..)).continuousOn
      (mem_Ioi.2 one_pos)
    simp only [Pi.add_apply] at e
    linarith [le z u 1, le u z 1]
  have e := one (y.shift (s - 1))
  rwa [Flag.map_shift, Flag.shift_add, call_shift_left, call_shift_left, add_sub_cancel] at e

theorem excess_map_add_independent_of_capped (hf : f.IsEmb) (_ : Capped y) (_ : Capped z) (_ : Capped w)
    (h : ∀ X t, rk (f X ⊓ w t) = rk X * rk (w t)) (s : ℝ) :
    Flag.excess (z.map f + w) (y.map f + w) s = Flag.excess z y s := excess_map_add_independent hf h s

end FiniteCoverTheory.Flags
