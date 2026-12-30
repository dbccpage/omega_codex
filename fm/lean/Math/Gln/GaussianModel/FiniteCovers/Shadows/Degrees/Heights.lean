import Gln.GaussianModel.FiniteCovers.Shadows.Degrees.FlagShadow
import Gln.GaussianModel.FiniteCovers.Shadows.Degrees.AlgebraicSheaves
import Gln.GaussianModel.FiniteCovers.Shadows.Degrees.LatticeSteps
import Gln.GaussianModel.Foundations.Sheaves.Main

namespace FiniteCoverTheory.Shadows
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Galois GaussianFoundations.Sheaf MeasureTheory Set Filter Topology
open scoped ENNReal
variable {L : Lin} [World L] {Z : Flow} {Ω : SubField L} {A : L.SubspaceFlag} {a b : ℝ} {g : L.Sub Unit → ℝ}

namespace Raise
variable [Sheaves L] {F : L.Sheaf Unit} (full : sat F = ⊤) (c : Continuous g) (e : ∀ X, Bdl X → Sheaf.height (sheaf X ⊓ F) = ht X + g X)
include full c e

theorem colength_mem (X) : g X ∈ Icc 0 (Sheaf.height F) := by
  refine Degrees.dense.induction (P := fun X => g X ∈ Icc 0 (Sheaf.height F)) (fun X (x : Bdl X) => ?_) (isClosed_Icc.preimage c) X
  exact ⟨by simpa [e X x, full, sat_sheaf x] using ht_sat_le (sheaf X ⊓ F), by simpa [e X x, x] using Sheaf.height_inf_le (sheaf X) F⟩

theorem height_le (h : Closure Ω) (st : HasSteps (Ω ·) (Bdl ·) fun X : L.Sub Unit => -Sheaf.height (sheaf X ⊓ F)) (l : a ≤ b) (s : A.LawSupportedIn (Icc a b)) :
    (shade Ω A).height + .ofReal (∫ τ in a..b, g (shade Ω A τ)) ≤ A.height + .ofReal (∫ τ in a..b, g (A τ)) := by
  have mem := colength_mem full c e
  let S : Super (L.Sub Unit) :=
    { P := (Bdl ·), d := fun X => -Sheaf.height (sheaf X ⊓ F), nonempty := ⟨⊥, Bdl.bot⟩, sup := Bdl.sup, inf := Bdl.inf
      super := fun x y => by linarith [height_submodular F full x y]
      bounded := ⟨0, by simp⟩
      closed := fun C => isClosed_iff_frequently.2 fun X f => by
        have key (ε : ℝ) (p : 0 < ε) : Bdl X ∧ ht X ≤ -C - g X + ε :=
          isClosed_iff_frequently.1 (Degrees.closed _) X ((f.and_eventually ((c.tendsto X).eventually_const_lt (sub_lt_self _ p))).mono
            fun Y ⟨⟨y, l⟩, k⟩ => ⟨y, by linarith [e Y y]⟩)
        exact ⟨(key 1 one_pos).1, le_of_forall_pos_le_add fun ε p => by linarith [e X (key ε p).1, (key ε p).2]⟩ }
  have moved {A : L.SubspaceFlag} (s : A.LawSupportedIn (Icc a b)) : (A.shift (-a)).LawSupportedIn (Icc 0 (b - a)) := by
    rw [lawSupportedIn_Icc_iff] at s ⊢; exact ⟨by simpa using s.1, fun t k => by rw [shift_apply]; exact s.2 _ (by linarith)⟩
  have total {A : L.SubspaceFlag} (s : A.LawSupportedIn (Icc a b)) :
      ∫⁻ t in Ioc 0 (b - a), loss S (A.shift (-a) t) = A.height + .ofReal (∫ τ in a..b, g (A τ)) := by
    have k (X) : loss S X = extendedHeight X + .ofReal (g X) := by
      by_cases x : Bdl X
      · simp [loss, S, extendedHeight, x, e X x, ENNReal.ofReal_add (Degrees.ht_nonneg x) (mem X).1]
      · simp [loss, S, extendedHeight, x]
    have m : Measurable fun t => g (A.shift (-a) t) := measurable_of_Ioi fun _ => (A.shift (-a)).measurableSet_step (isOpen_Ioi.preimage c)
    obtain ⟨p, q⟩ := lawSupportedIn_Icc_iff.1 (moved s)
    simp only [k]
    rw [lintegral_add_left (measurable_extendedHeight _), setLIntegral_eq_of_support_subset (f := fun t => extendedHeight (A.shift (-a) t)),
      ← ofReal_integral_eq_lintegral_ofReal (.of_mem_Icc _ _ m.aemeasurable (.of_forall fun _ => mem _)) (.of_forall fun _ => (mem _).1),
      ← intervalIntegral.integral_of_le (sub_nonneg.2 l), ← height_shift A (-a), GaussianFoundations.Flag.height]
    · simp [intervalIntegral.integral_comp_add_right fun t => g (A t)]
    · exact fun t n => ⟨not_le.1 fun x => n (by beta_reduce; rw [top_unique (p.ge.trans (step_le _ x)), eheight_top]),
        not_lt.1 fun x => n (by beta_reduce; rw [q t x, eheight_bot])⟩
  rw [← total s, ← total (shade_lawSupportedIn_Icc s)]
  exact lintegral_shadow_le (by simp [S]) Bdl.bot Bdl.top (isLat_class Ω.toClass) (Ω.closed _)
    (fun X x => Metric.nhds_basis_ball.frequently_iff.2 fun ε p => (h.dense x p).imp fun Y y => ⟨Metric.mem_ball'.2 y.2.2, y.1, y.2.1⟩)
    st (sub_nonneg.2 l) (moved s) ((isShadow_shade Ω A).flag_shift _)

end Raise

theorem Closure.height_shade_le (h : Closure Ω) (A : L.SubspaceFlag) : (shade Ω A).height ≤ A.height := by
  obtain ⟨z, t, k⟩ := Raise.exists_bounded A
  refine height_le_of_tendsto (Raise.converges_shade Ω t).tendsto (.of_forall fun n => le_trans ?_ (k n).2.2.1)
  obtain ⟨a, b, l, s⟩ := (k n).2.1
  simpa using Raise.height_le (g := fun _ => 0) (sat_ideals fun _ => 0) continuous_const (fun X x => by simp [ideal_zero, x]) h
    (Raise.hasSteps_ideals h.steps (fun _ => le_rfl) fun _ => .zero) l s

theorem Probe.Over.shade_le [Sheaves L] [Places L] {P : Probe L Z} (o : P.Over Ω) (h : Closure Ω) {F : L.Sheaf Unit} (m : P.sheaves Ω F)
    (full : sat F = ⊤) (c : Continuous g) (e : ∀ X, Bdl X → Sheaf.height (sheaf X ⊓ F) = ht X + g X) (l : a ≤ b) (s : A.LawSupportedIn (Icc a b))
    (f : A.height ≠ ∞) : (shade Ω A).height.toReal + ∫ τ in a..b, g (shade Ω A τ) ≤ A.height.toReal + ∫ τ in a..b, g (A τ) := by
  have p (A : L.SubspaceFlag) : 0 ≤ ∫ τ in a..b, g (A τ) := intervalIntegral.integral_nonneg l fun _ _ => (Raise.colength_mem full c e _).1
  have k := Raise.height_le full c e h (by
    obtain ⟨_, _, V, X, f, v, x, y, rfl⟩ := Probe.sheaves_iff.1 m
    exact (Raise.hasSteps_ideals h.steps (fun i => (v i).nonneg) fun i => o.div (v i)).map x y (by simpa [sat_sheaf y] using full)) l s
  simpa [ENNReal.toReal_add, f, ne_top_of_le_ne_top f (h.height_shade_le A), p] using ENNReal.toReal_mono (by simp [f]) k

end FiniteCoverTheory.Shadows
