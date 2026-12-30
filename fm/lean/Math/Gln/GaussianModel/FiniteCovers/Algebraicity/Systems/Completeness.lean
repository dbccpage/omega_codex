import Gln.GaussianModel.FiniteCovers.Algebraicity.Systems.System
import Gln.GaussianModel.FiniteCovers.Algebraicity.Systems.Slice
import Gln.GaussianModel.Foundations.Existence.Flags.MeasurableFamilies
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FiniteCoverTheory.Systems.Frame
open GaussianFoundations (Lin World Sited Complete Constants On)
open Entropy (Gauss Model Reg Gates)
open Shtuka₂ FiniteCoverTheory.Flags DivisibilityMarkings.Completion Filter Topology

variable {L K : Lin} [World L] [Sited K] [Complete K] (R : Frame L K) {C : Constants L} {G : Gauss C} {Ω A B : Type}

def member (M : Model G Ω) (y : (R.system G).Flag Ω) : GaussianFoundations.Flag (K.Sub Unit) := GaussianFoundations.Flag.map y (R.ev M)

theorem dist_member (M : Model G Ω) (y z) : dist (R.member M y) (R.member M z) = dist y z := (R.isEmb_ev M).dist_map y z

variable [Finite Ω] [Nonempty Ω] [Finite A] [Nonempty A] [Finite B] [Nonempty B]

theorem member_smul (γ : Gates) (M : Model G Ω) (y) : R.member (γ • M) y = GaussianFoundations.Flag.map (R.member M y) (R.act (G.gate γ)) :=
  (by simp only [member]; exact R.map_ev_smul ..)

theorem on_member {M : Model G Ω} {T : Finset Reg} (h : Carries T M) (y) : (R.member M y).In (On (G.sitesOf T) ·) := by
  simp only [member]; exact fun _ => R.on_ev h _

theorem exists_member {f : Model G Ω → GaussianFoundations.Flag (K.Sub Unit)} (a : ∀ (γ : Gates) M, f (γ • M) = GaussianFoundations.Flag.map (f M) (R.act (G.gate γ)))
    (b : ∀ M (T : Finset Reg), Carries T M → (f M).In (On (G.sitesOf T) ·)) : ∃ y, ∀ M, R.member M y = f M :=
  ⟨(R.glueFlag fun M => (f M)), fun M => R.ev_glueFlag M (by simp [a]) b⟩

theorem member_flag (M : Model G Ω) (l : Lens A Ω) (y) :
    R.member M (l.flag y) = R.member (M.restrict ⟨l.get, l.put, l.get_put, l.put_get, l.put_put⟩) y := by
  refine .trans (congrArg (R.member M) ((l.flag_eq_map y).trans (map_congr (fun X => ?_) y))) (R.map_push_map_ev ..)
  refine (l.sub_apply X).trans ((R.push_push ..).trans (congrArg (R.push · X) (lens_ext (fun _ => rfl) fun _ _ => rfl)))

def _root_.FiniteCoverTheory.Systems.Extends (M : Model G Ω) (j : ℕ) (N : Model G (Ω × B)) : Prop := N.restrict .fst = M ∧ N.restrict .snd = fresh G B j

theorem dist_eq_far {N : Model G (Ω × A)} {N' : Model G (Ω × B)} {T j} (h : Carries T N) (l : T.sup (·.2) < j)
    (e : Extends (N.restrict .fst) j N') (x z) : dist (R.member N x) (R.member N' z) = (flags (R.system G)).far x z := by
  obtain ⟨P, rfl, b, -⟩ := h.exists_prod (carries_fresh G B j)
    (Finset.disjoint_singleton_right.2 fun m => l.not_ge (Finset.le_sup (f := (·.2)) m))
  obtain rfl : N' = P.restrict (.prod .fst .id) := prod_ext e.1 (e.2.trans b.symm)
  refine .trans ?_ (R.dist_member (P.restrict (.ofEquiv (.prodAssoc ..))) ..)
  simp only [member_flag]; rfl

variable {P : ℕ → Type} [∀ n, Finite (P n)] [∀ n, Nonempty (P n)] {x : ∀ n, (R.system G).Flag (Ω × P n)} {M : Model G Ω} {s s' : GaussianFoundations.Flag (K.Sub Unit)}

variable (x M s) in
def IsLim : Prop := ∀ (A : Spare) (z : (R.system G).Flag (Ω × A)) (N : Model G (Ω × A)), N.restrict .fst = M →
  Tendsto (fun n => (flags (R.system G)).far z (x n)) atTop (𝓝 (dist (R.member N z) s))

variable {R}

theorem IsLim.le (h : R.IsLim x M s) {z : (R.system G).Flag (Ω × A)} {N : Model G (Ω × A)} (e : N.restrict .fst = M) {ε}
    (k : ∀ᶠ n in atTop, (flags (R.system G)).far (x n) z < ε) : dist (R.member N z) s ≤ ε :=
  le_of_tendsto (h ⟨A⟩ z N e) (k.mono fun _ l => (LiftableMetricFamily.far_comm ..).trans_le l.le)

theorem IsLim.smul (h : R.IsLim x M s) (γ : Gates) : R.IsLim x (γ • M) (GaussianFoundations.Flag.map s (R.act (G.gate γ))) := fun A z N e => by
  rw [← smul_inv_smul γ N, member_smul, (R.isEmb _).dist_map]
  exact h A z _ (by rw [smul_restrict, e, inv_smul_smul])

section
variable (c : (flags (R.system G)).IsCauchy x)
include c

theorem IsLim.unique (h : R.IsLim x M s) (k : R.IsLim x M s') : s = s' := eq_of_forall_dist_le fun ε p => by
  obtain ⟨A, z, a⟩ := c _ (half_pos p)
  obtain ⟨N, e⟩ := M.exists_extend (.fst : Entropy.Lens (Ω × A) Ω)
  linarith [h.le e a, k.le e a, dist_triangle_left s s' (R.member N z)]

theorem exists_isLim {T : Finset Reg} (h : Carries T M) (b : ℕ) :
    ∃ s, R.IsLim x M s ∧ s.In (On (G.sitesOf {r | r ∈ T ∨ r.2 % 2 = b % 2}) ·) := by
  let j (n) := 2 * (n + T.sup (·.2) + 1) + b
  choose N u v w using fun n => h.exists_prod (carries_fresh G (P n) (j n))
    (Finset.disjoint_singleton_right.2 fun m => (Finset.le_sup (f := (·.2)) m).not_gt (by simp only [reg, j]; omega))
  have far (A : Spare) (z : (R.system G).Flag (Ω × A)) {Q : Model G (Ω × A)} (e : Q.restrict .fst = M) :
      ∀ᶠ n in atTop, dist (R.member Q z) (R.member (N n) (x n)) = (flags (R.system G)).far z (x n) :=
    let ⟨S, k⟩ := exists_carries Q
    (eventually_ge_atTop (S.sup (·.2))).mono fun n l => R.dist_eq_far k (by simp only [j]; omega) ⟨(u n).trans e.symm, v n⟩ ..
  obtain ⟨s, lim⟩ := cauchySeq_tendsto_of_complete (u := fun n => R.member (N n) (x n)) <| Metric.cauchySeq_iff.2 fun ε p => by
    obtain ⟨A, z, a⟩ := c _ (half_pos p)
    obtain ⟨Q, e⟩ := M.exists_extend (.fst : Entropy.Lens (Ω × A) Ω)
    refine (eventually_atTop.1 (a.and (far A z e))).imp fun _ k m a n b => (dist_triangle_left _ _ (R.member Q z)).trans_lt ?_
    rw [(k m a).2, (k n b).2, LiftableMetricFamily.far_comm _ z, LiftableMetricFamily.far_comm _ z]
    linarith [(k m a).1, (k n b).1]
  refine ⟨s, fun A z Q e => (tendsto_const_nhds.dist lim).congr' (far A z e),
    (@IsClosed.preimage _ _ (_) (_) _ F.continuous_val _ (GaussianFoundations.Flag.isClosed_in (On.closed (L := K) (G.sitesOf {r | r ∈ T ∨ r.2 % 2 = b % 2}) Unit))).mem_of_tendsto lim <| .of_forall fun n t =>
      On.mono (R.on_member (w n) _ t) (Set.image_mono (Set.preimage_mono fun r m => ?_))⟩
  exact (Finset.mem_union.1 m).imp_right fun m => by simp [Finset.mem_singleton.1 m, reg, j]

end

variable (R G)

theorem complete : (flags (R.system G)).Complete := by
  intro Ω _ _ P _ _ x c
  choose s h using fun M : Model G Ω => (exists_isLim c (exists_carries M).choose_spec 0).imp fun _ => And.left
  obtain ⟨y, e⟩ := R.exists_member (f := s) (fun γ M => (h _).unique c ((h M).smul γ)) fun M T k t => by
    have on (b) := let ⟨_, l, o⟩ := exists_isLim c k b
      show (s M).In (On (G.sitesOf {r | r ∈ T ∨ r.2 % 2 = b % 2}) ·) from l.unique c (h M) ▸ o
    refine On.mono (On.inter (on 0 t) (on 1 t)) ((Set.image_inter G.site.injective).superset.trans (Set.image_mono fun r m => ?_))
    exact m.1.elim id fun a => m.2.resolve_right (by omega)
  refine ⟨y, tendsto_order.2 ⟨fun _ p => .of_forall fun _ => p.trans_le dist_nonneg, fun ε p => ?_⟩⟩
  obtain ⟨A, z, a⟩ := c _ (half_pos p)
  have N := fresh G (Ω × A) 0
  have : (flags (R.system G)).off z y ≤ ε / 2 := (R.dist_member N ..).ge.trans (by simp only [member_flag, e]; exact (h _).le rfl a)
  exact a.mono fun n l => by linarith [(flags (R.system G)).off_le (x n) z y]

def slices : DivisibilityMarkings.Slices (R.system G) := DivisibilityMarkings.Completion.slices (R.complete G) (R.exact G)

end FiniteCoverTheory.Systems.Frame
