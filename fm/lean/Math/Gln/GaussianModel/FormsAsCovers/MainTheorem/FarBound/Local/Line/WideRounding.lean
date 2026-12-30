import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.DefectRanks
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Shifts.Restriction
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Value.Level
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTests.TermwiseAgreement

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Transport Finset Filter Topology Tests.Filtration Robustness.Ranks
open GenericFibreTheory.Rational (Spaces)
open Grand.Limit (Divisors)
open Language.Thick (coh)
open Transport.Frame (irreg)
open FormsAsCovers.Shear (tw)
open Diagonal.PartialClassEmbedding (termMap)
open FormsAsCovers.Near (ThickOn)

section
variable {G B S B' S' : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [Ring B'] [SetLike S' B']
  [AddSubgroupClass S' B'] {𝒜' : G → S'} [GradedRing 𝒜'] {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {M : GrMod 𝒜 (Spaces R)} {E : 𝔸.Mod R} {c h k : G} {η δ : ℝ}

theorem flaw_eq_flaw_restrict {𝔹 : Axes 𝒜' r} (φ : B' →+* B) (mem) (e : 𝔸.h = 𝔹.h) (x : ∀ i, 𝔸.x i = φ (𝔹.x i)) : koszulHomologyLength₃ 𝔸 M c = koszulHomologyLength₃ 𝔹 (M.restrict (.id G) φ mem) c := by
  have key p q a b (k : b - a = 𝔹.h) : deltaRank 𝔹 (M.restrict (.id G) φ mem) p q a b = deltaRank 𝔸 M p q a b :=
    congrArg (fun u => rank (@biproduct.matrix _ _ _ _ _ _ _ Abelian.hasFiniteBiproducts _ _ u)) <| funext₂ fun _ _ =>
      (M.restrict_act _ _ mem (k ▸ Robustness.Hodge.coef_mem ..)).trans (congrArg _ (coef_eq_map φ x ..).symm)
  simp only [flaw_eq_sum_ranks, e]
  exact sum_congr rfl fun _ _ => by rw [key _ _ _ _ (by simp), key _ _ _ _ (by simp)]; rfl

variable [Module ℝ G] {A : Language.Rich 𝔸}

variable (A k η M E) in
def IsNear : Prop := ∃ (Z : GrMod 𝒜 (Spaces R)) (u : Z ⟶ M) (v : Z ⟶ coh 0 E), ∀ c, Dom A k c → isoError (u.app c) + isoError (v.app c) + irreg E c ≤ η

theorem IsNear.mono (n : IsNear M E k η A) (l : ∀ ⦃c⦄, Dom A h c → Dom A k c) (le : η ≤ δ) : IsNear M E h δ A :=
  let ⟨Z, u, v, b⟩ := n; ⟨Z, u, v, fun c d => (b c (l d)).trans le⟩

theorem IsNear.of_iso {N} (n : IsNear M E k η A) (e : M ≅ N) : IsNear N E k η A := by
  obtain ⟨Z, u, v, b⟩ := n
  refine ⟨Z, u ≫ e.hom, v, fun c d => le_trans ?_ (b c d)⟩
  have : IsIso (e.hom.app c) := ((GrMod.eval _ _ c).mapIso e).isIso_hom
  grw [show (u ≫ e.hom).app c = u.app c ≫ e.hom.app c from rfl, isoError_comp_le, isoError_of_isIso (e.hom.app c), add_zero]

theorem IsNear.parts (n : IsNear M E k η A) :
    ∃ (Z : GrMod 𝒜 (Spaces R)) (u : Z ⟶ M) (v : Z ⟶ coh 0 E), ∀ c, Dom A k c → isoError (u.app c) ≤ η ∧ isoError (v.app c) ≤ η ∧ irreg E c ≤ η :=
  let ⟨Z, u, v, b⟩ := n; ⟨Z, u, v, fun c d => by and_intros <;> linarith [b c d, isoError_nonneg (u.app c), isoError_nonneg (v.app c), Frame.irreg_nonneg E c]⟩

theorem IsNear.nonneg (n : IsNear M E k η A) (nef : k ∈ A.nef) : 0 ≤ η := let ⟨_, _, _, b⟩ := n.parts; (isoError_nonneg _).trans (b 0 (.zero nef)).1

theorem IsNear.koszulDefect_le_of_isNear (n : IsNear M E k η A) (𝔹 : Axes 𝒜 r) [Same 𝔸 𝔹] (d : ∀ j < r + 2, Dom A k (c + j • 𝔹.h)) : koszulHomologyLength₃ 𝔹 M c ≤ 3 * 2 ^ (r + 1) * (r + 2) * η := by
  obtain ⟨Z, u, v, b⟩ := n.parts
  have sum {f : ℕ → ℝ} (l : ∀ j < r + 2, f j ≤ η) : 2 ^ (r + 1) * ∑ j ∈ range (r + 2), f j ≤ 2 ^ (r + 1) * ((r + 2) * η) := by
    grw [sum_le_card_nsmul _ _ η fun j m => l j (mem_range.1 m)]; simp
  linarith [(abs_le.1 ((abs_koszulHomologyLength_sub_le_sum_isoError u).trans (sum fun j l => (b _ (d j l)).1))).1, (abs_le.1 ((abs_koszulHomologyLength_sub_le_sum_isoError v).trans (sum fun j l => (b _ (d j l)).2.1))).2,
    (defect_coh_le_sum_irreg E).trans (sum fun j l => (b _ (d j l)).2.2)]

end

theorem IsTestValue.of_near {r N} {l : Stage r} {a η t σ M Q} (w : IsTestValue l N a t σ) (q : l.κ.Has l.h Q) (n : IsNear M Q ((N : ℝ) • l.h) η l.A) :
    |σ M - t Q| ≤ 3 * (a * (N * η)) := by
  obtain ⟨Z, u, v, b⟩ := n.parts
  replace b j (m : j ∈ Icc 1 N) := b (j • l.h) (Nat.cast_smul_eq_nsmul ℝ j l.h ▸ .of_abs l.ample.nef (by simpa using (mem_Icc.1 m).2))
  linarith [abs_sub_le (σ M) (σ Z) (t Q), abs_sub_le (σ Z) (σ (coh 0 Q)) (t Q), abs_sub_comm (σ M) (σ Z), w.near u fun j m => (b j m).1,
    w.near v fun j m => (b j m).2.1, w.rows q fun j m => (b j m).2.2]

theorem exists_near (r K : ℕ) [NeZero r] : ∃ N : ℕ, ∀ (l : Stage r) (𝔸) [Same l.𝔸 𝔸] (M : l.Mod) {m η}, 𝔸.h = l.h →
    (∀ c, Dom l.A ((N : ℝ) • l.h) c → len (M.obj c) ≤ m ∧ koszulHomologyLength₃ 𝔸 M c ≤ η) → ∃ Q : l.Cx, IsNear M Q ((K : ℝ) • l.h) (N * η) l.A ∧
      (∀ y : Form l.𝒜, Dom l.A l.h ((N : ℝ) • y.g) → (∀ a b, M.act a b y.x = 0) → Grand.GradedComplexes.Kills y (𝟙 Q.obj)) ∧
      ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ s ε, (∀ c, Dom l.A ((N : ℝ) • l.h) c → isoError (M.act c (c + θ • l.h) s) ≤ ε) → loss l.h (θ • l.h) s Q ≤ cost r K * (N * (ε + θ * m)) := by
  obtain ⟨N, pos, bare⟩ := ((eventually_gt_atTop 0).and (exists_bare r (2 * K))).exists
  refine ⟨N + K, fun l 𝔸 _ M m η e bound => ?_⟩
  have nef := l.ample.nef
  have mid : Dom l.A ((K : ℝ) • l.h) ((K : ℝ) • l.h) := .of_abs nef K.abs_cast.le
  have dom {c j} (d : Dom l.A ((K : ℝ) • l.h) c) (le : j ≤ N) : Dom l.A (((N + K : ℕ) : ℝ) • l.h) (c + j • l.h) :=
    (d.add (.of_abs nef (j.abs_cast.trans_le (Nat.cast_le.2 le)))).congr
  have win {c} (w : c ∈ l.window N) : Dom l.A (((N + K : ℕ) : ℝ) • l.h) (c + -((K : ℝ) • l.h)) :=
    (Dom.sub (h := N • l.h) (g := c) ⟨add_mem (nsmul_mem nef N) (by simpa using add_mem w.1 nef), w.2⟩ mid).congr
  obtain ⟨Q, q⟩ := bare l 𝔸 e (M.twist (-((K : ℝ) • l.h)))
  have m0 := (len_nonneg _).trans (bound _ (dom mid le_rfl)).1
  have η0 := koszulHomologyLength_nonneg₂.trans (bound _ (dom mid le_rfl)).2
  refine ⟨(tw _ _ ((K : ℝ) • l.h)).obj Q, ?_, fun y d z => ?_, fun θ mem s ε thick => ?_⟩
  · obtain ⟨Z, u, v, k⟩ := q.near
    obtain ⟨i⟩ := Rate.Fast.rows_tw 0 ((K : ℝ) • l.h) Q
    let T := GrMod.twistF l.𝒜 (Spaces l.c.R) ((K : ℝ) • l.h)
    refine IsNear.of_iso ⟨_, T.map u, T.map v ≫ i.inv, fun c d => ?_⟩
      (Hom.isoMk' (fun c => castIso M (add_neg_cancel_right c _)) fun c d _ _ => Hom.cast_comm M (add_neg_cancel_right c _) (add_neg_cancel_right d _) rfl rfl rfl)
    obtain ⟨iso, k⟩ := k (c + (K : ℝ) • l.h) (add_comm _ c ▸ d.1) (by convert d.2 using 1; module)
    have twist {a g b} (e : a + g = b) : koszulHomologyLength₃ 𝔸 (M.twist g) a = koszulHomologyLength₃ 𝔸 M b := e ▸ Robustness.Hodge.koszulHomologyLength_twist
    have : IsIso (i.inv.app c) := ((GrMod.eval _ _ c).mapIso i).isIso_inv
    change isoError (u.app _) + isoError (v.app _ ≫ i.inv.app c) + _ ≤ _
    grw [isoError_comp_le, isoError_of_isIso (u.app _), isoError_of_isIso (i.inv.app c), Frame.irreg_tw, zero_add, add_zero,
      k η fun n lt => ⟨(twist (add_comm ..)).trans_le (bound _ (dom mid.neg lt)).2, (twist (by module)).trans_le (bound _ (dom d lt.le)).2⟩, ← N.le_add_right]
  · have p : (0 : ℝ) < (N + K : ℕ) := by positivity
    exact Tests.Mods.kills_twist_obj.2 ((Category.id_comp _).trans (congrArg (·.hom) (q.kill y
      (((d.smul (inv_pos.2 p).le).congr rfl (inv_smul_smul₀ p.ne' _)).of_le nef (by gcongr; simp)) fun _ _ => z ..)))
  have ε0 := (isoError_nonneg _).trans (thick _ (dom mid le_rfl))
  have := cost_twist_constant_pos r K; have := mem.1
  grw [loss_tw nef mid, q.loss (η := ε) s mem.1 mem.2 (.of_abs nef (abs_of_nonneg mem.1).le) (fun c w => (bound _ (win w)).1) fun c w _ => ?_, ← N.le_add_right]
  have k := thick _ (win w)
  rw [add_right_comm, isoError_eq] at k
  change len (M.obj _) ≤ rank (M.act _ _ s) + ε
  linarith [rank_le_src (M.act (c + -((K : ℝ) • l.h)) (c + θ • l.h + -((K : ℝ) • l.h)) s)]

variable {P R : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} [Ring R] [BigLength R]

instance self_wide_isWhole : X.self.wide.IsWhole := ⟨rfl⟩

variable (X H) in
abbrev termAxes : Grand.AxesMap (X.self.all.axes H) (X.self.wide.axes H) :=
  ⟨.id _, (termMap X H).alg, (termMap X H).alg_mem, (Diagonal.PartialClassEmbedding.proper_term X H).central, (Diagonal.PartialClassEmbedding.proper_term X H).noZero⟩

theorem restricts_term : Restricts (R := R) (termMap X H) (direct (termAxes X H)) :=
  ⟨direct_ext _, coh_direct _, by rintro _ _ ⟨_, _, _, c⟩ (rfl : _ = (termMap X H).deg _) (rfl : _ = (termMap X H).alg _); exact kills_direct (termAxes X H) c⟩

def wideMoves (Y : X.Over) (H : (convex P).Convex) : Rate.Moves (Y.wide.deg H) .univ := Nonempty.some <| Frame.nonempty_moves (fun γ s => by
  obtain ⟨s, rfl⟩ := Summit.Model.Over.seq_surjective s
  choose θ a θ' b i e using fun q => Y.hasSwaps γ (s q)
  have mem {θ} (a : ∀ q, θ q ∈ Y.all.sec 0) := (Summit.Model.Over.NearSection₂.of_mem (b := θ) X.isBig_first a).mem X.isBig_first (zero_mem (convex P).Convex)
  exact ⟨_, mem a, _, mem b, by rw [← Y.seq.map_mul, show θ * θ' = 1 from funext i, Y.seq.map_one],
    by rw [← Y.seq.map_mul, ← Y.seq.map_mul, show θ * s * θ' = γ • s from funext e]
       simp only [Summit.Model.Over.seq_apply, mk₃_apply, mk₂_apply, GaussianFoundations.Laurent.UltraPower.smul_mk, Pi.smul_def]⟩)
  (fun a b => GaussianFoundations.Laurent.Apart.commute ⟨_, a, b⟩) (fun _ _ => mul_eq_one_symm) H

omit [NeZero d] in
theorem term_commute {g x} (m : x ∈ X.self.all.deg H g) (c : ∀ y, Commute x y) (y) : Commute ((termMap X H).alg x) y := by
  rw [← of_value m, Map.alg_of _ (value_mem m)]
  exact (Subring.mem_center_iff.1 (X.self.wide.cen _ ⟨_, Diagonal.PartialClassEmbedding.central_map (Diagonal.termwise X) (Diagonal.PartialClassEmbedding.fn_central ⟨_, Frame.value_central c⟩)⟩).2 y).symm

structure RoundsWide (h : Deg H) (K N : ℕ) (η : ℝ) (W : WideMod X.self H R) (Q : (X.self.wide.axes H).Mod R) : Prop where
  near : IsNear W Q ((K : ℝ) • h) η (X.self.wide.rich H)
  thick : Tendsto (fun θ : ℝ => loss h (θ • h) (X.self.wide.of (θ • h) 1) Q) (𝓝[>] 0) (𝓝 0)
  kill (y : Form (X.self.wide.deg H)) : Dom (X.self.wide.rich H) h ((N : ℝ) • y.g) → (∀ a b, W.act a b y.x = 0) → Grand.GradedComplexes.Kills y (𝟙 Q.obj)

theorem exists_roundsWide (d K : ℕ) [NeZero d] : ∃ N : ℕ, ∀ {P R : Type} [Divisors P] [Ring R] [Algebra ℚ R] [BigLength R] {X : Summit.Model P d} {H} {h : Deg H}
    {W : WideMod X.self H R} {E m η}, IsAmple (X.self.all.rich H) h → IsNear ((termMap X H).res W) E ((N + d + 1 : ℝ) • h) η (X.self.all.rich H) →
    (∀ c, Dom (X.self.all.rich H) ((N : ℝ) • h) c → len (W.obj c) ≤ m) →
    (∀ ε > 0, ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ c, Dom (X.self.all.rich H) ((N : ℝ) • h) c → isoError (W.act c (c + θ • h) (X.self.wide.of (θ • h) 1)) ≤ ε) →
    ∃ Q, RoundsWide h K N (N * (3 * 2 ^ (d + 1) * (d + 2) * η)) W Q := by
  refine (exists_near d K).imp fun N near P R _ _ _ _ X H h W E m η am n size thick => ?_
  obtain ⟨𝔸, _, rfl⟩ : ∃ 𝔸, Same (X.self.all.axes H) 𝔸 ∧ 𝔸.h = h := ⟨am.axes, inferInstance, rfl⟩
  have wide : IsAmple (X.self.wide.rich H) 𝔸.h := am
  have comm i := term_commute (𝔸.mem i) (𝔸.central i)
  let 𝔹 := wide.axesOf (fun i => (termMap X H).alg (𝔸.x i)) (fun i => (termMap X H).alg_mem _ _ (𝔸.mem i)) comm
  have : Same (X.self.wide.axes H) 𝔹 := IsAmple.same (𝔸' := 𝔹) wide fun j => Summit.Model.pow_mem_trans (termAxes X H).central ((X.self.wide.axes H).central j) ((termAxes X H).noZero j) fun i =>
    (Same.left (𝔸 := X.self.all.axes H) (𝔸' := 𝔸) i).imp fun _ m => by
      have := Ideal.mem_map_of_mem (termMap X H).alg m
      rwa [Ideal.map_span, ← Set.range_comp, RingHom.map_pow] at this
  obtain ⟨Q, q, kill, loss⟩ := near ⟨⟨X.self.wide.rich H, ⟨R⟩⟩, wideMoves X.self H, 𝔸.h, wide, ∅, ∅, ∅⟩ 𝔹 W (m := m) rfl fun c dom => ⟨size c dom,
    (flaw_eq_flaw_restrict (𝔹 := 𝔸) _ (termMap X H).alg_mem rfl fun _ => rfl).trans_le (n.koszulDefect_le_of_isNear 𝔸 fun j l =>
      (Dom.add (A := X.self.all.rich H) dom (.of_abs am.nef (j.abs_cast.trans_le (Nat.cast_le.2 (Nat.le_of_lt_succ l))))).congr)⟩
  refine ⟨Q, q, Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => ?_, kill⟩
  obtain ⟨δ, z, l⟩ := exists_pos_mul_lt p (cost d K * N)
  filter_upwards [thick δ z, Icc_mem_nhdsGT one_pos, nhdsWithin_le_nhds
    (((by fun_prop : Continuous fun θ => cost d K * (N * (δ + θ * m))).tendsto' 0 _ (by ring)).eventually_le_const l)] with θ k mem l
  rw [mem_closedBall_zero_iff, Real.norm_of_nonneg (loss_nonneg ..)]; exact (loss θ mem _ δ k).trans l

namespace Restricts
omit [NeZero d]
variable {ρ : X.self.Ring →+* X.self.flat.Fn} {mem} {F} (r : Restricts (R := R) (Y := X.self) (H := H) ⟨.id _, ρ, mem⟩ F) {Q : (X.self.wide.axes H).Mod R} {h g : Deg H}
include r

theorem len_eq (j a) : len ((coh j (F Q)).obj a) = len ((coh j Q).obj a) := len_congr ((GrMod.eval _ _ a).mapIso (r.rows j Q).some)

theorem row_eq (a) : Tests.Mods.row (F Q) a = Tests.Mods.row Q a := (hasSum_row _ a).unique (by simpa only [r.len_eq] using hasSum_row Q a)

theorem chi_eq : (F Q).obj.chi = Q.obj.chi := funext fun a =>
  let ⟨_, u, v⟩ := ((Frame.chi_eq_sum (F Q) a).and (Frame.chi_eq_sum Q a)).exists; by simp only [u, v, r.len_eq]

theorem loss_eq (p : 0 ≤ g.1) : loss h g (X.self.all.of g 1) (F Q) = loss h g (X.self.wide.of g 1) Q := by
  have same j a : rank ((coh j (F Q)).act a (a + g) (X.self.all.of g 1)) = rank ((coh j Q).act a (a + g) (X.self.wide.of g 1)) := by
    obtain ⟨e⟩ := r.rows j Q
    refine (rank_congr ((GrMod.eval _ _ a).mapIso e) ((GrMod.eval _ _ (a + g)).mapIso e) (e.hom.comm ..).symm).trans (congrArg _ ?_)
    rw [GrMod.restrict_act _ _ _ _ (by simpa using of_mem ..), Map.alg_of _ (X.self.all.one p), RingHom.map_one]; rfl
  simp only [loss_eq_sum]
  exact sum_congr rfl fun _ _ => (hasSum_lossAt ..).unique (by simpa only [isoError_eq, r.len_eq, same] using hasSum_lossAt _ _ _ Q)

theorem near {W η} (n : IsNear W Q h η (X.self.wide.rich H)) : IsNear (Map.res ⟨.id _, ρ, mem⟩ W) (F Q) h η (X.self.all.rich H) := by
  obtain ⟨⟨Z, u, v, b⟩, ⟨i⟩⟩ := And.intro n (r.rows 0 Q)
  let T := GrMod.restrictF (Spaces R) _ _ (Map.alg_mem (F := X.self.all) (F' := X.self.wide) ⟨.id _, ρ, mem⟩)
  refine ⟨_, T.map u, T.map v ≫ i.inv, fun c dom => le_trans ?_ (b c dom)⟩
  have : IsIso (i.inv.app c) := ((GrMod.eval _ _ c).mapIso i).isIso_inv
  refine add_le_add (add_le_add le_rfl ((isoError_comp_le _ (i.inv.app c)).trans_eq ?_)) (by simp only [irreg, r.row_eq, r.len_eq, le_rfl])
  rw [isoError_of_isIso (i.inv.app c), add_zero]; rfl

theorem thick {K N η W} (q : RoundsWide h K N η W Q) (p : 0 ≤ h.1) : Tendsto (fun θ : ℝ => thin (equations _ H) h (θ • h) (F Q)) (𝓝[>] 0) (𝓝 0) :=
  q.thick.congr' (eventually_mem_nhdsWithin.mono fun θ (z : 0 < θ) => ((thin_equations (g := θ • h) (smul_nonneg z.le p)).trans (r.loss_eq (smul_nonneg z.le p))).symm)

end Restricts

theorem exists_same_value (r : ℕ) [NeZero r] : ∀ᶠ K : ℕ in atTop, ∀ {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B]
    {𝒜 : G → S} [GradedRing 𝒜] [Ring R] [Algebra ℚ R] [BigLength R] {𝔸 : Axes 𝒜 r} {A : Language.Rich 𝔸} (_ : Rate.Moves 𝒜 .univ) {h U M a η δ} {E F : 𝔸.Mod R}
    {t : (G → ℝ) →ₗ[ℝ] ℝ}, IsAmple A h → 0 ≤ a → letI T (E : 𝔸.Mod R) := Tendsto (fun θ : ℝ => thin U h (θ • h) E) (𝓝[>] 0) (𝓝 0)
    (∀ E, T E → |t E.obj.chi| ≤ a * size h E) → T E → T F → IsNear M E ((K : ℝ) • h) η A → IsNear M F ((K : ℝ) • h) δ A → |t F.obj.chi - t E.obj.chi| ≤ 3 * a * K * (δ + η) := by
  refine (exists_isTestExtension r).mono fun K worth => ?_
  intro G B S R _ _ _ _ _ _ 𝒜 _ _ _ _ 𝔸 A moves h U M a η δ E F t am a0 bound e f u v
  have key (l : Stage r) (none : l.κ.unit = ∅) (small : l.κ.Small l.A ((K : ℝ)⁻¹ • l.h)) (t : (l.G → ℝ) →ₗ[ℝ] ℝ) (bound : ∀ E : l.Cx, l.κ.Has l.h E → |t E.obj.chi| ≤ a * size l.h E)
      (M) (E F : l.Cx) (e : l.κ.Has l.h E) (f : l.κ.Has l.h F) (u : IsNear M E ((K : ℝ) • l.h) η l.A) (v : IsNear M F ((K : ℝ) • l.h) δ l.A) :
      |t F.obj.chi - t E.obj.chi| ≤ 3 * a * K * (δ + η) := by
    obtain ⟨σ, w⟩ := @worth l (t ·.obj.chi) a none small (fun X Y Z x _ _ _ => by
      dsimp only; rw [← map_add]; congr 1; exact funext fun a => chi_additive _ _ a x) a0 bound
    linarith [w.of_near e u, w.of_near f v, abs_sub_le (t F.obj.chi) (σ M) (t E.obj.chi), abs_sub_comm (t F.obj.chi) (σ M)]
  exact key ⟨⟨A, ⟨R⟩⟩, moves, h, am, U, ∅, ∅⟩ rfl ⟨fun _ => False.elim, fun _ => False.elim⟩ t (fun F k => bound F k.thick) M E F
    ⟨e, fun _ => False.elim, fun _ => False.elim⟩ ⟨f, fun _ => False.elim, fun _ => False.elim⟩ u v

end FormsAsCovers.Summit.Far.Line
