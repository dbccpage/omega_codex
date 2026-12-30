import Gln.GaussianModel.Arakelov.Currents.CycleModels.Naturality
import Gln.GaussianModel.Arakelov.Hodge.DifferentialForms.Kunneth

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
noncomputable section
namespace Arakelov.Current
open Filter Topology Function Finset MulOpposite GaussianFoundations.Laurent Locus
open QuaternionForms hiding mean
open GaussianFoundations (Site)
open GaussianVarieties (Qbar Germs Blocks Problem Embedded Λ)
open RamanujanBound (copyAlong IsHard)
open Hodge (Form basic charge closed res fn AmbientAffineSpace)
open Fintype (card)
variable {F R E X : Type} [OpField F] [OpField R] [Algebra Qbar F] [Algebra Qbar R] [VField E] [Algebra Qbar ℂ] {γ : Germs F R} {τ : Maass.Scale} [Divisible τ] {S T T' : Blocks}
  [Nonempty S.ι] [Nonempty T.ι] [Nonempty T'.ι]

theorem _root_.Arakelov.Locus.Embeds.quotient {M : Type} [AddCommGroup M] [Module (𝒪 E)ᵐᵒᵖ M] (h : Embeds E M) {Y : Submodule (𝒪 E)ᵐᵒᵖ M} (s : Saturated Y) : Embeds E (M ⧸ Y) := by
  obtain ⟨κ, _, i, inj⟩ := h
  have := Saturated.isLat (Rk.closed_closure (Y.map i))
  have e : (Rk.closure (Y.map i)).comap i = Y := by rw [← Rk.closure_comap, Submodule.comap_map_eq_of_injective inj, s.closure_eq]
  exact Embeds.of_isLat.of (Y.mapQ _ i e.ge) (LinearMap.ker_eq_bot.1 (by simp [Submodule.ker_mapQ, e]))

open Hodge in
theorem vanishes_mem {Z a} (h : Vanishes (S := S) Z a) (P : Submodule ℂ (Form S)) (ex : exact S ≤ P) (k : ∀ f, Hodge.Smooth f → (∀ x ∈ Z, f x = 0) → ∀ b ∈ basic S, res (fn f) * b ∈ P) : a ∈ P := by
  suffices ∀ c ∈ basic S, ∀ b ∈ basic S, c * a * b ∈ P by simpa using this 1 (one_mem _) 1
  induction h with intro c i b j
  | fn s z => rw [← fn_comm, mul_assoc]; exact k _ s z _ (mul_mem i j)
  | @df f s z =>
    have comm (c : Form S) : res (fun x => Ext.ι (fderiv ℝ f x)) * c = Form.scale (-1) c * res fun x => Ext.ι (fderiv ℝ f x) := by
      induction c; exact congrArg res (funext fun _ => Ext.ι_mul ..)
    refine basic_induction i (fun _ _ p q => by simpa only [add_mul] using add_mem p q) fun m c i e => (P.smul_mem_iff (zpow_ne_zero m (by simp : (-1 : ℂ) ≠ 0))).1 ?_
    obtain ⟨β, b, eq : res β = _⟩ := mul_mem i j
    rw [← smul_mul_assoc, ← smul_mul_assoc, ← mem_charge.1 e (-1) (by simp), ← comm, mul_assoc, ← eq]
    have := sub_mem (ex ⟨_, (Hodge.Basic.fn s).mul b, rfl⟩) (k f s z _ b.d_mem)
    rw [(Hodge.Basic.fn s).d_mul b, res_congr fun _ m => d_fn (s.smooth m).diff, show res (fun x => Ext.scale (-1) (fn f x)) = res (fn f) from Form.scale_fn _ f, add_sub_cancel_right] at this
    exact this
  | add _ _ p q => rw [mul_add, add_mul]; exact add_mem (p c i b j) (q c i b j)
  | right _ m p => simpa only [mul_assoc] using p c i _ (mul_mem m j)
  | left m _ p => simpa only [mul_assoc] using p _ (mul_mem i m) b j

theorem le_koszulHomologySize {G Λ M : Type} [AddCommGroup G] [Ring Λ] [AddCommGroup M] [Module Λ M] {r} {z : Fin r → Module.End Λ M} {L : G → _} {u a} (μ : Gauge Λ) (comm : ∀ i j, Commute (z i) (z j))
    (inj : ∀ m, (∀ j, z j m = 0) → m = 0) : μ (⨅ j, Submodule.comap (z j) (L (a + u))) (L a) ≤ koszulHomologySize μ z L u a := by
  refine μ.le_of_map (GaussianVarieties.Jets.kos z ∘ₗ .single Λ (fun _ => M) ∅) (fun m k => ⟨fun V _ => ?_, GaussianVarieties.Jets.kos_kos comm _⟩) fun m _ ⟨b, i, e⟩ => ?_
  · simp at k; exact (kos_single (z := z) m V).symm ▸ sum_mem fun j _ => by split_ifs <;> simp [*]
  rw [← sub_eq_zero.1 (inj (b ∅ - m) fun j => by simpa [GaussianVarieties.Jets.kos_apply, RamanujanBound.Koszul.sign, filter_singleton, sub_eq_zero] using congrFun e {j})]
  simpa using i ∅ trivial

theorem aeval_eq_zero (Z : RamanujanBound.Variety Qbar) [e : Embedded Z S] (I : Ideal Z.A) [h : Z.Homog I] {x} (m : x ∈ Hodge.locus S) (k : ∀ g, ∀ p ∈ S.forms Qbar g, e.reduce p ∈ I → p.aeval x = 0) (p)
    (i : e.reduce p ∈ I) : p.aeval x = 0 := by
  classical
  have eq := AlgHom.liftOfSurjective_apply e.reduce e.surjective (MvPolynomial.aeval x) fun p z =>
    (MvPolynomial.eval_map ..).symm.trans (S.locus.reduce_eq_zero.1 (complexify_eq_zero (e.reduce_eq_zero.1 z)) x m)
  rw [← eq, ← DirectSum.sum_support_decompose Z.deg (e.reduce p), map_sum]
  refine sum_eq_zero fun g _ => ?_
  obtain ⟨q, a, b : e.reduce q = _⟩ := (e.deg_eq _).le ((e.degree.apply_symm_apply g).symm ▸ (DirectSum.decompose Z.deg (e.reduce p) g).2 : (DirectSum.decompose Z.deg (e.reduce p) g).1 ∈ Z.deg (e.degree (e.degree.symm g)))
  rw [← b, eq, k _ q a (b ▸ h.1 g i)]

namespace Infinite
open Sheaf
variable (𝔓 : Infinite τ γ E) [Theta.Multipliers R] (J : Set (S.Poly ℂ))

def Killed (m : ℕ) (T : ((S.locus.singles τ).tensor R).Mod (𝒪 E)ᵐᵒᵖ) : Prop :=
  ∀ f ∈ J, ∀ n ∈ Set.Ioc 0 m, ∀ a b v, ↑(fun i : τ => S.locus.reduce f ^ (τ.N i / n)) ∈ (S.locus.singles τ).deg (b - a) →
    T.act a b ((𝔓.tensorScalarPowerAction S.locus).ring fun i => S.locus.reduce f ^ (τ.N i / n)) v = 0

structure Thin (m : ℕ) where
  T : ((S.locus.singles τ).tensor R).Mod (𝒪 E)ᵐᵒᵖ
  lattice : (𝔓.tensorScalarPowerAction S.locus).IsLattice T
  regular {n : ℕ} : n + card S.Var ≤ (𝔓.test S.locus).w → T.Regular ((S.locus.frame τ).tensor R) (S.locus.ball n)
  killed : 𝔓.Killed J m T

variable {𝔓 J} in
theorem Thin.isVolume {m} (T : 𝔓.Thin J m) : S.locus.IsVolume (volume T.T) (Locus.rank T.T) := T.lattice.isVolume (T.regular (𝔓.test _).wide)

open Real MvPolynomial in
theorem exists_bump {f a} (m : f ∈ J) (h : f ∈ S.locus.forms a) {x : S.locus.sphere} (n : eval x f ≠ 0) : ∃ g, S.locus.Smooth g ∧ 0 ≤ g ∧ 0 < g x ∧
    ∀ᶠ m in atTop, ∀ T : 𝔓.Thin J m, ∀ D ∈ S.locus.ball 1, T.isVolume.measure D g = 0 := by
  let t v := ‖eval v f‖ ^ 2
  let ψ (k y : ℝ) := smoothTransition (2 * y / t x - k)
  have s := smooth_normSq (Y := S.locus) h
  have pos v : 0 < t v + (1 - ψ 0 (t v)) := (sq_nonneg _ : 0 ≤ t v).eq_or_lt.elim (fun (e : 0 = t v) => by simp [← e, ψ]) (add_pos_of_pos_of_nonneg · (sub_nonneg.2 (smoothTransition.le_one _)))
  have g : S.locus.Smooth fun v => ψ 1 (t v) := s.comp (ψ := ψ 1) (by fun_prop)
  have w : S.locus.Smooth fun v => log √(t v + (1 - ψ 0 (t v))) := s.comp (ψ := fun y => log √(y + (1 - ψ 0 y))) fun v => .log (.sqrt (by fun_prop) (pos v).ne') (sqrt_pos.2 (pos v)).ne'
  refine ⟨_, g, fun _ => smoothTransition.nonneg _, by norm_num [ψ, t, n], ?_⟩
  obtain ⟨k, k0, ball⟩ := ((eventually_gt_atTop 0).and (eventually_narrow (Smooth.mem (D := (a, fun v => log √(t v + (1 - ψ 0 (t v))))) w) one_pos)).exists
  filter_upwards [eventually_ge_atTop k] with j l T D i
  refine tendsto_nhds_unique (T.isVolume.tendsto (ball_inner i) g) (tendsto_nhds_of_eventually_eq ((eventually_div (Smooth.mem (D := (0, fun v => ψ 1 (t v))) g) one_pos).mono fun q b => ?_))
  have nonneg v := (div_mem q ⟨smoothTransition.nonneg (2 * t v / t x - 1), le_rfl⟩).1
  rw [Locus.slope, fwdDiff, T.lattice.volume_sub (below_add ⟨_, i⟩ ⟨_, b⟩ (nonneg ·)), gap, Len.eq_zero fun z _ => ?_]
  · simp
  have sum := @Exists.choose_spec _ _ ((𝔓.tensorScalarPowerAction S.locus).eventually_sum 2).exists
  have le := ((𝔓.tensorScalarPowerAction S.locus).exists_test ((𝔓.tensorScalarPowerAction S.locus).eventually_sum 2).exists.choose).choose_spec
  have cancel (D : MetrisedLineBundle S.Var S.ι) : k • (k : ℚ)⁻¹ • D = D := by rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (by positivity)]
  have sec := Sec.cast (Y := S.locus) (D := (a, fun v => log √(t v + (1 - ψ 0 (t v))))) ⟨⟨f, h, rfl⟩, fun v => (congrArg _ (S.locus.ev_reduce v f)).trans_le
    ((le_sqrt_of_sq_le (le_add_of_nonneg_right (sub_nonneg.2 (smoothTransition.le_one _)))).trans (le_exp_log _))⟩ (cancel _).symm
  have H := sum (e := ![_, _]) (u := ![1, S.locus.reduce f]) (T.regular le) k0 (Fin.forall_fin_two.2 ⟨by exact Sec.one.mono fun v => nsmul_nonneg (nonneg v) _, sec⟩)
    (Fin.forall_fin_two.2 ⟨b, ball⟩) (fun v => ?_) _ (ball_mono (Locus.ball_add i b) (by norm_num)) z
  · obtain ⟨y, rfl⟩ := H
    have := T.killed f m k ⟨k0, l⟩ _ _ (y 1) (Graded.cast (Small.mem (.of_sec ((Divisible.out k k0).mono fun _ d => (sec.pow _).cast (by rw [smul_smul _ k, Nat.div_mul_cancel d]))) ⟨_, ball⟩)
      (sub_sub_cancel ..).symm)
    rw [Fin.sum_univ_two]
    exact add_mem ⟨T.T.act _ _ 1 (y 0), (T.T.act_act_one (add_sub_cancel_right ..) _).trans (by simp [← Pi.one_def])⟩ ⟨0, (map_zero _).trans this.symm⟩
  obtain c | c := le_total (2 * t v / t x) 1
  · exact ⟨0, by simp [ψ, t, smoothTransition.zero_of_nonpos (sub_nonpos.2 c)]⟩
  · have e : ψ 0 (t v) = 1 := smoothTransition.one_of_one_le (by simpa)
    exact ⟨1, le_trans (by simp [Rat.smul_def, k0.ne', t]) ((exp_log (sqrt_pos.2 (pos v))).trans_le (by rw [e]; simp [t, -Blocks.locus_reduce]))⟩

def tiny : Submodule ℂ (Form S) where
  carrier := {a | ∀ ε > 0, ∀ᶠ m in atTop, ∀ T : 𝔓.Thin J m, ‖current T.isVolume a‖ ≤ ε * Locus.rank T.T 0}
  zero_mem' _ l := .of_forall fun _ _ => by simpa using! mul_nonneg l.le ENNReal.toReal_nonneg
  add_mem' p q _ l := ((p _ (half_pos l)).and (q _ (half_pos l))).mono fun _ h T => by grw [map_add, norm_add_le, h.1, h.2]; linarith
  smul_mem' c _ h _ l := let ⟨_, p, l⟩ := exists_pos_mul_lt l ‖c‖; (h _ p).mono fun _ h T => by
    grw [map_smul, norm_smul, h, ← mul_assoc]; exact mul_le_mul_of_nonneg_right l.le ENNReal.toReal_nonneg

variable {J} (hom : ∀ f ∈ J, ∃ a, f ∈ S.locus.forms a)
include hom

theorem exists_above {f : AmbientAffineSpace S → ℂ} (s : S.locus.Smooth f) (z : ∀ x : S.locus.sphere, (∀ p ∈ J, p.eval x.1 = 0) → f x = 0) {ε : ℝ} (pos : 0 < ε) : ∃ g : AmbientAffineSpace S → ℝ, S.locus.Smooth g ∧
    (∀ x : S.locus.sphere, ‖f x‖ ≤ g x + ε) ∧ ∀ᶠ m in atTop, ∀ T : 𝔓.Thin J m, ∀ D ∈ S.locus.ball 1, T.isVolume.measure D g = 0 := by
  let G := {g : AmbientAffineSpace S → ℝ // S.locus.Smooth g ∧ 0 ≤ g ∧ ∀ᶠ m in atTop, ∀ T : 𝔓.Thin J m, ∀ D ∈ S.locus.ball 1, T.isVolume.measure D g = 0}
  let zero : G := ⟨0, .const 0, le_rfl, .of_forall fun _ _ _ _ => LinearMap.map_zero _⟩
  have : Nonempty G := ⟨zero⟩
  have cont {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {h : AmbientAffineSpace S → V} (s : S.locus.Smooth h) : Continuous fun v : S.locus.sphere => h v :=
    continuous_iff_continuousAt.2 fun v => (s.diff v).continuousAt.comp continuous_subtype_val.continuousAt
  have H := isCompact_univ.elim_directed_cover (fun h : G => {v : S.locus.sphere | ‖f v‖ < h.1 v + ε}) (fun h => isOpen_lt (cont s).norm ((cont h.2.1).add_const _))
    (fun v _ => Set.mem_iUnion.2 ?_) fun a b => ?_
  · obtain ⟨g, le⟩ := H
    exact ⟨g.1, g.2.1, fun v => le_of_lt (@le v trivial), g.2.2.2⟩
  · by_cases! k : ∀ p ∈ J, p.eval v.1 = 0
    · exact ⟨zero, by simpa [z v k, zero]⟩
    obtain ⟨p, i, k⟩ := k
    obtain ⟨h, s, l, lt, zero⟩ := 𝔓.exists_bump J i (hom p i).choose_spec k
    exact ⟨⟨(‖f v‖ / h v) • h, (Smooth.const (‖f v‖ / h v)).mul s, smul_nonneg (by positivity) l, zero.mono fun _ z T D m => by rw [LinearMap.map_smul, z T D m, smul_zero]⟩,
      by simpa [lt.ne']⟩
  exact ⟨⟨a.1 + b.1, a.2.1.add b.2.1, add_nonneg a.2.2.1 b.2.2.1, (a.2.2.2.and b.2.2.2).mono fun _ z T D m => by rw [LinearMap.map_add, z.1 T D m, z.2 T D m, add_zero]⟩,
    fun v (l : ‖f v‖ < a.1 v + ε) => show ‖f v‖ < a.1 v + b.1 v + ε by linarith [show 0 ≤ b.1 v from b.2.2.1 v],
    fun v (l : ‖f v‖ < b.1 v + ε) => show ‖f v‖ < a.1 v + b.1 v + ε by linarith [show 0 ≤ a.1 v from a.2.2.1 v]⟩

theorem gen_mem_tiny {f u} (s : Hodge.Smooth f) (z : ∀ x ∈ Hodge.locus S, (∀ p ∈ J, p.eval x = 0) → f x = 0) (n : Nice u) (m : (0, u) ∈ S.locus.ball 1) :
    res (fn f * expo (Current.theta u)) ∈ 𝔓.tiny J := fun ε pos => by
  obtain ⟨h, sh, le, zero⟩ := 𝔓.exists_above hom s.locus (fun x => z x x.2.1) (half_pos pos)
  filter_upwards [zero] with _ zero T
  have e := current_eq (D := (0, u)) T.isVolume s n m
  rw [potential_zero₂] at e
  rw [e]
  refine (T.isVolume.norm_integral_le (g := h + fun _ => ε / 2) (ball_inner m) s.locus (sh.add (.const (ε / 2))) le).trans ?_
  rw [LinearMap.map_add, zero T _ m, T.isVolume.measure_const (ball_inner m)]; linarith

theorem mul_mem_tiny {f} (s : Hodge.Smooth f) (z : ∀ x ∈ Hodge.locus S, (∀ p ∈ J, p.eval x = 0) → f x = 0) {b} (m : b ∈ basic S) : res (fn f) * b ∈ 𝔓.tiny J := by
  refine Hodge.basic_induction (P := fun b => res (fn f) * b ∈ 𝔓.tiny J) m (fun _ _ p q => by rw [mul_add]; exact add_mem p q) fun n b m c => ?_
  obtain ne | rfl := ne_or_eq n 0
  · have k : res (fn f) * b ∈ charge S (0 + n) := Hodge.charge_mul (Hodge.mem_charge.2 (by simp)) c
    exact fun ε l => .of_forall fun _ T => by rw [current_charge T.isVolume (by simpa) k, norm_zero]; exact mul_nonneg l.le ENNReal.toReal_nonneg
  have span := mem_span (Q := fun u => (0, u) ∈ S.locus.ball 1) (fun _ h => h.narrow) m c
  clear m c
  induction span using Submodule.span_induction with
  | zero => rw [mul_zero]; exact zero_mem _
  | add _ _ _ _ p q => rw [mul_add]; exact add_mem p q
  | smul _ _ _ p => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ p
  | mem _ m =>
    obtain ⟨g, u, ⟨t, n, -, m⟩, rfl⟩ := m
    rw [gen, ← map_mul res, ← mul_assoc, ← map_mul fn]
    exact 𝔓.gen_mem_tiny hom (s.mul t) (fun x m k => mul_eq_zero_of_left (z x m k) _) n m

end Infinite
end Arakelov.Current
