import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.AnalyticGerms.UniformLimitsOfFractions
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.DifferentialForms
noncomputable section
open Filter Topology
open MvPolynomial (eval)
namespace ArtinSoluble.L.BerkovichSpaces
variable {p : ℕ} [Fact p.Prime] {I J : Type} {N : Set (I → ℂ_[p])} {F G : (I → ℂ_[p]) → ℂ_[p]} {B δ : ℝ} {u v : I → ℂ_[p]} {t : ℂ_[p]}
namespace AnalyticGerms₂
open Function (update)

theorem poly_edge (h : ‖t‖ < 1) (P : Polynomial ℂ_[p]) : ∀ᶠ s in (𝓝[<] 1).comap norm,
    ‖P.eval t‖ ≤ ‖P.eval s‖ ∧ ((∀ a, ‖a‖ < 1 → P.eval a ≠ 0) → ‖P.eval s‖ = ‖P.eval t‖) := by
  induction IsAlgClosed.splits P using Submonoid.closure_induction with
  | one => simp
  | mul P Q _ _ a b =>
    filter_upwards [a, b] with s a b
    simp only [Polynomial.eval_mul, norm_mul, mul_ne_zero_iff]
    exact ⟨by gcongr; exacts [a.1, b.1], fun k => by rw [a.2 fun _ l => (k _ l).1, b.2 fun _ l => (k _ l).2]⟩
  | mem P m =>
    obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := m
    · simp
    have e {x y : ℂ_[p]} (l : ‖x‖ < ‖y‖) := (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm l.ne).trans (max_eq_right l.le)
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    obtain l | l := lt_or_ge ‖a‖ 1
    · filter_upwards [preimage_mem_comap (Ioo_mem_nhdsLT h), preimage_mem_comap (Ioo_mem_nhdsLT l)] with s x y
      rw [add_comm s, e y.1]
      exact ⟨add_le x.1.le y.1.le, fun k => (k (-a) (by simpa) (by simp)).elim⟩
    · filter_upwards [preimage_mem_comap (Ioo_mem_nhdsLT h)] with s x
      simp [e (h.trans_le l), e (x.2.trans_le l)]

section
variable [Fintype I] [DecidableEq I]
local notation "𝔻" => Metric.ball (0 : I → ℂ_[p]) 1

theorem mem_disc : u ∈ 𝔻 ↔ ∀ i, ‖u i‖ < 1 := mem_ball_zero_iff.trans (pi_norm_lt_iff one_pos)
theorem update_mem (m : u ∈ 𝔻) (i) (l : ‖t‖ < 1) : update u i t ∈ 𝔻 := mem_disc.2 fun j => by
  rw [Function.update_apply]; split_ifs; exacts [l, mem_disc.1 m j]

theorem frac_le (h : F ∈ frac 𝔻) (i) (b : ∀ u ∈ 𝔻, ‖u i * F u‖ ≤ B) (m : u ∈ 𝔻) : ‖F u‖ ≤ B := by
  obtain ⟨P, Q, h⟩ := h
  have ex (P : MvPolynomial I ℂ_[p]) : ∃ q : Polynomial ℂ_[p], ∀ t, q.eval t = eval (update u i t) P :=
    ⟨P.eval₂ Polynomial.C fun j => if j = i then .X else .C (u j), fun t => by
      clear h; induction P using MvPolynomial.induction_on <;> simp [*, Function.update_apply, apply_ite (Polynomial.eval t)]⟩
  choose q hq using ex
  have : ((𝓝[<] 1).comap (norm : ℂ_[p] → ℝ)).NeBot := ((nhdsLT_basis 1).comap _).neBot_iff.2 fun {r} l =>
    let ⟨_, a, b, c⟩ := C.Rec.Ser.exists_rho l; let ⟨z, a, b⟩ := C.Rec.Ser.exists_norm_btwn p a b; ⟨z, c.trans_lt a, b⟩
  refine (one_mul _).ge.trans (le_of_tendsto (x := (𝓝[<] 1).comap (norm : ℂ_[p] → ℝ)) ((tendsto_comap.mono_right nhdsWithin_le_nhds).mul_const _) ?_)
  filter_upwards [poly_edge (mem_disc.1 m i) (q P), poly_edge (mem_disc.1 m i) (q Q), preimage_mem_comap self_mem_nhdsWithin] with s ⟨x, _⟩ ⟨_, y⟩ l
  simp only [hq, Function.update_eq_self] at x y
  refine le_trans ?_ (b _ (update_mem m i l))
  rw [(h u m).2, (h _ (update_mem m i l)).2, norm_mul, norm_div, norm_div, Function.update_self, y fun a l => ne_zero (h _ (update_mem m i l)).1]
  gcongr

theorem frac_div (h : F ∈ frac 𝔻) (i) : ∃ G ∈ frac 𝔻, ∀ u ∈ 𝔻, u i * G u = F u - F (update u i 0) := by
  have ex (P : MvPolynomial I ℂ_[p]) : ∃ A, ∀ u, eval (update u i 0) P = eval u (P - .X i * A) := by
    induction P using MvPolynomial.induction_on with
    | C a => exact ⟨0, by simp⟩
    | add _ _ a b => obtain ⟨⟨A, a⟩, A', b⟩ := And.intro a b; exact ⟨A + A', fun u => by simp [a, b]; ring⟩
    | mul_X P j a =>
      obtain ⟨A, a⟩ := a
      by_cases e : j = i
      exacts [⟨P, by simp [e, mul_comm]⟩, ⟨A * .X j, fun u => by simp [a, e]; ring⟩]
  choose A hA using ex
  obtain ⟨P, Q, h⟩ := h
  have k (u) (m : u ∈ 𝔻) := h _ (update_mem (t := 0) m i (by simp))
  simp only [hA] at k
  refine ⟨fun u => eval u (Q * A P - P * A Q) / eval u (Q * (Q - .X i * A Q)), ⟨_, _, fun u m => ⟨?_, rfl⟩⟩, fun u m => ?_⟩
  · rw [map_mul, norm_mul]; exact one_le_mul_of_one_le_of_one_le (h u m).1 (k u m).1
  · rw [(h u m).2, (k u m).2, div_sub_div _ _ (ne_zero (h u m).1) (ne_zero (k u m).1)]
    simp only [map_mul, map_sub, MvPolynomial.eval_X]; ring

def Bd (B : ℝ) (F : (I → ℂ_[p]) → ℂ_[p]) : Prop := F ∈ alg 𝔻 ∧ ∀ u ∈ 𝔻, ‖F u‖ ≤ B

theorem Bd.div (h : Bd B F) (i) : ∃ G, Bd B G ∧ ∀ u ∈ 𝔻, u i * G u = F u - F (update u i 0) := by
  obtain ⟨e, anti, pos, t⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose f hf near using fun n => h.1.2 _ (pos n)
  choose g hg eq using fun n => frac_div (hf n) i
  have z {u} (m : u ∈ 𝔻) := update_mem (t := 0) m i (by simp)
  have k (n) {u} (m : u ∈ 𝔻) : ‖u i * g n u - (F u - F (update u i 0))‖ ≤ e n := sub_le (near n _ (z m)) (near n u m) (by rw [eq n u m]; ring)
  have c {u} (m : u ∈ 𝔻) (n n') (l : n ≤ n') : ‖g n' u - g n u‖ ≤ e n :=
    frac_le (sub_mem (hg n') (hg n)) i (fun u m => sub_le ((k n' m).trans (anti.antitone l)) (k n m) (by simp [mul_sub])) m
  choose! G hG using fun u (m : u ∈ 𝔻) => cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_tendsto_0' (s := (g · u)) e (fun n n' l => (dist_eq_norm' _ _).trans_le (c m n n' l)) t)
  have b (u) (m : u ∈ 𝔻) : ‖G u‖ ≤ B := (le_of_tendsto_of_tendsto' (hG u m).norm (t.const_add B) fun n => frac_le (hg n) i
    (fun u m => (norm_le_norm_add_norm_sub' _ _).trans (add_le_add (sub_le (h.2 u m) (h.2 _ (z m)) rfl) (k n m))) m).trans_eq (add_zero B)
  refine ⟨G, ⟨⟨⟨B, b⟩, fun ε l => ?_⟩, b⟩, fun u m =>
    tendsto_nhds_unique ((hG u m).const_mul _) (tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (k · m) t))⟩
  obtain ⟨n, l⟩ := (t.eventually (ge_mem_nhds l)).exists
  exact ⟨_, hg n, fun u m => (le_of_tendsto ((hG u m).sub_const _).norm (eventually_atTop.2 ⟨n, c m n⟩)).trans l⟩

theorem Bd.hadamard (h : Bd B F) (s : Finset I) : ∃ g : I → (I → ℂ_[p]) → ℂ_[p], (∀ i, Bd B (g i)) ∧
    ∀ u ∈ 𝔻, ∑ i ∈ s, u i * g i u = F u - F (s.piecewise 0 u) := by
  induction s using Finset.induction generalizing F with
  | empty => exact ⟨_, fun _ => h, by simp⟩
  | insert i s n ih =>
    have z (u) (m : u ∈ 𝔻) := update_mem (t := 0) m i (by simp)
    obtain ⟨G, a, e⟩ := h.div i
    obtain ⟨g, b, e'⟩ := @ih (fun u => F (update u i 0)) ⟨comp h.1 (fun j => by
      simp only [Function.update_apply]; split_ifs; exacts [const _, coord j fun u m => (mem_disc.1 m j).le]) z, fun u m => h.2 _ (z u m)⟩
    refine ⟨fun j => if j ∈ s then g j else G, fun j => by dsimp only; split_ifs; exacts [b j, a], fun u m => ?_⟩
    simp +contextual [n, e u m, e' u m, Finset.piecewise_insert]

theorem Bd.expand (h : Bd B F) : ∃ q : FormalMultilinearSeries ℂ_[p] (I → ℂ_[p]) ℂ_[p], (∀ n, ‖q n‖ ≤ B) ∧
    ∀ u ∈ 𝔻, HasSum (fun n => q n fun _ => u) (F u) := by
  have B0 := (norm_nonneg _).trans (h.2 0 (by simp))
  choose D hD e using fun g : {g : (I → ℂ_[p]) → _ // Bd B g} => g.2.hadamard .univ
  obtain ⟨q, q0, q1⟩ : ∃ q : ∀ n, {g : (I → ℂ_[p]) → _ // Bd B g} → (I → ℂ_[p]) [×n]→L[ℂ_[p]] ℂ_[p], (∀ g w, q 0 g w = g.1 0) ∧
      ∀ n g w, q (n + 1) g w = ∑ i, w 0 i * q n ⟨_, hD g i⟩ fun j => w j.succ :=
    ⟨Nat.rec (fun g => .constOfIsEmpty _ (fun _ : Fin 0 => _) (g.1 0)) fun n q g => ∑ i, ContinuousLinearMap.uncurryLeft (Ei := fun _ => I → ℂ_[p])
      ((ContinuousLinearMap.proj (R := ℂ_[p]) (φ := fun _ => ℂ_[p]) i).smulRight (q ⟨_, hD g i⟩)), fun _ _ => rfl,
      fun _ _ _ => by simp; rfl⟩
  have le (n g) : ‖q n g‖ ≤ B := by
    induction n generalizing g <;> refine ContinuousMultilinearMap.opNorm_le_bound B0 fun w => ?_
    · rw [q0]; simpa using g.2.2 0 (by simp)
    · rename_i n ih
      rw [q1, Fin.prod_univ_succ, mul_left_comm]
      exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ =>
        norm_mul_le_of_le (norm_le_pi_norm _ i) (ContinuousMultilinearMap.le_of_opNorm_le (ih _) _)
  refine ⟨(q · ⟨F, h⟩), (le · _), fun u m => ?_⟩
  have rem (n g) : ‖∑ j ∈ .range n, q j g (fun _ => u) - g.1 u‖ ≤ B * ‖u‖ ^ n := by
    induction n generalizing g with
    | zero => simpa using g.2.2 u m
    | succ n ih =>
      simp only [Finset.piecewise_univ] at e
      simp only [Finset.sum_range_succ', q0, q1]
      rw [← sub_sub_eq_add_sub, ← e g u m, Finset.sum_comm, ← Finset.sum_sub_distrib, pow_succ', mul_left_comm]
      simp only [← Finset.mul_sum, ← mul_sub]
      exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => norm_mul_le_of_le (norm_le_pi_norm _ i) (ih _)
  have s := (summable_geometric_of_lt_one (norm_nonneg u) (mem_ball_zero_iff.1 m)).mul_left B
  exact (s.of_norm_bounded fun n => (ContinuousMultilinearMap.le_of_opNorm_le (le n _) _).trans_eq (by simp)).hasSum_iff_tendsto_nat.2
    (tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (rem · ⟨F, h⟩) s.tendsto_atTop_zero))

theorem analyticAt (h : F ∈ alg 𝔻) : AnalyticAt ℂ_[p] F 0 := by
  obtain ⟨B, b⟩ := h.1
  obtain ⟨q, le, s⟩ := Bd.expand ⟨h, b⟩
  exact ⟨q, (1 : NNReal), q.le_radius_of_bound B (by simpa), by simp, fun m => by rw [zero_add]; rw [Metric.eball_coe] at m; exact s _ m⟩
end

def der (v : I → ℂ_[p]) (F : (I → ℂ_[p]) → ℂ_[p]) (u : I → ℂ_[p]) : ℂ_[p] := lineDeriv ℂ_[p] F u v

theorem iterate_der (n : ℕ) (z : ℂ_[p]) :
    iteratedDeriv n (fun t => F (u + (z * t) • v)) = fun t => z ^ n * (der v)^[n] F (u + (z * t) • v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    ext t
    rw [iteratedDeriv_succ, ih, deriv_const_mul_field, deriv_comp_mul_left z fun t => (der v)^[n] F (u + t • v), pow_succ, mul_assoc,
      Function.iterate_succ_apply', der, lineDeriv]
    simp only [add_assoc, ← add_smul, deriv_comp_const_add fun t : ℂ_[p] => (der v)^[n] F (u + t • v), add_zero, smul_eq_mul]

theorem taylor (h : F ∈ alg N) (b : ∀ u ∈ N, ‖F u‖ ≤ B) (pos : 0 < δ) (m : ∀ t : ℂ_[p], ‖t‖ < δ → u + t • v ∈ N) :
    (∀ n, ‖(der v)^[n] F u / n.factorial‖ * δ ^ n ≤ B) ∧
      ∀ t : ℂ_[p], ‖t‖ < δ → HasSum (fun n => t ^ n * ((der v)^[n] F u / n.factorial)) (F (u + t • v)) := by
  suffices key : ∀ z : ℂ_[p], ‖z‖ < δ → (∀ n, ‖z ^ n * ((der v)^[n] F u / n.factorial)‖ ≤ B) ∧
      ∀ t : ℂ_[p], ‖t‖ < 1 → HasSum (fun n => t ^ n * (z ^ n * ((der v)^[n] F u / n.factorial))) (F (u + (z * t) • v)) by
    refine ⟨fun n => C.Rec.Ser.le_of_lt_rho (d := n) pos (fun r a l => ?_) |>.trans_eq' (by rw [Real.rpow_natCast]), fun t l => ?_⟩
    · obtain ⟨z, _, l⟩ := C.Rec.Ser.exists_norm_btwn p a l
      exact le_trans (by rw [Real.rpow_natCast, mul_comm, norm_mul, norm_pow]; gcongr) ((key z l).1 n)
    · obtain ⟨r, a, l⟩ := exists_between l
      obtain ⟨z, c, l⟩ := C.Rec.Ser.exists_norm_btwn p ((norm_nonneg _).trans_lt a) l
      have z0 := (norm_nonneg _).trans_lt (a.trans c)
      simpa only [← mul_assoc, ← mul_pow, mul_comm z, div_mul_cancel₀ _ (norm_pos_iff.1 z0)] using
        (key z l).2 (t / z) (by rw [norm_div, div_lt_one z0]; exact a.trans c)
  intro z l
  have maps (w) (k : w ∈ Metric.ball (0 : Unit → ℂ_[p]) 1) := m _ ((norm_mul_le_of_le (a₁ := z) le_rfl (mem_disc.1 k ()).le).trans_lt (by simpa))
  obtain ⟨q, le, s⟩ := Bd.expand ⟨comp (Φ := fun w => u + (z * w ()) • v) h (fun i => (alg _).add_mem (const (u i))
    (mul_mem (mul_mem (const z) (coord () fun _ k => (mem_disc.1 k ()).le)) (const (v i)))) maps, fun w k => b _ (maps w k)⟩
  have s (t : ℂ_[p]) (l : ‖t‖ < 1) : HasSum (fun n => t ^ n * q n fun _ => 1) (F (u + (z * t) • v)) := by
    simpa [ContinuousMultilinearMap.map_smul_univ] using s (t • 1) (mem_disc.2 (by simpa))
  obtain ⟨r, H⟩ : HasFPowerSeriesAt (fun t => F (u + (z * t) • v)) (.ofScalars ℂ_[p] fun n => q n fun _ => 1) 0 :=
    hasFPowerSeriesAt_iff.2 (eventually_of_mem (Metric.ball_mem_nhds _ one_pos) (by simpa using s))
  have e (n) : z ^ n * ((der v)^[n] F u / n.factorial) = q n fun _ => 1 := by
    have := H.factorial_smul 1 n
    rw [← iteratedDeriv, iterate_der] at this
    rw [← mul_div_assoc, div_eq_iff (Nat.cast_ne_zero.2 n.factorial_ne_zero), mul_comm (q n _)]
    simpa using this.symm
  simp only [e]
  exact ⟨fun n => (ContinuousMultilinearMap.le_of_opNorm_le (le n) _).trans_eq (by simp), s⟩

namespace Sat
variable {s : Finset I} (S : Sat s δ N)
include S

theorem line (v : I → ℂ_[p]) : ∃ r > 0, ∀ u ∈ N, ∀ t : ℂ_[p], ‖t‖ < r → u + t • v ∈ N := by
  obtain ⟨r, r0, h⟩ := Metric.eventually_nhds_iff.1 (s.eventually_all.2 fun i _ =>
    ((by fun_prop : Continuous fun t : ℂ_[p] => ‖t * v i‖).tendsto' 0 0 (by simp)).eventually (gt_mem_nhds S.pos))
  exact ⟨r, r0, fun u m t l => S.mem u m _ (by simpa using @h t (by simpa))⟩

theorem hasDer (h : F ∈ alg N) (m : u ∈ N) (v) : HasDerivAt (fun t : ℂ_[p] => F (u + t • v)) (der v F u) 0 := by
  obtain ⟨r, r0, k⟩ := S.line v
  exact (hasFPowerSeriesAt_iff (p := .ofScalars ℂ_[p] fun n => (der v)^[n] F u / n.factorial) |>.2 (eventually_of_mem (Metric.ball_mem_nhds _ r0)
    (by simpa using (taylor h h.1.choose_spec r0 (k u m)).2))).differentiableAt.hasDerivAt

theorem der_near (v) {ε : ℝ} (e : 0 < ε) : ∃ d > 0, ∀ F ∈ alg N, ∀ G ∈ alg N, (∀ u ∈ N, ‖F u - G u‖ ≤ d) → ∀ u ∈ N, ‖der v F u - der v G u‖ ≤ ε := by
  obtain ⟨r, r0, k⟩ := S.line v
  refine ⟨ε * r, by positivity, fun F f G g b u m => ?_⟩
  have : der v (F - G) u = _ := ((S.hasDer f m v).sub (S.hasDer g m v)).deriv
  simpa [this, r0] using (taylor (sub_mem f g) b r0 (k u m)).1 1

theorem der_mem (h : F ∈ alg N) (v) : der v F ∈ alg N := by
  obtain ⟨r, r0, k⟩ := S.line v
  obtain ⟨B, b⟩ := h.1
  refine ⟨⟨B / r, fun u m => (le_div_iff₀ r0).2 (by simpa using (taylor h b r0 (k u m)).1 1)⟩, fun ε e => ?_⟩
  obtain ⟨d, d0, H⟩ := S.der_near v e
  obtain ⟨g, a, l⟩ := h.2 d d0
  refine ⟨der v g, ?_, H F h g (of_frac (B := B + d) a fun u m => by simpa using norm_sub_le_of_le (b u m) (l u m)) l⟩
  obtain ⟨D, hD⟩ : ∃ D : MvPolynomial I ℂ_[p] → _, ∀ u P, HasDerivAt (fun t : ℂ_[p] => eval (u + t • v) P) (eval u (D P)) 0 := by
    refine ⟨MvPolynomial.mkDerivation ℂ_[p] fun i => .C (v i), fun u P => ?_⟩
    induction P using MvPolynomial.induction_on with
    | C c => simpa using hasDerivAt_const _ c
    | add _ _ a b => simpa using a.fun_add b
    | mul_X _ i a => simpa [add_comm, mul_comm (u i)] using a.fun_mul ((hasDerivAt_mul_const (v i)).const_add (u i))
  obtain ⟨P, Q, a⟩ := a
  refine ⟨D P * Q - P * D Q, Q ^ 2, fun u m => ⟨by simpa using (a u m).1, ?_⟩⟩
  exact (((hD u P).fun_div (hD u Q) (by simpa using ne_zero (a u m).1)).congr_of_eventuallyEq (f₁ := fun t => g (u + t • v))
    (eventually_of_mem (Metric.ball_mem_nhds _ r0) fun t l => (a _ (k u m t (mem_ball_zero_iff.1 l))).2)).deriv.trans (by simp)

theorem eq (h : F ∈ alg N) (m : u ∈ N) (e : ∀ i ∈ s, v i = u i) : v ∈ N ∧ F v = F u := by
  obtain ⟨B, b⟩ := h.1
  have k (t : ℂ_[p]) : u + t • (v - u) ∈ N := S.mem u m _ fun i m => by simp [e i m, S.pos]
  have T {r : ℝ} (r0 : 0 < r) := taylor h b r0 fun t _ => k t
  have := ((T two_pos).2 1 (by simp)).unique (hasSum_single 0 fun n n0 => mul_eq_zero_of_right _ (by_contra fun c =>
    let ⟨_, a, l⟩ := ((eventually_gt_atTop 0).and (((tendsto_pow_atTop n0).const_mul_atTop (norm_pos_iff.2 c)).eventually_gt_atTop B)).exists
    l.not_ge ((T a).1 n)))
  simpa using And.intro (k 1) this

theorem isCyl (h : F ∈ alg N) : IsCylinderAnalytic s (N.indicator F) := by
  classical
  let E (w : s → ℂ_[p]) (i : I) := if m : i ∈ s then w ⟨i, m⟩ else 0
  refine ⟨fun w => N.indicator F (E w), fun w => ?_, fun u => ?_⟩
  · have near {w w'} (l : dist w' w < δ) (m : E w ∈ N) : E w' ∈ N := S.mem _ m _ fun i m => by
      simpa [E, m, dist_eq_norm] using (dist_le_pi_dist _ _ ⟨i, m⟩).trans_lt l
    by_cases m : E w ∈ N
    swap
    · exact analyticAt_const.congr (eventually_of_mem (Metric.ball_mem_nhds w S.pos) fun w' l =>
        (Set.indicator_of_notMem (mt (near (Metric.mem_ball'.1 l)) m) F).symm)
    obtain ⟨z, z0, l⟩ := NormedField.exists_norm_lt ℂ_[p] S.pos
    refine ((analyticAt (comp (Φ := fun y => E (w + z • y)) h (fun i => ?_) fun y k => near ?_ m)).comp_of_eq
      (f := fun y => z⁻¹ • (y - w)) (by fun_prop) (by simp)).congr (eventually_of_mem (Metric.ball_mem_nhds w S.pos) fun y l => ?_)
    · simp only [E]; split_ifs with k
      exacts [(alg _).add_mem (const (w _)) (mul_mem (const z) (coord _ fun _ k => (mem_disc.1 k _).le)), const _]
    · simpa [norm_smul] using (mul_le_of_le_one_right z0.le (mem_ball_zero_iff.1 k).le).trans_lt l
    · simp [near l m, norm_pos_iff.1 z0]
  · have e : ∀ i ∈ s, E (fun i => u i) i = u i := fun i m => dif_pos m
    by_cases m : u ∈ N
    · simp [m, S.eq h m e]
    · simp [m, mt (fun k => (S.eq h k fun i m => (e i m).symm).1) m]

theorem comp {l : Filter (J → ℂ_[p])} {Φ : (J → ℂ_[p]) → I → ℂ_[p]} (h : F ∈ alg N) (a : ∀ i ∈ s, (Φ · i) ∈ germs l) (m : ∀ᶠ u in l, Φ u ∈ N) :
    (fun u => F (Φ u)) ∈ germs l := ((s.eventually_all.2 a).and (eventually_smallSets_forall.2 m)).mono fun M ⟨a, m⟩ => by
  classical
  have e (u k) := S.eq (v := fun i => if i ∈ s then Φ u i else 0) h (m u k) fun _ => (if_pos ·)
  exact of_eq (AnalyticGerms₂.comp h (fun i => by split_ifs with k; exacts [a i k, const _]) fun u k => (e u k).1) fun u k => (e u k).2
end Sat

theorem partialDeriv_eq_der_single [DecidableEq I] (F : CylinderFunction ℂ_[p] I) (i : I) : CylinderFunction.pd i F = der (Pi.single i 1) F := funext fun u => by
  rw [← (CylinderFunction.hasDerivAt_partialDeriv i F u).deriv, ← add_zero (u i), ← deriv_comp_const_add]
  exact congrArg (deriv · 0) (funext fun t => congrArg F (funext fun j => by by_cases e : j = i <;> simp [e]))

namespace Thick
variable {l : Filter (I → ℂ_[p])} (T : Thick l)
include T
theorem der_mem (h : F ∈ germs l) (v) : der v F ∈ germs l := let ⟨N, m, h, _, _, S⟩ := T.exists h; mem_germs.2 ⟨N, m, S.der_mem h v⟩
theorem pd {F : CylinderFunction ℂ_[p] I} (h : ⇑F ∈ germs l) (i) : ⇑(CylinderFunction.pd i F) ∈ germs l := by classical rw [partialDeriv_eq_der_single]; exact T.der_mem h _
theorem exists_cylinderFunction_of_mem_germs (h : F ∈ germs l) : ∃ G : CylinderFunction ℂ_[p] I, F =ᶠ[l] G :=
  let ⟨_, m, h, s, _, S⟩ := T.exists h; ⟨.mk _ ⟨s, S.isCyl h⟩, eventually_of_mem m fun _ m => (Set.indicator_of_mem m F).symm⟩
theorem comp {l' : Filter (J → ℂ_[p])} {Φ} (h : F ∈ germs l) (t : Tendsto Φ l' l) (a : ∀ i, (Φ · i) ∈ germs l') : (fun u => F (Φ u)) ∈ germs l' :=
  let ⟨_, m, h, _, _, S⟩ := T.exists h; S.comp h (fun i _ => a i) (t m)
end Thick

def nearTo (y : MvPolynomial I ℂ_[p] → ℝ) : Filter (I → ℂ_[p]) := ⨅ P, comap (fun u => ‖eval u P‖) (𝓝 (y P))

theorem tendsto_nearTo {α : Type} {l : Filter α} {Φ : α → I → ℂ_[p]} {y} :
    Tendsto Φ l (nearTo y) ↔ ∀ P, Tendsto (fun a => ‖eval (Φ a) P‖) l (𝓝 (y P)) := tendsto_iInf.trans (forall_congr' fun _ => tendsto_comap_iff)

theorem nearTo_eq (y : MvPolynomial I ℂ_[p] → ℝ) : nearTo y = comap (fun u P => ‖eval u P‖) (𝓝 y) := by
  simp only [nhds_pi, Filter.pi, comap_iInf, comap_comap]; rfl

theorem isOpen_nearTo (N : Set (I → ℂ_[p])) : IsOpen {y | N ∈ nearTo y} := by
  simp only [nearTo_eq, mem_comap']; exact isOpen_setOf_eventually_nhds

theorem thick_nearTo (y : MvPolynomial I ℂ_[p] → ℝ) : Thick (nearTo y) := by
  refine ⟨fun i => ⟨y (.X i) + 1, by simpa using ((tendsto_nearTo (y := y)).1 tendsto_id (.X i)).eventually (ge_mem_nhds (lt_add_one _))⟩, fun M m => ?_⟩
  have a := tendsto_nearTo.1 (tendsto_fst (f := nearTo y) (g := 𝓝 (0 : I → ℂ_[p])))
  have b (P) : Tendsto (fun u : (I → ℂ_[p]) × (I → ℂ_[p]) => eval (u.1 + u.2) P - eval u.1 P) (nearTo y ×ˢ 𝓝 0) (𝓝 0) := by
    induction P using MvPolynomial.induction_on with
    | C c => simpa using tendsto_const_nhds
    | add _ _ a b => simpa [add_sub_add_comm] using a.add b
    | mul_X P i h =>
      have s := tendsto_pi_nhds.1 (tendsto_snd (f := nearTo y) (g := 𝓝 (0 : I → ℂ_[p]))) i
      have := ((h.zero_mul_isBoundedUnder_le (a (.X i)).isBoundedUnder_le).add (s.zero_mul_isBoundedUnder_le (a P).isBoundedUnder_le)).add (h.mul s)
      simp only [zero_mul, add_zero] at this
      exact this.congr fun u => by simp; ring
  obtain ⟨U, hU, V, hV, le⟩ := mem_prod_iff.1 (tendsto_nearTo (Φ := fun u : (I → ℂ_[p]) × (I → ℂ_[p]) => u.1 + u.2) |>.2 (fun P => (a P).congr_dist
    (squeeze_zero (fun _ => dist_nonneg) (fun _ => (dist_comm _ _).trans_le (dist_norm_norm_le _ _)) (tendsto_zero_iff_norm_tendsto_zero.1 (b P)))) m)
  rw [nhds_pi, mem_pi'] at hV
  obtain ⟨s, W, hW, sub⟩ := hV
  obtain ⟨δ, pos, h⟩ := (s.eventually_all.2 fun i _ => eventually_ball_subset (hW i)).exists_gt
  refine ⟨{v | ∃ u ∈ U, ∀ i ∈ s, ‖v i - u i‖ < δ}, mem_of_superset hU fun u m => ⟨u, m, by simp [pos]⟩, fun v ⟨u, m, l⟩ => ?_, s, δ, pos,
    fun v ⟨u, m, l⟩ w k => ⟨u, m, fun i m => by simpa using C.Rec.Ser.add_lt' (k i m) (l i m)⟩⟩
  simpa using @le (u, v - u) ⟨m, sub fun i m => h i m (mem_ball_zero_iff.2 (l i m))⟩

end AnalyticGerms₂
end ArtinSoluble.L.BerkovichSpaces
