import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.HondaFormalModule.Points
noncomputable section
namespace ArtinSoluble.P.Honda
open Filter Topology Phase Finset
variable {p f : ℕ} [hp : Fact p.Prime] {R K : Type} [CommRing R] [IsDomain R] [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {x y : K}

variable (p f) in
def lg (x : K) : K := ∑' i : ℕ, x ^ (p ^ f) ^ i / p ^ i

variable (p f K) in
structure Mixed : Prop where
  two_le : 2 ≤ f
  ne : (p : K) ≠ 0
  lt : ‖(p : K)‖ < 1

theorem q_ne : p ^ f ≠ 0 := pow_ne_zero f hp.1.ne_zero
theorem pow_q_lt (hx : ‖x‖ < 1) : ‖x ^ p ^ f‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hx q_ne
@[simp] theorem hondaLog_zero : lg p f (0 : K) = 0 := by simp [lg, hp.1.ne_zero]

namespace Mixed
variable (h : Mixed p f K)
include h

theorem pos : 0 < ‖(p : K)‖ := norm_pos_iff.2 h.ne
theorem four_le : 4 ≤ p ^ f := (Nat.pow_le_pow_left hp.1.two_le 2).trans (Nat.pow_le_pow_right hp.1.pos h.two_le)
theorem mono : StrictMono fun i : ℕ => (p ^ f) ^ i := pow_right_strictMono₀ (by have := h.four_le; omega)

theorem summable_real {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) : Summable fun i : ℕ => r ^ (p ^ f) ^ i / ‖(p : K)‖ ^ i := by
  have := h.pos
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  filter_upwards [(pow_tendsto h0 h1 h.mono).eventually_le_const (half_pos h.pos)] with i hi
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have e : r ^ (p ^ f) ^ (i + 1) ≤ r ^ (p ^ f) ^ i * r ^ (p ^ f) ^ i := by
    rw [← pow_add, ← mul_two]; exact pow_le_pow_of_le_one h0 h1.le (Nat.mul_le_mul_left _ (by have := h.four_le; omega))
  calc _ ≤ r ^ (p ^ f) ^ i * (‖(p : K)‖ / 2) / ‖(p : K)‖ ^ (i + 1) := by gcongr; exact e.trans (by gcongr)
    _ = _ := by rw [pow_succ]; field_simp

theorem hasSum (hx : ‖x‖ < 1) : HasSum (fun i : ℕ => x ^ (p ^ f) ^ i / p ^ i) (lg p f x) :=
  (Summable.of_norm (by simpa using h.summable_real (norm_nonneg _) hx)).hasSum

theorem tendsto_ell (hx : ‖x‖ < 1) : Tendsto (fun n => ell p (p ^ f) n x / p ^ n) atTop (𝓝 (lg p f x)) := by
  refine ((tendsto_add_atTop_iff_nat 1).2 (h.hasSum hx).tendsto_sum_nat).congr fun n => ?_
  induction n with
  | zero => simp [ell]
  | succ n ih => rw [sum_range_succ, ih, ell_succ, add_div, pow_succ' (p : K), mul_div_mul_left _ _ h.ne]

theorem hondaLog_law (E : IntegralType p f R K) (a : R) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : lg p f (E.law a x y) = E.τ a * lg p f x + lg p f y := by
  have h0 : 0 ≤ max ‖x‖ ‖y‖ := by positivity
  refine sub_eq_zero.1 (tendsto_nhds_unique ((h.tendsto_ell (E.law_lt a hx hy)).sub (((h.tendsto_ell hx).const_mul _).add (h.tendsto_ell hy)))
    (squeeze_zero_norm (fun m => ?_) (h.summable_real h0 (max_lt hx hy)).tendsto_atTop_zero))
  rw [mul_div, ← add_div, ← sub_div, norm_div, norm_pow]
  gcongr
  have hc : Continuous (ell p (p ^ f) m : K → K) := by
    induction m with
    | zero => exact continuous_id
    | succ m ih => exact (continuous_const.mul continuous_id).add (ih.comp (continuous_pow _))
  refine le_of_tendsto (((hc.tendsto _).comp (E.tendsto_law a hx hy)).sub_const _).norm ?_
  filter_upwards [eventually_ge_atTop m, eventually_ge_atTop ((p ^ f) ^ m)] with n h1 h2
  have := E.ev_pow h0 (max_lt hx hy) (IntegralType.two (x := x) (y := y) le_sup_left le_sup_right) (E.base.defect_mem a h1 h2)
  simp only [defect, map_sub, map_add, map_mul, map_ell] at this
  simpa using this

theorem hondaLog_p_smul {E : IntegralType p f R K} (x : E.Pt) : lg p f ((p : R) • x).c = p * lg p f x.c := by
  simpa [IntegralType.Pt.c_smul] using h.hondaLog_law E p x.lt (0 : E.Pt).lt

theorem frobenius_hondaLog_functional_equation (hx : ‖x‖ < 1) : lg p f x = x + lg p f (x ^ p ^ f) / p := by
  rw [lg, (h.hasSum hx).summable.tsum_eq_zero_add, lg, ← tsum_div_const]
  simp only [pow_zero, pow_one, div_one, pow_succ' (p ^ f), pow_mul, div_div, pow_succ (p : K)]

theorem pow_sub (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (e : ‖x - y‖ ≤ ‖(p : K)‖) {m n : ℕ} (hn : n ≤ m) :
    ‖x ^ p ^ m - y ^ p ^ m‖ ≤ ‖(p : K)‖ ^ n * ‖x - y‖ := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h.pos.le h.lt.le hn) (norm_nonneg _))
  clear hn
  induction m with
  | zero => simp
  | succ m ih =>
    have := (norm_pow_sub_pow_le₂ hx hy (p ^ m)).trans e
    rw [pow_succ p, pow_mul, pow_mul, pow_succ', mul_assoc]
    exact (norm_pow_p_sub hp.1 (npow hx _) (npow hy _) le_rfl
      ((pow_le_of_le_one (norm_nonneg _) (this.trans h.lt.le) (by have := hp.1.two_le; omega)).trans this)).trans (by gcongr)

theorem lipschitz_norm_hondaLog_sub_le (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (e : ‖x - y‖ ≤ ‖(p : K)‖) : ‖lg p f x - lg p f y‖ ≤ ‖x - y‖ := by
  rw [← ((h.hasSum hx).sub (h.hasSum hy)).tsum_eq]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun i => ?_
  rw [← sub_div, norm_div, norm_pow, div_le_iff₀' (pow_pos h.pos _), ← pow_mul]
  exact h.pow_sub hx.le hy.le e (by nlinarith [h.two_le])

theorem norm_hondaLog_sub_sub_le (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (e : ‖x - y‖ ≤ ‖(p : K)‖) : ‖lg p f x - lg p f y - (x - y)‖ ≤ ‖(p : K)‖ * ‖x - y‖ := by
  rw [h.frobenius_hondaLog_functional_equation hx, h.frobenius_hondaLog_functional_equation hy, add_sub_add_comm, add_sub_cancel_left, ← sub_div, norm_div, div_le_iff₀' h.pos, ← mul_assoc, ← sq]
  exact (h.lipschitz_norm_hondaLog_sub_le (pow_q_lt hx) (pow_q_lt hy) ((norm_pow_sub_pow_le₂ hx.le hy.le _).trans e)).trans (h.pow_sub hx.le hy.le e h.two_le)

theorem near_lt (hy : ‖y‖ < 1) (e : ‖x - y‖ ≤ ‖(p : K)‖) : ‖x‖ < 1 := (nle (le_max_of_le_left e) le_sup_right).trans_lt (max_lt h.lt hy)

theorem exists_hondaLog_eq (hy : ‖y‖ < 1) {w : K} (e : ‖lg p f y - w‖ ≤ ‖(p : K)‖) : ∃ x, ‖x - y‖ ≤ ‖(p : K)‖ ∧ lg p f x = w := by
  let S := {x : K | ‖x - y‖ ≤ ‖(p : K)‖}
  have : CompleteSpace S := (isClosed_le (by fun_prop) continuous_const : IsClosed S).completeSpace_coe
  have : Nonempty S := ⟨y, by simp [S]⟩
  let F (x : S) : S := ⟨x - (lg p f x.1 - w), by
    change ‖_‖ ≤ _
    rw [sub_right_comm]; exact norm_sub_le_of_le_ultrametric₂ x.2 (norm_sub_le_trans_ultrametric₂ ((h.lipschitz_norm_hondaLog_sub_le (h.near_lt hy x.2) hy x.2).trans x.2) e)⟩
  have hF : ContractingWith ‖(p : K)‖₊ F := ⟨h.lt, .of_dist_le_mul fun a b => by
    simp only [Subtype.dist_eq, dist_eq_norm, F]
    refine le_of_eq_of_le ?_ (h.norm_hondaLog_sub_sub_le (h.near_lt hy a.2) (h.near_lt hy b.2) (norm_sub_le_trans_ultrametric₂ a.2 (norm_sub_rev b.1 y ▸ b.2)))
    rw [← norm_neg]; congr 1; ring⟩
  exact ⟨_, (hF.fixedPoint F).2, sub_eq_zero.1 (sub_eq_self.1 (congrArg Subtype.val hF.fixedPoint_isFixedPt))⟩

theorem exists_div {E : IntegralType p f R K} (w : E.Pt) (hy : ‖y‖ < 1) (e : y ^ p ^ f + p * y = w.c) :
    ∃ x : E.Pt, (p : R) • x = w ∧ ‖x.c - y‖ ≤ ‖(p : K)‖ := by
  have h1 : ‖y ^ p ^ f - w.c‖ ≤ ‖(p : K)‖ := by rw [← e, sub_add_cancel_left, norm_neg]; exact nmul' le_rfl hy.le
  obtain ⟨x, hx, h2⟩ := h.exists_hondaLog_eq hy (w := lg p f w.c / p) (by
    refine le_trans ?_ h1
    rw [← mul_le_mul_iff_right₀ h.pos, ← norm_mul, h.frobenius_hondaLog_functional_equation hy]
    refine le_of_eq_of_le (congrArg norm ?_) (h.norm_hondaLog_sub_sub_le (pow_q_lt hy) w.lt h1)
    have := h.ne; field_simp; linear_combination e)
  let z : E.Pt := ⟨x, h.near_lt hy hx⟩
  have := h.norm_hondaLog_sub_sub_le ((p : R) • z).lt w.lt (norm_sub_le_trans_ultrametric₂ z.c_p (norm_sub_le_trans_ultrametric₂ ((norm_pow_sub_pow_le₂ z.lt.le hy.le _).trans hx) h1))
  rw [h.hondaLog_p_smul, show lg p f z.c = _ from h2, mul_div_cancel₀ _ h.ne, sub_self, zero_sub, norm_neg] at this
  exact ⟨z, IntegralType.Pt.ext (eq_of_norm_sub_le_zero (by nlinarith [h.lt])), hx⟩
end Mixed

structure Tower (E : IntegralType p f R K) where
  mixed : Mixed p f K
  ξ : ℕ → E.Pt
  zero : ξ 0 = 0
  succ : ∀ m, (p : R) • ξ (m + 1) = ξ m
  norm : ‖(ξ 1).c‖ ^ (p ^ f - 1) = ‖(p : K)‖
  big : ‖(p : K)‖ < ‖(ξ 1).c‖

open Polynomial in
theorem Mixed.nonempty_tower [IsAlgClosed K] (h : Mixed p f K) (E : IntegralType p f R K) : Nonempty (Tower E) := by
  have hq := h.four_le
  have hlt (w : E.Pt) {y : K} (e : y ^ p ^ f + p * y = w.c) : ‖y‖ < 1 := by
    by_contra! h1
    have := norm_sub_le_of_le_ultrametric₂ (le_max_left ‖w.c‖ ‖p * y‖) (le_max_right _ _)
    rw [← eq_sub_of_add_eq e, norm_pow, norm_mul] at this
    exact ((le_self_pow₀ h1 q_ne).trans this).not_gt (max_lt (w.lt.trans_le h1) (by nlinarith [h.lt]))
  have div (w : E.Pt) : ∃ x : E.Pt, (p : R) • x = w := by
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_root (X ^ p ^ f + C (p : K) * X - C w.c) fun e => h.ne (by
      simpa [show 1 ≠ p ^ f by omega] using coeff_eq_zero_of_degree_lt (n := 1) (e.trans_lt (by simp)))
    have e : y ^ p ^ f + p * y = w.c := by simpa [sub_eq_zero] using hy
    exact (h.exists_div w (hlt w e) e).imp fun _ h => h.1
  choose d hd using div
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (-p : K) (n := p ^ f - 1) (by omega)
  have e : y ^ p ^ f + p * y = (0 : E.Pt).c := by rw [← pow_sub_one_mul q_ne, hy]; simp
  obtain ⟨x, h1, h2⟩ := h.exists_div 0 (hlt 0 e) e
  have h3 : ‖y‖ ^ (p ^ f - 1) = ‖(p : K)‖ := by simpa using congrArg norm hy
  have h4 : ‖(p : K)‖ < ‖y‖ := h3 ▸ pow_lt_self_of_lt_one₀
    (norm_pos_iff.2 fun e => h.ne (by rwa [e, zero_pow (by omega), zero_eq_neg] at hy)) (hlt 0 e) (by omega)
  rw [← neq (h2.trans_lt h4)] at h3 h4
  refine ⟨h, fun m => m.casesOn 0 fun m => d^[m] x, rfl, ?_, h3, h4⟩
  rintro (_ | m)
  · exact h1
  · simp only [Function.iterate_succ_apply', hd]
end ArtinSoluble.P.Honda
