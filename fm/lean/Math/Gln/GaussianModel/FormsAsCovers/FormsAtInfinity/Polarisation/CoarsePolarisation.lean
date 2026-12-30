import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.FlatFunctions

noncomputable section

namespace FormsAsCovers.Infinity.Polar

open Grand.Limit hiding Tame
open Filter Topology Set Real
open FormsAsCovers.Infinity.Unit (slideMap periodMap)
open Norm (Fn derivLinearMap Size by₁)
open scoped ContDiff ComplexConjugate Matrix

variable {n : ℕ} {x : Point n} {P : Type} [Divisors P] {H H' : P → ℝ} {R : ℝ}

theorem invar_le (w : Within R x) (R1 : 1 ≤ R) : ‖invar x‖ ≤ R ^ 4 := by
  obtain ⟨g, p, α⟩ := norm_point x
  have u (a) : ‖outerProductEntry x a‖ ≤ R * R := norm_mul_le_of_le ((norm_le_pi_norm ..).trans (p.trans w.le)) ((norm_le_pi_norm ..).trans (α.trans w.le))
  exact max_le ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => (norm_le_pi_norm (x.1 a.1) _).trans
    ((norm_le_pi_norm ..).trans (g.trans (w.le.trans (le_self_pow₀ R1 four_ne_zero))))) ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun a =>
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun b => (norm_mul_le_of_le (u a) ((Complex.norm_conj _).trans_le (u b))).trans_eq (by ring))

theorem above_mono {b c : ℝ} (k : IsConvex H) (h : IsConvex fun p => b * H p - H' p) (l : b ≤ c) : IsConvex fun p => c * H p - H' p :=
  (h.add (k.const_mul (sub_nonneg.2 l))).congr fun _ => by ring

theorem eventually_weights {X : Type} {f : X → P → ℝ} {S w : X → ℝ} (h : ∀ a, IsConvex (f a)) (s : ∀ a, SizeLE (f a) (S a)) (S0 : ∀ a, 0 < S a) (w0 : ∀ a, 0 < w a)
    (sum : Summable fun a => (w a)⁻¹) : ∀ᶠ H in large P, ∀ a, IsConvex fun p => w a * S a * H p - f a p := by
  have p (a) := mul_pos (w0 a) (S0 a)
  exact (eventually_series (fun a => (h a).const_mul (inv_pos.2 (p a)).le) (fun a => ((s a).const_mul (inv_pos.2 (p a)).le).mono
    (by rw [mul_inv, inv_mul_cancel_right₀ (S0 a).ne'])) sum).mono fun H c a => ((c a).const_mul (p a).le).congr fun _ => by rw [mul_sub, mul_inv_cancel_left₀ (p a).ne']

theorem summable_squares : Summable fun k : ℕ => (((k : ℝ) + 2) ^ 2)⁻¹ := by simpa using (summable_nat_add_iff 2).2 (summable_nat_pow_inv.2 one_lt_two)

theorem eventually_frames [NeZero n] {δ : ℝ} (δ0 : 0 < δ) {C₀ : ℕ} {Q : ℝ → Frame n → (P → ℝ) → Prop}
    (each : ∀ R ≥ 2, ∀ F : Frame n, F.EntriesBoundedBy₄ R → ∃ H, IsConvex H ∧ SizeLE H (R ^ C₀) ∧ Q R F H) : ∃ y₀ > 0, ∃ C : ℕ, ∀ᶠ H in large P, ∀ R ≥ 2, ∀ x : Point n,
    Within R x → ‖yAt x‖ ≤ y₀ → ∃ S ≥ R, S ≤ R ^ C ∧ ∃ F H', F.EntriesBoundedBy₄ S ∧ Close δ (F.map x) ∧ Q S F H' ∧ IsConvex fun p => R ^ C * H p - H' p := by
  obtain ⟨y₀, y0, a, frame⟩ := exists_frame n (half_pos δ0)
  obtain ⟨c, comb⟩ := exists_combine (P := P) (Invariants n)
  obtain ⟨b, hb⟩ := pol fun R => R ^ 4 + 2 / δ * ((n * R ^ (a + 1)) ^ 2 + (n * R ^ (a + 1)) ^ 4)
  obtain ⟨C, hC⟩ := pol fun R => (R + 3) ^ (a + 1) + (R + 3) ^ 2 * (((R + 3) ^ b) ^ c * ((R + 3) ^ (a + 1)) ^ C₀)
  have key (R : ℝ) (R2 : 2 ≤ R) := comb (R ^ b) (R2.trans ((le_self_pow₀ (by linarith) four_ne_zero).trans ((le_add_of_nonneg_right (by positivity)).trans (hb R R2))))
    ((R ^ (a + 1)) ^ C₀) (by positivity) (fun x : {x : Point n // Within R x ∧ ‖yAt x‖ ≤ y₀} => invar x.1)
    (fun x H => ∃ F : Frame n, F.EntriesBoundedBy₄ (R ^ (a + 1)) ∧ Close δ (F.map x) ∧ Q (R ^ (a + 1)) F H)
    (fun x => (invar_le x.2.1 (by linarith)).trans ((le_add_of_nonneg_right (by positivity)).trans (hb R R2))) fun x => by
      obtain ⟨F, le, cl⟩ := frame R R2 x x.2.1 x.2.2
      have le := le.mono (pow_le_pow_right₀ (by linarith) (a.le_add_right 1))
      obtain ⟨A, nA, eA⟩ := exists_linear le.h le.γ
      refine (each _ (R2.trans (le_self_pow₀ (by linarith) (by simp))) F le).imp fun H u => ⟨u.1, u.2.1, fun y near => ⟨F, le,
        (norm_sub_le_norm_sub_add_norm_sub ..).trans ((add_le_add ?_ cl).trans_eq (add_halves δ)), u.2.2⟩⟩
      simp only [Frame.map, ← eA, ← map_sub]
      grw [A.le_of_opNorm_le_of_le nA near, mul_inv_le_iff₀ (by positivity), ← (le_add_of_nonneg_left (by positivity)).trans (hb R R2)]
      exact le_of_eq (by field_simp)
  choose V cV sV all using fun k : ℕ => key (k + 2) (by simp)
  refine ⟨y₀, y0, C, ?_⟩
  filter_upwards [eventually_convex, eventually_weights cV sV (fun _ => by positivity) (fun _ => by positivity) summable_squares] with H cH above R R2 x w small
  obtain ⟨k, k₁, k₂⟩ : ∃ k : ℕ, R ≤ k + 2 ∧ k + 2 ≤ R + 3 := ⟨⌈R⌉₊, by linarith [Nat.le_ceil R], by linarith [Nat.ceil_lt_add_one (a := R) (by linarith)]⟩
  obtain ⟨H', c', F, le, cl, q⟩ := all k ⟨x, w.mono k₁, small⟩
  refine ⟨_, k₁.trans (le_self_pow₀ (by linarith) (by simp)), le_trans (le_add_of_le_of_nonneg (by gcongr) (by positivity)) (hC R R2), F, H', le, cl, q,
    ((above_mono cH (above k) (le_trans (le_add_of_nonneg_of_le (by positivity) (by gcongr)) (hC R R2))).add c').congr fun _ => by ring⟩

theorem norm_le_of_dotProduct_atomVec_le [NeZero n] (v : Vec n) {w : Vec n} {e : ℝ} (h : ∀ j, ‖v‖ ≤ 2 * ‖v ⬝ᵥ atomVec (probe n j)‖ → ‖w ⬝ᵥ atomVec (probe n j)‖ ≤ e) : ‖w‖ ≤ 2 * e := by
  have val (v : Vec n) (i k b) : v ⬝ᵥ atomVec (probe n (i, k, b)) = v i + v k * if b then 1 else .I := by
    cases b <;> simp [dotProduct, atomVec, probe, Pi.single_apply, mul_add, Finset.sum_add_distrib, apply_ite GaussianInt.toComplex, GaussianInt.toComplex_def']
  obtain ⟨k, top⟩ := exists_norm_eq v
  have wk : 2 * ‖w k‖ ≤ e := by simpa [val, ← two_mul] using h (k, k, true) (by simp [val, ← two_mul, top]; linarith [norm_nonneg v])
  refine (pi_norm_le_iff_of_nonneg (by linarith [norm_nonneg (w k)])).2 fun i => ?_
  obtain ⟨b, l⟩ : ∃ b, ‖v‖ ≤ 2 * ‖v ⬝ᵥ atomVec (probe n (i, k, b))‖ := by
    have := norm_sub_le (v i + v k * 1) (v i + v k * .I)
    grw [add_sub_add_left_eq_sub, ← mul_sub, norm_mul, ← Complex.re_le_norm (1 - _), top] at this
    simp [val] at this ⊢; grind
  have := h _ l
  grw [norm_le_add_norm_add (w i) (w k * if b then 1 else .I), ← val, this]
  cases b <;> simp <;> linarith [norm_nonneg (w k)]

def entryOf (j : (Fin n × Fin n × Bool) × Fin n × Fin n × Bool) (p α : Vec n) : ℂ := p ⬝ᵥ atomVec (probe n j.1) * α ⬝ᵥ atomVec (probe n j.2)

theorem log_entry (F : Frame n) {j} (ne : entryOf j (F.map x).2.1 (F.map x).2.2 ≠ 0) :
    ContDiffAt ℝ 2 (fun x => log ‖entryOf j (F.map x).2.1 (F.map x).2.2‖) x ∧ ∀ v, fderiv ℝ (fun x => log ‖entryOf j (F.map x).2.1 (F.map x).2.2‖) x v =
      ((entryOf j (F.map v).2.1 (F.map x).2.2 + entryOf j (F.map x).2.1 (F.map v).2.2) / entryOf j (F.map x).2.1 (F.map x).2.2).re := by
  obtain ⟨A, B, e⟩ : ∃ A B : Point n →L[ℝ] ℂ, ∀ x y, entryOf j (F.map x).2.1 (F.map y).2.2 = A x * B y :=
    ⟨((dotProductBilin ℝ ℝ).flip (atomVec (probe n j.1))).toContinuousLinearMap ∘L .fst ℝ _ _ ∘L .snd ℝ _ _ ∘L (moveContinuousLinearMap₂ F.h (complex F.γ)).restrictScalars ℝ,
      ((dotProductBilin ℝ ℝ).flip (atomVec (probe n j.2))).toContinuousLinearMap ∘L .snd ℝ _ _ ∘L .snd ℝ _ _ ∘L (moveContinuousLinearMap₂ F.h (complex F.γ)).restrictScalars ℝ, fun _ _ => rfl⟩
  simp only [e] at ne ⊢
  obtain ⟨a, b⟩ := mul_ne_zero_iff.1 ne
  obtain ⟨s, d, -⟩ := Unit.jet_log A a
  obtain ⟨t, d', -⟩ := Unit.jet_log B b
  have eq : (fun x => log ‖A x * B x‖) =ᶠ[𝓝 x] fun x => log ‖A x‖ + log ‖B x‖ := ((A.continuous.mul B.continuous).continuousAt.eventually_ne ne).mono fun y z => by
    simp only [norm_mul]; exact log_mul (norm_ne_zero_iff.2 (left_ne_zero_of_mul z)) (norm_ne_zero_iff.2 (right_ne_zero_of_mul z))
  refine ⟨(s.add t).congr_of_eventuallyEq eq, fun v => ?_⟩
  rw [eq.fderiv_eq, fderiv_fun_add (s.differentiableAt two_ne_zero) (t.differentiableAt two_ne_zero), ← div_add_div _ _ a b]
  exact congrArg₂ (· + ·) (d v) (d' v)

namespace Labels

variable (L : Labels n P)

def covectors (H : P → ℝ) (x : Point n) : Set (Idx n → ℂ) :=
  {a | ∃ (s : Bool) (f : Fn n), (L.Loc x fun p y => H p - L.z p * (f.1 y - f.1 x) ^ 2) ∧ derivLinearMap x s f = a}

structure Squares (H : P → ℝ) (x : Point n) (w : ℝ) (X : Point n → ℝ) : Prop where
  phase_invariant : IsUnitScalingInvariant X
  smooth : ContDiffAt ℝ 2 X x
  loc : L.Loc x fun p y => H p - L.z p * ((X y - X x) / w) ^ 2

variable {L} in
theorem Flat.size_of {ι : Type} [Fintype ι] (flat : L.Flat H x) (hα : x.2.2 ≠ 0) {X : ι → Point n → ℝ} {w c B : ℝ} (w0 : 0 < w) (c1 : 1 ≤ c) (B0 : 0 ≤ B) (cH : IsConvex H)
    (above : IsConvex fun p => c * H p - H' p) (sq : ∀ j, L.Squares H' x w (X j)) {i k} (ne : x.2.1 i ≠ 0)
    (h : ∀ a b M, a.1 i = 0 → b.1 i = 0 → 0 ≤ M → Bounds X x a b M → ‖k ⬝ᵥ Sum.elim a.1 a.2‖ ≤ B * M) {e v} (hv : IsCovector x i k e v) :
    Size (L.covectors H x) 1 (by₁ v exteriorUnit) (4 * Fintype.card ι * (B * (2 * c * w))) := by
  obtain ⟨a, u⟩ := exists_uAt (x := x) (fun z => ne (congrFun z i)) hα
  choose f same loc using fun j => flat.short (X := fun y => (2 * c * w)⁻¹ * X j y) (h := fun _ => 0) u (fun c d e y => congrArg (_ * ·) ((sq j).1 c d e y))
    (contDiffAt_const.mul (sq j).2) (weight_zero fun _ _ _ _ => rfl) contDiffAt_const (by rw [Unit.jet_const]; exact (Unit.flatJets x).zero_mem)
    ((((sq j).3.add (.of_convex (above_mono (c := 2 * c ^ 2) cH above (by nlinarith)))).mul (c := (4 * c ^ 2)⁻¹) (by positivity)).congr fun _ _ => by field_simp; ring)
  refine size_of_bounds (S := L.covectors H x) (x := x) f (fun j s => ⟨s, _, loc j, rfl⟩) ne (by positivity) (fun a b M a0 b0 M0 l => (h a b (2 * c * w * M) a0 b0 (by positivity) fun j u one => ?_).trans_eq (by ring)) hv
  have p : 0 < 2 * c * w := by positivity
  simpa only [same, fderiv_const_mul ((sq j).2.differentiableAt two_ne_zero), ContinuousLinearMap.smul_apply, smul_eq_mul, abs_mul (_⁻¹), abs_inv, abs_of_pos p,
    inv_mul_le_iff₀ p] using l j u one

variable {L} in
theorem Flat.size {ι : Type} [Fintype ι] (flat : L.Flat H x) (hα : x.2.2 ≠ 0) {X : ι → Point n → ℝ} {w c B : ℝ} (w0 : 0 < w) (c1 : 1 ≤ c) (B0 : 0 ≤ B) (cH : IsConvex H)
    (above : IsConvex fun p => c * H p - H' p) (sq : ∀ j, L.Squares H' x w (X j)) {i k} (ne : x.2.1 i ≠ 0)
    (h : ∀ a b M, a.1 i = 0 → b.1 i = 0 → 0 ≤ M → Bounds X x a b M → ‖Sum.elim a.1 a.2 k‖ ≤ B * M) (e) :
    Size (L.covectors H x) 1 (by₁ (Norm.lower x i (Newton.idx e k)) exteriorUnit) (4 * Fintype.card ι * (B * (2 * c * w))) :=
  flat.size_of hα w0 c1 B0 cH above sq ne (by simpa only [single_dotProduct, one_mul] using h) (isCovector_lower ne e k)

variable [NeZero n]

theorem exists_logs : ∃ δ > 0, ∃ C : ℕ, ∀ R ≥ 2, ∀ F : Frame n, F.EntriesBoundedBy₄ R → ∃ H, IsConvex H ∧ SizeLE H (R ^ C) ∧ ∃ M ≠ 0, ∀ j κ X, |X| ≤ (R ^ 2 * (n + 2)) ^ 2 / 2 →
    ∃ v, IsConvex v ∧ ∀ p x, L.HasLabelModulo M κ p x → Close δ (F.map x) → entryOf j (F.map x).2.1 (F.map x).2.2 ≠ 0 →
      ‖(F.map x).2.1‖ < 3 * ‖(F.map x).2.1 ⬝ᵥ atomVec (probe n j.1)‖ → |log ‖entryOf j (F.map x).2.1 (F.map x).2.2‖| ≤ (R ^ 2 * (n + 2)) ^ 2 / 2 →
      v p = H p - L.z p * ((log ‖entryOf j (F.map x).2.1 (F.map x).2.2‖ - X) / (R ^ 2 * (n + 2))) ^ 2 := by
  classical
  obtain ⟨ρ, K, M₀, h⟩ := exists_polarises n 2
  obtain ⟨δ, δ0, close⟩ := exists_close n h.pos
  have n0 : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  let χ : ContDiffBump (0 : ℝ) := ⟨(3 * n : ℝ)⁻¹ ^ 2 / 2, (3 * n : ℝ)⁻¹ ^ 2, by positivity, half_lt_self (by positivity)⟩
  have sφ : ContDiff ℝ 2 fun s => log (s ^ 2 + χ s) / 4 := (((contDiff_id.pow 2).add χ.contDiff).log fun s => by
    obtain rfl | z := eq_or_ne s 0
    exacts [by simp [χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le)], (add_pos_of_pos_of_nonneg (sq_pos_iff.2 z) χ.nonneg).ne']).div_const 4
  have wt (A : ℝ) : HasWeight (A * K) fun x : Point n => A * polar K x := by simpa using weight_comb (weight_polar (n := n) K) (weight_polar K) A 0
  choose C₁ h₁ using fun j => let ⟨A, _, d⟩ := h.atom j (fun _ => 1) contDiff_const
    L.exists_divisor (f := logAtom (probe n j)) M₀.succ_ne_zero (dominates_congr (d _ M₀.le_succ) fun _ _ => mul_one _) (wt A) (weight_zero (phase_invariant_logAtom _))
  choose C₂ h₂ using fun t : Vec n => show ∃ C : ℕ, ∀ R ≥ 2, ∀ (F : Frame n) κ, F.EntriesBoundedBy₄ R → ∃ v, DominatedSizeLE v (R ^ C) ∧ ∀ p x, L.HasLabelModulo ((M₀ + 1) * F.d) κ p x →
      Inside (leafPatch n 2 ρ) (F.map x) → v p = L.z p * (fun s => log (s ^ 2 + χ s) / 4) ((‖(F.map x).2.1 ⬝ᵥ t‖ / len (F.map x).2.1) ^ 2) by
    obtain ⟨A, -, d⟩ := h.smooth _ (sφ.comp (Complex.reCLM.contDiff.comp (f := fun c => ∑ a, ∑ b, c.2.1 a b * (t a * conj (t b))) (by fun_prop)))
    refine L.exists_divisor (f := fun x => (fun s => log (s ^ 2 + χ s) / 4) ((‖x.2.1 ⬝ᵥ t‖ / len x.2.1) ^ 2)) M₀.succ_ne_zero
      (dominates_congr (d _ M₀.le_succ) fun x _ => congrArg (fun s => log (s ^ 2 + χ s) / 4) (.trans (congrArg Complex.re ?_) (Complex.ofReal_re _))) (wt A)
      (weight_zero fun c d e x => ?_)
    · push_cast; rw [div_pow, ← Complex.mul_conj']
      simp only [coords, dotProduct, map_sum, map_mul, Finset.sum_mul_sum, Finset.sum_div, Complex.star_def]; congr! 2; ring
    simp only [rescale, smul_dotProduct, norm_smul, len_mul, mul_div_mul_left _ _ (show ‖c‖ ≠ 0 from fun z => by simp [z] at e)]
  obtain ⟨D, hD⟩ := (eventually_all.2 fun j => (eventually_ge_atTop (C₁ j)).and (eventually_ge_atTop (C₂ (atomVec (probe n j))))).exists
  obtain ⟨A, A0, square⟩ := L.exists_square
  obtain ⟨E, cells⟩ := L.exists_cells
  obtain ⟨C, hC⟩ := pol fun R => Fintype.card ((Fin n × Fin n × Bool) × Fin n × Fin n × Bool) *
    (((M₀ + 1) * R) ^ E * (A * (4 * R ^ D + (R ^ 2 * (n + 2)) ^ 2)))
  refine ⟨δ, δ0, C, fun R R2 F le => ?_⟩
  have z := mul_ne_zero M₀.succ_ne_zero F.ne
  choose H cH sH all using fun j => cells ((M₀ + 1) * R) (by nlinarith [M₀.cast_nonneg (α := ℝ)]) (A * (4 * R ^ D + (R ^ 2 * (n + 2)) ^ 2)) (by positivity) _
    (fun O H => ∀ X, |X| ≤ (R ^ 2 * (n + 2)) ^ 2 / 2 → ∃ v, IsConvex v ∧ ∀ p x, O p x → Close δ (F.map x) → entryOf j (F.map x).2.1 (F.map x).2.2 ≠ 0 →
      ‖(F.map x).2.1‖ < 3 * ‖(F.map x).2.1 ⬝ᵥ atomVec (probe n j.1)‖ → |log ‖entryOf j (F.map x).2.1 (F.map x).2.2‖| ≤ (R ^ 2 * (n + 2)) ^ 2 / 2 →
      v p = H p - L.z p * ((log ‖entryOf j (F.map x).2.1 (F.map x).2.2‖ - X) / (R ^ 2 * (n + 2))) ^ 2) z (by push_cast; gcongr; exact le.d) fun κ => by
    obtain ⟨u, du, eu⟩ := h₁ j.2 R R2 F κ le
    obtain ⟨v, dv, ev⟩ := h₂ (atomVec (probe n j.1)) R R2 F κ le
    obtain ⟨s, H, t, d⟩ := (du.mono (pow_le_pow_right₀ (by linarith) (hD _).1)).add (dv.mono (pow_le_pow_right₀ (by linarith) (hD _).2))
    have p := sq_nonneg (R ^ 2 * (n + 2))
    refine (square (S := 4 * R ^ D + (R ^ 2 * (n + 2)) ^ 2) (μ := (R ^ 2 * (n + 2)) ^ 2 / 2) d.1 d.2 ((t.add s).mono (by linarith)) ((t.sub s).mono (by linarith))
      (by positivity) (by linarith [s.nonneg])).imp fun G g => ⟨g.1, g.2.1, fun X l => (g.2.2 X l).imp fun w e => ⟨e.1, fun p x on cl ne big l => ?_⟩⟩
    have : u p + v p = L.z p * log ‖entryOf j (F.map x).2.1 (F.map x).2.2‖ := by
      rw [eu p x on (close _ cl), ev p x on (close _ cl), ← mul_add]; congr 1
      generalize F.map x = x at ne big
      obtain ⟨a, b⟩ := (mul_ne_zero_iff.1 ne).imp norm_ne_zero_iff.2 norm_ne_zero_iff.2
      have l0 : 0 < len x.2.1 := len_pos' fun z => a (by simp [z])
      simp only [χ.zero_of_le_dist (x := (‖x.2.1 ⬝ᵥ atomVec (probe n j.1)‖ / len x.2.1) ^ 2) (by
        rw [dist_zero_right, norm_of_nonneg (sq_nonneg _)]; simp only [χ]; gcongr
        rw [le_div_iff₀ l0, inv_mul_le_iff₀ (by positivity)]; grw [len_le', big]; linarith), add_zero, log_pow, log_div a l0.ne', logAtom, alphaAt, log_mul b l0.ne',
        entryOf, norm_mul, log_mul a b]
      push_cast; ring
    rw [e.2 p (H p) _ on.pos l (by rw [this]) (by rw [this]), div_pow]; ring
  refine ⟨_, convex_sum (s := .univ) fun j _ => cH j, (SizeLE.sum fun j _ => sH j).mono (by rw [Finset.sum_const, nsmul_eq_mul]; exact hC R R2), _, z, fun j κ X l => ?_⟩
  obtain ⟨H', above, q⟩ := all j κ
  obtain ⟨v, cv, ev⟩ := q X l
  exact ⟨_, (cv.add above).add (convex_sum (s := Finset.univ.erase j) fun j _ => cH j), fun p x a b c d e => by
    rw [ev p x a b c d e, Finset.sum_erase_eq_sub (Finset.mem_univ j)]; ring⟩

set_option maxHeartbeats 600000 in
theorem eventually_frame_covectors_pow : ∃ y₀ > 0, ∃ C : ℕ, ∀ᶠ H in large P, ∀ R ≥ 2, ∀ x : Point n, Within R x → exp (-R) ≤ ‖x.2.2‖ → ‖yAt x‖ ≤ y₀ → ∀ i, ‖x.2.1 i‖ = ‖x.2.1‖ →
    Norm.Frame (L.covectors H x) x i (R ^ C) := by
  classical
  obtain ⟨δ, δ0, _, logs⟩ := L.exists_logs
  obtain ⟨y₁, p₁, c, frames⟩ := eventually_frames (half_pos δ0) logs
  obtain ⟨y₂, p₂, flat⟩ := L.eventually_flat
  obtain ⟨C, hC⟩ := pol fun R => 4 * Fintype.card ((Fin n × Fin n × Bool) × Fin n × Fin n × Bool) *
    (R ^ 3 * (16 * n ^ 6 * (R ^ c) ^ 5) * (2 * R ^ c * ((R ^ c) ^ 2 * (n + 2))))
  refine ⟨_, lt_min p₁ p₂, C, ?_⟩
  filter_upwards [frames, flat, eventually_convex] with H frames flat cH R R2 x w deep small i top
  obtain ⟨S, (RS : R ≤ S), SR, F, H', le, cl, ⟨M, z, all⟩, above⟩ := frames R R2 x w (small.trans (min_le_left ..))
  have α0 := (exp_pos _).trans_le deep; have p0 := norm_pos_iff.2 w.ne; have hα := norm_pos_iff.1 α0
  have ne : x.2.1 i ≠ 0 := norm_pos_iff.1 (top ▸ p0)
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  have S2 := R2.trans RS
  obtain ⟨pR, αR⟩ := (norm_point x).2.imp (·.trans w.le) (·.trans w.le)
  have size {g γ : Matrix (Fin n) (Fin n) ℂ} (a : ∀ i j, ‖g i j‖ ≤ S) (b : ∀ i j, ‖γ i j‖ ≤ S) (x) :
      ‖(move g γ x).2.1‖ ≤ n * S * ‖x.2.1‖ ∧ ‖(move g γ x).2.2‖ ≤ n * S * ‖x.2.2‖ := by
    constructor <;> refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => (norm_dot_le ..).trans ?_
    · grw [(pi_norm_le_iff_of_nonneg (by linarith)).2 (a j), mul_assoc]
    · grw [(pi_norm_le_iff_of_nonneg (by linarith)).2 (b · j)]; linarith
  obtain ⟨up₁, up₂⟩ : ‖(F.map x).2.1‖ ≤ _ ∧ ‖(F.map x).2.2‖ ≤ _ := size le.h le.γ x
  obtain ⟨lo₁, lo₂⟩ : ‖(F.back (F.map x)).2.1‖ ≤ _ ∧ ‖(F.back (F.map x)).2.2‖ ≤ _ := size le.h' le.inv (F.map x)
  rw [F.back_map] at lo₁ lo₂
  let I := {j : (Fin n × Fin n × Bool) × Fin n × Fin n × Bool //
    ‖(F.map x).2.1‖ ≤ 2 * ‖(F.map x).2.1 ⬝ᵥ atomVec (probe n j.1)‖ ∧ ‖(F.map x).2.2‖ ≤ 2 * ‖(F.map x).2.2 ⬝ᵥ atomVec (probe n j.2)‖}
  have up (j) : ‖entryOf j (F.map x).2.1 (F.map x).2.2‖ ≤ 4 * n ^ 4 * S ^ 3 * ‖x.2.2‖ := by
    have two (j) : ‖atomVec (probe n j)‖ ≤ 2 := (pi_norm_le_iff_of_nonneg two_pos.le).2 fun k => by
      simp only [atomVec, probe, Pi.add_apply, map_add, Pi.single_apply]
      exact (norm_add_le_of_le (by split_ifs <;> simp) (by split_ifs <;> simp [GaussianInt.toComplex_def'])).trans_eq one_add_one_eq_two
    grw [entryOf, norm_mul, norm_dot_le, norm_dot_le, two, two, up₁, up₂, pR, (id RS : R ≤ S)]; exact le_of_eq (by ring)
  have low (j : I) : exp (-S) / (4 * n ^ 2 * S ^ 3) ≤ ‖entryOf j (F.map x).2.1 (F.map x).2.2‖ := (div_le_iff₀ (by positivity)).2 <| calc
    _ ≤ 1 * exp (-R) := by simpa
    _ ≤ _ := by grw [w.dir, deep, lo₁, lo₂, j.2.1, j.2.2, (id RS : R ≤ S), entryOf, norm_mul]; exact le_of_eq (by ring)
  have pos (j : I) := lt_of_lt_of_le (by positivity) (low j)
  have logs (j : I) : |log ‖entryOf j (F.map x).2.1 (F.map x).2.2‖| < (S ^ 2 * (n + 2)) ^ 2 / 2 := by
    have a := log_le_log (by positivity) (low j); have b := log_le_log (pos j) ((up j).trans (mul_le_mul_of_nonneg_left (αR.trans RS) (by positivity)))
    simp (disch := positivity) only [log_div, log_mul, log_pow, log_exp] at a b
    have : 2 ^ 3 * S * (3 * (n + 2)) ≤ S ^ 3 * S * ((n + 2) * (n + 2)) := by gcongr; linarith
    have := mul_le_mul_of_nonneg_right S2 n.cast_nonneg
    have := log_le_self four_pos.le; have := log_le_self n.cast_nonneg; have := log_le_self (x := S) (by linarith)
    push_cast at a b; exact abs_lt.2 ⟨by linarith, by linarith⟩
  have sq (j : I) : L.Squares H' x (S ^ 2 * (n + 2)) fun x => log ‖entryOf j (F.map x).2.1 (F.map x).2.2‖ := by
    have sm := (log_entry F (norm_pos_iff.1 (pos j))).1
    have ph : IsUnitScalingInvariant fun x => ‖entryOf j.1 (F.map x).2.1 (F.map x).2.2‖ := fun c d e y => by
      simp only [Frame.map, move_rescale]; simp only [entryOf, rescale, smul_dotProduct, smul_eq_mul]; rw [mul_mul_mul_comm, norm_mul, e, one_mul]
    have cF : Continuous F.map := (moveContinuousLinearMap₂ _ _).continuous
    have ci := (contDiff_invar (n := n) (k := 0)).continuous
    have near := (((ci.comp cF).sub continuous_const).norm.continuousAt.eventually_le_const (lt_of_le_of_lt cl (half_lt_self δ0))).and <|
      ((Continuous.tendsto (f := fun x => ‖entryOf j.1 (F.map x).2.1 (F.map x).2.2‖) (by unfold entryOf; fun_prop) x).eventually_const_lt (pos j)).and <|
      (ContinuousAt.eventually_lt (f := fun x => ‖(F.map x).2.1‖) (g := fun x => 3 * ‖(F.map x).2.1 ⬝ᵥ atomVec (probe n j.1.1)‖) (by fun_prop) (by fun_prop)
        (by linarith [j.2.1, norm_pos_iff.2 (left_ne_zero_of_mul (norm_pos_iff.1 (pos j)))])).and (sm.continuousAt.abs.eventually_le_const (logs j))
    refine ⟨fun c d e y => congrArg log (ph c d e y), sm, M, z, _, eventually_saturate (exists_uAt w.ne hα).choose_spec near, fun κ =>
      (all j κ _ (logs j).le).imp fun v q => ⟨q.1, fun p y on m => ?_⟩⟩
    obtain ⟨c, d, e, m₁, m₂, m₃, m₄⟩ := m y rfl
    simp only [ph c d e] at m₂ m₄
    refine q.2 p y on (by simpa only [Pi.sub_apply, Function.comp, Frame.map, move_rescale, phase_invariant_invar c d e] using! m₁) (norm_pos_iff.1 m₂) ?_ m₄
    simp only [Frame.map, move_rescale] at m₃; simp only [rescale, smul_dotProduct, norm_smul, mul_left_comm (3 : ℝ)] at m₃
    exact lt_of_mul_lt_mul_left m₃ (norm_nonneg c)
  have key {a b M} (M0 : 0 ≤ M) (l : Bounds (fun (j : I) x => log ‖entryOf j (F.map x).2.1 (F.map x).2.2‖) x a b M) (j k) :
      ‖a.1 j * x.2.2 k + x.2.1 j * a.2 k‖ ≤ 16 * n ^ 6 * S ^ 5 * M * ‖x.2.2‖ := by
    have one (j : I) : ‖entryOf j (F.map (0, a)).2.1 (F.map x).2.2 + entryOf j (F.map x).2.1 (F.map (0, a)).2.2‖ ≤ M * (4 * n ^ 4 * S ^ 3 * ‖x.2.2‖) := by
      grw [← up j, ← div_le_iff₀ (pos j), ← norm_div]
      obtain ⟨c, c1, e⟩ := Complex.exists_norm_eq_mul_self
        ((entryOf j (F.map (0, a)).2.1 (F.map x).2.2 + entryOf j (F.map x).2.1 (F.map (0, a)).2.2) / entryOf j (F.map x).2.1 (F.map x).2.2)
      refine le_of_eq_of_le ((congrArg Complex.re e).trans ?_) (abs_le.1 (l j (conj c) (by simpa)).1).2
      rw [(log_entry F (norm_pos_iff.1 (pos j))).2, ← mul_div_assoc]; congr 2
      simp [entryOf, Frame.map, move, Unit.periodMap_apply, Unit.slideMap_apply, Matrix.mulVec_smul, Matrix.smul_vecMul]; ring
    have two (b) : ‖outerProductEntry (F.map (0, a.1, x.2.2)) b + outerProductEntry (F.map (0, x.2.1, a.2)) b‖ ≤ 2 * (2 * (M * (4 * n ^ 4 * S ^ 3 * ‖x.2.2‖))) :=
      (norm_le_pi_norm ((F.map (0, a)).2.1 b.1 • (F.map x).2.2 + (F.map x).2.1 b.1 • (F.map (0, a)).2.2) b.2).trans <| norm_le_of_dotProduct_atomVec_le (F.map x).2.2 fun t ht =>
        le_of_eq_of_le (by simp [mul_comm]) <| (norm_le_pi_norm (((F.map x).2.2 ⬝ᵥ atomVec (probe n t)) • (F.map (0, a)).2.1 +
          ((F.map (0, a)).2.2 ⬝ᵥ atomVec (probe n t)) • (F.map x).2.1) b.1).trans <| norm_le_of_dotProduct_atomVec_le (F.map x).2.1 fun s hs =>
        le_of_eq_of_le (by simp [entryOf, mul_comm]) (one ⟨(s, t), hs, ht⟩)
    have := norm_comb_le le.h' le.inv (j, k) two
    simp only [mul_add, Finset.sum_add_distrib, ← uAt_move (h := F.h') (j, k), ← Frame.back.eq_1, F.back_map] at this
    refine le_of_le_of_eq (b := (n * S) ^ 2 * (2 * (2 * (M * (4 * n ^ 4 * S ^ 3 * ‖x.2.2‖))))) this (by ring)
  refine ⟨ne, by positivity, fun k => ?_⟩
  obtain ⟨e, k, rfl⟩ : ∃ e j, k = Newton.idx e j := by cases k; exacts [⟨false, _, rfl⟩, ⟨true, _, rfl⟩]
  have eu : Norm.unitOf x (Newton.idx e k) = Sum.elim (1 : Fin n → ℝ) (fun _ => ‖x.2.2‖) k := by cases e <;> cases k <;> rfl
  have u0 : 0 ≤ Norm.unitOf x (Newton.idx e k) := by rw [eu]; cases k <;> simp
  have := (flat x w.ne hα w.det (small.trans (min_le_right ..))).size hα (B := Norm.unitOf x (Newton.idx e k) * (R ^ 3 * (16 * n ^ 6 * S ^ 5))) (k := k)
    (by positivity) (one_le_pow₀ (by linarith)) (by positivity) cH above sq ne (fun a b M a0 _ M0 l => ?_) e
  · simpa using this.add .zero (c := Norm.unitOf x (Newton.idx e k) * R ^ C) (by
      grw [← hC R R2, add_zero, mul_assoc (Norm.unitOf ..), mul_left_comm _ (Norm.unitOf ..)]; gcongr; exact Fintype.card_subtype_le _)
  have hα (k) : ‖x.2.1‖ * ‖a.2 k‖ ≤ 16 * n ^ 6 * S ^ 5 * M * ‖x.2.2‖ := by simpa [a0, top] using key M0 l i k
  have R3 : R ≤ R ^ 3 := le_self_pow₀ (by linarith) three_ne_zero
  grw [← R3, eu]
  obtain k | k := k <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.one_apply]
  · obtain ⟨j, top⟩ := exists_norm_eq x.2.2
    refine le_of_mul_le_mul_right ?_ α0
    have := norm_le_add_norm_add (a.1 k * x.2.2 j) (x.2.1 k * a.2 j)
    grw [key M0 l, norm_mul, norm_mul, norm_le_pi_norm x.2.1, hα, top] at this
    linarith [mul_le_mul_of_nonneg_right R2 (show 0 ≤ 16 * n ^ 6 * S ^ 5 * M * ‖x.2.2‖ by positivity)]
  grw [le_mul_of_one_le_left (norm_nonneg (a.2 k)) w.dir, mul_assoc, hα]; linarith

end Labels

end FormsAsCovers.Infinity.Polar
