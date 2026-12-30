import Gln.GaussianModel.FormsAsCovers.Boundary.LowerBound.GapForms
import Gln.GaussianModel.FormsAsCovers.Boundary.TriangularPlaces.PeriodBound

noncomputable section
namespace FormsAsCovers.Boundary.Lower
open Grand Grand.𝔸 Grand.Chain.Blocks MeasureTheory Filter Topology Set Real Bars
variable {n k m : ℕ} {c : Chain n} {g : Gap c.fwd.1} {κ r z : ℝ} {w : Euc (Fin g.ℓ ⊕ Fin n)} {j : Fin n} {b : BlurredBall n m}

structure Lifted (g : Gap c.fwd.1) (k : ℕ) extends Bars.Flag n k where
  τ : Fin n → Fin g.ℓ ⊕ Fin n → 𝔸
  mem {i : Fin n} : i < k → τ i ∈ g.H
  pt_eq (i : Fin n) : pt (τ i) = t i

namespace Lifted
variable (F : Lifted g k)

def take (l : m ≤ k) : Lifted g m :=
  ⟨⟨F.t, (F.int <| ·.trans_le l), (F.abs_le <| ·.trans_le l), (F.high <| ·.trans_le l), (F.residue <| ·.trans_le l)⟩, F.τ, (F.mem <| ·.trans_le l), F.pt_eq⟩

def cr : Euc (Fin g.ℓ ⊕ Fin n) →ₗ[ℝ] Fin n → ℝ := F.equiv.symm.1 ∘ₗ (WithLp.linearEquiv 2 ℝ _).1 ∘ₗ part .inr

theorem cr_real_eq_co_pt (x) : F.cr (real x) = F.co (pt x) := rfl

theorem coordinate_eq_of_infinitePart (w) : F.cr w = F.co (vec (part .inr w) 0) := rfl

def Loose (κ : ℝ) : Prop := ∀ w ∈ realPart g.H, ∑ i : {i : Fin n // i < k}, |F.cr w i| * ‖arg (F.τ i)‖ ≤ κ * ‖part .inl w‖

def sum (a : {i : Fin n // i < k} → ℤ) : Fin g.ℓ ⊕ Fin n → 𝔸 := ∑ i, a i • F.τ i

theorem sum_mem (a) : F.sum a ∈ g.H := g.H.sum_mem fun i _ => zsmul_mem (F.mem i.2) _

theorem pt_sum (a) : pt (F.sum a) = F.comb a := by simp only [sum, map_sum, map_zsmul, F.pt_eq, Flag.comb]

variable {F}

namespace Loose
variable (h : F.Loose κ) (le : κ ≤ 2⁻¹)
include h le

theorem reduce (m : w ∈ realPart g.H) : ∃ a, ‖arg (F.sum a + vec w 0)‖ ≤ 2 * ‖part .inl w‖ ∧ pt (F.sum a + vec w 0) ∈ integralVectors₃ n ∧
    ∀ i : Fin n, (i < k → |F.co (pt (F.sum a + vec w 0)) i| ≤ 2⁻¹) ∧ (k ≤ i → F.co (pt (F.sum a + vec w 0)) i = F.cr w i) := by
  refine ⟨fun i => -round (F.cr w i), ?_, ?_, fun i => ?_⟩
  · have (x : ℝ) : |(round x : ℝ)| ≤ 2 * |x| := by have := round_le x 0; simp at this; linarith [abs_sub_abs_le_abs_sub (round x : ℝ) x, abs_sub_comm x (round x)]
    have : ‖arg (F.sum fun i => -round (F.cr w i))‖ ≤ 2 * (2⁻¹ * ‖part .inl w‖) := by
      grw [← le, ← h w m, sum, map_sum, norm_sum_le, Finset.mul_sum]
      gcongr with i; rw [map_zsmul, norm_zsmul ℝ, ← mul_assoc]; gcongr; simpa using this _
    grw [map_add, norm_add_le, show arg (vec w 0) = part .inl w from rfl]; linarith
  · rw [map_add, pt_sum]; exact add_mem (F.comb_int _) (mem_integers_iff₂.2 (zero_mem _))
  simp only [map_add, pt_sum, Pi.add_apply, ← cr_real_eq_co_pt, real_vec]
  exact ⟨fun l => by simpa [F.co_comb _ l, neg_add_eq_sub] using abs_sub_round (F.cr w i), fun l => by rw [F.co_comb' _ l, zero_add]⟩

theorem high (no : Disjoint (points c (g.ρ r)) (triangularExceptionalSet n k)) (m : w ∈ realPart g.H) (l : k ≤ j) : |F.cr w j| * exp r ≤ ‖part .inl w‖ := by
  obtain ⟨i, ki, top⟩ := exists_max_image {i : Fin n | k ≤ i} (|F.cr w ·|) (toFinite _) ⟨j, l⟩
  grw [top j l]
  by_contra! big
  have p : 0 < |F.cr w i| := pos_of_mul_pos_left ((norm_nonneg _).trans_lt big) (exp_pos r).le
  obtain ⟨s, zs, e⟩ : ∃ s > 0, s * |F.cr w i| = 2⁻¹ := ⟨_, by positivity, div_mul_cancel₀ _ p.ne'⟩
  replace m := Submodule.smul_mem _ s m
  obtain ⟨a, small, int, co⟩ := h.reduce le m
  simp only [map_smul, norm_smul, Pi.smul_apply, smul_eq_mul, norm_of_nonneg zs.le] at small co
  have := (F.clean int (no.notMem_of_mem_left (points_gap g (add_mem (F.sum_mem a) ((mem_realPart g.haar.isClosed).1 m)) (by
    grw [small, big, ← mul_assoc s, e]; simp))) (fun j => (lt_or_ge j.1 k).elim (by linarith [(co j).1 ·]) fun l => by
      grw [(co j).2 l, abs_mul, abs_of_pos zs, top j l, e]; norm_num) ki).1
  rw [(co i).2 ki, abs_mul, abs_of_pos zs, e] at this; norm_num at this

theorem eq_zero (first : g.First) {a : {i : Fin n // i < k} → ℝ} (m : ∑ i, a i • real (F.τ i) ∈ realPart g.H) : a = 0 := by
  have e (j : {i : Fin n // i < k}) : F.cr (∑ i, a i • real (F.τ i)) j = a j := by
    simp [cr_real_eq_co_pt, F.pt_eq, fun i : {i : Fin n // i < k} => F.co_t i.2, Pi.single_apply, Subtype.val_inj]
  have one := h _ m
  have two : ‖part .inl (∑ i, a i • real (F.τ i))‖ ≤ ∑ i, |a i| * ‖arg (F.τ i)‖ := by
    rw [map_sum]; exact norm_sum_le_of_le _ fun i _ => (norm_smul (a i) (arg (F.τ i))).le
  simp only [e] at one
  grw [le] at one
  ext j
  rw [← e, first.real_eq_zero _ m (norm_le_zero_iff.1 (by linarith))]; simp

theorem mass (first : g.First) (B : HasForms g.1 b z) (zero : ∀ w ∈ realPart g.H, ∀ j : Fin n, k ≤ j → F.cr w j = 0) (r) :
    .ofReal (exp (-(g.m * log 2)) * z) ≤ g.ball (r + log 2) (Bars.cube n (2 * n)) := by
  have K := (isCompact_cube (n := n) (2 * n)).measurableSet
  have K' := K.preimage (continuous_pt (κ := Fin g.ℓ)).measurable
  have S := IsHaar.measurableSet_sheet (H := g.H)
  rw [ball_eq g K, lifted, withDensity_apply _ K', ← lintegral_indicator K', ENNReal.ofReal_mul (exp_pos _).le, ← B.sheet r, ← lintegral_const_mul' _ _ (by simp), ← lintegral_indicator S]
  generalize e : indicator (M := ENNReal) (pt (κ := Fin g.ℓ) ⁻¹' Bars.cube n (2 * n)) _ = f
  have mf : Measurable f := e ▸ .indicator (by fun_prop) K'
  calc _ ≤ ∫⁻ x, ∑' a, indicator (sheet g.H) (fun y => f (F.sum a + y)) x ∂g.μ := lintegral_mono_ae (g.haar.ae_mem.mono fun x m => ?_)
    _ = ∫⁻ x, ∑' a, ((-F.sum a + ·) ⁻¹' (sheet g.H : Set _)).indicator f x ∂g.μ := by
      rw [lintegral_tsum fun a => (Measurable.indicator (by fun_prop) S).aemeasurable, lintegral_tsum fun a => (mf.indicator (measurable_const_add _ S)).aemeasurable]
      classical exact tsum_congr fun a => .trans (by simp [indicator_apply]) (g.haar.lintegral_add (F.sum_mem a) _)
    _ ≤ _ := lintegral_mono fun x => ?_
  · refine indicator_apply_le' (M := ENNReal) (fun s => ?_) (by simp)
    obtain ⟨a, small, int, co⟩ := h.reduce le (w := real x) s.1
    rw [← (g.haar.mem_sheet first.eq_zero m).1 s, vec_real_finite] at small int co
    refine le_trans ?_ (ENNReal.le_tsum a)
    rw [indicator_of_mem s, ← e, indicator_of_mem (s := pt ⁻¹' Bars.cube n _) ⟨int, F.real_le fun i => (lt_or_ge i.1 k).elim (by linarith [(co i).1 ·]) fun l => by
      rw [(co i).2 l, zero (real x) s.1 i l]; simp⟩, ← ENNReal.ofReal_mul (exp_pos _).le, ← weight_smul, exp_log two_pos]
    simp only [weight, neg_mul]; gcongr; simpa only [norm_smul, norm_two]
  by_cases! some : ∀ a, -F.sum a + x ∉ sheet g.H
  · simp [some]
  obtain ⟨a, m⟩ := some
  refine (tsum_eq_single a fun b ne => indicator_of_notMem (fun s => ne (funext fun i => ?_)) f).trans_le (indicator_le_self ..)
  have : real _ ∈ realPart g.H := (sub_mem m s).1
  simpa [sub_eq_zero] using congrFun (h.eq_zero le first (a := fun i => b i - a i) (by
    simpa only [sub_smul, Finset.sum_sub_distrib, add_sub_add_right_eq_sub, neg_sub_neg, map_sub, sum, map_sum, map_zsmul, Int.cast_smul_eq_zsmul])) i

end Loose

theorem Loose.weak {F : Lifted g n} (h : F.Loose κ) (le : κ ≤ 2⁻¹) (zκ : 0 ≤ κ) (first : g.First) (B : HasForms g.1 b z) : m = n ∧ Weak b (2 * κ) := by
  obtain ⟨X, pos, quad, span⟩ := B.atoms
  choose s hs using fun i : {i : Fin n // i < n} => span _ (F.mem i.2)
  have mem (a) : ∑ i, a i • real (F.τ i.1) - X (Fintype.linearCombination ℝ s a) ∈ realPart g.H := by
    simpa [Fintype.linearCombination_apply, smul_sub] using Submodule.sum_mem _ (t := .univ) fun i _ => Submodule.smul_mem _ (a i) (hs i)
  have inj := (injective_iff_map_eq_zero (Fintype.linearCombination ℝ s)).2 fun a e => h.eq_zero le first (by simpa only [e, map_zero, sub_zero] using mem a)
  obtain rfl := b.rank_le.antisymm (by simpa using LinearMap.finrank_le_finrank_of_injective inj)
  refine ⟨rfl, ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 inj).forall.2 fun a ξ e => ?_⟩
  obtain ⟨w, mw, ew, nw⟩ := B.blur ξ
  replace mem := mem a
  have co (j : {i : Fin m // i < m}) : F.cr (∑ i, a i • real (F.τ i)) j = a j := by simp [cr_real_eq_co_pt, F.pt_eq, F.co_t, Pi.single_apply, Subtype.val_inj]
  have norm : ‖part .inl (∑ i, a i • real (F.τ i))‖ ≤ ∑ i, |a i| * ‖arg (F.τ i)‖ := by
    rw [map_sum]; exact norm_sum_le_of_le _ fun i _ => (norm_smul (a i) (arg (F.τ i))).le
  generalize ∑ i, a i • real (F.τ i.1) = v at *
  generalize Fintype.linearCombination ℝ s a = s at *
  have small := h _ (add_mem mem mw)
  rw [show F.cr (v - X s + w) = F.cr v by simp [cr, pos, e, ew]] at small
  simp only [co, map_add] at small
  have pyth := quad s _ mem
  rw [add_sub_cancel] at pyth
  have : ‖part .inl (v - X s)‖ ≤ ‖part .inl v‖ := le_of_sq_le_sq (by linarith [show 0 ≤ b.quad s from b.q_nonneg.dotProduct_mulVec_nonneg s]) (norm_nonneg _)
  grw [norm_add_le, this, ← norm] at small
  grw [← nw, ← mul_pow, ← show ‖part .inl v‖ ≤ 2 * κ * ‖part .inl w‖ by linarith [mul_le_mul_of_nonneg_right le (norm_nonneg (part .inl v))], pyth]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem loose (zκ : 0 ≤ κ) (le : κ ≤ 2⁻¹)
    (h : ∀ i : Fin n, i < k → ∃ r, Disjoint (points c (g.ρ r)) (triangularExceptionalSet n i) ∧ n * (3 * (4 * (n + 1)) ^ n) * ‖arg (F.τ i)‖ ≤ κ * exp r) : F.Loose κ := by
  induction k using Nat.strong_induction_on with | _ k ih
  intro w m
  have zn : (0 : ℝ) < n := mod_cast c.dim_ne_zero.bot_lt
  refine (Finset.sum_le_card_nsmul _ _ (κ * ‖part .inl w‖ / n) ?_).trans
    (by grw [Finset.card_univ, nsmul_eq_mul, Fintype.card_subtype_le, Fintype.card_fin, mul_div_cancel₀ _ zn.ne'])
  rintro ⟨i, l⟩ -
  obtain ⟨r, no, small⟩ := h i l
  have high {j} := (ih i l (F := F.take l.le) fun j a => h j (a.trans l)).high (j := j) le no m
  have e := (F.take l.le).real_eq (vec (part .inr w) 0)
  simp only [← coordinate_eq_of_infinitePart] at e
  generalize (F.take l.le).cr w = a at e high
  have := F.coef_le (a := fun j => F.cr w j - if j < i then a j else 0) (R := ‖part .inl w‖ / exp r) (fun j => by
    have : ∑ s, (F.cr w s - if s < i then a s else 0) * F.mat s j = ∑ s, if j = s then if s < i then 0 else a s else 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib, coordinate_eq_of_infinitePart, ← F.real_eq, e]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases a : s < i
      exacts [by simp [Flag.mat, take, a, Nat.lt_trans a l], by simp [Flag.mat, a]]
    rw [this, Fintype.sum_ite_eq, le_div_iff₀ (exp_pos _)]
    split_ifs with a; exacts [by simp, high (not_lt.1 a)]) i
  simp only [lt_self_iff_false, ite_false, sub_zero] at this
  grw [this, (le_div_iff₀' (by positivity)).2 small]; exact le_of_eq (by field_simp)

end Lifted

theorem tendsto_first (z : 0 < c.z) : Tendsto (fun s => Bars.bumpMass c (c.fwd.scale 2 s) - Bars.bumpMass c s) atBot (𝓝 (c.z * log 2)) := by
  have := c.anomaly_nat two_ne_zero
  rw [(mul_eq_zero.1 (c.z_mul_fibreWeight 2)).resolve_left z.ne', Nat.cast_ofNat] at this
  convert (c.tendsto_upto_atBot (φ := Chain.shrink 2 (standardBump n) - standardBump n) (by simp [Chain.shrink_apply])).add_const (c.z * log 2) using 2
  · simp only [map_sub, c.upto_shrink two_ne_zero, isPositiveDefiniteBump_box_one.zero, Bars.bumpMass, this]; ring_nf
  · simp

theorem exists_first (w : Whole c) (z : 0 < c.z) : ∃ g : Gap c.fwd.1, g.m ≤ n + 2 ∧ g.First ∧ g.Thin ∧ Covered c.fwd.1 := by
  obtain ⟨s, l⟩ := eventually_atBot.1 ((tendsto_first z).eventually_const_lt (mul_pos z (log_pos one_lt_two)))
  have no (a) (le : a ≤ s) (h : IsBall c.fwd.1 a) := (sub_pos.1 (l a le)).not_ge (bumpMass_mono c (scale_le_of_ball h Nat.prime_two))
  obtain ⟨g, dim, r, rfl⟩ := (w.fwd s).resolve_left (no s le_rfl)
  have free (c : Chain n) {u} (h : ∀ s, u ∈ c.fwd.stab s) : u = 0 := by_contra fun ne =>
    have ⟨s, d⟩ := (c.eventually_disjoint_stab (isCompact_singleton (x := u)) (Ne.symm ne)).exists; d u (h s) rfl
  have cov : Covered c.fwd.1 := ⟨fun s => (w.fwd s).imp_right (.imp fun _ => And.right), fun s t => ⟨_, c.isTransform s t⟩, free c,
    fun h => free c.mirror fun _ a b _ => (c.mirror.isTransform a b).map_add_iff.2 (h _ _)⟩
  have inj (x) (m : x ∈ g.H) (e : arg x = 0) : x = 0 := by
    have k := pair_arg (g.waste_eq m)
    rw [← k, e] at m ⊢
    suffices pt x = 0 by rw [this]; exact map_zero pair
    refine cov.free fun s => (le_total (g.ρ r) s).elim (c.stab_mono · (g.mem_stab m r)) fun l => by_contra fun out => ?_
    obtain ⟨b, -, ball, -, lt⟩ := exists_bot g (fun ⟨t, e⟩ => out (e ▸ g.mem_stab m t)) l
    exact no b (lt r).le ball
  have thin : g.Thin := g.haar.eq_zero_of_prime g.modulus Nat.prime_two fun y _ m => by rw [show y = 0 from congrArg finite (inj _ m rfl)]; exact zero_mem _
  exact ⟨g, dim, ⟨thin.1, inj⟩, thin, cov⟩

variable (n) in
theorem long_blurred : ∃ C > 0, ∀ {c : Chain n} {ε ρ}, Whole c → 0 < c.z → ε ≤ slack n → Long c ε 2 ρ → C * c.z ≤ ρ →
    c.z ≤ C * c.mirror.z ∧ c.mirror.z ≤ C * c.z ∧ ∃ (b : BlurredBall n n) (E : ℝ), c.IsSmoothedChain b ∧ Weak b (exp (-E)) ∧ ρ ≤ C * (c.z * E) := by
  obtain ⟨A, zA, grow⟩ := exists_gap_le n
  obtain ⟨L, zL, near⟩ := exists_graph_point (Chain.box_mem_nhds (ι := Fin n) (Bars.slack_pos n) two_ne_zero)
  obtain ⟨D, zD, box⟩ := exists_real_le' (Chain.isCompact_box (ι := Fin n) 1 1)
  obtain ⟨K, zK, ball⟩ := exists_ball_le (isCompact_cube (n := n) (2 * n))
  obtain ⟨M, zM, mir⟩ := exists_mirror_le n
  obtain ⟨I, big⟩ := pow_unbounded_of_one_lt (2 * (n * (3 * (4 * (n + 1)) ^ n) * L)) one_lt_two
  have l2 := log_pos one_lt_two
  obtain ⟨P, zP, eP⟩ : ∃ P > 0, P = (A + 1) ^ n * (A * log 2) := ⟨_, by positivity, rfl⟩
  obtain ⟨C, zC, c1, c2, c3, c4⟩ := ((eventually_gt_atTop (0 : ℝ)).and <| (eventually_ge_atTop ((2 * I + 1) * (D * P))).and <| (eventually_ge_atTop (2 * (D * P) / log 2)).and <|
    (eventually_ge_atTop (M * P / log 2)).and (eventually_ge_atTop (exp ((n + 2) * log 2) * K * M * log 2))).exists
  refine ⟨C, zC, fun {c ε ρ} w z le ⟨t, y, d, h, long⟩ deep => ?_⟩
  obtain ⟨g, dim, first, thin, cov⟩ := exists_first w z
  obtain ⟨m, b, _, B⟩ := exists_forms first
  obtain ⟨rfl, a, blurred⟩ := B.isBlurred thin cov
  have std (i) := (h.std i).mono le dvd_rfl
  have lower {s r} (l : s ≤ g.ρ r) : s ∈ range g.ρ := not_not.1 fun m => have ⟨_, _, x, y⟩ := thin.above m; (g.mono (lt_add_one r)).not_ge ((y _).trans (x.trans l))
  have short (k) (kn : k ≤ n) (r) (l : ∀ i : Fin n, i = k → g.ρ r ≤ d i) : period c 2 (g.ρ r) ≤ (A + 1) ^ k * (A * log 2) * c.z := by
    have no {k r} (l : ∀ i : Fin n, i.1 = k → g.ρ r ≤ d i) : Disjoint (points c (g.ρ r)) (triangularExceptionalSet n k) := disjoint_right.2 fun x m =>
      have ⟨j, a, _⟩ := m.2.2; mt (points_mono c (l ⟨k, by omega⟩ rfl) ·) ((h.clean _).notMem_of_mem_right m)
    induction k generalizing r with
    | zero =>
      refine (ge_of_tendsto ((((tendsto_first z).comp (g.mono.monotone.tendsto_atBot_atBot (thin.exists_lt · |>.imp fun _ => le_of_lt))).abs).const_mul A)
        ((eventually_le_atBot r).mono fun s a => grow (t := t) dim (by simp) (by simp) a (no l))).trans_eq ?_
      rw [abs_of_pos (by positivity)]; ring
    | succ k ih =>
      replace ih {r} (l : g.ρ r ≤ d ⟨k, kn⟩) := ih (by omega) r (by rintro i rfl; exact l)
      obtain a | a := le_total (g.ρ r) (d ⟨k, kn⟩)
      · grw [ih a]; gcongr <;> simp [zA.le]
      obtain ⟨s, e⟩ := lower ((h.lt _).le.trans a)
      have := e ▸ (h.lt ⟨k, kn⟩).le
      grw [grow dim (fun i _ => std i) (fun i l => e ▸ points_mono c (h.mono (Nat.le_of_lt_succ l)) (h.born i)) (g.mono.le_iff_le.1 (this.trans a)) (no l), ih this, pow_succ']
      simp only [mul_assoc]; gcongr; simp
  replace short (r) : period c 2 (g.ρ r) ≤ P * c.z := eP ▸ short n le_rfl r (by omega)
  obtain ⟨J, IJ, lo, hi⟩ : ∃ J : ℕ, 2 * I + 1 ≤ J ∧ J * (D * P * c.z) ≤ ρ ∧ ρ < (J + 1) * (D * P * c.z) := by
    have p : 0 < D * P * c.z := by positivity
    have := (mul_pos zC z).trans_le deep
    exact ⟨_, Nat.le_floor ((le_div_iff₀ p).2 (by grw [← deep, ← c1]; simp [mul_assoc])), (le_div_iff₀ p).1 (Nat.floor_le (by positivity)), (div_lt_iff₀ p).1 (Nat.lt_floor_add_one _)⟩
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le (by omega : I ≤ J)
  have half : (2 ^ N : ℝ)⁻¹ / 2 ≤ 2⁻¹ := by grw [← one_le_pow₀ (one_le_two (α := ℝ)) (n := N)]; simp
  have flag (k : ℕ) (m : ∀ i : Fin n, i < k → y i ∈ range g.ρ) : ∃ F : Lifted g k, F.Loose ((2 ^ N)⁻¹ / 2) := by
    choose! r e using m
    choose! τ mem small close using fun i l => near dim ((e i l).symm ▸ h.born i)
    refine ⟨⟨.near (pt <| τ ·) (fun i _ => std i) close, τ, mem _, fun _ => rfl⟩, Lifted.loose (by positivity) half fun i l =>
      ⟨r i + (I + N : ℕ) * log 2, (h.clean i).mono_left (points_mono c ((strictMono_reparam c).le_iff_le.1 ?_)), ?_⟩⟩
    · have (J : ℕ) : Bars.bumpMass c (g.ρ (r i + J * log 2)) - Bars.bumpMass c (y i) ≤ J * (P * c.z) := by
        induction J with
        | zero => simp [e i l]
        | succ J ih => rw [Nat.cast_succ, add_one_mul, ← add_assoc]; linarith [period_gap g _ ▸ short (r i + J * log 2)]
      exact le_of_mul_le_mul_left (by linarith [long i, box c (h.lt i).le, mul_le_mul_of_nonneg_left (this (I + N)) zD.le]) zD
    dsimp only
    grw [small i l, exp_add, exp_nat_mul, exp_log two_pos, pow_add, ← big]; exact le_of_eq (by field_simp)
  have mass {k} {F : Lifted g k} (l : F.Loose ((2 ^ N)⁻¹ / 2)) (zero : ∀ w ∈ realPart g.H, ∀ j : Fin n, k ≤ j → F.cr w j = 0) (r) :
      c.z ≤ exp ((n + 2) * log 2) * K * period c 2 (g.ρ r) := by
    have p := period_nonneg c 2 (g.ρ r)
    have := (l.mass half first B zero (r - log 2)).trans (by simpa using ball dim r 0 : _ ≤ ENNReal.ofReal (K * period c 2 (g.ρ r)))
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity), exp_neg, inv_mul_le_iff₀ (exp_pos _)] at this
    grw [← dim, mul_assoc, ← this]
  have all (s) : s ∈ range g.ρ := by
    by_contra out
    obtain ⟨k, lo, hi⟩ : ∃ k : ℕ, (∀ i : Fin n, i < k → y i ∈ range g.ρ) ∧ (k < n → ∀ r, Disjoint (points c (g.ρ r)) (triangularExceptionalSet n k)) := by
      by_cases all : ∀ i, y i ∈ range g.ρ
      · exact ⟨n, fun i _ => all i, by simp⟩
      obtain ⟨k, out, least⟩ := wellFounded_lt.has_min {i | y i ∉ range g.ρ} (not_forall.1 all)
      exact ⟨k, fun i l => not_not.1 (least i · l), fun _ r => (h.clean k).mono_left (points_mono c ((le_of_not_ge (mt lower out)).trans (h.lt k).le))⟩
    obtain ⟨F, l⟩ := flag k lo
    obtain ⟨e, -, -, lim, -⟩ := exists_top g out (le_of_not_ge (mt (lower (r := 0)) out))
    replace lim := ((continuous_bumpMass c).tendsto e).comp lim
    refine z.not_ge ((ge_of_tendsto' (((lim.comp (tendsto_atTop_add_const_right _ (log 2) tendsto_id)).sub lim).const_mul _) fun r =>
      (mass l (fun w m j a => by_contra fun ne => ?_) r).trans_eq (congrArg _ (period_gap g r))).trans (by simp))
    obtain ⟨r, big⟩ := ((tendsto_exp_atTop.const_mul_atTop (abs_pos.2 ne)).eventually_gt_atTop ‖part .inl w‖).exists
    exact big.not_ge (l.high half (hi (by omega) r) m a)
  obtain ⟨F, l⟩ := flag n fun _ _ => all _
  obtain ⟨rfl, weak⟩ := l.weak half (by positivity) first B
  have e (r) : c.mirror.fwd.scale 2 (-g.ρ (r + log 2)) = -g.ρ r := by rw [scale_mirror c two_ne_zero, ← scale_two, scale_comm c (by simp) (by simp), scale_inv c two_ne_zero]
  have far := tendsto_neg_atTop_atBot.comp ((g.mono.monotone.tendsto_atTop_atTop (all · |>.imp fun _ => Eq.ge)).comp (tendsto_atTop_add_const_right _ (log 2) tendsto_id))
  have z' : 0 < c.mirror.z := c.mirror.z_nonneg.lt_of_ne' fun o => by
    obtain ⟨r, A⟩ := (far.eventually_le_atBot _).exists.imp fun _ => c.mirror.exists_atomic.choose_spec.mono
    exact ((c.mirror.beginsSharp o).scale_le A two_ne_zero).not_gt ((neg_lt_neg (g.mono (lt_add_of_pos_right r l2))).trans_eq (e r).symm)
  have lim := ((tendsto_first z').comp far).abs
  simp only [Function.comp_def, id, e, abs_of_pos (mul_pos z' l2)] at lim
  refine ⟨?_, ?_, _, N * log 2, blurred, by simpa [exp_neg, exp_nat_mul, exp_log, mul_div_cancel₀] using weak.flow a, ?_⟩
  · refine (ge_of_tendsto' ((lim.const_mul M).const_mul (exp ((m + 2) * log 2) * K)) fun r => (mass l (by omega) r).trans ?_).trans (by grw [← c4]; exact le_of_eq (by ring))
    gcongr; simpa [period, scale_two] using mir c.mirror (-g.ρ (r + log 2)) (-g.ρ r)
  · grw [← c3, div_mul_eq_mul_div, le_div_iff₀ l2]
    exact le_of_tendsto' lim fun r => by grw [mir, mul_assoc, ← short r, period, scale_two]
  grw [hi, ← c2, show ((I + N : ℕ) + 1 : ℝ) ≤ 2 * N by norm_cast; omega]; exact le_of_eq (by field_simp)

end FormsAsCovers.Boundary.Lower
