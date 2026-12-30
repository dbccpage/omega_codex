import Gln.GaussianModel.AllRanks.Ample.Rough
import Gln.GaussianModel.AllRanks.Ample.LegendreTransform
import Gln.GaussianModel.AllRanks.Ample.Balls
noncomputable section
namespace Grand.Ample.Inner
open Limit Entry Real Matrix
open scoped RealInnerProductSpace
variable {n C : ℕ} {ι P : Type} [Places n P] {S : Regime ι P} {N : ι → Window} {A : ∀ i (p : P), Atoms (chain p) (N i)} {W w ρ M : ι → ℝ}
  {y : ι → P → ℝ}

namespace Stopped
theorem blur (h : Stopped A S C W w y) : S.Blur z fun i p => blur (chain p) (y i p) := by
  have F := h.fibre
  have hW := h.radius
  have le (i p t) : Tube.quad (Entry.blur (chain p) (y i p)) t ≤ W i ^ 2 * (t ⬝ᵥ t) :=
    (quad_le_trace (blur_nonneg ..) t).trans (mul_le_mul_of_nonneg_right (sqrt_le_iff.1 (h.spread_le' le_rfl)).2 (Tube.dot_nonneg t))
  have unit {ξ : Euc (Fin n)} (hξ : ‖ξ‖ = 1) : S.Mem fun i p => z p * Tube.quad (Entry.blur (chain p) (y i p)) ξ := by
    have le (i p) : Tube.quad (Entry.blur (chain p) (y i p)) ξ ≤ W i ^ 2 := (le i p ξ).trans (by simp [dotProduct, ← sq, ← EuclideanSpace.real_norm_sq_eq, hξ])
    obtain ⟨B, hB⟩ := F.exists_shallow
    have C1 : (1 : ℝ) ≤ C := mod_cast (h.est (Divisors.nonempty P).some).one_le
    have k1 (i) : 1 ≤ C * W i := one_le_mul_of_one_le_of_one_le C1 (h.one_le i)
    let δ (i) := S.ε i / (C * W i)
    have δ0 (i) : 0 < δ i := div_pos (S.ε_pos i) (one_pos.trans_le (k1 i))
    have δε (i) : δ i ≤ S.ε i := div_le_self (S.ε_pos i).le (k1 i)
    have inv (i) : C * W i ≤ (δ i)⁻¹ := by rw [inv_div]; exact le_div_self (by linarith [k1 i]) (S.ε_pos i) (S.ε_le i)
    have δ1 (i) : C * δ i ≤ 1 := (le_div_iff₀ (δ0 i)).1 (by rw [one_div]; nlinarith [inv i, h.one_le i])
    have sp (i p) : spread (chain p) (y i p) ≤ (δ i)⁻¹ := (h.spread_le' le_rfl).trans (by nlinarith [inv i, h.one_le i])
    have st (i p) := ((A i p).le_stop (h.pos i)).1 (show y i p ≤ _ by linarith [h.le_stop' i p, F.nonneg p])
    have ms (i p) : (A i p).Misses (y i p) 2 0 := fun b ne m => (st i p).2.2 b ne ⟨m.1, m.2.trans (by linarith [h.twelve i])⟩
    have V : S.Vertical z fun i p => max (y i p - across (chain p) (N i) (δ i) ξ) 0 :=
      (F.vertical.smul ((Bounded.const (C : ℝ)).mul (F.log_div ((Bounded.const (C : ℝ)).mul hW) k1))).mono fun i p => by
        have := (h.est p).le_across (A i p) hξ (δ0 i) (δ1 i) (st i p).1 (sp i p) (ms i p)
        rw [inv_div] at this
        rw [abs_of_nonneg (le_max_right ..)]; exact max_le (le_trans (by linarith) (le_abs_self _)) (abs_nonneg _)
    have near (i p) (s : S.ε i * majorant p ≤ z p) : |Tube.quad (Entry.blur (chain p) (y i p)) ξ -
        slabConst (δ i) ξ * exp (2 * (max (y i p - across (chain p) (N i) (δ i) ξ) 0 / z p))| ≤ C * (1 + W i ^ 2) * S.ε i := by
      rw [← mul_div_assoc]
      refine ((h.est p).blur_sub_le (A i p) hξ (δ0 i) (δ1 i) ((mul_le_mul_of_nonneg_right (δε i) (h_nonneg p)).trans s) (sp i p) (ms i p)).trans ?_
      have := spread_nonneg (chain p) (y i p)
      have := S.ε_pos i
      grw [δε i, h.spread_le' le_rfl]
    have m := (hB V).1 (((h.regular.up.add (.up_of_isConvex fun i => isConvex_neg_across (N i) (δ i) ξ)).max Regime.Mem.zero.1.up).mem (F.thin V))
    refine (hB (F.vertical.mul_one (.one (hW.pow 2) fun i p => (abs_of_nonneg (Tube.quad_nonneg (blur_nonneg ..) _)).trans_le (le i p)))).2
      (((m.smul (.const 2)).mul_exp (c := fun i => slabConst (δ i) ξ) (fun _ => sq_nonneg _) (b := fun i => W i ^ 2 + C * (1 + W i ^ 2)) (by fun_prop)
      fun i p s => ?_).close (.of_bounded (b := fun i => C * (1 + W i ^ 2)) (by fun_prop) fun i M _ l p s => ?_))
    · linarith [(abs_le.1 (near i p s)).1, le i p, mul_le_of_le_one_right (show 0 ≤ C * (1 + W i ^ 2) by positivity) (S.ε_le i)]
    · rw [mul_div_cancel_left₀ _ ((mul_pos (S.ε_pos i) (majorant_pos p)).trans_le s).ne']
      exact (near i p s).trans (mul_le_mul_of_nonneg_right l (S.ε_pos i).le)
  have all (t : Euc (Fin n)) : S.Mem fun i p => z p * Tube.quad (Entry.blur (chain p) (y i p)) t := by
    by_cases e : t = 0
    · simpa [e] using Regime.Mem.zero
    refine ((unit (norm_smul_inv_norm (𝕜 := ℝ) e)).smul (.const (‖t‖ ^ 2))).congr fun i p => ?_
    have := norm_ne_zero_iff.2 e
    simp [Tube.quad_smul_vec]; field_simp
  refine ⟨F, fun _ _ => blur_nonneg .., fun k l => .of_bounded (hW.pow 2) fun i M _ m p => (Tube.abs_entry_le (blur_nonneg ..) (le i p) k l).trans m, fun k l =>
    ((((all (.toLp 2 (Pi.single k 1 + (1 : ℝ) • Pi.single l 1))).sub (all (.toLp 2 (Pi.single k 1)))).sub (all (.toLp 2 (Pi.single l 1)))).smul (.const (1 / 2))).congr fun i p => ?_⟩
  simp only [Tube.quad_add_smul (blur_nonneg ..).1]; simp; ring

theorem exact (h : Stopped A S C W w y) (hM : Bounded S.R M) (M1 : ∀ i, 1 ≤ M i) (ext : ∀ i, Extrapolates n (M i) (S.ε i)) (ρ0 : ∀ i, 0 ≤ ρ i)
    (le : ∀ i, 2 * (ρ i + 6 * (M i * W i)) ≤ w i) {a : ∀ i, (N i).Cell n} (ne : ∀ i, a i ≠ 0)
    (rough : S.Rough (fun i => 2 * (ρ i + 6 * (M i * W i))) (fun i p => spot (A i p) (w i) (a i)) fun i => horo A w y i (a i))
    {ω} (hω : SmoothAddr S.R ω) (supp : ∀ i u, ω i u ≠ 0 → ‖u‖ ≤ ρ i) :
    S.Regular fun i p => ω i (spot (A i p) (w i) (a i)) * horo A w y i (a i) p := by
  classical
  have F := h.fibre
  have hW := h.radius
  have W1 := h.one_le
  have MW (i) : W i ≤ M i * W i := by nlinarith [W1 i, M1 i]
  have z0 (p : P) : 0 ≤ z p ∧ 0 ≤ C * z p := ⟨F.nonneg p, mul_nonneg C.cast_nonneg (F.nonneg p)⟩
  have C1 : (1 : ℝ) ≤ C := mod_cast (h.est (Divisors.nonempty P).some).one_le
  have k1 (i) : 8 * (M i * W i) ≤ C ^ 2 * (8 * (M i * W i)) := le_mul_of_one_le_left (by linarith [MW i, W1 i]) (one_le_pow₀ C1)
  obtain ⟨d, hd, D⟩ := F.exists_modulus (b := fun i => C ^ 2 * (8 * (M i * W i))) (by fun_prop) (fun i => by linarith [k1 i, MW i, W1 i]) 4
  obtain ⟨X, X0, XV, XR⟩ := rough
  obtain ⟨B, hB⟩ := F.exists_shallow
  let u (i p) := spot (A i p) (w i) (a i)
  let τ (i p) := (A i p).time (first (A i p) (w i) (a i))
  let ρ₁ (i) := ρ i + 4 * (M i * W i)
  have ρ1 (i) : 0 < ρ₁ i := by linarith [ρ0 i, MW i, W1 i]
  let X₁ (i p) := disc (ρ i + 6 * (M i * W i)) (u i p) * X i p
  have hX : S.Regular X₁ := XR (smooth_disc fun i => by linarith [ρ0 i, MW i, W1 i]) fun i u => le_of_disc (by linarith [ρ0 i, MW i, W1 i])
  have X1 (i p) : 0 ≤ X₁ i p ∧ X₁ i p ≤ horo A w y i (a i) p := ⟨mul_nonneg (hat_nonneg _) (X0 i p).1, (mul_le_of_le_one_left (X0 i p).1 (hat_le _)).trans (X0 i p).2⟩
  let Z (i p) := y i p - X₁ i p + (C + 9) * z p
  let Q (v r : ℝ) (ξ i p) := min (legendre (chain p) (N i) (d i) v r (a i) ξ - Z i p) 0
  have wide (i p) {v r} (hv : W i ≤ v ∧ v ≤ M i * W i) (hr : 0 ≤ r ∧ r ≤ ρ₁ i) : Wide (A i p) C (d i) (majorant p) v (w i) r (y i p) (a i) :=
    ⟨h.est p, ne i, (W1 i).trans hv.1, by linarith [hv.2, k1 i, (D i).2.1], hr.1, by linarith [hv.2, hr.2, le i], h.le_stop i p, (h.spread_le le_rfl).trans hv.1⟩
  have hQ {v r : ι → ℝ} (hv : ∀ i, W i ≤ v i ∧ v i ≤ M i * W i) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ ρ₁ i) (ξ : ι → Euc (Fin n)) (hξ : ∀ i, ‖ξ i‖ * r i ≤ 1) :
      (S.Vertical z fun i => Q (v i) (r i) (ξ i) i) ∧ S.Mem fun i => Q (v i) (r i) (ξ i) i := by
    have V : S.Vertical z fun i => Q (v i) (r i) (ξ i) i := (XV.add (F.vertical.smul (.const (2 * C + 10 : ℝ)))).le fun i p => by
      have p0 : 0 ≤ disc (ρ i + 6 * (M i * W i)) (u i p) * horo A w y i (a i) p := mul_nonneg (hat_nonneg _) (age_nonneg ..)
      have p1 : disc (ρ i + 6 * (M i * W i)) (u i p) * _ ≤ _ := mul_le_of_le_one_left (sub_nonneg.2 (X0 i p).2) (hat_le _)
      have := (wide i p (hv i) (hr i)).le_legendre (hξ i) (τ := y i p - disc (ρ i + 6 * (M i * W i)) (u i p) * horo A w y i (a i) p) (by linarith [z0 p]) fun e l => by
        rw [disc_eq_one (by linarith [hv i, hr i]), one_mul, horo, Atoms.age, ite_eq_right e]; exact sub_le_comm.1 (le_max_left ..)
      rw [abs_of_nonpos (min_le_right ..), neg_le]; exact le_min (by linarith) (by linarith [z0 p, (X0 i p).2])
    have U : S.Up fun i p => -legendre (chain p) (N i) (d i) (v i) (r i) (a i) (ξ i) :=
      (((upAll_entry (fun i => (D i).1) v r a).add (F.up_neg_zp hd fun i => (D i).1).all).add (F.mem.neg.1.all (.const 1) fun i u =>
        abs_inner_le (hξ i) (mem_closedBall_zero_iff.1 u.2))).isLUB fun i p => by
        simpa only [Set.neg_range, neg_add, mul_neg] using ((wide i p (hv i) (hr i)).isGLB (hξ i)).neg
    exact ⟨V, by simpa using ((((U.add ((h.regular.sub hX).add (F.mem.1.smul (.const (C + 9 : ℝ)))).up).max Regime.Mem.zero.1.up).congr fun i p => by
      simp only [Q, Z, ← max_neg_neg]; congr 1 <;> ring).mem (F.thin V.neg)).neg⟩
  let Clear (i p) := first (A i p) (w i) (a i) ≠ 0 ∧ ‖u i p‖ ≤ ρ i + 2 * W i ∧ τ i p ≤ y i p + (C + 5) * z p
  have pos {i} {p : P} (s : S.ε i * majorant p ≤ z p) : 0 < z p := (mul_pos (S.ε_pos i) (majorant_pos p)).trans_le s
  have εz (i) (p : P) : S.ε i * z p ≤ z p := mul_le_of_le_one_left (F.nonneg p) (S.ε_le i)
  have err {i} {p : P} (s : S.ε i * majorant p ≤ z p) {v} (hv : v ≤ M i * W i) : C * √(v / d i) * majorant p ≤ S.ε i * z p := by
    have : C * √(v / d i) ≤ S.ε i ^ 2 := by
      rw [← sqrt_sq C.cast_nonneg, ← sqrt_mul (sq_nonneg _), sqrt_le_left (sq_nonneg _), ← pow_mul, ← mul_div_assoc]
      refine le_trans ?_ (D i).2.2; gcongr; linarith [MW i, W1 i]
    nlinarith [h_nonneg p, S.ε_pos i]
  have late {i p} (c : Clear i p) : τ i p + 4 * z p ≤ Z i p := by
    have := (X1 i p).2
    rw [horo, Atoms.age, ite_eq_right c.1, le_max_iff] at this
    rcases this with k | k <;> linarith [z0 p, c.2.2]
  have val {i p} (s : S.ε i * majorant p ≤ z p) (c : Clear i p) {v} (hv : W i ≤ v ∧ v ≤ M i * W i) {ξ} (hξ : ‖ξ‖ * ρ₁ i ≤ 1) :
      |Q v (ρ₁ i) 0 i p + Z i p - Entry.single (chain p) v (τ i p)| ≤ S.ε i * z p ∧
      |Q v (ρ₁ i) ξ i p - Q v (ρ₁ i) (-ξ) i p - 2 * (⟪ξ, u i p⟫ * z p)| ≤ S.ε i * z p := by
    have H := wide i p hv ⟨(ρ1 i).le, le_rfl⟩
    have l : ‖u i p‖ + 2 * v ≤ ρ₁ i := by linarith [c.2.1, MW i]
    have l' : ‖u i p‖ ≤ ρ₁ i := by linarith [H.one_le]
    have up {ξ} (hξ : ‖ξ‖ * ρ₁ i ≤ 1) := H.legendre_le (pos s) (err s hv.2) c.1 c.2.2 hξ l'
    have ev {ξ} (hξ : ‖ξ‖ * ρ₁ i ≤ 1) := H.even (pos s) (err s hv.2) c.1 c.2.2 (εz i p) hξ l
    have eq {ξ} (hξ : ‖ξ‖ * ρ₁ i ≤ 1) : Q v (ρ₁ i) ξ i p = legendre (chain p) (N i) (d i) v (ρ₁ i) (a i) ξ - Z i p := min_eq_left <| by
      linarith [up hξ, inner_mul_le (chain p) hξ l', late c, εz i p, (h.est p).single_le (τ := τ i p) (one_pos.trans_le H.one_le)]
    have a := up (ξ := 0) (by simp)
    have b := (ev (ξ := -ξ) (by simpa)).2
    simp only [inner_zero_left, neg_neg, inner_neg_left] at a b
    rw [eq hξ, eq (by simp), eq (by simpa), abs_le, abs_le]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [ev hξ]
  have WW (i) := And.intro (le_refl (W i)) (MW i)
  have ρρ (i) := And.intro (ρ1 i).le (le_refl (ρ₁ i))
  have addr (k) : ∃ f, B.Mem f ∧ ∀ i p, Clear i p → f i p = u i p k := by
    let e (i) : Euc (Fin n) := EuclideanSpace.single k (ρ₁ i)⁻¹
    have he (i) : ‖e i‖ * ρ₁ i ≤ 1 := by simp [e, abs_of_pos (ρ1 i), (ρ1 i).ne']
    have b : Bounded S.R fun i => ρ₁ i / 2 := h.bounded.of_nonneg (fun i => by linarith [ρ1 i]) fun i => by linarith [le i, ρ0 i, MW i, W1 i]
    have q := hQ WW ρρ e he
    have q' := hQ WW ρρ (fun i => -e i) (by simpa using he)
    refine ⟨fun i p => if Clear i p then u i p k else ρ₁ i / 2 * ((Q (W i) (ρ₁ i) (e i) i p - Q (W i) (ρ₁ i) (-e i) i p) / z p),
      (((hB (q.1.sub q'.1)).1 (q.2.sub q'.2)).smul b).close (.of_bounded b fun i M _ l p s => ?_), fun _ _ c => ite_eq_left c⟩
    have := S.ε_pos i
    have := pos s
    have := ρ1 i
    split_ifs with c
    swap; · simp; positivity
    calc _ = |ρ₁ i / 2 / z p * -(Q (W i) (ρ₁ i) (e i) i p - Q (W i) (ρ₁ i) (-e i) i p - 2 * (⟪e i, u i p⟫ * z p))| := by
          rw [show ⟪e i, u i p⟫ = (ρ₁ i)⁻¹ * u i p k by simp [e, EuclideanSpace.inner_single_left]]; congr 1; field_simp; ring
      _ ≤ _ := by grw [abs_mul, abs_neg, (val s c (WW i) (he i)).2, abs_of_pos (by positivity), ← l]; field_simp; rfl
  obtain ⟨G, hG, time⟩ : ∃ f, B.Mem f ∧ ∀ i p, Clear i p → f i p = (horo A w y i (a i) p - X i p) / z p := by
    choose m c s c₀ hm hc one hs E using ext
    have _ne (i) : Nonempty (Fin (m i)) := not_isEmpty_iff.1 fun _ => by simpa using one i
    have card : Bounded S.R fun i => (Fintype.card (Fin (m i)) : ℝ) := hM.of_abs_le (by simpa using hm)
    have sW (i k) : W i ≤ s i k * W i ∧ s i k * W i ≤ M i * W i := by constructor <;> nlinarith [hs i k, W1 i]
    have q (k : ∀ i, Fin (m i)) := hQ (fun i => sW i (k i)) ρρ (fun _ => 0) (by simp)
    have bc (k : ∀ i, Fin (m i)) := hM.of_abs_le fun i => (hs i (k i)).1
    have b0 := (hM.of_abs_le hc).sub (.const (C + 9 : ℝ))
    let T (i p) := (c₀ i - (C + 9)) * z p - ∑ k, c i k * Q (s i k * W i) (ρ₁ i) 0 i p
    have TV : S.Vertical z T := (F.vertical.smul b0).sub (.sum card fun k => (q k).1.smul (bc k))
    have TM : S.Mem T := (F.mem.smul b0).sub (.sum card fun k => (q k).2.smul (bc k))
    have V : S.Vertical z fun i p => max (T i p) (-X₁ i p) := TV.mono fun i p => by have := (X1 i p).1; clear * - this; grind
    refine ⟨fun i p => (if Clear i p then horo A w y i (a i) p - X i p else max (T i p) (-X₁ i p)) / z p,
      ((hB V).1 ((TM.1.up.max hX.down).mem (F.thin V))).close (.of_bounded ((hM.mul hM).add hM) fun i M' _ l p sh => ?_), fun _ _ c => by simp only [c, ↓reduceIte]⟩
    have := S.ε_pos i
    split_ifs with cl
    swap; · simp; positivity
    have e := E i (chain p) (W i) (τ i p) (by linarith [W1 i]) (h.spread_le (by linarith [cl.2.2, z0 p]))
    have f := abs_sum_le (f := fun k => c i k * (Q (s i k * W i) (ρ₁ i) 0 i p + Z i p - Entry.single (chain p) (s i k * W i) (τ i p))) (M := M i) (a := M i * (S.ε i * z p))
      (by simpa using hm i) ((abs_nonneg _).trans e) fun k => by
        rw [abs_mul]; exact mul_le_mul (hs i k).1 (val sh cl (sW i k) (ξ := 0) (by simp)).1 (abs_nonneg _) (by linarith [M1 i])
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, one] at f
    have x : X₁ i p = X i p := by simp only [X₁, disc_eq_one (show ‖u i p‖ ≤ ρ i + 6 * (M i * W i) by linarith [cl.2.1, MW i, W1 i]), one_mul]
    have := pos sh
    grw [← sub_div, abs_div, abs_of_pos (pos sh), div_le_iff₀ (pos sh), horo, Atoms.age, ite_eq_right cl.1, ← max_sub_sub_right, zero_sub, x, abs_max_sub_max_le_abs, ← l]
    rw [abs_le] at e f ⊢; constructor <;> linarith
  choose f hf addr using addr
  have rρ (i) : 0 ≤ ρ i ∧ ρ i ≤ ρ₁ i := ⟨ρ0 i, by linarith [MW i, W1 i]⟩
  have q := hQ WW rρ (fun _ => 0) (by simp)
  have V : S.Vertical z fun i p => max ((C + 5) * z p - X₁ i p) 0 := (F.vertical.smul (.const (C + 5 : ℝ))).mono fun i p => by
    have := (X1 i p).1; clear * - this; grind
  have Ξ := (hB ((V.add q.1).neg.max (.zero V.nonneg))).1
    ((((((F.mem.1.smul (.const (C + 5 : ℝ))).sub hX).up.max Regime.Mem.zero.1.up).mem (F.thin V)).add q.2).neg.max .zero)
  have bω : Ord S.R (fun _ _ => 1) fun i p => ω i (u i p) := (hω.lipschitz_addr h.bounded).mono fun i M _ k p => by
    simpa using (k _ (norm_spot (A i p) (h.pos i).le (a i))).1
  refine ((XR hω fun i u e => by beta_reduce; linarith [supp i u e, ρ0 i, MW i, W1 i]).add ((hB (XV.mul_one bω)).2 (((hG.mul (hω.addr (u := fun i p => .toLp 2 (f · i p)) hf)).mul
    ((Alg.Mem.const (.const 1)).sub (Ξ.smul (.const 2)).hat)).congr fun i p s => ?_)).1).congr fun _ _ => by ring
  have H := wide i p (WW i) (rρ i)
  have key : (horo A w y i (a i) p - X i p) * ω i (u i p) = 0 ∨ Clear i p ∧ ‖u i p‖ ≤ ρ i ∧ τ i p ≤ y i p := by
    refine or_iff_not_imp_left.2 fun k => ?_
    have l := supp i _ (right_ne_zero_of_mul k)
    have t := (X0 i p).1.trans_lt ((X0 i p).2.lt_of_ne' (sub_ne_zero.1 (left_ne_zero_of_mul k)))
    have e := (ite_ne_left_iff.1 t.ne').1
    replace t : τ i p < y i p := by simpa [horo, Atoms.age, e] using t
    exact ⟨⟨e, by linarith [W1 i], by linarith [z0 p]⟩, l, t.le⟩
  by_cases c : Clear i p
  · rw [time i p c, show WithLp.toLp 2 (f · i p) = u i p by ext k; exact addr k i p c, div_mul_eq_mul_div]
    obtain k | ⟨-, l, t⟩ := key
    · simp [k]
    have b := H.legendre_le (pos s) (err s (MW i)) c.1 c.2.2 (ξ := 0) (by simp) l
    rw [inner_zero_left] at b
    have := (h.est p).single_le (τ := τ i p) (one_pos.trans_le (W1 i))
    have : Q (W i) (ρ i) 0 i p ≤ _ := min_le_left ..
    have : max ((C + 5) * z p - X₁ i p) 0 ≤ Z i p - τ i p - 4 * z p := max_le (by linarith) (by linarith [late c])
    rw [hat_eq_zero (le_mul_of_one_le_right zero_le_two ((one_le_div (pos s)).2 (le_max_of_le_left (by linarith [εz i p]))))]; ring
  have := H.le_legendre (ξ := 0) (by simp) (τ := y i p + (C + 5) * z p) (by linarith [z0 p]) fun e l => le_of_not_ge fun t => c ⟨e, l, t⟩
  have : -max ((C + 5) * z p - X₁ i p) 0 ≤ Q (W i) (ρ i) 0 i p := le_min (by linarith [le_max_left ((C + 5) * z p - X₁ i p) 0]) (by simp)
  rw [key.resolve_right fun k => c k.1, max_eq_right (a := -_) (by linarith)]; simp
end Stopped
end Grand.Ample.Inner
