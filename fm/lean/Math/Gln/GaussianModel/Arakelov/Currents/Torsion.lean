import Gln.GaussianModel.Arakelov.HermitianLineBundles.SmallForms
import Gln.GaussianModel.Arakelov.Currents.HilbertFunctionEstimate
import Gln.GaussianModel.Arakelov.GradedModules.EulerCharacteristic
import Gln.GaussianModel.Arakelov.GradedModules.KoszulEstimates
import Gln.GaussianModel.Arakelov.GradedModules.Main

noncomputable section
open Finset in
theorem Arakelov.Graded.Mod.KoszulExact.length_le {G A Λ κ : Type} [AddCommGroup G] [Ring A] [Ring Λ] [LinearOrder κ] [Fintype κ] {𝒜 : Graded G A} {T : 𝒜.Mod Λ}
    {z : κ → 𝒜.Central} {a} (h : T.KoszulExact (z · |>.val) (a + ∑ k ∈ ·, (z k).deg)) {μ} : T.length μ a ≤ ∑ k, T.length μ (a + (z k).deg) := by
  suffices T.length μ (a + ∑ k ∈ ∅, (z k).deg) ≤ ∑ j, T.length μ (a + ∑ k ∈ {j}, (z k).deg) by simpa only [sum_empty, sum_singleton, add_zero] using this
  let f j := T.act (a + ∑ k ∈ ∅, (z k).deg) (a + ∑ k ∈ {j}, (z k).deg) (z j).val
  have le (s : Finset κ) : μ ⊤ (s.inf (f · |>.ker)) ≤ ∑ j ∈ s, T.length μ (a + ∑ k ∈ {j}, (z k).deg) := by
    induction s using Finset.cons_induction with
    | empty => exact (μ.eq_zero le_top).le
    | cons j s _ ih => rw [sum_cons, add_comm (T.length ..)]; exact (μ.le_inf_add ..).trans (add_le_add ih (μ.le_of_map (f j) (fun _ _ => trivial) fun _ a b => by rw [inf_cons]; exact ⟨b, a.2⟩))
  refine le_trans (μ.le_of_map .id (fun _ _ => Submodule.mem_top) fun m _ k => ?_) (le univ)
  obtain ⟨b, e⟩ := @h (Pi.single ∅ m) <| funext fun U => (T.koszul_apply ..).trans <| sum_eq_zero fun j i => by
    by_cases e : U.erase j = ∅
    · obtain rfl : U = {j} := by rw [← insert_erase i, e]; rfl
      rw [e, Pi.single_eq_same, Submodule.mem_finsetInf.1 k j (mem_univ j) |> (id : f j m = 0 → _), smul_zero]
    · simp [Pi.single_eq_of_ne e]
  exact Eq.trans (by rw [Pi.single_eq_same]) ((congrFun e.symm ∅).trans ((T.koszul_apply ..).trans sum_empty))

namespace Arakelov.Locus
open Filter Finset Real Topology Arakelov.Graded
open QuaternionForms (Gauge)
open Fintype (card)
open scoped ENNReal NNReal
variable {σ ι A B Λ κ : Type} [Fintype σ] [Fintype ι] [Fintype κ] [DecidableEq ι] [CommRing A] [Algebra ℂ A] [Ring B] [Ring Λ] {Y : Locus σ ι A} {τ : Maass.Scale}
  {ℬ : Graded (MetrisedLineBundle σ ι) B} {r w : ℕ} {x : ℬ.Axes r} {T : ℬ.Mod Λ} {D : MetrisedLineBundle σ ι} {V : Set Y.sphere}

variable (Y τ x) in
structure Acts where
  ring : (τ → A) →+* B
  congr {f g} : (∀ᶠ i in τ.𝒰, f i = g i) → ring f = ring g
  mem' {D : MetrisedLineBundle σ ι} {f} : Y.Small D f → D ∈ Y.bounded → ring f ∈ ℬ.deg D
  comm (f b) : Commute (ring f) b
  cone : x.cone = Y.cone
  unit : x.unit = .unit
  form (j) : ∃ f, Y.Small .unit f ∧ ring f = x.form j

theorem Small.pow {f : τ → A} (h : Y.Small D f) : ∀ n : ℕ, Y.Small (n • D) (f ^ n)
  | 0 => by rw [zero_smul, pow_zero]; exact one
  | n + 1 => by rw [succ_nsmul, pow_succ]; exact (h.pow n).mul h

variable (σ) in
def margin (r : ℕ) := card σ + 2 + Axes.reach r (2 * ((card σ + 3) * card σ + 1))

namespace Acts
variable (φ : Y.Acts τ x)

theorem mem {f : τ → A} (h : Y.Small D f) (m : D ∈ Y.bounded := by first | assumption | simp) : φ.ring f ∈ ℬ.deg D := φ.mem' h m

abbrev central {f : τ → A} (h : Y.Small D f) (m : D ∈ Y.bounded) : ℬ.Central := ⟨D, _, φ.mem h, φ.comm f⟩

include φ in
theorem ball_eq (n : ℕ) : x.ball n = Y.ball n := by
  ext; simp only [Axes.ball, Axes.window, φ.cone, φ.unit]
  exact ⟨fun h => ⟨Positive.cast h.1, Positive.cast h.2⟩, fun h => ⟨h.1.cast, h.2.cast⟩⟩

def Supports (V : Set Y.sphere) (T : ℬ.Mod Λ) : Prop :=
  ∃ (f : _) (b : ℝ), (0, f) ∈ Y.ball 1 ∧ (∀ v : Y.sphere, -b ≤ f v.1) ∧ (∀ v : Y.sphere, -b < f v → ∃ w ∈ V, Same v w) ∧ T.Kills .univ (0, f) (φ.ring (varpi A τ b))

variable {φ} [Nonempty ι] (dvd : ∀ n > 0, ∀ᶠ i in τ.𝒰, n ∣ τ.N i)
include dvd

theorem Supports.exact (h : φ.Supports V T) (reg : T.Regular x (Y.ball (w + margin σ r : ℕ))) {n} (l : n ≤ card σ + 2) {E} (m : E ∈ Y.ball 1)
    (c : Y.Covers (fun _ : Fin n => E) V) : ∃ z : Fin n → ℬ.Central, (∀ k, (z k).deg = E) ∧ ∀ D ∈ Y.ball w, T.KoszulExact (z · |>.val) (D + ∑ k ∈ ·, (z k).deg) := by
  obtain ⟨f, b, i, le, out, kills⟩ := h
  choose y small e using φ.form
  have _ : E ∈ Y.bounded := ⟨_, m⟩
  have _ : (0, f) ∈ Y.bounded := ⟨_, i⟩
  have top := Y.bounded.nsmul_mem ⟨_, unit_mem_ball⟩ (2 * ((card σ + 3) * card σ + 1))
  have _ := Y.bounded.sub_mem top ⟨_, m⟩
  have _ := Y.bounded.sub_mem top ⟨_, i⟩
  obtain ⟨u, hu, h⟩ := (c.saturate fun _ => ⟨_, m⟩).divide dvd (D := (0, f)) (c := -b) (n := (card σ + 3) * card σ + 1)
    ((Sec.number (Complex.norm_of_nonneg (exp_nonneg _)).le).mono le) (fun v n => not_lt.1 (mt (out v) n)) (fun _ => m.2.cast) i.2.cast
    (by grw [Fintype.card_fin, l]; simp) fun j => (small j).pow _
  refine ⟨fun k => φ.central (hu k) ⟨_, m⟩, fun _ => rfl, fun D d => x.koszulExact reg _ (c := 2 * ((card σ + 3) * card σ + 1)) (by simp) (fun q _ j => ?_) fun U q k => ?_⟩
  · obtain ⟨g, g₀, hg, h₀, eq⟩ := h j
    refine ⟨(φ.ring <| g ·), fun k => Graded.cast (φ.mem (hg k)) (by rw [← φ.unit]; rfl), fun _ a a' _ d t => ?_⟩
    obtain rfl : a + (2 * ((card σ + 3) * card σ + 1)) • .unit = a' := by rw [← φ.unit]; exact d
    have p := φ.mem ((small_varpi (τ := τ) b).mono (E := (0, f)) le)
    rw [show (x.axis j ^ _).val = φ.ring (varpi A τ b) * φ.ring g₀ + ∑ k, φ.ring (u k) * φ.ring (g k) from
        .trans (by simp [e]) ((φ.congr (f := y j ^ (2 * ((card σ + 3) * card σ + 1))) (g := varpi A τ b * g₀ + ∑ k, u k * g k) (eq.mono fun i e => e.trans (by
          simp [varpi, ← map_pow, ← Complex.exp_nat_mul, mul_comm (b : ℂ)]))).trans (by simp)),
      T.act_add (Graded.mul_mem p (φ.mem h₀)) (sum_mem fun k _ => Graded.mul_mem (φ.mem (hu k)) (φ.mem (hg k))),
      ← T.act_act (b := a + (0, f)) (Graded.cast p) (Graded.cast (φ.mem h₀)), kills a trivial _ rfl]
    simp
  · simp only [sum_const, φ.unit]
    refine ball_mono (ball_add (ball_add d (ball_nsmul m _)) (ball_nsmul unit_mem_ball q)) ?_
    norm_cast; have := card_finset_fin_le U; simp only [margin]; omega

theorem Supports.lives (h : φ.Supports V T) {W} (e : W = w + (card σ + 2)) (reg : T.Regular x (Y.ball (3 * W + 1 + margin σ r : ℕ))) {μ : Gauge Λ} (fin : T.Finite μ (Y.ball (W + 1 : ℕ))) :
    Y.Lives (T.len μ) V w (card σ ^ (2 * W + 1) * T.len μ ((W + 1) • .unit)) := by
  have top : (W + 1) • .unit ∈ Y.ball (W + 1 : ℕ) := by simpa only [mul_one] using ball_nsmul unit_mem_ball (W + 1)
  refine ⟨fun D m => ?_, fun n l E i c D m => ?_⟩
  · rw [← e] at m
    have i : (2 * W + 1 : ℚ)⁻¹ • ((W + 1) • .unit + -D) ∈ Y.ball 1 := ball_mono (ball_smul (ball_add top (ball_neg m)) (by positivity)) (by field_simp; push_cast; linarith)
    obtain ⟨z, deg, ex⟩ := h.exact dvd reg le_self_add i (Covers.smul (Positive.covers (Positive.unit.add m.2).cast
      (fun e => by have := congr($e (Classical.arbitrary _)); have l := m.2.nonneg (Classical.arbitrary _); simp at this l; linarith) le_rfl) (by positivity))
    have sum : D + (2 * W + 1) • (2 * W + 1 : ℚ)⁻¹ • ((W + 1) • .unit + -D) = (W + 1) • .unit := by match_scalars <;> field_simp; ring
    generalize (2 * W + 1 : ℚ)⁻¹ • ((W + 1) • .unit + -D) = E at i deg sum
    have le k (l : k ≤ 2 * W + 1) : T.length μ D ≤ card σ ^ k * T.length μ (D + k • E) := by
      induction k with
      | zero => rw [zero_smul, add_zero, pow_zero, one_mul]
      | succ k ih =>
        grw [ih (by omega), (ex _ (ball_mono (ball_add m (ball_nsmul i k)) (by norm_cast; omega))).length_le]
        simp only [deg, sum_const, card_fin, nsmul_eq_mul (card σ), pow_succ, mul_assoc, succ_nsmul, add_assoc, le_refl]
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (fin _ top)) (sum ▸ le _ le_rfl)
    rw [ENNReal.toReal_mul] at this
    exact ENNReal.abs_toReal.trans_le (this.trans_eq (congrArg (· * _) (by simp)))
  obtain ⟨z, deg, ex⟩ := h.exact dvd reg l i c
  have := (T.sum_len_le μ (a := D) z fun U => fin _ (by
    simp only [deg, sum_const]; exact ball_mono (ball_add m (ball_nsmul i _)) (by norm_cast; have := card_finset_fin_le U; omega))).trans_eq
      (μ.eq_zero (ex D (ball_mono m (by norm_cast; omega))))
  simp only [deg, sum_const, nonpos_iff_eq_zero, enorm_eq_zero, ← powerset_univ, sum_powerset_apply_card fun k => (-1) ^ k * T.len μ (D + k • E), card_fin] at this
  rw [fwdDiff_iter_eq_sum_shift, ← mul_zero ((-1 : ℝ) ^ n), ← this, mul_sum]
  refine sum_congr rfl fun k l => ?_
  obtain ⟨j, rfl⟩ := exists_add_of_le (mem_range_succ_iff.1 l)
  obtain e | e := neg_one_pow_eq_or ℝ k <;> simp [pow_add, e, mul_assoc]

end Acts

theorem eventually_sum_len [Nonempty ι] [Y.Manifold] (dvd : ∀ n > 0, ∀ᶠ i in τ.𝒰, n ∣ τ.N i) (R : Type) [Ring R] [Layers.Multipliers R] (r : ℕ) (w0 : 0 < w) :
    ∀ᶠ n : ℕ in atTop, ∀ {κ : Type} [Fintype κ] {c : κ → ℝ} {D : κ → MetrisedLineBundle σ ι}, (∀ k, Y.Smooth (D k).2) → (∀ k, D k ∈ Y.ball w) → (∀ x : Y.sphere, Cancels x (c ·) D) →
      ∀ {B Λ : Type} [Ring B] [Ring Λ] {ℬ : Graded _ B} {x : ℬ.Axes r} (φ : Y.Acts τ x)
      (μ : Gauge Λ) (T : ℬ.Mod Λ), ∀ ρ : x.Room R, (∀ f, ρ.copy (φ.ring f) = φ.ring f) → x.IsRegular → T.Regular x (Y.ball n) → T.Finite μ (Y.ball n) →
        (∀ a ∈ Y.ball n, Tendsto (fun k : ℕ => μ (T.act a a (φ.ring (varpi A τ k))).range ⊥) atTop (𝓝 0)) → ∑ k, c k * T.len μ (D k) = 0 := by
  classical
  obtain ⟨W, hW⟩ : ∃ W, W = wide σ w + (card σ + 2) := ⟨_, rfl⟩
  obtain ⟨n, C, H⟩ := Layers.count_le_of_kills R r (3 * W + 1 + margin σ r)
  filter_upwards [eventually_ge_atTop (W + 1 + n)] with N big κ _ c D s mem z B Λ _ _ ℬ x φ μ T ρ copy ring reg fin nil
  have top : (W + 1) • .unit ∈ Y.ball (W + 1 : ℕ) := by simpa only [mul_one] using ball_nsmul unit_mem_ball (W + 1)
  have sub {a b : ℕ} (l : a ≤ b) : Y.ball a ⊆ x.ball b := fun _ m => (φ.ball_eq b).ge (ball_mono m (mod_cast l))
  have sup : x.ball n ⊆ Y.ball N := fun _ m => ball_mono ((φ.ball_eq n).le m) (by norm_cast; omega)
  have ne : T.size μ (x.near n {(W + 1) • .unit}) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∑ i ∈ Icc (-n : ℤ) n, T.length μ ((W + 1) • .unit + i • x.unit)) (ENNReal.sum_ne_top.2 fun i m => fin _ ?_) (iSup₂_le ?_)
    · refine ball_mono (ball_add top (t := n) ?_) (mod_cast big)
      convert degree_mem_ball (Y := Y) (a := fun _ => i) (t := n) fun _ => mod_cast abs_le.2 (mem_Icc.1 m) using 1
      rw [φ.unit]; bundles
    · rintro _ ⟨_, rfl, i, l, rfl⟩; exact single_le_sum (f := fun i : ℤ => T.length μ (_ + i • x.unit)) (by simp) (mem_Icc.2 (abs_le.1 l))
  suffices ∀ ε > (0 : ℝ≥0), ‖∑ k, c k * T.len μ (D k)‖ₑ ≤ C * ε * T.size μ (x.near n {(W + 1) • .unit}) by
    lift T.size μ (x.near n {(W + 1) • .unit}) to ℝ≥0 using ne with M
    simpa using ge_of_tendsto (b := ‖∑ k, c k * T.len μ (D k)‖₊) (show ContinuousWithinAt (C * · * M) (.Ioi 0) 0 by fun_prop)
      (eventually_mem_nhdsWithin.mono fun ε p => ENNReal.coe_le_coe.1 (this ε p))
  intro ε p
  choose V near est using fun x => (z x).estimate s mem w0 (ε := ε / (card σ ^ (2 * W + 1) + 1)) (div_pos p (by positivity))
  obtain ⟨J, y, g, smooth, pos⟩ := exists_partition near
  let f j v := g j v - (∑ j, g j v) / J
  have hf j (v : Y.sphere) : f j v = g j v - (J : ℝ)⁻¹ := by simp [f, (pos v).1]
  have bd j : (0, f j) ∈ Y.bounded := Smooth.mem ((Smooth.pi smooth).comp (ψ := fun b => b j - (∑ j, b j) / J) fun v => by fun_prop)
  obtain ⟨m, m0, narrow⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun j => eventually_narrow (bd j) (t := (J + 1)⁻¹) (by positivity))).exists
  let b : ℝ := (m : ℝ)⁻¹ * (J : ℝ)⁻¹
  have le j (v : Y.sphere) : -b ≤ (m : ℚ)⁻¹ • f j v := by
    have := ((pos v).2 j).1
    simp only [hf, Rat.smul_def, mul_sub, b, Rat.cast_inv, Rat.cast_natCast, neg_le_sub_iff_le_add, le_add_iff_nonneg_left]; positivity
  simp only [Prod.smul_mk, smul_zero] at narrow
  have count (S : ℬ.Mod Λ) : S.count μ (∑ k, .single (D k) (c k)) 0 = ∑ k, c k * S.len μ (D k) := by
    rw [Mod.count, ← Finsupp.sum_finsetSum_index] <;> simp [add_mul]
  rw [← count, ← sum_singleton (fun a => T.size μ (x.near n {a}))]
  refine H x ρ μ .univ (fun _ => ⟨φ.ring (varpi A τ b), Subring.mem_center_iff.2 fun _ => (φ.comm ..).symm⟩) (fun j => (0, (m : ℚ)⁻¹ • f j)) _ _ ε ring (by constructor <;> simp)
    (fun j => ⟨φ.mem ((small_varpi b).mono (le j)) ⟨_, narrow j⟩, copy _⟩) ⟨fun _ => (J + 1 : ℚ)⁻¹ • .unit, ?_⟩ ?_ (fun E m => ?_) (by simpa using sub (by omega) top)
    (fun j S ⟨_, reg, fin⟩ kills => ?_) T ⟨trivial, fun a m => reg a (sup m), fun a m => fin a (sup m)⟩ fun a i => ?_
  · rw [φ.cone, φ.unit]
    exact ⟨fun j => ⟨Positive.unit.smul (by positivity), narrow j⟩, (Positive.unit.smul (t := (J + 1)⁻¹) (by positivity)).cast (by rw [sum_const, card_fin]; match_scalars; field_simp; ring)⟩
  · obtain rfl | n := eq_or_ne J 0
    · simp
    ext v <;> simp [Prod.fst_sum, Prod.snd_sum, ← smul_sum, f, ← sum_div, mul_div_cancel₀, n]
  · obtain ⟨k, -, m⟩ := Finsupp.mem_support_finsetSum _ m
    exact ((Finsupp.mem_support_single ..).1 m).1 ▸ sub (by simp only [wide] at hW; omega) (mem k)
  · have h : φ.Supports (V (y j)) S := ⟨_, b, ball_mono (narrow j) (by field_simp; simp), le j, fun v l => ((pos v).2 j).2 (by simpa [hf, b, Rat.smul_def, mul_sub, m0] using l), kills⟩
    have := est _ _ _ (h.lives dvd hW (fun a m => reg a (sub le_rfl m)) fun a m => fin a (sub (by omega) m))
    rw [count, sum_singleton, ← ENNReal.ofReal_toReal (fin _ (sub (by omega) top)), ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul ε.coe_nonneg, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal (le_trans (by norm_cast) (this.trans ?_))
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by field_simp; simp) ENNReal.toReal_nonneg
  have e : varpi A τ b ^ J = varpi A τ (m : ℝ)⁻¹ := by
    nontriviality A
    have : J ≠ 0 := by rintro rfl; simp at pos
    simp only [← varpi_nsmul, b]; field_simp
  refine tendsto_nhds_bot_mono' ((nil a (sup i)).comp (Nat.tendsto_div_const_atTop m0.ne')) fun k => ?_
  have p {b} (l : 0 ≤ b) : φ.ring (varpi A τ b) ∈ ℬ.deg (a - a) := φ.mem ((small_varpi b).mono (by simp [l]))
  obtain ⟨t, l, sum⟩ := exists_nonneg_add_of_le (Nat.cast_div_le (α := ℝ) (m := k) (n := m))
  rw [prod_const, card_fin, Subring.coe_pow, ← map_pow, ← map_pow, e, ← varpi_nsmul, ← div_eq_mul_inv, ← sum, add_comm _ t, varpi_add, map_mul]
  exact μ.le_of_map .id (fun _ ⟨_, e⟩ => ⟨_, (T.act_act (p l) (p (Nat.cast_nonneg _)) _).trans e⟩) fun _ _ => id
end Arakelov.Locus
