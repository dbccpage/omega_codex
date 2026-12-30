import Gln.GaussianModel.FiniteCovers.CostFunction.Crossings.ShortIntervalPrimes
import Gln.GaussianModel.FiniteCovers.CostFunction.Crossings.LiouvilleHeights

noncomputable section
namespace FiniteCoverTheory.Cost.Target
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules GaussianFoundations.Motives MeasureTheory Set Filter
open Integers (placesOver)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} (T : Target P) {B : P.Band} {δ ξ ε ε' : ℝ}

structure Probes (X : B.Crossing) (δ ξ ε : ℝ) : Prop where
  β_eq : X.β = stripOn T.H δ ξ δ
  mod : ∀ p ∈ X.S, p.1 % 4 = 1
  frobenius : ∀ p ∈ X.S, ∀ᵐ v ∂placesOver P.D p, P.θ (p, v) ∈ T.H ∧ ∃ π : GaussianInt, T.χ (P.θ (p, v)) = π
  depth_le : ∀ p ∈ X.S, ∀ z ∈ T.H, Z.pos z + Real.log p ∈ Icc ξ (ξ + δ) → X.Δ p ≤ B.ψ z * Real.exp ξ * (Real.log p / p)
  even {f : Z → ℝ} : Stepwise f → (∀ z, |f z| ≤ 1) →
    |(∑ p ∈ X.S, X.Δ p * ∫ v, meanOver X.β fun z => f (z * (P.θ (p, v))⁻¹) ∂placesOver P.D p) - Real.exp ξ * ∫ z, B.ψ z * f z| ≤ Real.exp ξ * ε

theorem meanOver_stripOn (p : 0 < δ) {θ : Z} (m : θ ∈ T.H) (f : Z → ℝ) :
    (meanOver (stripOn T.H δ ξ δ) fun z => f (z * θ⁻¹)) = ∫ z, stripOn T.H (2 / δ) (ξ - Z.pos θ) δ z * f z := by
  rw [meanOver, T.mass_stripOn p.le, ← integral_mul_right_eq_self _ θ, ← integral_div]; congr with z
  have : Z.pos (z * θ) ∈ Ioo ξ (ξ + δ) ↔ Z.pos z ∈ Ioo (ξ - Z.pos θ) (ξ - Z.pos θ + δ) := by
    rw [Z.pos_mul]; constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith
  have k : z * θ ∈ T.H ↔ z ∈ T.H := mul_mem_cancel_right m
  rw [stripOn_apply, stripOn_apply, mul_inv_cancel_right]; split_ifs
  exacts [by field_simp, by tauto, by tauto, by simp]

theorem exists_isTestProfileCrossing : ∃ A : ℝ, ∀ δ ∈ Ioc (0 : ℝ) (1 / 2), ∀ ξ ≥ A * (1 + Real.log δ⁻¹), ∀ (B : P.Band) (a b : ℝ → ℝ), ∀ s ≤ 0, B.ψ = onGroup T.H a →
    mass B.ψ + 1 < B.w → (∀ t, a t ∈ Icc 0 1) → (∀ t, a t ≠ 0 → t ∈ Ioo s (s + Real.log 2)) → (∀ t t', |t - t'| ≤ δ → b t ≤ a t') →
      Integrable (a - b) → ∃ X : B.Crossing, T.Probes X δ ξ ((∫ t, (a - b) t) + 3 * δ) := by
  classical
  obtain ⟨A, short⟩ := T.sum_short
  obtain ⟨u₀, large⟩ := T.exists_large
  refine ⟨|A| + |u₀| + 1, fun δ ⟨d, d'⟩ ξ hξ B a b s s0 e width mem sup low int => ?_⟩
  have lg : 0 ≤ Real.log δ⁻¹ := Real.log_nonneg ((one_le_inv₀ d).2 (by linarith))
  have x1 : A * (1 + Real.log δ⁻¹) + 1 ≤ ξ := by nlinarith [le_abs_self A, abs_nonneg u₀]
  have x2 : |u₀| + 1 ≤ ξ := by nlinarith [abs_nonneg A, abs_nonneg u₀]
  have l1 := Real.log_two_lt_d9
  have l2 := Real.log_two_gt_d9
  obtain ⟨h, up, down⟩ : ∃ h : Nat.Primes → ℝ, (∀ (p : Nat.Primes) t, t + Real.log p ∈ Icc ξ (ξ + δ) → h p ≤ a t) ∧
      ∀ (p : Nat.Primes) t, t + Real.log p ∈ Icc ξ (ξ + δ) → b t ≤ h p :=
    ⟨fun p => sInf (a '' {t | t + Real.log p ∈ Icc ξ (ξ + δ)}), fun p t m => csInf_le ⟨0, forall_mem_image.2 fun t _ => (mem t).1⟩ ⟨t, m, rfl⟩,
      fun p t m => le_csInf ⟨_, t, m, rfl⟩ (forall_mem_image.2 fun t' k => low _ _ (abs_le.2 ⟨by linarith [m.1, k.2], by linarith [m.2, k.1]⟩))⟩
  have rng {p : Nat.Primes} (l : δ < h p) := sup _ (d.trans (l.trans_le (up p (ξ - Real.log p) (by simp [d.le])))).ne'
  obtain ⟨S, hS⟩ := ((finite_log_le (ξ - s)).subset (t := {p | p.1 % 4 = 1 ∧ δ < h p}) fun p m =>
    show Real.log p ≤ _ by linarith [(rng m.2).1]).exists_finset
  simp only [mem_ofPred_eq] at hS
  have big {p} (m : p ∈ S) : T.Large p := large p (by linarith [(rng ((hS p).1 m).2).2, le_abs_self u₀])
  have fr p (m : p ∈ S) := (big m).ae.mono fun _ k => k.imp_left (·.2 ((hS p).1 m).1)
  have p0 (p : Nat.Primes) : (0 : ℝ) < p := Nat.cast_pos.2 p.2.pos
  have p1 (p : Nat.Primes) : 0 < Real.log p := Real.log_pos (Nat.one_lt_cast.2 p.2.one_lt)
  refine ⟨{
    β := stripOn T.H δ ξ δ, profile := isOpenProfile_stripOn _ d.le, width, S, Δ := fun p => (h p - δ) * Real.exp ξ * (Real.log p / p)
    mass_mem := by rw [T.mass_stripOn d.le]; constructor <;> nlinarith
    low := ⟨s, s0, fun z n => sup _ (by rw [e, onGroup_apply, ite_ne_right_iff] at n; exact n.2)⟩
    high := ⟨ξ, by linarith [abs_nonneg u₀], fun z n => Ioo_subset_Ioo_right (by linarith) (stripOn_ne_zero.1 n).1.2⟩
    good := fun _ m => (big m).good
    pos := fun p m => mul_pos (mul_pos (sub_pos.2 ((hS p).1 m).2) (Real.exp_pos _)) (div_pos (p1 p) (p0 p))
    le := fun p m => (fr p m).mono fun v f z n => ?_ }, rfl, fun p m => ((hS p).1 m).1, fr, fun p _ z m k => ?_, fun {f} st bd => ?_⟩
  · have k := (stripOn_ne_zero.1 n.ne').1
    rw [stripOn_apply, ite_eq_left k, e, onGroup_apply, ite_eq_left ((mul_mem_cancel_right f.1).1 k.1), ← le_sub_iff_add_le']
    rw [Z.pos_mul, P.pos_θ] at k
    have l : Real.exp ξ ≤ Z.exp z * p := by rw [← Real.exp_log (p0 p), Flow.exp, ← Real.exp_add]; exact Real.exp_le_exp.2 k.2.1.le
    have := p0 p; have := p1 p; have := sub_pos.2 ((hS p).1 m).2; have : 0 < Z.exp z := Real.exp_pos _
    grw [l, ← up p _ (Ioo_subset_Icc_self k.2)]; apply le_of_eq; field_simp
  · dsimp only; gcongr; rw [e, onGroup_apply, ite_eq_left m]; linarith [up p _ k]
  dsimp only
  have i (p : Nat.Primes) := (st.integrable (isOpenProfile_stripOn T.H (h := 2 / δ) (ξ := ξ - Real.log p) (ℓ := δ)
    (by positivity)).profile.integrable).const_mul ((h p - δ) * Real.exp ξ * (Real.log p / p))
  have over' p (m : p ∈ S) : ∫ v, meanOver (stripOn T.H δ ξ δ) fun z => f (z * (P.θ (p, v))⁻¹) ∂placesOver P.D p =
      ∫ z, stripOn T.H (2 / δ) (ξ - Real.log p) δ z * f z :=
    integral_eq_const ((fr p m).mono fun v k => (T.meanOver_stripOn d k.1 f).trans (by rw [P.pos_θ]))
  rw [Finset.sum_congr rfl fun p m => (congrArg _ (over' p m)).trans (integral_const_mul ..).symm]
  rw [← integral_finsetSum _ fun p _ => i p, ← integral_const_mul,
    ← integral_sub (integrable_finsetSum _ fun p _ => i p) ((st.integrable B.profile.profile.integrable).const_mul _)]
  have j : Integrates (fun t => Real.exp ξ * ((a - b) t + (Ioo s (s + 1)).indicator (fun _ => 3 * δ) t)) (Real.exp ξ * ((∫ t, (a - b) t) + 3 * δ)) :=
    (Integrates.add ⟨int, rfl⟩ ⟨(integrableOn_const (by simp)).integrable_indicator measurableSet_Ioo, by simp [integral_indicator]⟩).mul _
  obtain ⟨j1, j2⟩ := integral_comp_pos (Z := Z) j.1
  rw [← j.2, ← j2, ← Real.norm_eq_abs]; refine norm_integral_le_of_norm_le j1 (.of_forall fun z => ?_)
  suffices |∑ p ∈ S, (h p - δ) * (Real.log p / p) * stripOn T.H (2 / δ) (ξ - Real.log p) δ z - B.ψ z| ≤
      (a - b) (Z.pos z) + (Ioo s (s + 1)).indicator (fun _ => 3 * δ) (Z.pos z) by
    grw [← this, ← mul_le_of_le_one_right (abs_nonneg _) (bd z)]
    rw [← abs_mul, ← Real.abs_exp ξ, ← abs_mul, Real.abs_exp, sub_mul _ (B.ψ z), mul_sub, Finset.sum_mul, Finset.mul_sum, Real.norm_eq_abs]
    apply le_of_eq; congr 3 with p; ring
  have ba := low (Z.pos z) (Z.pos z) (by simpa using d.le)
  have nn : 0 ≤ (a - b) (Z.pos z) + (Ioo s (s + 1)).indicator (fun _ => 3 * δ) (Z.pos z) :=
    add_nonneg (sub_nonneg.2 ba) (indicator_nonneg (fun _ _ => by positivity) _)
  by_cases m : z ∈ T.H; swap
  · simpa [stripOn_apply, e, onGroup_apply, m] using nn
  simp only [stripOn_apply, e, onGroup_apply, m, true_and, ite_true, mul_ite, mul_zero, ← Finset.sum_filter, ← Finset.sum_mul]
  generalize Z.pos z = t at *
  have iv {p : Nat.Primes} (k : t ∈ Ioo (ξ - Real.log p) (ξ - Real.log p + δ)) : t + Real.log p ∈ Icc ξ (ξ + δ) := ⟨by linarith [k.1], by linarith [k.2]⟩
  by_cases z : a t = 0
  · rw [Finset.filter_false_of_mem fun p m k => by linarith [up p t (iv k), ((hS p).1 m).2]]; simpa [z] using nn
  obtain ⟨t1, t2⟩ := sup t z
  obtain ⟨W, hW, w⟩ := short δ ⟨d, d'⟩ (ξ - t) (by linarith)
  replace hW p : p ∈ W ↔ p.1 % 4 = 1 ∧ t ∈ Ioo (ξ - Real.log p) (ξ - Real.log p + δ) :=
    (hW p).trans (and_congr_right' (by constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith))
  have eq : ∑ p ∈ S with t ∈ Ioo (ξ - Real.log (p : Nat.Primes)) (ξ - Real.log (p : Nat.Primes) + δ), (h p - δ) * (Real.log p / p) =
      ∑ p ∈ W, max (h p - δ) 0 * (Real.log p / p) :=
    Finset.sum_subset_zero_on_sdiff (fun p m => by rw [Finset.mem_filter, hS] at m; exact (hW p).2 ⟨m.1.1, m.2⟩)
      (fun p m => by
        rw [Finset.mem_sdiff, Finset.mem_filter, hS, hW] at m
        rw [max_eq_right (sub_nonpos.2 (not_lt.1 fun l => m.2 ⟨⟨m.1.1, l⟩, m.1.2⟩)), zero_mul])
      fun p m => by rw [Finset.mem_filter, hS] at m; rw [max_eq_left (sub_nonneg.2 m.1.2.le)]
  have ω : |(∑ p ∈ W, Real.log p / p) * (2 / δ) - 1| ≤ 2 * δ := by
    have := mul_le_mul_of_nonneg_right w (abs_nonneg (2 / δ))
    rw [← abs_mul, abs_of_pos (by positivity : 0 < 2 / δ)] at this
    convert this using 1; congr 1; all_goals field_simp
  have U : (∑ p ∈ W, max (h p - δ) 0 * (Real.log p / p)) * (2 / δ) ≤ a t * ((∑ p ∈ W, Real.log p / p) * (2 / δ)) := by
    rw [← mul_assoc, Finset.mul_sum]; gcongr with p m; exact max_le (by linarith [up p t (iv ((hW p).1 m).2)]) (mem t).1
  have D : (b t - δ) * ((∑ p ∈ W, Real.log p / p) * (2 / δ)) ≤ (∑ p ∈ W, max (h p - δ) 0 * (Real.log p / p)) * (2 / δ) := by
    rw [← mul_assoc, Finset.mul_sum]; gcongr with p m; exact le_max_of_le_left (by linarith [down p t (iv ((hW p).1 m).2)])
  have N : 0 ≤ (∑ p ∈ W, max (h p - δ) 0 * (Real.log p / p)) * (2 / δ) := by positivity
  rw [eq, indicator_of_mem (show t ∈ Ioo s (s + 1) from ⟨t1, by linarith⟩), Pi.sub_apply]
  generalize (∑ p ∈ W, max (h p - δ) 0 * (Real.log p / p)) * (2 / δ) = r at *
  generalize (∑ p ∈ W, Real.log p / p) * (2 / δ) = o at *
  obtain ⟨o1, o2⟩ := abs_le.1 ω
  obtain ⟨a0, a1⟩ := mem t
  clear * - o1 o2 a0 a1 U D N ba d
  refine abs_le.2 ⟨?_, by nlinarith⟩
  rcases le_total (b t) δ with l | l <;> nlinarith

namespace Probes
variable {T} {X : B.Crossing} (h : T.Probes X δ ξ ε)
include h

theorem mono (l : ε ≤ ε') : T.Probes X δ ξ ε' := { h with even := fun s b => (h.even s b).trans (by gcongr) }

theorem abs_deg_sub : |X.deg - Real.exp ξ * mass B.ψ| ≤ Real.exp ξ * ε := by
  simpa [meanOver_const X.mass_mem.1, Plane.Band.Crossing.deg, mass] using h.even (.const 1) (by simp)

theorem ne_zero {p} (m : p ∈ X.S) (d : 0 ≤ δ) : B.ψ (Z.real (ξ - Real.log p)) ≠ 0 := fun e =>
  (X.pos p m).not_ge (by simpa only [e, zero_mul] using h.depth_le p m _ (T.real_mem (ξ - Real.log p)) (by simp [Z.pos_real, d]))

theorem stepanov (d : δ ∈ Ioc 0 1) (f : P.Fin X.β) {N M : B.J} (n : Bdl N.1) (m : Bdl M.1) :
    mass B.ψ * (rk (N ⊔ M) - X.mean (X.span · N.1 M.1) - 2 * δ) ≤ ε + (B.w * (ht N.1 + ht M.1) + P.E X.β) / (Real.exp ξ * (δ * δ / 2)) := by
  have d0 := d.1
  have w := X.w_pos
  have μ := B.pos
  have s := mul_le_mul_of_nonneg_left (X.stepanov f n m) w.le
  have m0 : 0 ≤ X.mean (X.span · N.1 M.1) := X.mean_nonneg fun _ _ => X.span_nonneg ..
  have m1 : X.mean (X.span · N.1 M.1) ≤ 1 := X.mean_le zero_le_one fun _ => X.span_le_one _ _
  have e : X.deg * X.mean (fun p => 1 - X.span p N.1 M.1) = X.deg * (1 - X.mean (X.span · N.1 M.1)) :=
    mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun z => by rw [X.mean_sub, X.mean_const z])
  have r := sub_nonneg.2 (N ⊔ M).rk_le_one
  have c : comass X.β ≤ Real.exp ξ * (1 + 2 * δ) * (δ * δ / 2) := by
    have := le_of_abs_le (Real.abs_exp_sub_one_le (x := δ) (by rw [abs_of_pos d0]; exact d.2))
    rw [abs_of_pos d0] at this; grw [h.β_eq, (T.comass_stripOn d0.le d0.le).2, Real.exp_add]; gcongr; linarith
  have g : Real.exp ξ * (mass B.ψ - ε) ≤ X.deg := by linarith [(abs_le.1 h.abs_deg_sub).1]
  have e0 := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans h.abs_deg_sub) (Real.exp_pos ξ)
  have m2 := sub_nonneg.2 m1
  rw [Plane.Band.Crossing.len, mul_assoc, e, X.jetCorank_eq_mass_div, show mass X.β = δ * δ / 2 by rw [h.β_eq, T.mass_stripOn d0.le]] at s
  grw [c, ← g] at s
  have : (mass B.ψ - ε) * (1 - X.mean (X.span · N.1 M.1)) - (1 + 2 * δ) * mass B.ψ * (1 - rk (N ⊔ M)) ≤
      (B.w * (ht N.1 + ht M.1) + P.E X.β) / (Real.exp ξ * (δ * δ / 2)) := by
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ w.ne', mul_div_cancel₀ _ w.ne'] at s
    rw [le_div_iff₀ (by positivity)]; linarith
  linarith [mul_nonneg e0 m0, mul_nonneg (mul_pos d0 μ).le (rk_nonneg (N ⊔ M))]

end Probes
end FiniteCoverTheory.Cost.Target
