import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.NewtonPotential.KahlerIdentity
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.NewtonPotential.SmoothingIdeal

noncomputable section

namespace FormsAsCovers.Infinity.Newton

open Finset

variable {n : ℕ}

def tilt (e : Bool) (a b : Fin n → Coef n) : FormOperator n := wedgeOp e (Sum.elim a 0) * contractOp e (Sum.elim 0 b)

lemma wedgeOp_sq (e) (h : Period n → Coef n) : wedgeOp e h * wedgeOp e h = 0 := sq_of_ac (ac_wedgeOp e e h h)
lemma contractOp_sq (e) (h : Period n → Coef n) : contractOp e h * contractOp e h = 0 := sq_of_ac (ac_contractOp e e h h)

lemma tilt_eq (e) (a b : Fin n → Coef n) : tilt e a b = -(contractOp e (Sum.elim 0 b) * wedgeOp e (Sum.elim a 0)) :=
  eq_neg_of_add_eq_zero_left ((ac_wedgeOp_contractOp e e _ _).trans (by simp [mul_bar_zero]))

lemma tilt_sq (e) (a b : Fin n → Coef n) : tilt e a b * tilt e a b = 0 := by
  nth_rw 2 [tilt_eq]; rw [tilt, mul_neg, mul_assoc, ← mul_assoc (contractOp _ _), contractOp_sq]; simp

def shear (e : Bool) (a b : Fin n → Coef n) : (FormOperator n)ˣ :=
  ⟨1 + tilt e a b, 1 - tilt e a b, by simp [add_mul, mul_sub, tilt_sq], by simp [mul_add, sub_mul, tilt_sq]⟩

def dualP (i : Fin n) : Coef n := reciprocalLengthCoef ^ 2 * (pC i).bar true

def timesG (s : Fin n → Coef n) (k : Fin n) : Coef n := ∑ j, s j * gC j k

def gaugeOf (e : Bool) : (FormOperator n)ˣ := shear e βC (timesG dualP) * shear e dualP (timesG fun j => βC j - yC * dualP j)

def gauge : (FormOperator n)ˣ := gaugeOf false * gaugeOf true

lemma dualP_mem_invariants (i : Fin n) : dualP i ∈ invs n := mul_mem (pow_mem isBase_reciprocalLengthCoef.mem 2) (bar_mem _ (isBase_pCoord i).mem)

lemma wedgeOp_inl_mem (e) {a : Fin n → Coef n} (h : ∀ i, a i ∈ invs n) : wedgeOp e (Sum.elim a 0) ∈ ops n :=
  wedgeOp_mem e (Sum.elim a 0) (by simp [h]) fun x _ b => by cases b <;> simp [coframe_inl]

lemma contractOp_timesG_mem (e) {s : Fin n → Coef n} (h : ∀ i, s i ∈ invs n) :
    contractOp e (Sum.elim 0 (timesG s)) ∈ ops n :=
  contractOp_mem e (Sum.elim 0 s) (by simp [h]) fun x _ b => by cases b <;> simp [dualFrame, timesG]

def unipotents (n : ℕ) : Submonoid (FormOperator n)ˣ where
  carrier := {U | (U.1 ∈ ops n ∧ U⁻¹.1 ∈ ops n) ∧ Near U.1 1 ∧ Near U⁻¹.1 1}
  one_mem' := ⟨⟨one_mem _, one_mem _⟩, .refl one_raises, .refl one_raises⟩
  mul_mem' a b := ⟨⟨mul_mem a.1.1 b.1.1, mul_mem b.1.2 a.1.2⟩, a.2.1.mul b.2.1, b.2.2.mul a.2.2⟩

lemma gauge_mem : gauge ∈ unipotents n := by
  have s (e) {a s : Fin n → Coef n} (h : ∀ i, a i ∈ invs n) (k : ∀ i, s i ∈ invs n) :
      shear e a (timesG s) ∈ unipotents n := by
    have m : tilt e a (timesG s) ∈ ops n := mul_mem (wedgeOp_inl_mem e h) (contractOp_timesG_mem e k)
    have r : tilt e a (timesG s) ∈ raises n 1 := raises_mul (wedgeOp_raises e a) (contractOp_raises e _)
    exact ⟨⟨add_mem (one_mem _) m, sub_mem (one_mem _) m⟩, ⟨one_raises, by simpa [shear]⟩, one_raises, by simpa [shear]⟩
  have g (e) : gaugeOf e ∈ unipotents n := mul_mem (s e βC_mem dualP_mem_invariants)
    (s e dualP_mem_invariants fun j => sub_mem (βC_mem j) (mul_mem isBase_yCoord.mem (dualP_mem_invariants j)))
  exact mul_mem (g _) (g _)

lemma lefschetz_mem : lefschetz ∈ ops n := sum_mem fun a _ =>
  mul_mem (contractOp_timesG_mem _ fun j => (isBase_ellCoef a j).mem) (contractOp_timesG_mem _ fun j => (isBase_ellCoef a j).mem)

def green (n : ℕ) : Kernel n (ℝ × Flat n) := (exists_green n).choose

def K₀ (R : ℝ) : FormOperator n := (R : ℂ) ^ 2 • (gauge.1 * (lefschetz * conv (green n) R) * gauge⁻¹.1)

def P (R : ℝ) : FormOperator n := (1 - hat (K₀ R)) ^ (2 * n + 1)

def K (R : ℝ) : FormOperator n := K₀ R * ∑ i ∈ range (2 * n + 1), (1 - hat (K₀ R)) ^ i

def S (R : ℝ) : FormOperator n := P R * K (2 * R) - K R * P (2 * R)

def Z (j : ℕ) : FormOperator n := P (2 ^ j) + d₁ * d₂ * ∑ i ∈ range j, S (2 ^ i)

lemma hat_mul {A C : FormOperator n} (a : Commute d₁ C) (b : Commute d₂ C) : hat (A * C) = hat A * C ∧ hat (C * A) = C * hat A := by
  have a (W) : d₁ (C W) = C (d₁ W) := congr($a.eq W)
  have b (W) : d₂ (C W) = C (d₂ W) := congr($b.eq W)
  constructor <;> exact LinearMap.ext fun W => by simp [hat, a, b]

variable (R : ℝ)

theorem d₁_P : Commute d₁ (P R : FormOperator n) := ((Commute.one_right _).sub_right (d₁_hat _)).pow_right _
theorem d₂_P : Commute d₂ (P R : FormOperator n) := ((Commute.one_right _).sub_right (d₂_hat _)).pow_right _

theorem hat_K : hat (K R) = (1 - P R : FormOperator n) := by
  rw [K, (hat_mul (.sum_right _ _ _ fun _ _ => ((Commute.one_right _).sub_right (d₁_hat _)).pow_right _)
    (.sum_right _ _ _ fun _ _ => ((Commute.one_right _).sub_right (d₂_hat _)).pow_right _)).1, P, ← mul_neg_geom_sum,
    sub_sub_cancel]

lemma hat_sub (A B : FormOperator n) : hat (A - B) = hat A - hat B := by unfold hat; noncomm_ring

theorem hat_S : hat (S R) = (P R - P (2 * R) : FormOperator n) := by
  rw [S, hat_sub, (hat_mul (d₁_P R) (d₂_P R)).2, (hat_mul (d₁_P _) (d₂_P _)).1, hat_K, hat_K]; noncomm_ring

theorem Z_succ (j : ℕ) : Z (j + 1) - Z j = (d₁ * S (2 ^ j) * d₂ + (S (2 ^ j) * d₂ - d₂ * S (2 ^ j)) * d₁ : FormOperator n) := by
  rw [Z, Z, sum_range_succ, pow_succ', show P (2 * 2 ^ j) = (P (2 ^ j) - hat (S (2 ^ j)) : FormOperator n) by rw [hat_S]; abel, hat]
  noncomm_ring

theorem d₁_Z (j : ℕ) : d₁ * Z j = (P (2 ^ j) * d₁ : FormOperator n) := by
  simp only [Z, mul_add, ← mul_assoc, d₁_d₁, zero_mul, add_zero, (d₁_P _).eq]

theorem d₂_Z (j : ℕ) : d₂ * Z j = (P (2 ^ j) * d₂ : FormOperator n) := by
  simp only [Z, mul_add, ← mul_assoc, d₂_d₁, neg_mul, (d₂_P _).eq]; rw [mul_assoc d₁, d₂_d₂]; simp

lemma K₀_mild : K₀ ∈ mild n := by
  convert mul_mem (pow_mem (IsMild.radius (n := n)).mem 2) (mul_mem (mul_mem (IsMild.op gauge_mem.1.1).mem
    (mul_mem (IsMild.op lefschetz_mem).mem (IsMild.conv (green n)).mem)) (IsMild.op gauge_mem.1.2).mem) using 1
  ext1 R; simp only [K₀, Pi.mul_apply, Pi.pow_apply, smul_pow, one_pow, smul_mul_assoc, one_mul]

lemma step_mild : (fun R => 1 - hat (K₀ R)) ∈ mild n := by
  have a := (IsMild.op (d₁_mem (n := n))).mem; have b := (IsMild.op (d₂_mem (n := n))).mem; have k := K₀_mild (n := n)
  exact sub_mem (one_mem _) (sub_mem (add_mem (sub_mem (mul_mem (mul_mem a b) k) (mul_mem (mul_mem a k) b))
    (mul_mem (mul_mem b k) a)) (mul_mem (mul_mem k b) a))

lemma K_mild : K ∈ mild n := by
  convert mul_mem K₀_mild (sum_mem (t := range (2 * n + 1)) fun i _ => pow_mem (step_mild (n := n)) i) using 1
  ext1 R; simp [K]

lemma exists_step : ∃ φ : Bump n, φ.kernel.IsRound ∧ ∫ v, φ v = 1 ∧ ∀ R, 1 - hat (K₀ R) - mollify φ R ∈ raises n 1 := by
  obtain ⟨φ, _, r, o, e⟩ := (exists_green n).choose_spec
  refine ⟨φ, r, o, fun R => ?_⟩
  have l : lefschetz * conv (green n) R ∈ raises n 0 := raises_mul (i := 0)
    (sum_mem fun a _ => raises_mul (contractOp_raises _ _) (contractOp_raises _ _)) (conv_raises _ R)
  have g := (gauge_mem.2.1.mul (.refl l)).mul (gauge_mem (n := n)).2.2
  rw [one_mul, mul_one] at g
  have k := neg_mem ((kahler (green n) R g).smul ((R : ℂ) ^ 2)).2
  have s (c : ℂ) (A : FormOperator n) : hat (c • A) = c • hat A := LinearMap.ext fun W => by simp [hat, smul_sub]
  rw [smul_neg, show (R : ℂ) ^ 2 • (conv (green n) R * lap) = _ from e R, ← s, neg_sub, neg_sub, sub_right_comm] at k
  exact k

theorem P_smoothing : P ∈ smoothing n := by
  obtain ⟨φ, _, _, r⟩ := exists_step (n := n)
  have a := step_mild (n := n)
  have b := sub_mem a (show mollify φ ∈ mild n from (IsMild.conv _).mem)
  have k (A : ℝ → FormOperator n) (a : A ∈ mild n) (b : A - mollify φ ∈ mild n) (m : ℕ) : A ^ m - (A - mollify φ) ^ m ∈ smoothing n := by
    induction m with
    | zero => simp
    | succ m i =>
      convert add_mem (smoothing_mul b i).2 (smoothing_mul (pow_mem a m) (mollify_mem φ)).1 using 1
      simp only [pow_succ, sub_mul, mul_sub]; abel
  convert k _ a b (2 * n + 1) using 1
  ext1 R; simp only [Pi.sub_apply, Pi.pow_apply, pow_of_raises (r R), sub_zero, P]

theorem S_smoothing : S ∈ smoothing n :=
  sub_mem (smoothing_mul (mild_dilate K_mild 2) P_smoothing).2
    (smoothing_mul K_mild (smoothing_dilate P_smoothing two_ne_zero)).1

def made (n : ℕ) : Subalgebra ℂ (FormOperator n) := Algebra.adjoin ℂ {B | B = d₁ * d₂ ∨ ∃ R, B = K₀ R ∨ B = hat (K₀ R)}

lemma step_made : 1 - hat (K₀ R) ∈ made n := sub_mem (one_mem _) (Algebra.subset_adjoin (.inr ⟨R, .inr rfl⟩))
lemma d_one_mul_d_two_mem_generated : d₁ * d₂ ∈ made n := Algebra.subset_adjoin (.inl rfl)
lemma P_made : P R ∈ made n := pow_mem (step_made R) _
lemma K_made : K R ∈ made n :=
  mul_mem (Algebra.subset_adjoin (.inr ⟨R, .inl rfl⟩)) (sum_mem fun _ _ => pow_mem (step_made R) _)
lemma S_made : S R ∈ made n := sub_mem (mul_mem (P_made _) (K_made _)) (mul_mem (K_made _) (P_made _))
lemma Z_made (j : ℕ) : Z j ∈ made n := add_mem (P_made _) (mul_mem d_one_mul_d_two_mem_generated (sum_mem fun _ _ => S_made _))

lemma made_keeps {M : Submodule ℂ (Forms n)} (d : ∀ W ∈ M, d₁ (d₂ W) ∈ M) (k : ∀ R, ∀ W ∈ M, K₀ R W ∈ M)
    (h : ∀ R, ∀ W ∈ M, hat (K₀ R) W ∈ M) {B : FormOperator n} (b : B ∈ made n) : ∀ W ∈ M, B W ∈ M := by
  induction b using Algebra.adjoin_induction with
  | algebraMap c => exact fun _ => M.smul_mem c
  | add A B _ _ a b => exact fun W w => add_mem (a W w) (b W w)
  | mul A B _ _ a b => exact fun W w => a _ (b W w)
  | mem B b => obtain rfl | ⟨R, rfl | rfl⟩ := b; exacts [d, k R, h R]

end FormsAsCovers.Infinity.Newton
