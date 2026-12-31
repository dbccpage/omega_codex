import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.ThetaFunction.Basic

namespace Abc.ThetaFunction

open Complex Matrix Topology Filter

variable {n : Type} [Fintype n] [DecidableEq n] {Ω : Matrix n n ℂ}

theorem expPiI_add (s t : ℂ) : expPiI (s + t) = expPiI s * expPiI t := by
  unfold expPiI; rw [mul_add, exp_add]

theorem expPiI_zero : expPiI 0 = 1 := by simp [expPiI]

theorem expPiI_ne_zero (t : ℂ) : expPiI t ≠ 0 := exp_ne_zero _

theorem expPiI_intCast (N : ℤ) : expPiI N = (-1 : ℂ) ^ N := by
  unfold expPiI; rw [mul_comm, exp_int_mul, exp_pi_mul_I]

theorem expPiI_two_mul_intCast (N : ℤ) : expPiI (2 * N) = 1 := by
  unfold expPiI
  rw [← exp_int_mul_two_pi_mul_I N]; congr 1; ring

theorem expPiI_sum {α : Type} (s : Finset α) (t : α → ℂ) :
    expPiI (∑ i ∈ s, t i) = ∏ i ∈ s, expPiI (t i) := by
  unfold expPiI; rw [Finset.mul_sum, exp_sum]

theorem norm_expPiI (t : ℂ) : ‖expPiI t‖ = Real.exp (-(Real.pi * t.im)) := by
  unfold expPiI; rw [norm_exp]; congr 1; simp

theorem differentiable_expPiI : Differentiable ℂ expPiI := by
  unfold expPiI; fun_prop

omit [Fintype n] [DecidableEq n] in
theorem complexOfReal_add (a b : n → ℝ) :
    complexOfReal (a + b) = complexOfReal a + complexOfReal b := by
  funext i; simp [complexOfReal]

omit [Fintype n] [DecidableEq n] in
theorem complexOfReal_neg (a : n → ℝ) : complexOfReal (-a) = -complexOfReal a := by
  funext i; simp [complexOfReal]

omit [Fintype n] [DecidableEq n] in
theorem complexOfReal_smul (c : ℝ) (a : n → ℝ) :
    complexOfReal (c • a) = (c : ℂ) • complexOfReal a := by
  funext i; simp [complexOfReal]

omit [DecidableEq n] in
theorem complexOfReal_dotProduct (a b : n → ℝ) :
    complexOfReal a ⬝ᵥ complexOfReal b = ((a ⬝ᵥ b : ℝ) : ℂ) := by
  simp [complexOfReal, dotProduct]

omit [DecidableEq n] in
theorem periodMap_add (a b : RealVector n) :
    periodPoint Ω (a + b) = periodPoint Ω a + periodPoint Ω b := by
  simp only [periodPoint, Prod.fst_add, Prod.snd_add, complexOfReal_add, mulVec_add]; abel

omit [DecidableEq n] in
theorem periodMap_neg (a : RealVector n) : periodPoint Ω (-a) = -periodPoint Ω a := by
  simp only [periodPoint, Prod.fst_neg, Prod.snd_neg, complexOfReal_neg, mulVec_neg]; abel

omit [DecidableEq n] in
theorem periodMap_smul (c : ℝ) (a : RealVector n) :
    periodPoint Ω (c • a) = (c : ℂ) • periodPoint Ω a := by
  simp only [periodPoint, Prod.smul_fst, Prod.smul_snd, complexOfReal_smul, mulVec_smul, smul_add]

omit [DecidableEq n] in
theorem dotProduct_mulVec_comm_of_isSymm (h : Ω.IsSymm) (x y : n → ℂ) :
    x ⬝ᵥ Ω *ᵥ y = y ⬝ᵥ Ω *ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, h.eq, dotProduct_comm]

omit [DecidableEq n] in
theorem dotProduct_periodMap_swap (h : Ω.IsSymm) (a b : RealVector n) :
    complexOfReal a.1 ⬝ᵥ periodPoint Ω b = complexOfReal b.1 ⬝ᵥ periodPoint Ω a + realSymplectic a
      b := by
  simp only [periodPoint, dotProduct_add, realSymplectic, complexOfReal_dotProduct]
  rw [dotProduct_mulVec_comm_of_isSymm h (complexOfReal a.1), dotProduct_comm b.1 a.2]
  push_cast; ring

omit [DecidableEq n] in
theorem realSymplectic_swap (a b : RealVector n) : realSymplectic b a = -realSymplectic a b := by
  simp only [realSymplectic]; rw [dotProduct_comm b.1, dotProduct_comm b.2]; ring

omit [DecidableEq n] in
theorem realSymplectic_add_left (a b c : RealVector n) :
    realSymplectic (a + b) c = realSymplectic a c + realSymplectic b c := by
  simp only [realSymplectic, Prod.fst_add, Prod.snd_add, add_dotProduct]; ring

omit [DecidableEq n] in
theorem realSymplectic_add_right (a b c : RealVector n) :
    realSymplectic a (b + c) = realSymplectic a b + realSymplectic a c := by
  simp only [realSymplectic, Prod.fst_add, Prod.snd_add, dotProduct_add]; ring

omit [DecidableEq n] in
theorem realSymplectic_smul_left (c : ℝ) (a b : RealVector n) :
    realSymplectic (c • a) b = c * realSymplectic a b := by
  simp only [realSymplectic, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem realSymplectic_smul_right (c : ℝ) (a b : RealVector n) :
    realSymplectic a (c • b) = c * realSymplectic a b := by
  simp only [realSymplectic, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem realSymplectic_latticeVector (l l' : (n → ℤ) × (n → ℤ)) :
    realSymplectic (latticeVector l) (latticeVector l') =
      ((l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 : ℤ) : ℝ) := by
  simp [realSymplectic, latticeVector, dotProduct]

omit [DecidableEq n] in
theorem im_complexOfReal_dotProduct (x : n → ℝ) (z : n → ℂ) :
    (complexOfReal x ⬝ᵥ z).im = x ⬝ᵥ fun i => (z i).im := by
  simp [complexOfReal, dotProduct]

omit [DecidableEq n] in
theorem im_mulVec_complexOfReal (x : n → ℝ) :
    (fun i => ((Ω *ᵥ complexOfReal x) i).im) = Ω.map im *ᵥ x := by
  funext i; simp [complexOfReal, mulVec, dotProduct]

omit [DecidableEq n] in
theorem riemannTheta_add_period (h : Ω.IsSymm) (z : n → ℂ) (l : (n → ℤ) × (n → ℤ)) :
    riemannTheta Ω (z + periodPoint Ω (latticeVector l)) =
      expPiI (-(complexOfReal (latticeVector l).1 ⬝ᵥ
        (Ω *ᵥ complexOfReal (latticeVector l).1 + 2 • z))) * riemannTheta Ω z := by
  unfold riemannTheta
  conv_rhs => rw [← (Equiv.addRight l.1).tsum_eq]
  rw [← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [← expPiI_add]
  have e1 : (fun i => (((Equiv.addRight l.1) m i : ℤ) : ℂ)) =
      (fun i => (m i : ℂ)) + complexOfReal (latticeVector l).1 := by
    funext i; simp [complexOfReal, latticeVector]
  have e2 : (fun i => (m i : ℂ)) ⬝ᵥ complexOfReal (latticeVector l).2 = ((m ⬝ᵥ l.2 : ℤ) : ℂ) := by
    simp [complexOfReal, latticeVector, dotProduct]
  rw [e1]
  have e3 : (fun i => (m i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i =>
    (m i : ℂ)) + 2 • (z + periodPoint Ω (latticeVector l))) =
      (-(complexOfReal (latticeVector l).1 ⬝ᵥ (Ω *ᵥ complexOfReal (latticeVector l).1 + 2 • z)) +
      ((fun i => (m i : ℂ)) + complexOfReal (latticeVector l).1) ⬝ᵥ
        (Ω *ᵥ ((fun i => (m i : ℂ)) + complexOfReal (latticeVector l).1) + 2 • z)) + 2 *
          ((m ⬝ᵥ l.2 : ℤ) : ℂ) := by
    rw [← e2]
    simp only [periodPoint, two_smul, mulVec_add, dotProduct_add, add_dotProduct]
    rw [dotProduct_mulVec_comm_of_isSymm h (complexOfReal (latticeVector l).1) (fun i => (m i : ℂ))]
    ring
  rw [e3, expPiI_add, expPiI_two_mul_intCast, mul_one]

omit [DecidableEq n] in
theorem riemannTheta_neg (z : n → ℂ) : riemannTheta Ω (-z) = riemannTheta Ω z := by
  unfold riemannTheta
  rw [← (Equiv.neg (n → ℤ)).tsum_eq]
  refine tsum_congr fun m => ?_
  have e1 : (fun i => (((Equiv.neg (n → ℤ)) m i : ℤ) : ℂ)) = -(fun i => (m i : ℂ)) := by
    funext i; simp
  rw [e1]
  congr 1
  simp only [two_smul, mulVec_neg, dotProduct_add, neg_dotProduct, dotProduct_neg, neg_neg]

theorem summable_exp_neg_sum_abs : Summable fun l : n → ℤ => Real.exp (-∑ i, |(l i : ℝ)|) := by
  have h1 : Summable fun k : ℤ => Real.exp (-|(k : ℝ)|) := by
    apply Summable.of_nat_of_neg <;> simpa using Real.summable_exp_neg_nat
  refine summable_of_sum_le (c := ∏ _i : n, ∑' k : ℤ, Real.exp (-|(k : ℝ)|))
    (fun l => (Real.exp_pos _).le) fun s => ?_
  set t : Finset ℤ := s.biUnion fun l => Finset.univ.image l with ht
  have hs : s ⊆ Fintype.piFinset fun _ : n => t := by
    intro l hl
    rw [Fintype.mem_piFinset]
    intro i
    exact Finset.mem_biUnion.2 ⟨l, hl, Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩⟩
  calc ∑ l ∈ s, Real.exp (-∑ i, |(l i : ℝ)|)
      ≤ ∑ l ∈ Fintype.piFinset fun _ : n => t, Real.exp (-∑ i, |(l i : ℝ)|) :=
        Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => (Real.exp_pos _).le
    _ = ∏ _i : n, ∑ k ∈ t, Real.exp (-|(k : ℝ)|) := by
        rw [Finset.prod_univ_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.sum_neg_distrib, Real.exp_sum]
    _ ≤ _ := by
        refine Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
          fun _ _ => h1.sum_le_tsum _ fun _ _ => (Real.exp_pos _).le

omit [DecidableEq n] in
theorem exists_mul_sq_sum_abs_le_of_posDef {Y : Matrix n n ℝ} (h : Y.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : n → ℝ, c * (∑ i, |x i|) ^ 2 ≤ x ⬝ᵥ Y *ᵥ x := by
  have hc : Continuous fun x : n → ℝ => x ⬝ᵥ Y *ᵥ x := by
    simp only [dotProduct, mulVec]; fun_prop
  obtain ⟨c, c0, hc⟩ := (isCompact_sphere (0 : n → ℝ) 1).exists_forall_le' (a := 0)
    hc.continuousOn fun x hx => by
      have : x ≠ 0 := by rintro rfl; simp at hx
      simpa using h.dotProduct_mulVec_pos this
  set N : ℝ := Fintype.card n + 1 with hN
  have N0 : 0 < N := by positivity
  refine ⟨c / N ^ 2, by positivity, fun x => ?_⟩
  by_cases hx : x = 0
  · subst hx; simp
  have r0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h1 := hc (‖x‖⁻¹ • x) (by simp [norm_smul, r0.ne'])
  simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at h1
  have h2 : c * ‖x‖ ^ 2 ≤ x ⬝ᵥ Y *ᵥ x := by
    have := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖x‖)
    refine this.trans (le_of_eq ?_)
    field_simp
  have h3 : ∑ i, |x i| ≤ N * ‖x‖ := by
    calc ∑ i, |x i| ≤ ∑ _i : n, ‖x‖ := Finset.sum_le_sum fun i _ => norm_le_pi_norm x i
      _ = Fintype.card n * ‖x‖ := by simp
      _ ≤ _ := by rw [hN]; nlinarith
  have h4 : (∑ i, |x i|) ^ 2 ≤ (N * ‖x‖) ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) h3 2
  calc c / N ^ 2 * (∑ i, |x i|) ^ 2 ≤ c / N ^ 2 * (N * ‖x‖) ^ 2 :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = c * ‖x‖ ^ 2 := by field_simp
    _ ≤ _ := h2

omit [DecidableEq n] in
theorem abs_dotProduct_le_mul_sum_abs (x y : n → ℝ) {R : ℝ} (h : ∀ i, |y i| ≤ R) :
    |x ⬝ᵥ y| ≤ R * ∑ i, |x i| := by
  unfold dotProduct
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (h i) (abs_nonneg _)

omit [DecidableEq n] in
theorem norm_thetaTerm_le {Y : Matrix n n ℝ} {c R : ℝ} (c0 : 0 < c)
    (hY : ∀ x : n → ℝ, 2 * c * (∑ i, |x i|) ^ 2 ≤ x ⬝ᵥ Y *ᵥ x)
    (hΩ : ∀ i j, |(Ω i j).im - Y i j| ≤ c) {z : n → ℂ} (hz : ∀ i, |(z i).im| ≤ R) (l : n → ℤ) :
    ‖expPiI ((fun i => (l i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i => (l i : ℂ)) + 2 • z))‖ ≤
      Real.exp (Real.pi * ((2 * R + 1) ^ 2 / (4 * c))) * Real.exp (-∑ i, |(l i : ℝ)|) := by
  set x : n → ℝ := fun i => l i with hx
  have e : (fun i => (l i : ℂ)) = complexOfReal x := by funext i; simp [complexOfReal, hx]
  rw [e, norm_expPiI, ← Real.exp_add, Real.exp_le_exp]
  change _ ≤ _ + -∑ i, |x i|
  set s := ∑ i, |x i| with hs
  have s0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have e2 : (complexOfReal x ⬝ᵥ (Ω *ᵥ complexOfReal x + 2 • z)).im =
      x ⬝ᵥ Y *ᵥ x + x ⬝ᵥ (Ω.map im - Y) *ᵥ x + 2 * x ⬝ᵥ fun i => (z i).im := by
    rw [two_smul, dotProduct_add, dotProduct_add, add_im, add_im, im_complexOfReal_dotProduct,
      im_complexOfReal_dotProduct,
      im_mulVec_complexOfReal, sub_mulVec, dotProduct_sub]
    ring
  have h1 := hY x
  have h2 : |x ⬝ᵥ (Ω.map im - Y) *ᵥ x| ≤ c * s * s := by
    refine abs_dotProduct_le_mul_sum_abs _ _ fun i => ?_
    change |(Ω.map im - Y) i ⬝ᵥ x| ≤ _
    rw [dotProduct_comm]
    exact abs_dotProduct_le_mul_sum_abs _ _ fun j => by simpa using hΩ i j
  have h3 : |x ⬝ᵥ fun i => (z i).im| ≤ R * s := abs_dotProduct_le_mul_sum_abs _ _ hz
  have h4 : s - (2 * R + 1) ^ 2 / (4 * c) ≤ c * s ^ 2 - 2 * R * s := by
    have : 0 ≤ (2 * c * s - (2 * R + 1)) ^ 2 / (4 * c) := by positivity
    have e : (2 * c * s - (2 * R + 1)) ^ 2 / (4 * c) =
      c * s ^ 2 - (2 * R + 1) * s + (2 * R + 1) ^ 2 / (4 * c) := by field_simp; ring
    rw [e] at this; linarith
  have h5 : s - (2 * R + 1) ^ 2 / (4 * c) ≤
    (complexOfReal x ⬝ᵥ (Ω *ᵥ complexOfReal x + 2 • z)).im := by
    rw [e2]
    have := (abs_le.1 h2).1
    have := (abs_le.1 h3).1
    rw [← hs] at h1
    nlinarith
  have hp : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have := mul_le_mul_of_nonneg_left h5 Real.pi_pos.le
  nlinarith

end Abc.ThetaFunction

namespace Abc.ThetaFunction

open Matrix MvPolynomial
section
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {r : ℕ} {e : ℚ →
    k} {θ : RatVector n → k}

def ratSymplecticBilin (n : Type) [Fintype n] : RatVector n →ₗ[ℚ] RatVector n →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ ratSymplectic
  (fun a b c => by simp only [ratSymplectic, Prod.fst_add, Prod.snd_add, add_dotProduct]; ring)
  (fun s a b => by
    simp only [ratSymplectic, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]; ring)
  (fun a b c => by simp only [ratSymplectic, Prod.fst_add, Prod.snd_add, dotProduct_add]; ring)
  fun s a b => by
    simp only [ratSymplectic, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem symplecticForm_eq_bilinear (a b : RatVector n) :
    ratSymplectic a b = ratSymplecticBilin n a b := rfl

omit [DecidableEq n] in
theorem symplecticBilinear_swap (a b : RatVector n) :
    ratSymplecticBilin n a b = -ratSymplecticBilin n b a := by
  simp only [← symplecticForm_eq_bilinear, ratSymplectic, dotProduct_comm a.1,
    dotProduct_comm a.2]; ring

def ofIntVector (z : (n → ℤ) × (n → ℤ)) : RatVector n := (fun i => z.1 i, fun i => z.2 i)

omit [Fintype n] [DecidableEq n] in
theorem mem_integralLattice_iff_exists_intVector {l : RatVector n} :
    l ∈ integralLattice n ↔ ∃ z, l = ofIntVector z := by
  simp only [integralLattice, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ, true_imp_iff,
    AddSubgroup.mem_zmultiples_iff, zsmul_one]
  constructor
  · rintro ⟨h1, h2⟩
    choose a ha using h1
    choose b hb using h2
    exact ⟨(a, b), Prod.ext (funext fun i => (ha i).symm) (funext fun i => (hb i).symm)⟩
  · rintro ⟨z, rfl⟩
    exact ⟨fun i => ⟨_, rfl⟩, fun i => ⟨_, rfl⟩⟩

omit [Fintype n] [DecidableEq n] in
theorem nsmul_characteristic_eq_intVector {m : ℕ} (hm : m ≠ 0) (b : LevelIndex n m) :
    m • ratCharacteristic b = ofIntVector (fun i => b.1 i, fun i => b.2 i) := by
  have : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  ext i <;> simp [ratCharacteristic, ofIntVector] <;> field_simp

omit [Fintype n] [DecidableEq n] in
theorem level_nsmul_characteristic_mem {m : ℕ} (hm : m ≠ 0) (b : LevelIndex n m) :
    m • ratCharacteristic b ∈ integralLattice n :=
  mem_integralLattice_iff_exists_intVector.2 ⟨_, nsmul_characteristic_eq_intVector hm b⟩

omit [Fintype n] [DecidableEq n] in
theorem sq_nsmul_mem_integralLattice {a : RatVector n} (h : r • a ∈ integralLattice n) :
    r ^ 2 • a ∈ integralLattice n := by
  rw [sq, mul_smul]
  exact nsmul_mem h r

omit [Fintype n] [DecidableEq n] in
theorem exists_characteristic_eq_emod {m : ℕ} (hm : m ≠ 0) {z : (n → ℤ) × (n → ℤ)} {β : RatVector n}
    (h : m • β = ofIntVector z) :
    ∃ b : LevelIndex n m, β - ratCharacteristic b ∈ integralLattice n ∧ ∀ i,
      ((b.1 i : ℕ) : ℤ) = z.1 i % m ∧
      ((b.2 i : ℕ) : ℤ) = z.2 i % m := by
  have m0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have m1 : (0 : ℤ) < m := by omega
  let f : ℤ → Fin m := fun a => ⟨(a % m).toNat, by have := Int.emod_lt_of_pos a m1; omega⟩
  have hf : ∀ a, ((f a : ℕ) : ℤ) = a % m := fun a => Int.toNat_of_nonneg (Int.emod_nonneg _ m1.ne')
  have k : ∀ (a : ℤ) (x : ℚ), m * x = a → x - ((f a : ℕ) : ℚ) / m = (a / m : ℤ) := fun a x h => by
    have := congrArg (Int.cast : ℤ → ℚ) ((congrArg (· + m * (a / m)) (hf a)).trans
      (Int.emod_add_mul_ediv a m))
    push_cast at this
    field_simp
    linear_combination h - this
  refine ⟨(fun i => f (z.1 i), fun i => f (z.2 i)), mem_integralLattice_iff_exists_intVector.2
    ⟨(fun i => z.1 i / m, fun i => z.2 i / m), ?_⟩, fun i => ⟨hf _, hf _⟩⟩
  ext i
  · exact k _ _ (by simpa [ofIntVector] using congrFun (congrArg Prod.fst h) i)
  · exact k _ _ (by simpa [ofIntVector] using congrFun (congrArg Prod.snd h) i)

def ratTranslate (e : ℚ → k) (θ : RatVector n → k) (A β : RatVector n) : k :=
  e (ratSymplectic β A) * θ (A + β)

variable (h : IsThetaValues r e θ)
include h

theorem character_zero : e 0 = 1 := by
  have := h.add 1 0
  rw [add_zero, h.one] at this
  linear_combination this

theorem character_ne_zero (t : ℚ) : e t ≠ 0 :=
  left_ne_zero_of_mul_eq_one ((h.add t (-t)).symm.trans (by rw [add_neg_cancel, character_zero h]))

theorem prod_character_eq_character_sum {J : Type} (s : Finset J) (f : J → ℚ) :
    ∏ j ∈ s, e (f j) = e (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [character_zero h]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, h.add, ih]

theorem character_two_mul_intCast (z : ℤ) : e (2 * z) = 1 := by
  have h2 : e 2 = 1 := by rw [← one_add_one_eq_two, h.add, h.one]; ring
  induction z with
  | zero => simp [character_zero h]
  | succ i ih =>
    rw [Int.cast_add, Int.cast_one, mul_add, mul_one, h.add, ih, h2, mul_one]
  | pred i ih =>
    have := h.add (2 * ((-i - 1 : ℤ) : ℚ)) 2
    rw [h2, mul_one, show 2 * ((-i - 1 : ℤ) : ℚ) + 2 = 2 * ((-i : ℤ) : ℚ) by
      push_cast; ring] at this
    rw [← this, ih]

theorem translate_neg_neg (A β : RatVector n) :
    ratTranslate e θ (-A) (-β) = ratTranslate e θ A β := by
  rw [ratTranslate, ratTranslate, ← neg_add, h.even, symplecticForm_eq_bilinear,
    symplecticForm_eq_bilinear]
  simp

theorem translate_at_zero (β : RatVector n) : ratTranslate e θ 0 β = θ β := by
  rw [ratTranslate, symplecticForm_eq_bilinear, map_zero, character_zero h, zero_add, one_mul]

theorem exists_translate_eq_mul_of_sub_mem {β β' : RatVector n} (hl : β - β' ∈ integralLattice n) :
    ∃ u, u ≠ 0 ∧ ∀ A, ratTranslate e θ A β = u * ratTranslate e θ A β' := by
  obtain ⟨l, rfl⟩ : ∃ l, β = β' + l := ⟨β - β', by abel⟩
  rw [add_sub_cancel_left] at hl
  refine ⟨e (l.1 ⬝ᵥ l.2 + ratSymplectic β' l), character_ne_zero h _, fun A => ?_⟩
  rw [ratTranslate, ratTranslate, ← add_assoc, h.per _ l hl, ← mul_assoc, ← mul_assoc, ← h.add,
    ← h.add]
  simp only [symplecticForm_eq_bilinear, map_add, LinearMap.add_apply, symplecticBilinear_swap l A]
  congr 2
  ring

theorem exists_riemann_relation_translate (hr : r ≠ 0) (h₀ : (r : k) ≠ 0) {J : Type} [Fintype J]
    (hJ : Fintype.card J = 2 * r)
    (β : J → RatVector n) (h₁ : ∀ j, r ^ 2 • β j ∈ integralLattice n) (h₂ : r • ∑ j,
      β j ∈ integralLattice n) :
    ∃ (κ : LevelIndex n r → k) (ι : LevelIndex n r → J → LevelIndex n (r ^ 2)),
      ∀ (A : J → RatVector n) (B : RatVector n),
      ∑ j, A j = r • B → ∏ j, ratTranslate e θ (A j) (β j) = ∑ b, κ b * ∏ j,
        ratTranslate e θ (A j - B) (ratCharacteristic (ι b j)) := by
  have r0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hr
  obtain ⟨c, hc⟩ := h.riemannTheta₂
  obtain ⟨δ, hδ⟩ : ∃ δ, ∑ j, β j = r • δ := ⟨(r : ℚ)⁻¹ • ∑ j, β j, by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ r0]⟩
  have : ∀ (b : LevelIndex n r) j, ∃ i : LevelIndex n (r ^ 2), ∃ u, ∀ A,
      ratTranslate e θ A (β j - δ + ratCharacteristic b) = u * ratTranslate e θ A
        (ratCharacteristic i) := fun b j => by
    obtain ⟨z, hz⟩ :=
      mem_integralLattice_iff_exists_intVector.1
      (show r ^ 2 • (β j - δ + ratCharacteristic b) ∈ integralLattice n by
      rw [smul_add, smul_sub]
      exact add_mem (sub_mem (h₁ j) (by
        rwa [sq, mul_smul,
          ← hδ])) (sq_nsmul_mem_integralLattice (level_nsmul_characteristic_mem hr b)))
    obtain ⟨i, h1, -⟩ := exists_characteristic_eq_emod (pow_ne_zero 2 hr) hz
    obtain ⟨u, -, hu⟩ := exists_translate_eq_mul_of_sub_mem h h1
    exact ⟨i, u, hu⟩
  choose ι u hu using this
  refine ⟨fun b => ((r : k) ^ Fintype.card n)⁻¹ * e (c b - ratSymplectic (ratCharacteristic b)
    (r • δ)) * ∏ j, u b j, ι,
    fun A B hA => ?_⟩
  let q := (Fintype.equivFinOfCardEq hJ).symm
  have s1 : ∀ (A : J → RatVector n) B, ∑ j, A j = r • B → ∑ j, (A j - B) = -(r • B) :=
    fun A B h => by
    rw [Finset.sum_sub_distrib, h, Finset.sum_const, Finset.card_univ, hJ]
    module
  have s2 : ∑ j, (A j - B + (β j - δ)) = -(r • (B + δ)) := by
    rw [Finset.sum_add_distrib, s1 A B hA, s1 β δ hδ]
    module
  have e1 := hc fun i => A (q i) - B + (β (q i) - δ)
  rw [q.sum_comp fun j => A j - B + (β j - δ), s2] at e1
  rw [q.prod_comp fun j => θ (A j - B + (β j - δ) - (r : ℚ)⁻¹ • -(r • (B + δ)))] at e1
  simp only [fun b => q.prod_comp fun j =>
    θ (A j - B + (β j - δ) + ratCharacteristic (m := r) b)] at e1
  have e2 : ∀ j, A j - B + (β j - δ) - (r : ℚ)⁻¹ • -(r • (B + δ)) = A j + β j := fun j => by
    rw [smul_neg, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ r0]
    abel
  simp only [e2] at e1
  simp only [ratTranslate, Finset.prod_mul_distrib, prod_character_eq_character_sum h]
  rw [← (inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ h₀)).2 e1.symm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have e3 := Finset.prod_congr (rfl : (Finset.univ : Finset J) = _) fun j _ => hu b j (A j - B)
  simp only [ratTranslate, Finset.prod_mul_distrib, prod_character_eq_character_sum h,
    ← add_assoc] at e3
  simp only [add_sub_assoc'] at e3 ⊢
  rw [mul_assoc _ (∏ j, u b j), ← e3]
  have e4 : ∑ j, ratSymplectic (β j) (A j) + (c b + ratSymplectic (ratCharacteristic b)
    (-(r • (B + δ)))) =
      c b - ratSymplectic (ratCharacteristic b) (r • δ) + ∑ j,
        ratSymplectic (β j - δ + ratCharacteristic b) (A j - B) := by
    simp only [symplecticForm_eq_bilinear, map_add, map_sub, LinearMap.add_apply,
      LinearMap.sub_apply,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← map_sum, ← LinearMap.sum_apply, hA, hδ,
      map_neg, map_nsmul, LinearMap.smul_apply, Finset.sum_const, Finset.card_univ, hJ]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  rw [mul_left_comm, ← mul_assoc (e _), ← h.add, e4, h.add]
  ring

end

end Abc.ThetaFunction
