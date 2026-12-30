import Gln.GaussianModel.AllRanks.Chart.Admissible
import Gln.GaussianModel.AllRanks.Chart.ReductionTheory.QuadraticForms
import Gln.GaussianModel.AllRanks.Chain.SmoothedBall
import Gln.GaussianModel.AllRanks.TestFunctions.MultilinearExtension
import Gln.GaussianModel.AllRanks.TestFunctions.PartialIntegrals
import Gln.GaussianModel.Foundations.Hecke.LFunctions.Poisson
import Gln.GaussianModel.AllRanks.Limit.BoundedSums

noncomputable section

namespace Grand.Tube

open 𝔸 Matrix MeasureTheory Real Test
open Limit (Counted Bounded big)
open scoped SchwartzMap

variable {n : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

variable (ι) in
theorem exists_truncation (l K : ℕ) : ∃ C > 0, ∀ (ψ : Test ι ℝ) (ρ : ℝ), 1 ≤ ρ → ∃ (θ : Test ι ℝ) (β : Euc ι → ℝ), (∀ x, θ x = β (real x) * ψ x) ∧
    β 0 = 1 ∧ (∀ u, |β u| ≤ 1) ∧ (∀ u, β u ≠ 0 → ‖u‖ ≤ ρ) ∧ ρ ^ K * (ψ - θ).seminorm l ≤ C * ψ.seminorm (l + K) := by
  obtain ⟨f, one, le, sup⟩ : ∃ f : 𝓢(Euc ι, ℝ), (∀ u, ‖u‖ ≤ 2⁻¹ → f u = 1) ∧ (∀ u, |f u| ≤ 1) ∧ ∀ u, f u ≠ 0 → ‖u‖ ≤ 1 :=
    let b : ContDiffBump (0 : Euc ι) := ⟨2⁻¹, 1, by norm_num, by norm_num⟩
    ⟨b.hasCompactSupport.toSchwartzMap b.contDiff, fun _ h => b.one_of_mem_closedBall (mem_closedBall_zero_iff.2 h),
      fun _ => (abs_of_nonneg b.nonneg).trans_le b.le_one, fun _ n => (mem_ball_zero_iff.1 (b.support_eq.le n)).le⟩
  have := Schwartz.size_nonneg l f
  refine ⟨2 ^ l * (1 + Schwartz.size l f) * 2 ^ K, by positivity, fun ψ ρ o => ?_⟩
  have e (u : Euc ι) : ‖ρ⁻¹ • u‖ = ρ⁻¹ * ‖u‖ := norm_smul_of_nonneg (by positivity) u
  have d (f : 𝓢(Euc ι, ℝ)) (k : ℕ) : Schwartz.Bound k (fun _ => Schwartz.size k f) fun u => f (ρ⁻¹ • u) := by
    simpa using (Schwartz.decays f k).bound.scale (c := ρ⁻¹) le_rfl ((abs_of_pos (by positivity)).trans_le (inv_le_one_of_one_le₀ o))
  have t : IsTest fun x => f (ρ⁻¹ • real x) * ψ x := by
    refine HasLevel.isTest ⟨ψ.level_ne_zero, fun n => ψ.hasLevel.support (right_ne_zero_of_mul n), fun p q => by rw [p, ψ.hasLevel.periodic p q]⟩
      fun k => ⟨2 ^ k * Schwartz.size k f * ψ.seminorm k, fun y => ?_⟩
    simpa only [Schwartz.Decays, real_vec, mul_div, smul_eq_mul] using (d f k).smul (ψ.decays k y)
  refine ⟨⟨_, t⟩, fun u => f (ρ⁻¹ • u), fun _ => rfl, one _ (by simp), fun _ => le _, fun u n => (inv_mul_le_one₀ (by positivity)).1 ((e u).ge.trans (sup _ n)), ?_⟩
  refine (le_div_iff₀' (by positivity)).1 (Decays.le fun y => ?_)
  rw [show (fun u => (ψ - ⟨_, t⟩) (𝔸.vec u y)) = fun u => (1 + (-f) (ρ⁻¹ • u)) • ψ (𝔸.vec u y) by ext; simp; ring]
  have := ψ.seminorm_nonneg (l + K)
  refine (((Schwartz.Bound.const l (1 : ℝ)).add (d (-f) l)).smul (Schwartz.Bound.of_le (ψ.decays (l + K) y) (l.le_add_right K))).decays_on (by positivity) fun u m => ?_
  have r : 2⁻¹ ≤ ‖ρ⁻¹ • u‖ := by
    refine closure_minimal (t := {u : Euc ι | 2⁻¹ ≤ ‖ρ⁻¹ • u‖}) ?_ (isClosed_le continuous_const (by fun_prop)) m
    exact Function.support_subset_iff'.2 fun u h => by simp [one _ (le_of_not_ge h)]
  rw [e, le_inv_mul_iff₀ (by positivity)] at r
  rw [norm_one, Schwartz.size_neg, le_div_iff₀ (by positivity)]
  grw [show ρ ≤ 2 * (1 + ‖u‖) by linarith]
  exact le_of_eq (by rw [mul_pow, pow_add]; field_simp)

theorem poisson_gauss [DecidableEq ι] {M N : Matrix ι ι ℝ} (e : Nᵀ * M = 1) (x : ι → ℝ) :
    ∃ S, HasSum (fun k => exp (-π * quad (Mᵀ * M) (x + pt k))) S ∧ HasSum (fun m => cos (2 * π * (x ⬝ᵥ pt m)) * exp (-π * quad (Nᵀ * N) (pt m))) (|M.det| * S) := by
  have f := GaussianFoundations.HeckeCharacters₂.fast_gauss (0 : Unit → ι → ℂ) ∅
  have h := GaussianFoundations.HeckeCharacters₂.hat_gauss (0 : Unit → ι → ℂ) (s := ∅) (by simp)
  simp only [Finset.card_empty, pow_zero, one_mul] at h
  obtain ⟨S, a, b⟩ := f.poisson_matrix (h ▸ f) e x
  have g (A : Matrix ι ι ℝ) (v : ι → ℝ) : GaussianFoundations.HeckeCharacters₂.gauss (0 : Unit → ι → ℂ) ∅ (A *ᵥ v) = exp (-π * quad (Aᵀ * A) v) := by
    simp only [GaussianFoundations.HeckeCharacters₂.gauss, Finset.prod_empty, one_mul, quad_gram, sq]; rfl
  simp only [h, g, show GaussianFoundations.HeckeCharacters₂.pt = pt (ι := ι) from rfl] at a b
  refine ⟨S.re, by simpa only [Complex.ofReal_re] using Complex.hasSum_re a, ?_⟩
  simpa only [Complex.re_ofReal_mul, GaussianFoundations.HeckeCharacters₂.ec, Complex.exp_ofReal_mul_I_re, mul_comm (cos _), dotProduct_comm x] using Complex.hasSum_re b

theorem theta_cos_le {Q : Matrix ι ι ℝ} (p : Q.PosDef) {x : ι → ℝ} {t : ι → ℤ} {T : ℝ} (z : t ≠ 0) (h : ∀ k : ℤ, T * quad Q (pt t) ≤ (x ⬝ᵥ pt t + k) ^ 2) :
    ∑' m, cos (2 * π * (x ⬝ᵥ pt m)) * exp (-π * quad Q (pt m)) ≤ 2 ^ Fintype.card ι * exp (-π * T / 2) * ∑' m, exp (-π * quad Q (pt m)) := by
  classical
  obtain ⟨P, rfl⟩ := exists_gram p.posSemidef
  obtain ⟨M, e⟩ := (isUnit_of_mul_isUnit_left p.isUnit).exists_right_inv
  have sc (c : ℝ) (A : Matrix ι ι ℝ) (v : ι → ℝ) : quad ((c • A)ᵀ * (c • A)) v = c * (c * quad (Aᵀ * A) v) := by simp [quad_smul]
  have nn (A : Matrix ι ι ℝ) (v : ι → ℝ) : 0 ≤ π * quad (Aᵀ * A) v := mul_nonneg pi_pos.le (quad_gram A v ▸ dot_nonneg _)
  obtain ⟨S, a, b⟩ := poisson_gauss e x
  obtain ⟨S', c, d⟩ := poisson_gauss (M := (2⁻¹ : ℝ) • M) (N := (2 : ℝ) • P) (by simp [e]) x
  obtain ⟨_, -, s⟩ := poisson_gauss e 0
  simp only [zero_dotProduct, mul_zero, cos_zero, one_mul] at s
  have l : S ≤ exp (-π * T / 2) * S' := hasSum_le (fun k => by
    have i : (M *ᵥ (x + pt k)) ⬝ᵥ P *ᵥ pt t = x ⬝ᵥ pt t + (k ⬝ᵥ t : ℤ) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, e, one_mulVec, add_dotProduct]; simp [dotProduct]
    have := dot_sq_le_dot (M *ᵥ (x + pt k)) (P *ᵥ pt t)
    rw [i, ← quad_gram, ← quad_gram] at this
    have := mul_le_mul_of_nonneg_left (le_of_mul_le_mul_right ((h _).trans this) (quad_pos p (by simpa))) pi_pos.le
    rw [← exp_add, sc, exp_le_exp]; linarith [nn M (x + pt k)]) a (c.mul_left _)
  have m := hasSum_le (fun m => (mul_le_of_le_one_left (exp_pos _).le (cos_le_one _)).trans (by rw [sc, exp_le_exp]; linarith [nn P (pt m)])) d s.summable.hasSum
  grw [b.tsum_eq, l, ← m, det_smul, abs_mul, abs_pow, abs_inv, abs_two, _root_.inv_pow]
  exact le_of_eq (by field_simp)

variable (n) in
theorem exists_blur_le : ∃ l C, ∀ (ψ : Test (Fin n) ℂ) (q : Matrix (Fin n) (Fin n) ℝ) (T : ℝ), q.PosSemidef →
    (∀ ξ, transform ψ ξ ≠ 0 → T ≤ quad q (real ξ)) → ∀ u y, ‖∫ v, ψ (vec (u + v) y) ∂BallForms.gauss q‖ ≤ C * exp (-π * T) * ψ.gauge l := by
  obtain ⟨A, p, a⟩ := Test.integral_norm_le (Fin n) ℂ
  obtain ⟨l, B, -, b⟩ := gauge_transform_le (Fin n) ℂ (Fintype.card (Fin n) + 1)
  refine ⟨l, A * B, fun ψ q T s h u y => ?_⟩
  have i : ∫ ξ, ‖transform ψ ξ‖ ≤ A * (B * ψ.gauge l) := (a _).trans (mul_le_mul_of_nonneg_left ((le_gauge _ (Nat.le_succ _) le_rfl).trans (b ψ)) p.le)
  simp only [← ψ.inversion]
  generalize transform ψ = χ at h i
  rw [integral_integral_swap]
  · refine (norm_integral_le_of_norm_le (χ.integrable.norm.const_mul (exp (-π * T))) (.of_forall fun ξ => ?_)).trans ?_
    · obtain z | z := eq_or_ne (χ ξ) 0
      · simp [z]
      have e (v : Euc (Fin n)) : (psi (𝔸.vec (u + v) y ⬝ᵥ ξ) : ℂ) = psi (𝔸.vec u y ⬝ᵥ ξ) * Complex.exp (inner ℝ v ((2 * π) • real ξ) * Complex.I) := by
        simp only [psi_dotProduct, real_vec, finite_vec, inner_add_left, AddChar.map_add_eq_mul, Circle.coe_mul, fourierChar_apply, inner_smul_right]; ring
      simp only [e]
      rw [integral_smul_const, integral_const_mul, ← charFun_apply, BallForms.charFun_gauss s, norm_smul, norm_mul, Circle.norm_coe, one_mul,
        Complex.norm_of_nonneg (exp_pos _).le]
      exact mul_le_mul_of_nonneg_right (exp_le_exp.2 (mul_le_mul_of_nonpos_left (h ξ z) (by simp [pi_pos.le]))) (norm_nonneg _)
    · rw [integral_const_mul]; linear_combination exp (-π * T) * i
  · refine ((integrable_const (1 : ℝ)).mul_prod χ.integrable.norm).mono' (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun p => ?_)
    simp [Function.uncurry, Circle.norm_coe]

variable (ι κ) in
structure Tiles (ε : ℝ) where
  J : Type
  scale : J → ℝ
  fn : J → κ → 𝓢(Euc ι, ℝ)
  coeff : J → 𝓢(Euc (ι × κ), ℂ) → ℂ
  counted : Counted scale
  bounded : ∀ a l, Bounded scale fun j => Schwartz.size l (fn j a)
  norm_le : ∀ {j a u}, fn j a u ≠ 0 → ‖u‖ ≤ scale j
  near : ∀ {j a u v}, fn j a u ≠ 0 → fn j a v ≠ 0 → ‖u - v‖ ≤ ε
  decay : ∀ K : ℕ, ∃ l C, ∀ j Φ, big (scale j) ^ K * ‖coeff j Φ‖ ≤ C * Schwartz.size l Φ
  meets : ∀ {j Φ}, coeff j Φ ≠ 0 → ∃ X, Φ X ≠ 0 ∧ ∀ a, fn j a (.toLp 2 fun i => X (i, a)) ≠ 0
  sums : ∀ {M : ℕ} [NeZero M] {Ψ : Test (ι × κ) ℂ}, Ψ.level ∣ M → Sums (fun p : J × (ι × κ → ZMod (M ^ 2)) => coeff p.1 (Ψ.slice (cellPoint (M : ℚ)⁻¹ p.2)) •
    columns fun a => toComplex (cell (fn p.1 a) (cellPoint (M : ℚ)⁻¹ fun i => p.2 (i, a)) M)) M Ψ

namespace Tiles

variable (δ : ℝˣ)

def small (j : WaveIndex ι) : 𝓢(Euc ι, ℝ) := (dilate (idele δ 1) (modulatedWindow j)).slice 0

def large (Φ : 𝓢(Euc ι, ℂ)) : Test ι ℂ := dilate (idele δ⁻¹ 1) (cell Φ 0 1)

theorem small_apply (j : WaveIndex ι) (u) : small δ j u = modulatedWindow j (𝔸.vec (δ⁻¹.1 • u) 0) := by
  rw [small, slice_apply, dilate_apply, idele_inv, idele_smul, real_vec, finite_vec, smul_zero]

theorem large_apply (Φ : 𝓢(Euc ι, ℂ)) (x) : large δ Φ x = cell Φ 0 1 (𝔸.vec (δ.1 • real x) (finite x)) := by
  rw [large, dilate_apply, idele_inv, idele_smul]; simp

theorem level_large (Φ : 𝓢(Euc ι, ℂ)) : (large δ Φ).level = 1 :=
  Nat.dvd_one.1 ((level_dilate_dvd one_ne_zero (by simp) (by simp) _).trans (by simp))

variable (ι) in
theorem size_small (k : ℕ) : ∃ C > 0, ∀ j : WaveIndex ι, Schwartz.size k (small δ j) ≤ C * j.size ^ k := by
  obtain ⟨C, p, h⟩ := seminorm_wave_le_size_pow ι k
  refine ⟨(max 1 |(idele δ 1).1.1| * max 1 |(idele δ 1)⁻¹.1.1|) ^ k * C, by positivity, fun j => (size_le_seminorm ..).trans ((seminorm_dilate_le ..).trans ?_)⟩
  grw [h, mul_assoc]

theorem sums_cell (Φ : 𝓢(Euc (ι × κ), ℂ)) {M : ℕ} (n : M ≠ 0) {y} (m : y ∈ lattice (ι × κ) (M : ℚ)⁻¹) :
    Sums (fun j => Test.coeff j (large δ Φ) • columns fun a => toComplex (cell (small δ (j.part (·, a))) (fun i => y (i, a)) M)) M (cell Φ y M) := by
  have q : (M : ℚ) ≠ 0 := mod_cast n
  refine ⟨n, fun j => (level_smul_dvd ..).trans (level_columns_dvd fun a => (level_map_dvd ..).trans (level_cell_dvd _ (fun i => m (i, a)) dvd_rfl)), fun k => ?_, fun x => ?_⟩
  · obtain ⟨C, p, h⟩ := size_small ι δ k
    refine (((large δ Φ).summable_coeff (k * Fintype.card κ)).mul_left ((2 ^ k * C) ^ Fintype.card κ)).of_nonneg_of_le (fun _ => seminorm_nonneg ..) fun j => ?_
    rw [seminorm_smul]
    refine (mul_le_mul_of_nonneg_left ((seminorm_columns_le ..).trans (Finset.prod_le_prod₀ (g := fun _ => 2 ^ k * (C * j.size ^ k))
      (fun _ _ => mul_nonneg (by positivity) (seminorm_nonneg ..)) fun a _ => ?_)) (norm_nonneg _)).trans_eq (by rw [Finset.prod_const, Finset.card_univ]; ring)
    have := (j.part (·, a)).one_le_size
    grw [toComplex, seminorm_map_le, Complex.ofRealCLM_norm, one_mul, seminorm_cell_le, h, j.size_part_le (Prod.mk_left_injective a)]
  simp only [Test.smul_apply, columns_apply, toComplex_apply]
  by_cases c : finite x - y ∈ lattice (ι × κ) M
  · have := (large δ Φ).sums_complex.hasSum (𝔸.vec (δ⁻¹.1 • real x) 0)
    rw [large_apply, cell_of_mem _ one_ne_zero (by simp), real_vec, real_vec, smul_smul, δ.mul_inv, one_smul, ← cell_of_mem Φ q c] at this
    refine this.congr_fun fun j => ?_
    simp only [Test.smul_apply, toComplex_apply, wave_eq_columns, columns_apply, Complex.ofReal_prod]
    refine congrArg _ (Finset.prod_congr rfl fun a _ => congrArg _ ?_)
    exact (cell_of_mem (x := fun i => x (i, a)) _ q fun i => c (i, a)).trans (small_apply ..)
  · obtain ⟨a, h⟩ : ∃ a, finite (fun i => x (i, a)) - (fun i => y (i, a)) ∉ lattice ι M := not_forall.1 fun h => c fun p => h p.2 p.1
    rw [cell_of_notMem _ c]
    exact hasSum_zero.congr_fun fun j => by rw [Finset.prod_eq_zero (Finset.mem_univ a) (by rw [cell_of_notMem _ h, Complex.ofReal_zero]), smul_zero]

end Tiles

variable (ι κ) in
open Tiles (small large small_apply large_apply level_large) in
theorem nonempty_tiles {ε : ℝ} (h : 0 < ε) : Nonempty (Tiles ι κ ε) := by
  obtain ⟨δ, p, d⟩ : ∃ δ : ℝˣ, 0 < δ.1 ∧ δ.1 * Fintype.card ι ≤ min ε 1 :=
    have ⟨δ, p, l⟩ := exists_pos_mul_lt (lt_min h one_pos) (Fintype.card ι)
    ⟨.mk0 δ p.ne', p, (mul_comm ..).trans_le l.le⟩
  have box {u : Euc ι} {r : ℝ} (o : 0 ≤ r) (b : ∀ i, |δ⁻¹.1 * u i| ≤ r) : ‖u‖ ≤ min ε 1 * r := by
    grw [← d, norm_le_sum_abs, Finset.sum_le_sum (g := fun _ => δ.1 * r) fun i _ => by simpa [abs_of_pos p, inv_mul_le_iff₀ p] using b i]
    exact le_of_eq (by simp; ring)
  have near {j : WaveIndex ι} {u} (n : small δ j u ≠ 0) (i : ι) : |δ⁻¹.1 * u i - j.1 i / 2| ≤ 2⁻¹ :=
    (mem_Zhat_and_abs_lt_of_wave_ne_zero (x := 𝔸.vec (δ⁻¹.1 • u) 0) ((small_apply ..).symm.trans_ne n) i).2.le
  have sw (j : WaveIndex (ι × κ)) : j.size ≤ j.weight :=
    have ⟨N, n, _, l⟩ := j.exists_fits
    (le_mul_of_one_le_left (zero_le_one.trans j.one_le_size) (Nat.one_le_cast.2 n.bot_lt)).trans l
  have wb (j : WaveIndex (ι × κ)) : j.weight ≤ big j.weight := le_max_of_le_right (le_abs_self _)
  refine ⟨WaveIndex (ι × κ), WaveIndex.weight, fun j a => small δ (j.part (·, a)), fun j Φ => coeff j (large δ Φ), ⟨1, ?_⟩, fun a l => ?_, fun {j a u} n => ?_,
    fun {j a u v} m n => ?_, fun K => ?_, fun {j Φ} n => ?_, fun {M _ Ψ} l => ?_⟩
  · simp only [pow_one]
    exact (WaveIndex.summable_weight _).of_nonneg_of_le (fun j => inv_nonneg.2 (zero_le_two.trans (Limit.two_le_big _))) fun j => inv_anti₀ (one_pos.trans_le j.one_le_weight) (wb j)
  · obtain ⟨C, p, h⟩ := Tiles.size_small ι δ l
    have (j : WaveIndex (ι × κ)) : ‖Schwartz.size l (small δ (j.part (·, a)))‖ ≤ C * big j.weight ^ l := by
      have := (j.part (·, a)).one_le_size
      grw [norm_of_nonneg (Schwartz.size_nonneg ..), h, ((j.size_part_le (Prod.mk_left_injective a)).trans (sw j)).trans (wb j)]
    obtain ⟨c, b⟩ := pow_unbounded_of_one_lt C one_lt_two
    refine ⟨c + l, fun j => (this j).trans ?_⟩
    have t := Limit.two_le_big j.weight
    rw [pow_add]; gcongr; exact b.le.trans (by gcongr)
  · have o := zero_le_one.trans j.one_le_weight
    refine (box o fun i => ?_).trans (mul_le_of_le_one_left o (min_le_right ..))
    have b : |(j.1 (i, a) : ℝ)| ≤ _ := PiLp.norm_apply_le (real (rat j.1)) (i, a)
    have c : 1 + ‖real (rat j.1)‖ ≤ j.size := le_mul_of_one_le_right (by positivity) (by simp)
    have e : |δ⁻¹.1 * u i - j.1 (i, a) / 2| ≤ 2⁻¹ := near n i
    rw [abs_le] at b e ⊢
    constructor <;> linarith [b.1, b.2, e.1, e.2, sw j]
  · refine (box zero_le_one fun i => ?_).trans (by simp)
    have a := abs_le.1 (near m i)
    have b := abs_le.1 (near n i)
    rw [PiLp.sub_apply, abs_le]
    constructor <;> linarith [a.1, a.2, b.1, b.2]
  · obtain ⟨l, C, p, h⟩ := coeff_le (ι × κ) ℂ K
    obtain ⟨A, a⟩ : ∃ A, ∀ Φ : 𝓢(Euc (ι × κ), ℂ), (large δ Φ).seminorm l ≤ A * Schwartz.size l Φ :=
      ⟨_, fun Φ => (seminorm_dilate_le (idele δ⁻¹ 1) _ l).trans (mul_le_mul_of_nonneg_left (seminorm_cell_le ..) (by positivity))⟩
    refine ⟨l, 2 ^ K * (C * A), fun j Φ => ?_⟩
    have o := j.one_le_weight
    have := Limit.two_le_big j.weight
    grw [show big j.weight ≤ 2 * j.weight from max_le (by linarith) (abs_le.2 ⟨by linarith, by linarith⟩), mul_pow, mul_assoc, h, Test.gauge, level_large, a]
    simp [mul_assoc]
  · obtain ⟨x, a, b⟩ := exists_of_coeff n
    have m : finite x ∈ lattice (ι × κ) 1 := by simpa [level_large] using (large δ Φ).hasLevel.support b
    rw [((modulatedWindow j).hasLevel.mono (fits_of_coeff n).level_dvd (by simp)).periodic (x := x) (y := 𝔸.vec (real x) 0) rfl (by simpa [level_large]),
      wave_eq_columns, columns_apply, Finset.prod_ne_zero_iff] at a
    rw [large_apply, cell_of_mem _ one_ne_zero (by simpa)] at b
    refine ⟨δ.1 • real x, b, fun c => ne_of_eq_of_ne ((small_apply ..).trans (congrArg _ ?_)) (a c (by simp))⟩
    ext1; simp
  · classical
    have := Sums.prod (NeZero.ne M) fun t : ι × κ → ZMod (M ^ 2) => Tiles.sums_cell δ (Ψ.slice (cellPoint (M : ℚ)⁻¹ t)) (NeZero.ne M) (cellPoint_mem t)
    rwa [sum_cells l] at this

end Grand.Tube
