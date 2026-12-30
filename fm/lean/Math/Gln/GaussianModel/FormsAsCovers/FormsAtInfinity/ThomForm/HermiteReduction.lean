import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.CompactSupportLimits
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.Atlas

namespace FormsAsCovers.Infinity.Thom

open Finset Matrix Filter
open Newton hiding mul_apply
open Polar (complex congruence)

variable {n : ℕ}

abbrev Integral (n : ℕ) := Matrix (Fin n) (Fin n) GaussianInt

theorem exists_round (z : ℂ) : ∃ a : GaussianInt, ‖z - a‖ ≤ 3 / 4 := by
  refine ⟨⟨round z.re, round z.im⟩, le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) ?_⟩
  have a := abs_le.1 (abs_sub_round z.re); have b := abs_le.1 (abs_sub_round z.im)
  rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith

theorem exists_first {h : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (z : h.det ≠ 0) :
    ∃ γ : Integral (n + 1), IsUnit γ.det ∧ ∀ δ : Integral (n + 1), IsUnit δ.det → ∀ i, ‖(complex γ * h) 0‖ < 5 / 4 * ‖(complex δ * h) i‖ := by
  let S := {r | ∃ δ : Integral (n + 1), IsUnit δ.det ∧ ∃ i, ‖(complex δ * h) i‖ = r}
  obtain ⟨K, p, k⟩ := (LinearMap.toContinuousLinearMap (vecMulLinear h⁻¹)).bound
  have l : K⁻¹ ∈ lowerBounds S := by
    rintro _ ⟨δ, u, i, rfl⟩
    obtain ⟨j, e⟩ := not_forall.1 fun e => u.ne_zero (det_eq_zero_of_row_eq_zero i e)
    refine (inv_le_iff_one_le_mul₀' p).2 (le_trans (le_trans ?_ (norm_le_pi_norm _ j)) (k _))
    change 1 ≤ ‖(complex δ * h * h⁻¹) i j‖
    rw [mul_nonsing_inv_cancel_right _ _ z.isUnit, ← Complex.one_le_normSq_iff]
    exact le_of_le_of_eq (by exact_mod_cast GaussianInt.norm_pos.2 e) (GaussianInt.intCast_real_norm (δ i j))
  have ne : S.Nonempty := ⟨_, 1, by simp, 0, rfl⟩
  obtain ⟨_, ⟨γ, u, i, rfl⟩, m⟩ := exists_lt_of_csInf_lt (b := 5 / 4 * sInf S) ne (by linarith [le_csInf ne l, inv_pos.2 p])
  exact ⟨γ.submatrix (Equiv.swap 0 i) id, det_permute _ γ ▸ ((Units.isUnit _).map (Int.castRingHom _)).mul u, fun δ v j =>
    lt_of_eq_of_lt (congrArg norm (by ext; simp [mul_apply])) (m.trans_le (by grw [csInf_le ⟨_, l⟩ (show _ ∈ S from ⟨δ, v, j, rfl⟩)]))⟩

theorem hermite (n) : ∃ C : ℝ, ∀ h : Matrix (Fin n) (Fin n) ℂ, h.det ≠ 0 →
    ∃ γ : Integral n, IsUnit γ.det ∧ ∏ i, ‖(complex γ * h) i‖ ≤ C * ‖(complex γ * h).det‖ := by
  have unit {n} {γ : Matrix (Fin n) (Fin n) GaussianInt} (u : IsUnit γ.det) : (complex γ).det ≠ 0 := GaussianInt.toComplex.map_det γ ▸ (u.map GaussianInt.toComplex).ne_zero
  induction n with
  | zero => exact ⟨1, fun _ _ => ⟨1, by simp⟩⟩
  | succ n ih =>
    obtain ⟨C, ih⟩ := ih
    refine ⟨16 ^ n * C, fun g z => ?_⟩
    obtain ⟨γ, u, first⟩ := exists_first z
    replace z : (complex γ * g).det ≠ 0 := det_mul _ g ▸ mul_ne_zero (unit u) z
    replace first (δ : Integral (n + 1)) (v : IsUnit δ.det) := first (δ * γ) (det_mul δ γ ▸ v.mul u)
    suffices ∃ δ : Integral (n + 1), IsUnit δ.det ∧ ∏ i, ‖(complex (δ * γ) * g) i‖ ≤ 16 ^ n * C * ‖(complex (δ * γ) * g).det‖ from
      this.elim fun δ v => ⟨_, det_mul δ γ ▸ v.1.mul u, v.2⟩
    simp only [map_mul, mul_assoc] at first ⊢
    generalize complex γ * g = h at *
    obtain ⟨k, -, top⟩ := exists_mem_eq_sup univ univ_nonempty fun k => ‖h 0 k‖₊
    replace top : ‖h 0‖ = ‖h 0 k‖ := congrArg NNReal.toReal top
    have p : h 0 k ≠ 0 := fun e => z (det_eq_zero_of_row_eq_zero 0 (congrFun (norm_eq_zero.1 (by simpa [e] using top))))
    let cut (h : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : Matrix (Fin n) (Fin n) ℂ := of fun i j => h i.succ (k.succAbove j) - h i.succ k / h 0 k * h 0 (k.succAbove j)
    have vol (h : Matrix _ _ ℂ) (p : h 0 k ≠ 0) : ‖h.det‖ = ‖h 0 k‖ * ‖(cut h).det‖ := by
      rw [det_eq_of_forall_row_eq_smul_add_const (A := h) (B := of (Fin.cons (h 0) fun i j => h i.succ j - h i.succ k / h 0 k * h 0 j))
        (Fin.cons 0 fun i => h i.succ k / h 0 k) 0 rfl (Fin.cases (by simp) (by simp)), det_succ_column _ k, Fin.sum_univ_succ]
      simp [p]; rfl
    obtain ⟨δ, v, small⟩ := ih (cut h) fun e => z (by simpa [e] using vol h p)
    choose a near using fun i => exists_round (∑ j, δ i j * (h j.succ k / h 0 k))
    let Δ : Matrix (Fin (n + 1)) (Fin (n + 1)) GaussianInt := of (Fin.cons (Fin.cons 1 0) fun i => Fin.cons (-a i) (δ i))
    have w : IsUnit Δ.det := by rw [det_succ_row_zero]; simpa [Δ, Fin.sum_univ_succ] using! v
    have r₀ : (complex Δ * h) 0 = h 0 := by ext; simp [Δ, mul_apply, Fin.sum_univ_succ]
    have r (i : Fin n) (j) : (complex Δ * h) i.succ j = -a i * h 0 j + ∑ l, δ i l * h l.succ j := by simp [Δ, mul_apply, Fin.sum_univ_succ]
    have e : cut (complex Δ * h) = complex δ * cut h := by
      ext i j; simp only [cut, of_apply, r, r₀]; simp [mul_apply, mul_sub, div_eq_mul_inv, ← mul_assoc, ← sum_mul]; field_simp; ring
    replace near (i : Fin n) : ‖(complex Δ * h) i.succ k / h 0 k‖ ≤ 3 / 4 := (congrArg norm (by
      simp only [r, ← mul_div_assoc, ← sum_div]; field_simp; ring)).trans_le (near i)
    refine ⟨Δ, w, ?_⟩
    replace first := first Δ w
    rw [← e] at small
    generalize complex Δ * h = c at *
    rw [← r₀] at first near top p
    have row (i : Fin n) : ‖c i.succ‖ ≤ 16 * ‖cut c i‖ := by
      have : ‖c i.succ - (c i.succ k / c 0 k) • c 0‖ ≤ ‖cut c i‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
        (k.succAboveCases (by simp [p]) (norm_le_pi_norm (cut c i)))
      have t := norm_sub_norm_le (c i.succ) ((c i.succ k / c 0 k) • c 0)
      rw [norm_smul] at t; nlinarith [near i, first i.succ, norm_nonneg (c 0)]
    grw [Fin.prod_univ_succ, show ∏ i : Fin n, ‖c i.succ‖ ≤ ∏ i, 16 * ‖cut c i‖ by gcongr; exact row _, prod_mul_distrib, small, vol c p, top]
    simp; linarith

theorem exists_cosets (n) {N : ℕ} (z : N ≠ 0) : ∃ S : Set (Matrix (Fin n) (Fin n) GaussianInt), S.Finite ∧ (∀ ρ ∈ S, IsUnit ρ.det) ∧
    ∀ δ : Integral n, IsUnit δ.det → ∃ ρ ∈ S, ∃ γ ∈ congruence n N, complex δ * γ.1 = complex ρ := by
  have : NeZero N := ⟨z⟩
  let U := {δ : Matrix (Fin n) (Fin n) GaussianInt // IsUnit δ.det}
  let key (δ : U) : (ZMod 3 × ZMod 3) × (Fin n → Fin n → ZMod N × ZMod N) := ((δ.1.det.re, δ.1.det.im), fun i j => ((δ.1 i j).re, (δ.1 i j).im))
  refine ⟨.range fun k => (Set.rangeSplitting key k).1, Set.finite_range _, by rintro _ ⟨k, rfl⟩; exact (Set.rangeSplitting key k).2, fun δ u => ⟨_, ⟨⟨_, ⟨δ, u⟩, rfl⟩, rfl⟩, ?_⟩⟩
  have e := Set.apply_rangeSplitting key ⟨_, ⟨δ, u⟩, rfl⟩
  dsimp only; generalize Set.rangeSplitting key _ = ρ at e
  simp only [key, Prod.ext_iff, funext_iff, ZMod.intCast_eq_intCast_iff_dvd_sub] at e
  have b {a : GaussianInt} (u : IsUnit a) : a.re ^ 2 ≤ 1 ∧ a.im ^ 2 ≤ 1 := by
    have := (Zsqrtd.norm_eq_one_iff' (by simp) a).2 u
    rw [Zsqrtd.norm_def] at this; constructor <;> nlinarith [sq_nonneg a.re, sq_nonneg a.im]
  have d : ρ.1.det = δ.det := by
    have p := b u; have q := b ρ.2; have := e.1
    simp only [sq_le_one_iff_abs_le_one, abs_le] at p q; ext <;> omega
  choose A a using fun i j => (Zsqrtd.intCast_dvd N (δ i j - ρ.1 i j)).2 (e.2 i j)
  have k : δ * (1 + N • -(δ⁻¹ * of A)) = ρ := by
    rw [mul_add, mul_smul_comm, mul_neg, mul_nonsing_inv_cancel_left _ _ u, mul_one]
    exact Matrix.ext fun i j => by have := a i j; simp at this ⊢; linear_combination this
  refine ⟨⟨complex (1 + N • -(δ⁻¹ * of A)), Polar.det_complex.2 (u.mul_left_cancel (by rw [← det_mul, k, d, mul_one]))⟩, ⟨_, rfl⟩, ?_⟩
  exact (map_mul complex ..).symm.trans (congrArg complex k)

theorem reduces_congruence [NeZero n] {N a : ℕ} {ht : Capelli.Mat n → ℝ} (z : N ≠ 0) (p : ∀ g, 0 ≤ ht g)
    (h : ∀ ξ : Fin n → GaussianInt, ξ ≠ 0 → ∀ M, ∀ᶠ C in atTop, ∀ x ∈ dom n, size x ≤ M →
      ht x.1 ≤ C * min 1 ‖(fun i => (ξ i : ℂ)) ᵥ* (of x.1)⁻¹‖ ^ (n * n * a)) : Reduces (congruence n N) ht a := fun M => by
  obtain ⟨K, red⟩ := hermite n
  obtain ⟨S, fin, unit, cos⟩ := exists_cosets n z
  obtain ⟨C, ⟨C1, CM, CK⟩, l⟩ := (((eventually_ge_atTop (1 : ℝ)).and ((eventually_ge_atTop M).and (eventually_ge_atTop K))).and
    (fin.eventually_all.2 fun ρ m => (eventually_ge_atTop ‖(complex ρ).det‖).and (eventually_all.2 fun i =>
      (h (ρ i) (fun e => (unit ρ m).ne_zero (det_eq_zero_of_row_eq_zero i (congrFun e))) M).and
        (eventually_all.2 fun j => eventually_ge_atTop ‖(complex ρ)⁻¹ i j‖)))).exists
  refine ⟨C * (C * n.factorial * (n * C ^ 4) ^ n) ^ a, fun x hx s => ?_⟩
  obtain ⟨δ, u, prod⟩ := red (of x.1)⁻¹ (isUnit_nonsing_inv_det _ (Ne.isUnit hx.2)).ne_zero
  obtain ⟨ρ, m, γ, i, e⟩ := cos δ u
  rw [← rightAt_inv γ, ← mul_assoc, e] at prod
  refine ⟨γ, i, ?_⟩
  rw [← rightAt_mem γ] at hx; rw [← size_right γ] at s
  generalize rightAt γ x = y at *
  obtain ⟨dρ, l⟩ := l ρ m
  have v : IsUnit (complex ρ).det := GaussianInt.toComplex.map_det ρ ▸ (unit ρ m).map GaussianInt.toComplex
  have w := isUnit_nonsing_inv_det _ (Ne.isUnit hx.2)
  obtain ⟨d₁, d₂⟩ : ‖(of y.1).det‖ ≤ C ∧ ‖(of y.1).det‖⁻¹ ≤ C := by
    constructor <;> exact le_trans (sub_nonneg.1 (by unfold size detAt; ring_nf; positivity)) (s.trans CM)
  obtain ⟨k, least⟩ := Finite.exists_min fun i => ‖(complex ρ * (of y.1)⁻¹) i‖
  obtain ⟨t, ht'⟩ : ∃ t, min 1 ‖(complex ρ * (of y.1)⁻¹) k‖ = t := ⟨_, rfl⟩
  have t0 : 0 < t := ht' ▸ lt_min one_pos (norm_pos_iff.2 fun e => (v.mul w).ne_zero ((det_mul ..).symm.trans (det_eq_zero_of_row_eq_zero k (congrFun e))))
  have t1 : t ≤ 1 := ht' ▸ min_le_left ..
  have row (i) : ‖(complex ρ * (of y.1)⁻¹) i‖ ≤ C ^ 3 / t ^ n := by
    rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ (prod.trans (by grw [CK, det_mul, norm_mul, dρ, det_nonsing_inv, Ring.inverse_eq_inv, norm_inv, d₂]; linarith))
    grw [← mul_prod_erase _ _ (mem_univ i), pow_le_pow_of_le_one t0.le t1 (show #(univ.erase i) ≤ n by simp), ← prod_const]
    gcongr with j; exact ht' ▸ (min_le_right ..).trans (least j)
  obtain ⟨B, b⟩ : ∃ B, n * C ^ 4 / t ^ n = B := ⟨_, rfl⟩
  have n1 : (1 : ℝ) ≤ n := by simpa using NeZero.one_le
  have B1 : 1 ≤ B := by rw [← b, one_le_div (by positivity)]; grw [t1, ← n1, ← C1]; simp
  have inv (i j) : ‖(of y.1)⁻¹ i j‖ ≤ B := by
    rw [← nonsing_inv_mul_cancel_left _ (of y.1)⁻¹ v, mul_apply]
    exact (norm_sum_le_of_le _ fun k _ => norm_mul_le_of_le ((l i).2 k) ((norm_le_pi_norm _ j).trans (row k))).trans_eq (by simp [← b]; ring)
  have big : B ≤ C * (n.factorial * B ^ n) := by grw [← C1, ← Nat.one_le_cast.2 n.factorial_pos, ← le_self_pow₀ B1 (NeZero.ne n)]; simp
  refine ⟨_, B1.trans big, (pi_norm_le_iff_of_nonempty _).2 fun i => (pi_norm_le_iff_of_nonempty _).2 fun j => ?_, fun i j => (inv i j).trans big, ?_⟩
  · rw [← of_apply y.1, ← nonsing_inv_nonsing_inv (of y.1) (Ne.isUnit hx.2), Matrix.inv_def, Matrix.smul_apply, adjugate_apply]
    refine norm_mul_le_of_le (by simpa using d₁) ?_
    simpa using! det_le (abv := IsAbsoluteValue.toAbsoluteValue (norm : ℂ → ℝ)) (A := (of y.1)⁻¹.updateRow j (Pi.single i 1)) (x := B) fun a b => by
      change ‖(_ : ℂ)‖ ≤ B; rw [updateRow_apply, Pi.single_apply]; split_ifs <;> simp [inv, B1, zero_le_one.trans B1]
  · grw [show ht y.1 ≤ C * t ^ (n * n * a) from ht' ▸ (l k).1 y hx s, ← b]
    simp only [mul_pow, div_pow, ← pow_mul]; exact le_of_eq (by field_simp)

end FormsAsCovers.Infinity.Thom
