import Gln.AutomorphicForms.GeneralLinear.NumberFields.EllipticCurves.Modularity.SchurIrreducibilityAndPoles
open NumberField Filter Matrix RamanujanSelberg Finset
open scoped Classical
noncomputable section
namespace GeneralLinearForms.Reciprocity.Curve
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Link GeneralLinearForms.Local ArithmeticRepresentations₂ GaussianFoundations.SlidingFunctions.Systems
open GaussianFoundations.EllipticCurves (IsGood HasType symmetricFactor)
open GaussianFoundations.SlidingFunctions.Elliptic (trace_sym)
namespace ClebschGordanSymmetricPowers
section
variable {k : Type} [Field k]

theorem reflect {x y : k} (h : x * y = 1) (n : ℕ) : x ^ n * ∑ i ∈ range (n + 1), y ^ i = ∑ i ∈ range (n + 1), x ^ i := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, geom_sum_succ (n := n + 1), ← ih, mul_add, ← mul_pow, h]; ring

theorem geom {x y : k} (h : x * y = 1) (n : ℕ) :
    (∑ i ∈ range (n + 1), x ^ i) * ∑ i ∈ range (n + 1), y ^ i = ∑ m ∈ range (n + 1), y ^ m * ∑ i ∈ range (2 * m + 1), x ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : ∑ i ∈ range (2 * (n + 1) + 1), x ^ i = ∑ i ∈ range (n + 1), x ^ i + x ^ (n + 1) + x ^ (n + 2) * ∑ i ∈ range (n + 1), x ^ i := by
      rw [show 2 * (n + 1) + 1 = (n + 2) + (n + 1) by ring, sum_range_add, sum_range_succ _ (n + 1), mul_sum]
      simp only [pow_add x (n + 2)]
    have p : x ^ (n + 1) * y ^ (n + 1) = 1 := by rw [← mul_pow, h, one_pow]
    rw [sum_range_succ _ (n + 1), sum_range_succ _ (n + 1), sum_range_succ _ (n + 1), ← ih, e]
    linear_combination x * reflect h n - (x * ∑ i ∈ range (n + 1), x ^ i) * p

theorem homog {α : k} (β : k) (h : α ≠ 0) (n : ℕ) : ∑ i : Fin (n + 1), α ^ (n - i) * β ^ i.1 = α ^ n * ∑ i ∈ range (n + 1), (β / α) ^ i := by
  rw [Fin.sum_univ_eq_sum_range fun i => α ^ (n - i) * β ^ i, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [pow_sub₀ _ h (Nat.lt_succ_iff.1 (mem_range.1 hi)), div_pow]
  ring

open GaussianFoundations.SlidingFunctions.Elliptic (sym) in
theorem rule [IsAlgClosed k] [CharZero k] {A B : Matrix (Fin 2) (Fin 2) k} (h : A * B = 1) (n : ℕ) :
    (sym n A).trace * (sym n B).trace = ∑ m ∈ range (n + 1), A.det ^ (-(m : ℤ)) * (sym (2 * m) A).trace := by
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_eq_mul_self (A.trace ^ 2 - 4 * A.det)
  obtain ⟨α, β, t, D⟩ : ∃ α β, A.trace = α + β ∧ A.det = α * β :=
    ⟨(A.trace + δ) / 2, (A.trace - δ) / 2, by ring, by linear_combination (-1 / 4 : k) * hδ⟩
  have one : α * β * B.det = 1 := by rw [← D, ← det_mul, h, det_one]
  obtain ⟨hα, hβ⟩ := mul_ne_zero_iff.1 (left_ne_zero_of_mul_eq_one one)
  have D' : B.det = α⁻¹ * β⁻¹ := by rw [← mul_inv]; exact eq_inv_of_mul_eq_one_right one
  have t' : B.trace = α⁻¹ + β⁻¹ := by
    have : (adjugate A).trace = α + β := by rw [← t]; simp [adjugate_fin_two, trace_fin_two, add_comm]
    rw [← inv_eq_right_inv h, Matrix.inv_def, trace_smul, this, D, Ring.inverse_eq_inv', smul_eq_mul]
    field_simp
    ring
  simp only [trace_sym t D, trace_sym t' D', homog _ hα, homog _ (inv_ne_zero hα)]
  rw [mul_mul_mul_comm, ← mul_pow, mul_inv_cancel₀ hα, one_pow, one_mul, geom (by field_simp)]
  refine sum_congr rfl fun m _ => ?_
  rw [← mul_assoc, D, _root_.zpow_neg, zpow_natCast, pow_mul, ← inv_pow, ← mul_pow]
  congr 2
  field_simp
end

variable {K : Type} [Field K] [NumberField K]
theorem pole (P : St_pole K) (E : WeierstrassCurve K) [E.IsElliptic] {μ d} (h : HasType E μ d) (n : ℕ) : HasPole (symSys E n) (if d ∣ n then 1 else 0) := by
  obtain ⟨F, hF⟩ := h.powers n
  refine P.one _ (fun v => if IsGood E v then symSys E n v else 0) _ ((GaussianFoundations.Fourth.elliptic_curves K E).1.mono fun v hv => by simp [hv]) (fun v z hz => ?_)
    ⟨F, hF.2, hF.3, fun s hs => ?_⟩
  · split_ifs at hz
    · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hz
      exact le_of_eq (by simpa using Complex.norm_exp_ofReal_mul_I ((n - 2 * i) * GaussianFoundations.EllipticCurves.angle E v))
    · simp at hz
  · convert hF.1 s hs using 2 with v
    unfold symmetricFactor
    beta_reduce
    split_ifs
    · rw [eulerFactorPolynomial, symSys, Multiset.map_map]
      simp only [qs, q, Complex.ofReal_natCast]
      rfl
    · simp [eulerFactorPolynomial]

theorem count (d n : ℕ) : ∑ m ∈ range (n + 1), (if d ∣ 2 * m then 1 else 0) = 1 ↔ Simple d n := by
  rw [sum_range_succ', mul_zero, ite_eq_left (dvd_zero d), add_eq_right, sum_eq_zero_iff]
  refine ⟨fun h m m0 mn => ?_, fun h m hm => ite_eq_right (h _ m.succ_pos (mem_range.1 hm))⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero m0.ne'
  simpa using h m (mem_range.2 mn)
end ClebschGordanSymmetricPowers
open ClebschGordanSymmetricPowers Schur

variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime]
theorem s_simple (G : Given K ℓ) (C : Chart K) (j : PadicAlgCl ℓ ≃+* ℂ) (E : WeierstrassCurve K) : St_simple C j E := by
  intro r s P n
  have := P.elliptic
  have h := G.chart C j
  have c (m : ℕ) := (isChar C j (s (2 * m))).twist (cycloPow (emb j) (-(m : ℤ)))
  have cg : C.ch j (s n) * dual (C.ch j (s n)) = ∑ m ∈ range (n + 1), ⇑(cycloPow (emb j) (-(m : ℤ))) * C.ch j (s (2 * m)) := by
    refine Schur.ext C ((isChar C j _).mul (isChar C j _).dual) (.sum fun m _ => c m) fun σ => ?_
    have := congrArg j (rule (A := (r σ).val) (B := (r σ⁻¹).val) (by rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]) n)
    rw [Finset.sum_apply, Pi.mul_apply, dual, ← Subgroup.coe_inv, ← map_inv C.g]
    simp only [Pi.mul_apply, cycloPow_apply, h.cyc, (h.val _ _ _).1, P.isSym _ _, ← P.det]
    simpa only [map_mul, map_sum, map_zpow₀] using this
  refine ⟨cg, fun μ d t => ⟨pole G.pole E t n, ?_⟩⟩
  rw [(s_schur G C j _ (s n)).2.1, cg, mult, pieces_sum fun m _ => c m, Multiset.count_sum', ← count]
  refine Eq.congr_left (sum_congr rfl fun m _ => ?_)
  exact (s_schur G C j _ (s (2 * m))).2.2 m _ _ (P.arithmetic _) (by simpa using P.pure (2 * m) j) (pole G.pole E t _)
end GeneralLinearForms.Reciprocity.Curve
