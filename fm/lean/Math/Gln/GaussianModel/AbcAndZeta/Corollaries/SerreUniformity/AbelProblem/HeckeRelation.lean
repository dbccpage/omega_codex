import Gln.ForMathlib.Field.Automorphism.Complex
import Gln.ForMathlib.LinearAlgebra.BaseChange.RationalRelation
import Gln.GaussianModel.AbcAndZeta.Corollaries.SerreUniformity.AbelProblem.Weight
import Gln.ForMathlib.Modular.Forms.Duality
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open UpperHalfPlane Matrix Modular Real Finset
open ZMod (stdAddChar)
open scoped MatrixGroups

namespace SerreUniformityTheory

variable {p n : ℕ} [Fact p.Prime]

theorem sum_stdAddChar (x : ZMod p) : ∑ t, stdAddChar (t * x) = if x = 0 then (p : ℂ) else 0 := by
  simp [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p)]

variable (ψ X : MatMod p) (φ : MatMod p → ℂ)

@[simps -isSimp]
noncomputable def rowTransform : (MatMod p → ℂ) →ₗ[ℂ] ℂ where
  toFun φ := (p ^ 2 : ℂ)⁻¹ * ∑ y : ZMod p × ZMod p,
    stdAddChar (-(y.1 * X 0 1 + y.2 * X 1 1)) * φ !![y.1, y.2; -X 1 0, X 0 0]
  map_add' := by simp [mul_add, sum_add_distrib]
  map_smul' := by simp [mul_sum, mul_left_comm]

theorem rowTransform_inv_mul (g : SL(2, ZMod p)) :
    rowTransform (g⁻¹.1 * X) φ = rowTransform X fun Y => φ (Y * g.1) := by
  set X' := g⁻¹.1 * X with X'_eq
  have det_eq : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := (det_fin_two g.1).symm.trans g.2
  let e (y : ZMod p × ZMod p) := (y.1 * g.1 0 0 + y.2 * g.1 1 0, y.1 * g.1 0 1 + y.2 * g.1 1 1)
  have injective : e.Injective := fun _ _ => by grind
  have phase (y) : (e y).1 * X' 0 1 + (e y).2 * X' 1 1 = y.1 * X 0 1 + y.2 * X 1 1 := by
    simp [e, X'_eq, adjugate_fin_two, vecMul, dotProduct]
    grind
  have argument (y) :
      !![(e y).1, (e y).2; -X' 1 0, X' 0 0] = !![y.1, y.2; -X 1 0, X 0 0] * g.1 := by
    simp [e, X'_eq, adjugate_fin_two, vecMul, dotProduct, funext_iff]
    grind
  rw [rowTransform_apply, rowTransform_apply, ← injective.bijective_of_finite.sum_comp]
  simp only [phase, argument]

theorem sum_rowTransform_mul (k a d : ZMod p) :
    ∑ u, rowTransform !![a, u; 0, d] φ * stdAddChar (k * u) =
      (p : ℂ)⁻¹ * ∑ b, φ !![k, b; 0, a] * stdAddChar (b * -d) :=
  calc _ = (p ^ 2 : ℂ)⁻¹ * ∑ y : ZMod p × ZMod p,
          (∑ u, stdAddChar (u * (k - y.1))) * (φ !![y.1, y.2; 0, a] * stdAddChar (y.2 * -d)) := by
        simp only [rowTransform_apply, mul_sum, sum_mul]
        refine sum_comm.trans (sum_congr rfl fun y _ => sum_congr rfl fun u _ => ?_)
        simp [sub_eq_add_neg, add_mul, AddChar.map_add_eq_mul, mul_comm u, -mul_eq_mul_left_iff]
        ring
    _ = _ := by simp [sum_stdAddChar, sub_eq_zero, Fintype.sum_prod_type, ← mul_sum, field]

theorem exists_rowTransform_eq_indicator : ∃ K : Fin 2 → MatMod p → ℂ,
    (∀ i X, rowTransform X (K i) = hyperplaneLineIndicator ψ X i) ∧ (∀ i Y, K i (-Y) = K i Y) ∧
      ∀ Y, K 0 Y = p * K 1 (reduce p ModularGroup.S * Y) := by
  let D (Z Y : MatMod p) : ℂ :=
    if Y 1 0 = -Z 1 0 ∧ Y 1 1 = Z 0 0 then stdAddChar (Y 0 0 * Z 0 1 + Y 0 1 * Z 1 1) else 0
  have point (X Z) : rowTransform X (D Z) = if X = Z then 1 else 0 := by
    by_cases column : X 1 0 = Z 1 0 ∧ X 0 0 = Z 0 0
    ·
      have term (k b) : stdAddChar (-(k * X 0 1 + b * X 1 1)) * D Z !![k, b; -X 1 0, X 0 0] =
          stdAddChar (k * (Z 0 1 - X 0 1)) * stdAddChar (b * (Z 1 1 - X 1 1)) := by
        simp [D, column, ← AddChar.map_add_eq_mul]
        ring_nf
      have eq_iff : X = Z ↔ Z 1 1 = X 1 1 ∧ Z 0 1 = X 0 1 := by
        simp only [← Matrix.ext_iff, Fin.forall_fin_two]
        grind
      calc _ = (p ^ 2 : ℂ)⁻¹ *
            ((∑ k, stdAddChar (k * (Z 0 1 - X 0 1))) * ∑ b, stdAddChar (b * (Z 1 1 - X 1 1))) := by
            simp only [rowTransform_apply, Fintype.sum_prod_type, term, sum_mul_sum]
        _ = if X = Z then 1 else 0 := by
            simp [sum_stdAddChar, sub_eq_zero, eq_iff, ite_and, ← sq, NeZero.ne]
    ·
      have ne : X ≠ Z := fun eq => column (by simp [eq])
      simp [rowTransform_apply, D, column, ne]
  have wave (X Z) : rowTransform X (fun Y => D Z (reduce p ModularGroup.S * Y)) =
      (p ^ 2 : ℂ)⁻¹ * stdAddChar (-detPairing Z X) := by
    have value (y : ZMod p × ZMod p) :
        D Z (reduce p ModularGroup.S * !![y.1, y.2; -X 1 0, X 0 0]) =
          if y = (-Z 1 0, Z 0 0) then stdAddChar (X 1 0 * Z 0 1 - X 0 0 * Z 1 1) else 0 := by
      simp [D, eta_fin_two (reduce p _), Prod.ext_iff, sub_eq_add_neg]
    have phase : -(-Z 1 0 * X 0 1 + Z 0 0 * X 1 1) + (X 1 0 * Z 0 1 - X 0 0 * Z 1 1) =
        -detPairing Z X := by
      rw [detPairing_fin_two]
      ring
    simp only [rowTransform_apply, value, mul_ite, mul_zero, Fintype.sum_ite_eq',
      ← AddChar.map_add_eq_mul, phase]
  let L := ∑ t : ZMod p, D (t • ψ)
  have even (Y) : L (-Y) = L Y := by
    have neg (t : ZMod p) : D (t • ψ) (-Y) = D (-t • ψ) Y := by simp [D, neg_eq_iff_eq_neg]
    simpa [L] using Fintype.sum_equiv (.neg (ZMod p)) _ _ neg
  have line (X) : rowTransform X L = hyperplaneLineIndicator ψ X 1 := by
    simp [L, point, hyperplaneLineIndicator]
  have hyperplane (X) : rowTransform X ((p : ℂ) • fun Y => L (reduce p ModularGroup.S * Y)) =
      hyperplaneLineIndicator ψ X 0 :=
    calc _ = p * ∑ t : ZMod p, rowTransform X fun Y => D (t • ψ) (reduce p ModularGroup.S * Y) := by
          simp [L, ← sum_fn, -ModularGroup.coe_S]
      _ = p * ((p ^ 2 : ℂ)⁻¹ * ∑ t, stdAddChar (t * -detPairing X ψ)) := by
          simp only [wave, detPairing_smul_left, detPairing_comm ψ, mul_sum, mul_neg]
      _ = hyperplaneLineIndicator ψ X 0 := by
          simp [↓sum_stdAddChar, hyperplaneLineIndicator, sq, NeZero.ne]
  exact ⟨![_, L], Fin.forall_fin_two.2 ⟨hyperplane, line⟩, by simp [even], fun _ => rfl⟩

variable {f : MatMod p → QSeriesFunction p} {i : ℤ}

theorem rowTransform_coeff_eq_zero (hf : f ∈ forms p (MatMod p) 0) (ne : i + X.det ≠ 0) :
    rowTransform X (fun Y => (f Y).series.coeff i) = 0 := by
  have law (Y : MatMod p) : (f Y).series.coeff i =
      stdAddChar (1 * i : ZMod p) * (f (!![1, 1; 0, 1] * Y)).series.coeff i :=
    coeff_series_eq_stdAddChar_mul hf (g := ⟨!![1, 1; 0, 1], by simp⟩) rfl Y i
  refine eq_zero_of_mul_eq_self_left
    (((ZMod.isPrimitive_stdAddChar p).zmod_char_eq_one_iff _ _).not.2 ne) (Eq.symm ?_)
  simp only [rowTransform_apply, mul_sum]
  refine Fintype.sum_equiv (.addRight (-X 1 0, X 0 0)) _ _ fun y => ?_
  rw [law]
  simp [mul_left_comm _ (p ^ 2 : ℂ)⁻¹, ← mul_assoc (stdAddChar _), ← AddChar.map_add_eq_mul,
    det_fin_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
  ring_nf

theorem exists_ratCast_eq_rowTransform (hf : f ∈ arithmeticForms p 0) :
    ∃ r : ℚ, r = rowTransform X fun Y => (f Y).series.coeff i := by
  refine Complex.mem_range_of_forall_ringEquiv_eq (algebraMap ℚ ℂ) fun σ _ => ?_
  have map_coeff (Y) : σ ((f Y).series.coeff i) =
      (f (!![cyclotomicExponent p σ, 0; 0, 1] * Y)).series.coeff i :=
    congr(($(hf.isConjugate σ Y)).coeff i)
  simp only [rowTransform_apply, map_mul, map_sum, map_inv₀, map_pow, map_natCast, map_coeff,
    map_stdAddChar]
  exact congrArg _ (Fintype.sum_bijective _ (isUnit_cyclotomicExponent p σ).smul_bijective _ _
    (by simp [mul_add, mul_assoc]))

noncomputable def indicatorPoleCoeffs (x : Fin 2 × ℕ) : ℕ →₀ MatMod p → ℚ :=
  .single x.2 (hyperplaneLineIndicator ψ · x.1)

variable (p) in
def functionPoleCoeffs : AddSubgroup (ℕ →₀ MatMod p → ℚ) where
  carrier := {P | ∃ f ∈ arithmeticForms p 0, ∀ (m : ℕ) (X : MatMod p), X.det = m →
    P m X = rowTransform X fun Y => (f Y).series.coeff (-m)}
  add_mem' := fun ⟨f, hf, eq⟩ ⟨f', hf', eq'⟩ =>
    ⟨f + f', add_mem hf hf', by simp +contextual [eq, eq', ← Pi.add_def]⟩
  zero_mem' := ⟨0, zero_mem _, by simp [← Pi.zero_def]⟩
  neg_mem' := fun ⟨f, hf, eq⟩ => ⟨-f, neg_mem hf, by simp +contextual [eq, ← Pi.neg_def]⟩

theorem exists_mem_functionPoleCoeffs (hf : f ∈ arithmeticForms p 0) (hi : (p : ℤ) ∣ i → i = 0) :
    ∃ P ∈ functionPoleCoeffs p,
      ∀ (m : ℕ) X, P m X = rowTransform X fun Y => (f Y).series.coeff (i - m) := by
  choose P hP using fun (m : ℕ) X => exists_ratCast_eq_rowTransform X (i := i - m) hf
  obtain ⟨A, pole_le⟩ := LaurentSeries.exists_poleOrderLE_of_finite 1 fun Y => (f Y).series
  have zero (m) (hm : m ∉ Iic (A + i.toNat)) : P m = 0 := funext fun X => by
    simpa [pole_le _ (i - m) (by grind), ← Pi.zero_def] using hP m X
  refine ⟨.onFinset _ P fun m => not_imp_comm.1 (zero m), ?_, hP⟩
  by_cases dvd : (p : ℤ) ∣ i
  · exact ⟨f, hf, by simp [hP, hi dvd]⟩
  · refine ⟨0, zero_mem _, fun m X det_eq => ?_⟩
    have ne : (i - m : ℤ) + X.det ≠ 0 := by simpa [det_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [hP, rowTransform_coeff_eq_zero X hf.mem_forms ne, ← Pi.zero_def]

open Function.Periodic ModularGroup in
theorem hasSum_decayWeights_mul_of_S_transform (hn : 1 ≤ n) {U : Fin 2 → ℍ → ℂ} {a : Fin 2 × ℕ → ℂ}
    (expansion : ∀ i (τ : ℍ), HasSum (fun m : ℕ => qParam p τ ^ m * a (i, m)) (U i τ))
    (law : ∀ τ : ℍ, p * U 1 (S • τ) = τ ^ 2 * U 0 τ) :
    HasSum (fun x : Fin 2 × ℕ => decayWeights p n x.2 x.1 * a x) 0 := by
  have p_pos := NeZero.pos p
  have p_ne : (p : ℂ) ≠ 0 := NeZero.ne _
  have n_ne : (n : ℂ) ≠ 0 := mod_cast Nat.one_le_iff_ne_zero.1 hn
  let τ : ℍ :=
    ⟨(p / n ^ 2 : ℝ) * Complex.I, by rw [Complex.mul_I_im, Complex.ofReal_re]; positivity⟩
  obtain ⟨q_τ, q_Sτ⟩ : (∀ m : ℕ, qParam p τ ^ m = exp (-2 * π * m / n ^ 2)) ∧
      ∀ m : ℕ, qParam p (S • τ : ℍ) ^ m = exp (-2 * π * m * n ^ 2 / p ^ 2) := by
    simp only [modular_S_smul, qParam, ← Complex.exp_nat_mul, Complex.ofReal_exp]
    refine ⟨fun m => congrArg _ ?_, fun m => congrArg _ ?_⟩ <;> simp [τ] <;> grind [Complex.I_sq]
  have hyperplane : HasSum (fun m : ℕ => decayWeights p n m 0 * a (0, m)) (U 0 τ) := by
    simpa [q_τ, decayWeights] using expansion 0 τ
  have line : HasSum (fun m : ℕ => decayWeights p n m 1 * a (1, m)) (n ^ 4 / p * U 1 (S • τ)) := by
    simpa [q_Sτ, decayWeights, mul_assoc,
      -sl_moeb] using (expansion 1 (S • τ)).mul_left (n ^ 4 / p : ℂ)
  have total : 0 = U 0 τ + n ^ 4 / p * U 1 (S • τ) := by
    rw [(eq_inv_mul_iff_mul_eq₀ p_ne).2 (law τ)]
    simp [τ, mul_pow, field]
  let split : Fin 2 × ℕ ≃ ℕ ⊕ ℕ := (finTwoEquiv.prodCongr (.refl ℕ)).trans (.boolProdEquivSum ℕ)
  rw [total, ← split.symm.hasSum_iff]
  exact hyperplane.sum line

open Function.Periodic ModularGroup in
theorem hasSum_decayWeights_mul {l₀ : Module.Dual ℚ (ℕ →₀ MatMod p → ℚ)}
    (hl₀ : ∀ P ∈ functionPoleCoeffs p, l₀ P = 0) (hn : 1 ≤ n) :
    HasSum (fun x : Fin 2 × ℕ => decayWeights p n x.2 x.1 * l₀ (indicatorPoleCoeffs ψ x)) 0 := by
  let l (m) := ∑ X, (l₀ (.single m (Pi.single X 1)) : ℂ) • rowTransform X
  have l_eq (m) {φ} {c : MatMod p → ℚ} (hc : ∀ X, c X = rowTransform X φ) :
      l m φ = l₀ (.single m c) := by
    have expand : l₀ (.single m c) = ∑ X, c X * l₀ (.single m (Pi.single X 1)) := by
      simpa using congr((l₀ ∘ₗ Finsupp.lsingle m) $(pi_eq_sum_univ' c))
    simp [l, expand, ← hc, mul_comm]
  have kills (f) (hf : f ∈ arithmeticForms p 0) (k) (hk : (p : ℤ) ∣ k → k = 0) :
      HasSum (fun m : ℕ => l m fun Y => (f Y).series.coeff (k - m)) 0 := by
    obtain ⟨P, mem, hP⟩ := exists_mem_functionPoleCoeffs hf hk
    have total : ∑ m ∈ P.support, (l₀ (.single m (P m)) : ℂ) = 0 := by
      rw [← Rat.cast_sum, ← map_sum, ← Finsupp.sum, P.sum_single, hl₀ P mem, Rat.cast_zero]
    simp only [l_eq _ (hP _), ← total]
    exact hasSum_sum_of_ne_finset_zero (by simp +contextual)
  obtain ⟨f, hf, expansion⟩ := exists_hasSum_dual kills
  obtain ⟨K, transform_eq, even, K_eq⟩ := exists_rowTransform_eq_indicator ψ
  have poles (i m) : l m (K i) = l₀ (indicatorPoleCoeffs ψ (i, m)) :=
    l_eq m (by simp [transform_eq])
  let U (i τ) := ∑ Y, K i Y * f Y τ
  let a (x : Fin 2 × ℕ) : ℂ := l₀ (indicatorPoleCoeffs ψ x)
  have hasSum (i) (τ : ℍ) : HasSum (fun m : ℕ => qParam p τ ^ m * a (i, m)) (U i τ) := by
    simpa only [poles] using expansion (K i) (even i) τ
  have law (τ : ℍ) : p * U 1 (S • τ) = τ ^ 2 * U 0 τ :=
    calc _ = p * ∑ Y, K 1 (reduce p S * Y) * f (reduce p S * Y) (S • τ) := by
          rw [(bijective_reduce_mul S).sum_comp fun Y => K 1 Y * f Y (S • τ)]
      _ = _ := by
          simp only [U, K_eq, apply_smul_of_mem_forms hf, denom_S, zpow_one, mul_sum, mul_assoc,
            mul_left_comm]
  rw [← Complex.hasSum_ofReal]
  simpa [a] using hasSum_decayWeights_mul_of_S_transform hn hasSum law

variable (n) in
structure HeckeRelation (ψ : MatMod p) where
  N : ℕ
  L : ℕ
  m₀ : ℕ
  c : ℕ → MatMod p → ℕ
  one_le : 1 ≤ n
  le_p : n ^ 4 ≤ p
  ne_zero : ψ ≠ 0
  N_pos : 0 < N
  N_eq : N = 10 ^ 6 * L
  exists_rowTransform_eq : ∃ f ∈ arithmeticForms p 0, ∀ (m : ℕ) (X : MatMod p), X.det = m →
    rowTransform X (fun Y => (f Y).series.coeff (-m)) = c m X
  eq_zero {m : ℕ} (hm : m₀ < m) (X : MatMod p) : c m X = 0
  le_c {m : ℕ} (hm : m ≤ n ^ 2) {X : MatMod p} (orthogonal : detPairing X ψ = 0) : L ≤ c m X
  c_le (m : ℕ) (X : MatMod p) : c m X ≤ N / 50 * isogenyWeight ψ n X m

theorem nonempty_heckeRelation (hn : 1 ≤ n) (hnp : n ^ 4 ≤ p) {ψ : MatMod p} (hψ : ψ ≠ 0) :
    Nonempty (HeckeRelation n ψ) := by
  let w (x : Fin 2 × ℕ) := 10 ^ 4 * decayWeights p n x.2 x.1
  have rounded : ∀ᶠ s in .atTop, ∃ L : ℕ, 0 < L ∧ ∃ b : Fin 2 × ℕ → ℕ,
      (∀ x ∈ s, (b x / L : ℝ) ∈ Set.Ioo (w x / 2) (2 * w x)) ∧
        ∑ x ∈ s, b x • indicatorPoleCoeffs ψ x ∈ functionPoleCoeffs p :=
    eventually_exists_sum_nsmul_mem_of_hasSum
      (fun x => by positivity [decayWeights_pos (p := p) hn x.2 x.1])
      fun l hl => by simpa [w, mul_assoc] using (hasSum_decayWeights_mul ψ hl hn).mul_left (10 ^ 4)
  have exhausts : Filter.Tendsto (fun M => univ (α := Fin 2) ×ˢ range (M + 1)) .atTop .atTop :=
    Monotone.tendsto_atTop_finset (fun _ _ _ => by gcongr) fun x => ⟨x.2, by simp⟩
  obtain ⟨M, le_M, L, L_pos, b, b_mem, f, hf, poles⟩ :=
    ((Filter.eventually_ge_atTop (n ^ 2)).and (exhausts.eventually rounded)).exists
  refine ⟨{
    N := 10 ^ 6 * L, L, m₀ := M
    c m X := if m ≤ M then ∑ i, b (i, m) * hyperplaneLineIndicator ψ X i else 0
    one_le := hn, le_p := hnp, ne_zero := hψ, N_pos := by omega, N_eq := rfl
    exists_rowTransform_eq := ⟨f, hf, fun m X det_eq => ?poles⟩
    eq_zero hm X := by simp [hm.not_ge]
    le_c {m} hm X orthogonal := ?lower
    c_le m X := ?upper }⟩
  case poles =>
    refine (poles m X det_eq).symm.trans ?_
    split_ifs with h <;> simp [sum_product, indicatorPoleCoeffs, Finsupp.single_apply, ite_apply, h]
  case lower =>
    have m_le : m ≤ M := hm.trans le_M
    have le_decay : (3 ^ 7)⁻¹ ≤ decayWeights p n m 0 :=
      calc (3 ^ 7)⁻¹ ≤ exp (-(7 : ℕ)) := by grw [Real.exp_neg, ← exp_one_lt_three, exp_one_pow]
        _ ≤ exp (-2 * π * m / n ^ 2) := by
          have div_le : (m / n ^ 2 : ℝ) ≤ 1 := div_le_one_of_le₀ (mod_cast hm) (by positivity)
          rw [exp_le_exp, mul_div_assoc]
          nlinarith [pi_pos, pi_lt_d2, Nat.cast_ofNat (R := ℝ) (n := 7)]
    have le_b : L ≤ b (0, m) := by
      rw [← Nat.cast_le (α := ℝ), ← one_le_div (by positivity)]
      linarith [(b_mem (0, m) (by simpa using m_le)).1]
    simpa [m_le, hyperplaneLineIndicator, orthogonal] using le_add_right le_b
  case upper =>
    split_ifs with h
    · simp only [isogenyWeight, Nat.cast_mul, Nat.cast_sum, mul_sum]
      refine sum_le_sum fun i _ => ?_
      grw [(div_lt_iff₀ (by positivity)).1 (b_mem (i, m) (by simpa using h)).2]
      exact le_of_eq (by push_cast; ring)
    · rw [Nat.cast_zero, isogenyWeight, Fin.sum_univ_two]
      positivity [decayWeights_pos (p := p) hn m 0, decayWeights_pos (p := p) hn m 1]

end SerreUniformityTheory
