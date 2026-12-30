import Gln.Functoriality.SmallRank.TraceFormula.EulerPoincarePairs.Statement
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.QuotientIntegrals
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.SmoothRepresentations
section
open scoped ComplexConjugate Classical
open MeasureTheory Filter Matrix Complex
noncomputable section
namespace QuaternionJacquetLanglands.EllipticOrbitalIntegrals
def TailIntegral (g0 : ℝ → ℂ) (u : ℝ) : ℂ := ∫ t in Set.Ioi u, g0 t
def ConjugateRadialParameter (A w P : ℝ) : ℝ := 4 * w ^ 2 * (P * (1 + P)) / (A ^ 2 + w ^ 2)
def ConjugateNormSq (A w P : ℝ) : ℝ := A ^ 2 + w ^ 2 * (1 + 2 * P) ^ 2
def ConjugateDifferenceIntegrand (g0 : ℝ → ℂ) (A w P : ℝ) : ℂ := (g0 (ConjugateRadialParameter A w P) + TailIntegral g0 (ConjugateRadialParameter A w P) / (1 + (ConjugateRadialParameter A w P : ℝ))) *
    (conj ((A : ℂ) + w * (1 + 2 * P) * I) ^ 2 / (‖(A : ℂ) + w * (1 + 2 * P) * I‖ ^ 2 : ℝ)) - g0 (ConjugateRadialParameter A w P)
def ComponentSum (g0 : ℝ → ℂ) (A w P : ℝ) : ℂ :=
  ((2 * (A ^ 2 - w ^ 2 * (1 + 2 * P) ^ 2) / ConjugateNormSq A w P - 2 : ℝ) : ℂ) * g0 (ConjugateRadialParameter A w P) +
  ((2 * (A ^ 2 + w ^ 2) * (A ^ 2 - w ^ 2 * (1 + 2 * P) ^ 2) / ConjugateNormSq A w P ^ 2 : ℝ) : ℂ) * TailIntegral g0 (ConjugateRadialParameter A w P)
def NegComponentSumPrimitive (g0 : ℝ → ℂ) (A w P : ℝ) : ℂ := ((-(1 + 2 * P) * (A ^ 2 + w ^ 2) / ConjugateNormSq A w P : ℝ) : ℂ) * TailIntegral g0 (ConjugateRadialParameter A w P)
variable {g0 : ℝ → ℂ} {A w P : ℝ}
theorem integrable_g0 (hc : Continuous g0) (hs : HasCompactSupport g0) : Integrable g0 := hc.integrable_of_hasCompactSupport hs
theorem Tl_eq_sub_intervalIntegral (hc : Continuous g0) (hs : HasCompactSupport g0) (u : ℝ) :
    TailIntegral g0 u = TailIntegral g0 0 - ∫ t in (0 : ℝ)..u, g0 t := by
  have := intervalIntegral.integral_interval_add_Ioi (a := 0) (b := u) (integrable_g0 hc hs).integrableOn
    (integrable_g0 hc hs).integrableOn
  rw [TailIntegral, TailIntegral, ← this]; ring
theorem hasDerivAt_Tl_neg (hc : Continuous g0) (hs : HasCompactSupport g0) (u : ℝ) : HasDerivAt (TailIntegral g0) (-g0 u) u := by
  have h := ((hc.integral_hasStrictDerivAt 0 u).hasDerivAt.const_sub (TailIntegral g0 0))
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun v => Tl_eq_sub_intervalIntegral hc hs v)
theorem continuous_Tl (hc : Continuous g0) (hs : HasCompactSupport g0) : Continuous (TailIntegral g0) :=
  continuous_iff_continuousAt.2 fun u => (hasDerivAt_Tl_neg hc hs u).continuousAt
theorem del_pos (hw : w ≠ 0) : 0 < A ^ 2 + w ^ 2 := by positivity
theorem Nf_pos (hw : w ≠ 0) (hP : 0 ≤ P) : 0 < ConjugateNormSq A w P := by
  have : 1 ≤ (1 + 2 * P) ^ 2 := by nlinarith
  have h2 : 0 < w ^ 2 := by positivity
  rw [ConjugateNormSq]; nlinarith [sq_nonneg A]
theorem one_add_U (hw : w ≠ 0) : 1 + ConjugateRadialParameter A w P = ConjugateNormSq A w P / (A ^ 2 + w ^ 2) := by
  have := (del_pos (A := A) hw).ne'
  rw [ConjugateRadialParameter, ConjugateNormSq]; field_simp; ring
theorem Uf_neg_eq_Uf : ConjugateRadialParameter A (-w) P = ConjugateRadialParameter A w P := by simp [ConjugateRadialParameter]
theorem Nf_neg : ConjugateNormSq A (-w) P = ConjugateNormSq A w P := by simp [ConjugateNormSq]
theorem norm_sq_add_mul_I_eq : ‖(A : ℂ) + w * (1 + 2 * P) * I‖ ^ 2 = ConjugateNormSq A w P := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ConjugateNormSq]
  have h : (A : ℂ) + w * (1 + 2 * P) * I = ((A : ℝ) : ℂ) + ((w * (1 + 2 * P) : ℝ) : ℂ) * I := by push_cast; ring
  rw [h]; simp; ring
theorem one_add_conjugateRadialParameter (hw : w ≠ 0) : (1 : ℂ) + (ConjugateRadialParameter A w P : ℝ) = ((ConjugateNormSq A w P : ℝ) : ℂ) / ((A ^ 2 + w ^ 2 : ℝ) : ℂ) := by
  rw [← Complex.ofReal_div, ← one_add_U hw]; push_cast; ring
theorem conjugateDifferenceIntegrand_add_neg (hw : w ≠ 0) (hP : 0 ≤ P) : ConjugateDifferenceIntegrand g0 A w P + ConjugateDifferenceIntegrand g0 A (-w) P = ComponentSum g0 A w P := by
  have hN : ((ConjugateNormSq A w P : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Nf_pos hw hP).ne'
  have hd : (((A ^ 2 + w ^ 2 : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast (del_pos hw).ne'
  simp only [ConjugateDifferenceIntegrand, ComponentSum, Uf_neg_eq_Uf, norm_sq_add_mul_I_eq, Nf_neg, one_add_conjugateRadialParameter hw]
  generalize g0 (ConjugateRadialParameter A w P) = g, TailIntegral g0 (ConjugateRadialParameter A w P) = T
  generalize hNN : ((ConjugateNormSq A w P : ℝ) : ℂ) = N at *
  have hs : conj ((A : ℂ) + w * (1 + 2 * P) * I) ^ 2 + conj ((A : ℂ) + ((-w : ℝ) : ℂ) * (1 + 2 * P) * I) ^ 2 =
      2 * ((A : ℂ) ^ 2 - w ^ 2 * (1 + 2 * P) ^ 2) := by
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, map_one, Complex.conj_ofNat]
    push_cast
    linear_combination 2 * ((w : ℂ) * (1 + 2 * P)) ^ 2 * Complex.I_sq
  have key : ∀ S1 S2 : ℂ, S1 + S2 = 2 * ((A : ℂ) ^ 2 - w ^ 2 * (1 + 2 * P) ^ 2) →
      (g + T / (N / ((A ^ 2 + w ^ 2 : ℝ) : ℂ))) * (S1 / N) - g + ((g + T / (N / ((A ^ 2 + w ^ 2 : ℝ) : ℂ))) * (S2 / N) - g) =
      ((2 * (A ^ 2 - w ^ 2 * (1 + 2 * P) ^ 2) / ConjugateNormSq A w P - 2 : ℝ) : ℂ) * g +
      ((2 * (A ^ 2 + w ^ 2) * (A ^ 2 - w ^ 2 * (1 + 2 * P) ^ 2) / ConjugateNormSq A w P ^ 2 : ℝ) : ℂ) * T := by
    intro S1 S2 h
    have e : (g + T / (N / ((A ^ 2 + w ^ 2 : ℝ) : ℂ))) * (S1 / N) - g + ((g + T / (N / ((A ^ 2 + w ^ 2 : ℝ) : ℂ))) * (S2 / N) - g) =
        (g + T / (N / ((A ^ 2 + w ^ 2 : ℝ) : ℂ))) * ((S1 + S2) / N) - 2 * g := by ring
    rw [e, h]
    push_cast at hd hNN ⊢
    rw [hNN]
    field_simp
    ring
  exact key _ _ hs
theorem Wf_deriv (hc : Continuous g0) (hs : HasCompactSupport g0) (hw : w ≠ 0) (hP : 0 ≤ P) :
    HasDerivAt (NegComponentSumPrimitive g0 A w) (-ComponentSum g0 A w P) P := by
  have hN := (Nf_pos (A := A) hw hP).ne'
  have hd := (del_pos (A := A) hw).ne'
  have hU : HasDerivAt (ConjugateRadialParameter A w) (4 * w ^ 2 * (1 + 2 * P) / (A ^ 2 + w ^ 2)) P := by
    have h := ((hasDerivAt_id' P).mul ((hasDerivAt_id' P).const_add 1))
    have h2 := (h.const_mul (4 * w ^ 2)).div_const (A ^ 2 + w ^ 2)
    refine h2.congr_deriv ?_
    ring
  have hNd : HasDerivAt (ConjugateNormSq A w) (4 * w ^ 2 * (2 * (1 + 2 * P)) / 2) P := by
    have h := ((((hasDerivAt_id' P).const_mul 2).const_add 1).pow 2).const_mul (w ^ 2)
    have h2 := h.const_add (A ^ 2)
    refine h2.congr_deriv ?_
    simp; ring
  have hnum : HasDerivAt (fun P : ℝ => -(1 + 2 * P) * (A ^ 2 + w ^ 2)) (-2 * (A ^ 2 + w ^ 2)) P := by
    have h := ((((hasDerivAt_id' P).const_mul 2).const_add 1).neg).mul_const (A ^ 2 + w ^ 2)
    refine h.congr_deriv ?_
    ring
  have hρ := (hnum.div hNd hN).ofReal_comp
  have hT := (hasDerivAt_Tl_neg hc hs (ConjugateRadialParameter A w P)).scomp P hU
  refine (hρ.mul hT).congr_deriv ?_
  simp only [ComponentSum, Function.comp, Complex.real_smul]
  have e1 : ((((-2 * (A ^ 2 + w ^ 2) * ConjugateNormSq A w P - -(1 + 2 * P) * (A ^ 2 + w ^ 2) * (4 * w ^ 2 * (2 * (1 + 2 * P)) / 2)) /
      ConjugateNormSq A w P ^ 2 : ℝ)) : ℂ) = -((2 * (A ^ 2 + w ^ 2) * (A ^ 2 - w ^ 2 * (1 + 2 * P) ^ 2) / ConjugateNormSq A w P ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_neg]; congr 1
    rw [ConjugateNormSq]; field_simp; ring
  have e2 : ((-(1 + 2 * P) * (A ^ 2 + w ^ 2) / ConjugateNormSq A w P : ℝ) : ℂ) * ((4 * w ^ 2 * (1 + 2 * P) / (A ^ 2 + w ^ 2) : ℝ) : ℂ) =
      ((2 * (A ^ 2 - w ^ 2 * (1 + 2 * P) ^ 2) / ConjugateNormSq A w P - 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1
    rw [ConjugateNormSq]; field_simp; ring
  rw [e1]
  linear_combination (-g0 (ConjugateRadialParameter A w P)) * e2
theorem van (hs : HasCompactSupport g0) (hw : w ≠ 0) :
    ∃ R, 0 ≤ R ∧ ∀ P, R ≤ P → g0 (ConjugateRadialParameter A w P) = 0 ∧ TailIntegral g0 (ConjugateRadialParameter A w P) = 0 := by
  obtain ⟨b, hb⟩ := hs.isCompact.bddAbove
  have h0 : ∀ u, b + 1 ≤ u → g0 u = 0 := fun u hu =>
    image_eq_zero_of_notMem_tsupport fun h => by linarith [hb h]
  have h1 : ∀ u, b + 1 ≤ u → TailIntegral g0 u = 0 := fun u hu =>
    setIntegral_eq_zero_of_forall_eq_zero fun t ht => h0 t (hu.trans (le_of_lt ht))
  have hd := del_pos (A := A) hw
  have hcp : 0 < 4 * w ^ 2 / (A ^ 2 + w ^ 2) := by positivity
  refine ⟨|b + 1| / (4 * w ^ 2 / (A ^ 2 + w ^ 2)), by positivity, fun P hP => ?_⟩
  have hP0 : 0 ≤ P := le_trans (by positivity) hP
  have h2 : |b + 1| ≤ P * (4 * w ^ 2 / (A ^ 2 + w ^ 2)) := (div_le_iff₀ hcp).1 hP
  have h3 : b + 1 ≤ ConjugateRadialParameter A w P := by
    have e : ConjugateRadialParameter A w P = P * (4 * w ^ 2 / (A ^ 2 + w ^ 2)) + P ^ 2 * (4 * w ^ 2 / (A ^ 2 + w ^ 2)) := by rw [ConjugateRadialParameter]; ring
    rw [e]
    have : 0 ≤ P ^ 2 * (4 * w ^ 2 / (A ^ 2 + w ^ 2)) := by positivity
    linarith [le_abs_self (b + 1)]
  exact ⟨h0 _ h3, h1 _ h3⟩
theorem Hc_cont (hc : Continuous g0) (hs : HasCompactSupport g0) (hw : w ≠ 0) :
    Continuous fun P => ComponentSum g0 A w |P| := by
  have hN : ∀ P : ℝ, ConjugateNormSq A w |P| ≠ 0 := fun P => (Nf_pos hw (abs_nonneg P)).ne'
  have hNc : Continuous fun P : ℝ => ConjugateNormSq A w |P| := by unfold ConjugateNormSq; fun_prop
  have hUc : Continuous fun P : ℝ => ConjugateRadialParameter A w |P| := by unfold ConjugateRadialParameter; fun_prop
  unfold ComponentSum
  refine Continuous.add (Continuous.mul (Complex.continuous_ofReal.comp ?_) (hc.comp hUc))
    (Continuous.mul (Complex.continuous_ofReal.comp ?_) ((continuous_Tl hc hs).comp hUc))
  · exact (Continuous.div (by fun_prop) hNc hN).sub continuous_const
  · exact Continuous.div (by fun_prop) (hNc.pow 2) fun P => pow_ne_zero 2 (hN P)
theorem Hc_supp (hs : HasCompactSupport g0) (hw : w ≠ 0) : HasCompactSupport fun P => ComponentSum g0 A w |P| := by
  obtain ⟨R, hR0, hR⟩ := van (A := A) hs hw
  refine HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R)) fun P hP => ?_
  have : R ≤ |P| := by
    by_contra h
    exact hP (abs_le.1 (not_le.1 h).le)
  obtain ⟨h1, h2⟩ := hR _ this
  simp [ComponentSum, h1, h2]
theorem integral_componentSum (hc : Continuous g0) (hs : HasCompactSupport g0) (hw : w ≠ 0) :
    ∫ P in Set.Ioi (0 : ℝ), ComponentSum g0 A w P = -TailIntegral g0 0 := by
  have hint : IntegrableOn (fun P => -ComponentSum g0 A w P) (Set.Ioi 0) :=
    (((Hc_cont (A := A) hc hs hw).integrable_of_hasCompactSupport (Hc_supp hs hw)).integrableOn.congr_fun
      (fun P hP => by simp [abs_of_pos (Set.mem_Ioi.1 hP)]) measurableSet_Ioi).neg
  obtain ⟨R, hR0, hR⟩ := van (A := A) hs hw
  have ht : Tendsto (NegComponentSumPrimitive g0 A w) atTop (nhds 0) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop R).mono fun P hP => by simp [NegComponentSumPrimitive, (hR P hP).2])
  have := integral_Ioi_of_hasDerivAt_of_tendsto (f := NegComponentSumPrimitive g0 A w) (f' := fun P => -ComponentSum g0 A w P) (a := 0) (m := 0)
    (Wf_deriv hc hs hw le_rfl).continuousAt.continuousWithinAt
    (fun P hP => Wf_deriv hc hs hw (le_of_lt hP)) hint ht
  rw [integral_neg] at this
  have hd := (del_pos (A := A) hw).ne'
  have e : NegComponentSumPrimitive g0 A w 0 = -TailIntegral g0 0 := by
    have u0 : ConjugateRadialParameter A w 0 = 0 := by simp [ConjugateRadialParameter]
    have n0 : ConjugateNormSq A w 0 = A ^ 2 + w ^ 2 := by simp [ConjugateNormSq]
    rw [NegComponentSumPrimitive, u0, n0]
    have : (-(1 + 2 * 0) * (A ^ 2 + w ^ 2) / (A ^ 2 + w ^ 2) : ℝ) = -1 := by field_simp; ring
    rw [this]; simp
  rw [e] at this
  linear_combination -this
end QuaternionJacquetLanglands.EllipticOrbitalIntegrals
end
end
section
open scoped ComplexConjugate Classical
open MeasureTheory Filter Matrix Complex Topology
open SimpleTraceFormula (cv adj)
noncomputable section
namespace QuaternionJacquetLanglands
namespace AbelTransform

theorem val_rot (θ : ℝ) : (rot θ).val = !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ] := rfl
theorem val_unipotent_nx (x : ℝ) : (nx x).val = !![1, x; 0, 1] := rfl
theorem val_diagonal_dg (s r : ℝ) : (dg s r).val = !![Real.exp (s / 2 + r), 0; 0, Real.exp (s / 2 - r)] := rfl

theorem rot_mul (a b : ℝ) : rot a * rot b = rot (a + b) := by
  apply Units.ext
  simp only [Units.val_mul, val_rot, Real.cos_add, Real.sin_add]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem rot_zero : rot 0 = 1 := by
  apply Units.ext
  simp only [val_rot, Units.val_one, Real.cos_zero, Real.sin_zero]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem rot_inv (θ : ℝ) : (rot θ)⁻¹ = rot (-θ) :=
  inv_eq_of_mul_eq_one_right (by rw [rot_mul, add_neg_cancel, rot_zero])

theorem nx_mul_nx_eq_nx_add (a b : ℝ) : nx a * nx b = nx (a + b) := by
  apply Units.ext
  simp only [Units.val_mul, val_unipotent_nx]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

theorem unipotent_nx_zero : nx 0 = 1 := by
  apply Units.ext
  simp only [val_unipotent_nx, Units.val_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem unipotent_nx_inv (a : ℝ) : (nx a)⁻¹ = nx (-a) :=
  inv_eq_of_mul_eq_one_right (by rw [nx_mul_nx_eq_nx_add, add_neg_cancel, unipotent_nx_zero])

theorem diagonal_dg_mul (s r s' r' : ℝ) : dg s r * dg s' r' = dg (s + s') (r + r') := by
  apply Units.ext
  simp only [Units.val_mul, val_diagonal_dg]
  have e1 : Real.exp (s / 2 + r) * Real.exp (s' / 2 + r') = Real.exp ((s + s') / 2 + (r + r')) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (s / 2 - r) * Real.exp (s' / 2 - r') = Real.exp ((s + s') / 2 - (r + r')) := by
    rw [← Real.exp_add]; ring_nf
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, e1, e2]

theorem diagonal_dg_zero : dg 0 0 = 1 := by
  apply Units.ext
  simp only [val_diagonal_dg, Units.val_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem diagonalElement_inv (s r : ℝ) : (dg s r)⁻¹ = dg (-s) (-r) :=
  inv_eq_of_mul_eq_one_right (by rw [diagonal_dg_mul, add_neg_cancel, add_neg_cancel, diagonal_dg_zero])

theorem unipotent_mul_diagonal_comm (a s r : ℝ) : nx a * dg s r = dg s r * nx (a * Real.exp (-2 * r)) := by
  apply Units.ext
  simp only [Units.val_mul, val_unipotent_nx, val_diagonal_dg]
  have e : Real.exp (s / 2 + r) * (a * Real.exp (-(2 * r))) = a * Real.exp (s / 2 - r) := by
    rw [mul_left_comm, ← Real.exp_add]; ring_nf
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, e]

theorem flip_mat (a b d : ℝ) : ∃ θ : ℝ, ∀ C S : ℝ, C = Real.cos θ → S = Real.sin θ →
    !![C, S; -S, C] * !![a, b; 0, d] * !![C, -S; S, C] = !![d, b; 0, a] := by
  let z : ℂ := ⟨b / 2, (d - a) / 2⟩
  refine ⟨arg z, fun C S hC hS => ?_⟩
  have h1 : ‖z‖ * C = b / 2 := by rw [hC]; exact Complex.norm_mul_cos_arg z
  have h2 : ‖z‖ * S = (d - a) / 2 := by rw [hS]; exact Complex.norm_mul_sin_arg z
  have h : C ^ 2 + S ^ 2 = 1 := by rw [hC, hS]; nlinarith [Real.sin_sq_add_cos_sq (arg z)]
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = ‖z‖ := ⟨_, rfl⟩
  rw [← hρ] at h1 h2
  obtain rfl : b = 2 * ρ * C := by linarith
  obtain rfl : a = d - 2 * ρ * S := by linarith
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination d * h
  · linear_combination 2 * ρ * C * h
  · ring
  · linear_combination (d - 2 * ρ * S) * h

theorem flip (s r x : ℝ) : ∃ θ : ℝ, dg s (-r) * nx (x * Real.exp (2 * r)) = rot θ * (dg s r * nx x) * rot (-θ) := by
  obtain ⟨θ, h⟩ := flip_mat (Real.exp (s / 2 + r)) (Real.exp (s / 2 + r) * x) (Real.exp (s / 2 - r))
  refine ⟨θ, ?_⟩
  apply Units.ext
  have e : Real.exp (s / 2 + -r) * (x * Real.exp (2 * r)) = Real.exp (s / 2 + r) * x := by
    rw [mul_left_comm, ← mul_assoc, mul_comm _ x, mul_assoc, ← Real.exp_add]; ring_nf
  have e0 : !![Real.exp (s / 2 + r), Real.exp (s / 2 + r) * x; 0, Real.exp (s / 2 - r)] = (dg s r * nx x).val := by
    simp only [Units.val_mul, val_unipotent_nx, val_diagonal_dg]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have e1 : !![Real.exp (s / 2 - r), Real.exp (s / 2 + r) * x; 0, Real.exp (s / 2 + r)]
      = (dg s (-r) * nx (x * Real.exp (2 * r))).val := by
    simp only [Units.val_mul, val_unipotent_nx, val_diagonal_dg]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, e, sub_eq_add_neg]
  have := h _ _ rfl rfl
  rw [e0, e1] at this
  have e2 : (rot θ * (dg s r * nx x) * rot (-θ)).val = (rot θ).val * (dg s r * nx x).val * (rot (-θ)).val := rfl
  rw [← this, e2, val_rot, val_rot, Real.cos_neg, Real.sin_neg, neg_neg]

theorem Typ_conj {k : ℤ} {f : RealGL2 → ℂ} (h : HasWeightType₂ k k f) (θ : ℝ) (g : RealGL2) : f (rot θ * g * rot (-θ)) = f g := by
  rw [h.wt]
  have : -(((k : ℂ) * (θ : ℂ) + k * ((-θ : ℝ) : ℂ)) * I) = 0 := by push_cast; ring
  rw [this, Complex.exp_zero, one_mul]

theorem Ab_neg {k : ℤ} {f : RealGL2 → ℂ} (h : HasWeightType₂ k k f) (s r : ℝ) : AbelTransform₂ f s (-r) = AbelTransform₂ f s r := by
  have key : ∀ x, f (dg s r * nx x) = f (dg s (-r) * nx (x * Real.exp (2 * r))) := by
    intro x; obtain ⟨θ, e⟩ := flip s r x; rw [e, Typ_conj h]
  have e2 : ∫ x : ℝ, f (dg s r * nx x) = ∫ x : ℝ, f (dg s (-r) * nx (x * Real.exp (2 * r))) :=
    integral_congr_ae (Eventually.of_forall key)
  unfold AbelTransform₂
  rw [e2, Measure.integral_comp_mul_right (fun y => f (dg s (-r) * nx y)) (Real.exp (2 * r)),
    abs_of_pos (inv_pos.mpr (Real.exp_pos _)), Complex.real_smul]
  have : Real.exp (-r) = Real.exp r * (Real.exp (2 * r))⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add]; ring_nf
  rw [this]; push_cast; ring

theorem continuous_unipotent_nx : Continuous nx := by
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [val_unipotent_nx] <;> fun_prop
  · simp only [unipotent_nx_inv]
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [val_unipotent_nx] <;> fun_prop

theorem continuous_entry_zero_one : Continuous fun g : RealGL2 => g.val 0 1 := by
  have h : Continuous (fun g : RealGL2 => (g.val : Matrix (Fin 2) (Fin 2) ℝ)) := Units.continuous_val
  exact h.matrix_elem 0 1

def UnipotentCompactSet (h : RealGL2) (K S : Set RealGL2) : Set ℝ := (fun p : RealGL2 × RealGL2 => (h⁻¹ * p.1 * p.2).val 0 1) '' (K ×ˢ S)

theorem isCompact_Lx (h : RealGL2) {K S : Set RealGL2} (hK : IsCompact K) (hS : IsCompact S) : IsCompact (UnipotentCompactSet h K S) :=
  (hK.prod hS).image (continuous_entry_zero_one.comp (by fun_prop))

theorem mem_unipotentCompactSet {h y : RealGL2} {K S : Set RealGL2} {x : ℝ} (hy : y ∈ K) (hx : y⁻¹ * (h * nx x) ∈ S) : x ∈ UnipotentCompactSet h K S := by
  refine ⟨(y, y⁻¹ * (h * nx x)), ⟨hy, hx⟩, ?_⟩
  have : h⁻¹ * y * (y⁻¹ * (h * nx x)) = nx x := by group
  simp only [this, val_unipotent_nx]; simp

def psi (f' : RealGL2 → ℂ) (h y : RealGL2) : ℂ := ∫ x : ℝ, f' (y⁻¹ * (h * nx x))

theorem psi_cont [SimpleTraceFormula.LG RealGL2] {f' : RealGL2 → ℂ} (hf : IsContinuousCompactSupport₈ f') (h : RealGL2) : Continuous (psi f' h) := by
  rw [continuous_iff_continuousAt]; intro y
  obtain ⟨K, hK, hy⟩ := exists_compact_mem_nhds y
  have hc : ContinuousOn (fun y => ∫ x : ℝ, f' (y⁻¹ * (h * nx x))) K := by
    refine continuousOn_integral_of_compact_support (isCompact_Lx h hK hf.2) ?_ ?_
    · refine Continuous.continuousOn ?_
      exact hf.1.comp (continuous_fst.inv.mul (continuous_const.mul (continuous_unipotent_nx.comp continuous_snd)))
    · intro p x hp hx
      by_contra hne
      exact hx (mem_unipotentCompactSet hp (subset_tsupport _ hne))
  exact hc.continuousAt hy

theorem psi_inv {f' : RealGL2 → ℂ} (s r a : ℝ) (y : RealGL2) : psi f' (dg s r) (nx a * y) = psi f' (dg s r) y := by
  unfold psi
  have e : ∀ x, (nx a * y)⁻¹ * (dg s r * nx x) = y⁻¹ * (dg s r * nx (-a * Real.exp (-2 * r) + x)) := by
    intro x
    rw [_root_.mul_inv_rev, unipotent_nx_inv, ← nx_mul_nx_eq_nx_add, mul_assoc, ← mul_assoc (nx (-a)), unipotent_mul_diagonal_comm, mul_assoc (dg s r)]
  simp_rw [e]
  exact integral_add_left_eq_self (fun x => f' (y⁻¹ * (dg s r * nx x))) _

theorem psi_wt {k : ℤ} {f' : RealGL2 → ℂ} (hf : HasWeightType₂ k k f') (h : RealGL2) : Wt (MonoidHom.id _) k (psi f' h) := by
  intro y θ
  unfold psi
  have e : ∀ x, ((y * (MonoidHom.id RealGL2) (rot θ))⁻¹ * (h * nx x)) = rot (-θ) * (y⁻¹ * (h * nx x)) * rot 0 := by
    intro x; simp [rot_zero, _root_.mul_inv_rev, rot_inv, mul_assoc]
  simp_rw [e, hf.wt]
  rw [integral_const_mul]
  congr 2
  push_cast; ring

theorem psi_diagonal_eq_abelTransform (f' : RealGL2 → ℂ) (s r s' r' : ℝ) :
    psi f' (dg s r) (dg s' r') = Real.exp (-(r - r')) * AbelTransform₂ f' (s - s') (r - r') := by
  unfold psi AbelTransform₂
  have e : ∀ x, (dg s' r')⁻¹ * (dg s r * nx x) = dg (s - s') (r - r') * nx x := by
    intro x; rw [diagonalElement_inv, ← mul_assoc, diagonal_dg_mul]; ring_nf
  simp_rw [e]
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  simp

theorem abelTransform_convolution [SimpleTraceFormula.LG RealGL2] (μ : Measure RealGL2) [μ.IsHaarMeasure] {f f' : RealGL2 → ℂ} (hf : IsContinuousCompactSupport₈ f) (hf' : IsContinuousCompactSupport₈ f') (s r : ℝ) :
    AbelTransform₂ (cv μ f f') s r = Real.exp r * ∫ y, f y * psi f' (dg s r) y ∂μ := by
  unfold AbelTransform₂ cv psi
  congr 1
  simp_rw [← integral_const_mul]
  refine integral_integral_swap ?_
  refine Continuous.integrable_of_hasCompactSupport ?_ ?_
  · refine (hf.1.comp continuous_snd).mul (hf'.1.comp ?_)
    exact continuous_snd.inv.mul (continuous_const.mul (continuous_unipotent_nx.comp continuous_fst))
  · refine HasCompactSupport.intro ((isCompact_Lx (dg s r) hf.2 hf'.2).prod hf.2) ?_
    rintro ⟨x, y⟩ hxy
    by_contra hne
    have h1 : f y ≠ 0 := fun h0 => hne (by simp [h0])
    have h2 : f' (y⁻¹ * (dg s r * nx x)) ≠ 0 := fun h0 => hne (by simp [h0])
    exact hxy ⟨mem_unipotentCompactSet (subset_tsupport _ h1) (subset_tsupport _ h2), subset_tsupport _ h1⟩

end AbelTransform
end QuaternionJacquetLanglands
end
end
section
open scoped ComplexConjugate Classical Topology
open MeasureTheory Filter Matrix Complex Topology
open SimpleTraceFormula (cv adj)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.S1
theorem exists_eq_zero_outside_ball {X : Type} [NormedAddCommGroup X] {f : X → ℂ} (h : HasCompactSupport f) :
    ∃ R, 0 ≤ R ∧ ∀ x, R < ‖x‖ → f x = 0 := by
  obtain ⟨R, hR⟩ := h.isCompact.isBounded.subset_closedBall 0
  refine ⟨max R 0, le_max_right _ _, fun x hx => image_eq_zero_of_notMem_tsupport fun hm => ?_⟩
  have := hR hm
  rw [Metric.mem_closedBall, dist_zero_right] at this
  linarith [le_max_left R 0]
theorem exists_abs_le_of_hasCompactSupport {f : ℝ → ℂ} (h : HasCompactSupport f) : ∃ R, 0 ≤ R ∧ ∀ x, f x ≠ 0 → |x| ≤ R := by
  obtain ⟨R, R0, hR⟩ := exists_eq_zero_outside_ball h
  exact ⟨R, R0, fun x hx => by simpa [Real.norm_eq_abs] using not_lt.1 (mt (hR x) hx)⟩
theorem exists_abs_fst_snd_le_of_hasCompactSupport {f : ℝ × ℝ → ℂ} (h : HasCompactSupport f) : ∃ R, 0 ≤ R ∧ ∀ x, f x ≠ 0 → |x.1| ≤ R ∧ |x.2| ≤ R := by
  obtain ⟨R, R0, hR⟩ := exists_eq_zero_outside_ball h
  refine ⟨R, R0, fun x hx => ?_⟩
  have := not_lt.1 (mt (hR x) hx)
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at this
  exact ⟨le_trans (le_max_left _ _) this, le_trans (le_max_right _ _) this⟩
theorem ab3 {a b R R' : ℝ} (h1 : |a - b| ≤ R') (h2 : |b| ≤ R) : |a| ≤ R + R' := by
  have := abs_sub_abs_le_abs_sub a b; linarith
theorem cc_int {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [FirstCountableTopology X]
    {H : X → ℝ → ℂ} (hc : Continuous (Function.uncurry H)) (hs : HasCompactSupport (Function.uncurry H)) :
    IsContinuousCompactSupport₈ fun x => ∫ r, H x r := by
  have hK : IsCompact (tsupport (Function.uncurry H)) := hs
  have z : ∀ x r, (x, r) ∉ tsupport (Function.uncurry H) → H x r = 0 := fun x r h =>
    image_eq_zero_of_notMem_tsupport (f := Function.uncurry H) h
  have e : ∀ x, ∫ r, H x r = ∫ r in Prod.snd '' tsupport (Function.uncurry H), H x r := fun x =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr => z x r fun h => hr (Set.mem_image_of_mem Prod.snd h)).symm
  refine ⟨?_, HasCompactSupport.intro (hK.image continuous_fst) fun x hx => ?_⟩
  · simp_rw [e]
    exact continuous_parametric_integral_of_continuous hc (hK.image continuous_snd)
  · have : ∀ r, H x r = 0 := fun r => z x r fun h => hx (Set.mem_image_of_mem Prod.fst h)
    simp [this]
theorem cc_cosh_int {A : ℝ → ℂ} (h : IsContinuousCompactSupport₈ A) : IsContinuousCompactSupport₈ fun r => (Real.cosh r : ℂ) * A r :=
  ⟨(Complex.continuous_ofReal.comp Real.continuous_cosh).mul h.1, h.2.mul_left⟩
theorem cc_sinh_int {A : ℝ → ℂ} (h : IsContinuousCompactSupport₈ A) : IsContinuousCompactSupport₈ fun r => (Real.sinh r : ℂ) * A r :=
  ⟨(Complex.continuous_ofReal.comp Real.continuous_sinh).mul h.1, h.2.mul_left⟩
theorem odd_int {b : ℝ → ℂ} (he : ∀ r, b (-r) = b r) : ∫ t, (Real.sinh t : ℂ) * b t = 0 := by
  have := integral_neg_eq_self (fun t => (Real.sinh t : ℂ) * b t) volume
  simp only [Real.sinh_neg, he, Complex.ofReal_neg, neg_mul, integral_neg] at this
  linear_combination this / 2 - (this / 2)  + (-(this) / 2)
theorem cosh_conv {a b : ℝ → ℂ} (ha : IsContinuousCompactSupport₈ a) (hb : IsContinuousCompactSupport₈ b) (he : ∀ r, b (-r) = b r) :
    ∫ r, (Real.cosh r : ℂ) * ∫ r', a r' * b (r - r') =
      (∫ r, (Real.cosh r : ℂ) * a r) * ∫ r, (Real.cosh r : ℂ) * b r := by
  obtain ⟨R, R0, hR⟩ := exists_abs_le_of_hasCompactSupport ha.2
  obtain ⟨R', R0', hR'⟩ := exists_abs_le_of_hasCompactSupport hb.2
  have ic : Integrable (Function.uncurry fun r r' => (Real.cosh r : ℂ) * (a r' * b (r - r')))
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    refine Continuous.integrable_of_hasCompactSupport ((Complex.continuous_ofReal.comp
      (Real.continuous_cosh.comp continuous_fst)).mul ((ha.1.comp continuous_snd).mul
      (hb.1.comp (continuous_fst.sub continuous_snd)))) ?_
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ × ℝ) (R + R')) fun p hp => ?_
    by_contra hne
    have h1 : a p.2 ≠ 0 := fun h => hne (by simp [Function.uncurry, h])
    have h2 : b (p.1 - p.2) ≠ 0 := fun h => hne (by simp [Function.uncurry, h])
    apply hp
    rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (ab3 (hR' _ h2) (hR _ h1)) (by linarith [hR _ h1])
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap ic]
  have ic1 := (cc_cosh_int hb).1.integrable_of_hasCompactSupport (μ := volume) (cc_cosh_int hb).2
  have ic2 := (cc_sinh_int hb).1.integrable_of_hasCompactSupport (μ := volume) (cc_sinh_int hb).2
  have inner : ∀ r', ∫ r, (Real.cosh r : ℂ) * (a r' * b (r - r')) =
      (Real.cosh r' : ℂ) * a r' * ∫ t, (Real.cosh t : ℂ) * b t := fun r' => by
    have e1 : ∀ r, (Real.cosh r : ℂ) * (a r' * b (r - r')) =
        a r' * (fun t => (Real.cosh (t + r') : ℂ) * b t) (r - r') := fun r => by
      simp only [sub_add_cancel]; ring
    simp_rw [e1]
    rw [integral_const_mul, integral_sub_right_eq_self (fun t => (Real.cosh (t + r') : ℂ) * b t) r']
    have e2 : ∀ t, (Real.cosh (t + r') : ℂ) * b t =
        (Real.cosh r' : ℂ) * ((Real.cosh t : ℂ) * b t) + (Real.sinh r' : ℂ) * ((Real.sinh t : ℂ) * b t) := fun t => by
      rw [Real.cosh_add]; push_cast; ring
    simp_rw [e2]
    rw [integral_add (ic1.const_mul _) (ic2.const_mul _), integral_const_mul, integral_const_mul, odd_int he]
    ring
  simp_rw [inner]
  rw [integral_mul_const, integral_const_mul]
end QuaternionJacquetLanglands.S1
end
end
section
open scoped ComplexConjugate
open MeasureTheory Filter Matrix Complex Set
noncomputable section
namespace QuaternionJacquetLanglands
namespace AbelTransformInjectivity

lemma dg_mul_dg_neg_eq_one (s r : ℝ) : dg s r * dg (-s) (-r) = 1 := by
  apply Units.ext
  rw [Units.val_mul, diagonalExp_val_eq_matrix, diagonalExp_val_eq_matrix, Matrix.mul_fin_two]
  have h1 : Real.exp (s / 2 + r) * Real.exp (-s / 2 + -r) = 1 := by
    rw [← Real.exp_add, show s / 2 + r + (-s / 2 + -r) = 0 by ring, Real.exp_zero]
  have h2 : Real.exp (s / 2 - r) * Real.exp (-s / 2 + r) = 1 := by
    rw [← Real.exp_add, show s / 2 - r + (-s / 2 + r) = 0 by ring, Real.exp_zero]
  simp [h1, h2, Matrix.one_fin_two]

lemma diagonalElement_inv_eq_neg (s r : ℝ) : (dg s r)⁻¹ = dg (-s) (-r) := inv_eq_of_mul_eq_one_right (dg_mul_dg_neg_eq_one s r)

lemma continuous_diagonal_dg_val : Continuous fun x : ℝ × ℝ => (dg x.1 x.2).val := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [diagonalExp_val_eq_matrix] <;> fun_prop

lemma continuous_diagonal_dg : Continuous fun x : ℝ × ℝ => dg x.1 x.2 := by
  rw [Units.continuous_iff]
  refine ⟨continuous_diagonal_dg_val, ?_⟩
  simp only [diagonalElement_inv_eq_neg]
  exact continuous_diagonal_dg_val.comp (by fun_prop : Continuous fun x : ℝ × ℝ => (-x.1, -x.2))

lemma cont_ent (i j : Fin 2) : Continuous fun g : RealGL2 => g.val i j :=
  Units.continuous_val.matrix_elem i j

lemma cont_det : Continuous fun g : RealGL2 => g.val.det := Units.continuous_val.matrix_det

lemma det_ne (g : RealGL2) : g.val.det ≠ 0 := (Matrix.isUnits_det_units g).ne_zero

lemma continuous_ls₂ : Continuous ls := cont_det.log det_ne

lemma continuous_uu₃ : Continuous uu := by
  have h0 := cont_ent 0 0
  have h1 := cont_ent 0 1
  have h2 := cont_ent 1 0
  have h3 := cont_ent 1 1
  have hq : Continuous qq := by unfold qq; fun_prop
  exact (hq.norm.pow 2).div cont_det det_ne

def Rr (u : ℝ) : ℝ := Real.arsinh √(max u 0)

lemma sinh_arsinhSqrtRadius_sq (u : ℝ) : Real.sinh (Rr u) ^ 2 = max u 0 := by
  rw [Rr, Real.sinh_arsinh, Real.sq_sqrt (le_max_right _ _)]

lemma continuous_arsinhSqrtRadius : Continuous Rr := by
  unfold Rr
  exact Real.continuous_arsinh.comp (by fun_prop)

def Kf (f : RealGL2 → ℂ) (x : ℝ × ℝ) : ℂ := f (dg x.1 (Rr x.2))

lemma cont_Kf {f : RealGL2 → ℂ} (h : Continuous f) : Continuous (Kf f) := by
  have := continuous_arsinhSqrtRadius
  exact h.comp (continuous_diagonal_dg.comp (by fun_prop : Continuous fun x : ℝ × ℝ => (x.1, Rr x.2)))

lemma van_Kf {f : RealGL2 → ℂ} (h : IsContinuousCompactSupport₈ f) : ∃ C, 0 ≤ C ∧ Van (Kf f) C := by
  have hc : IsCompact ((fun g => (ls g, uu g)) '' tsupport f) :=
    h.2.isCompact.image (continuous_ls₂.prodMk continuous_uu₃)
  obtain ⟨C, hC⟩ := hc.isBounded.subset_closedBall (0 : ℝ × ℝ)
  refine ⟨max C 0, le_max_right _ _, fun s t ht => ?_⟩
  by_contra hne
  have h1 : (s, max t 0) ∈ Metric.closedBall (0 : ℝ × ℝ) C := by
    refine hC ⟨dg s (Rr t), subset_tsupport _ hne, ?_⟩
    simp only [logDet_diagonalExp, radialCoord_diagonalExp, sinh_arsinhSqrtRadius_sq]
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at h1
  have h2 : |s| ≤ C := le_trans (le_max_left _ _) h1
  have h3 : |max t 0| ≤ C := le_trans (le_max_right _ _) h1
  have h4 : t ≤ C := le_trans (le_trans (le_max_left _ _) (le_abs_self _)) h3
  have h5 := le_max_left C 0
  have h6 : 0 ≤ C := le_trans (abs_nonneg _) h2
  rw [max_eq_left h6] at ht
  rcases ht with ht | ht <;> linarith

lemma uu_nonneg_of_det_pos₂ {g : RealGL2} (h : 0 < g.val.det) : 0 ≤ uu g := by
  rw [uu]; positivity

lemma Rr_uu_eq_arsinh_sqrt {g : RealGL2} (h : 0 < g.val.det) : Rr (uu g) = Real.arsinh √(uu g) := by
  rw [Rr, max_eq_left (uu_nonneg_of_det_pos₂ h)]

lemma eq_Kf_of_hasWeightType_zero {f : RealGL2 → ℂ} (hf : HasWeightType₂ 0 0 f) {g : RealGL2} (h : 0 < g.val.det) : f g = Kf f (ls g, uu g) := by
  obtain ⟨a, b, h1, -⟩ := exists_cartan_decomposition_of_det_pos g h
  have h2 := hf.wt a b (dg (ls g) (Real.arsinh √(uu g)))
  rw [← h1] at h2
  rw [h2, Kf]
  simp [Rr_uu_eq_arsinh_sqrt h]

lemma eq_Kf_mul_of_hasWeightType_two {f : RealGL2 → ℂ} (hf : HasWeightType₂ 2 2 f) {g : RealGL2} (h : 0 < g.val.det) :
    f g = Kf f (ls g, uu g) * (conj (pp g) ^ 2 / (‖pp g‖ ^ 2 : ℝ)) := by
  obtain ⟨a, b, h1, h3⟩ := exists_cartan_decomposition_of_det_pos g h
  have h2 := hf.wt a b (dg (ls g) (Real.arsinh √(uu g)))
  rw [← h1] at h2
  have hp : ‖pp g‖ ≠ 0 := by
    intro h0
    have := det_eq_norm_sq_sub_norm_sq g
    rw [h0] at this
    nlinarith [sq_nonneg ‖qq g‖]
  have hpc : (‖pp g‖ : ℂ) ≠ 0 := by exact_mod_cast hp
  have h4 : conj (pp g) = (‖pp g‖ : ℂ) * cexp (-(((a + b : ℝ) : ℂ) * I)) := by
    conv_lhs => rw [h3]
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    simp
  have h5 : (conj (pp g)) ^ 2 / ((‖pp g‖ ^ 2 : ℝ) : ℂ) = cexp (-((2 * (a : ℂ) + 2 * b) * I)) := by
    rw [h4, mul_pow, ← Complex.exp_nat_mul]
    push_cast
    rw [show (2 : ℂ) * -(((a : ℂ) + b) * I) = -((2 * (a : ℂ) + 2 * b) * I) by ring]
    field_simp
  rw [h5, h2, Kf]
  simp only [Rr_uu_eq_arsinh_sqrt h]
  push_cast
  ring

lemma not_pos {f : RealGL2 → ℂ} {m k : ℤ} (hf : HasWeightType₂ m k f) {g : RealGL2} (h : ¬ 0 < g.val.det) : f g = 0 :=
  hf.neg g (lt_of_le_of_ne (not_lt.1 h) (det_ne g))

theorem exists_eq_fG_of_typ_kw {b : Bool} {f : RealGL2 → ℂ} (hf : HasWeightType₂ (kw b) (kw b) f) : ∃ G, IsContinuousCompactSupport₈ G ∧ f = fG G b := by
  obtain ⟨C, hC0, hC⟩ := van_Kf hf.cc
  have hKc := cont_Kf hf.cc.1
  cases b with
  | false =>
    refine ⟨_, cut_cc hKc hC, funext fun g => ?_⟩
    by_cases h : 0 < g.val.det
    · simp only [fG, if_pos h]
      rw [eq_Kf_of_hasWeightType_zero hf h]
      simp [chi_one (uu_nonneg_of_det_pos₂ h)]
    · simp only [fG, if_neg h]
      exact not_pos hf h
  | true =>
    obtain ⟨G, hG, hs⟩ := solve hKc hC0 hC
    refine ⟨G, hG, funext fun g => ?_⟩
    by_cases h : 0 < g.val.det
    · simp only [fG, if_pos h]
      rw [eq_Kf_mul_of_hasWeightType_two hf h, ← hs _ _ (uu_nonneg_of_det_pos₂ h)]
      simp
    · simp only [fG, if_neg h]
      exact not_pos hf h

lemma Ab_false (G : ℝ × ℝ → ℂ) (s r : ℝ) :
    AbelTransform₂ (fG G false) s r = 2 * ∫ t : ℝ, G (s, Real.sinh r ^ 2 + t ^ 2) := by
  have h1 : ∀ x, fG G false (dg s r * nx x) = G (s, Real.sinh r ^ 2 + (Real.exp r / 2 * x) ^ 2) := by
    intro x
    have : 0 < (dg s r * nx x).val.det := by rw [det_dn]; exact Real.exp_pos _
    simp only [fG, if_pos this]
    rw [logDet_diagonalExp_mul_unipotent_eq, radialCoord_diagonalExp_mul_unipotent_eq]
    simp
  simp only [AbelTransform₂, h1]
  rw [Measure.integral_comp_mul_left (fun t : ℝ => G (s, Real.sinh r ^ 2 + t ^ 2)) (Real.exp r / 2)]
  have h2 : |(Real.exp r / 2)⁻¹| = 2 * (Real.exp r)⁻¹ := by
    rw [abs_of_pos (by positivity)]
    field_simp
  rw [h2, Complex.real_smul]
  have h3 : (Real.exp r : ℂ) ≠ 0 := by exact_mod_cast Real.exp_ne_zero r
  push_cast
  field_simp

lemma slice {G : ℝ × ℝ → ℂ} (hG : IsContinuousCompactSupport₈ G) (s : ℝ) :
    Continuous (fun t => G (s, t)) ∧ HasCompactSupport (fun t => G (s, t)) := by
  have hc := hG.1
  refine ⟨by fun_prop, ?_⟩
  have := hG.2.isCompact.image continuous_snd
  refine HasCompactSupport.of_support_subset_isCompact this fun t ht => ?_
  exact ⟨(s, t), subset_tsupport _ ht, rfl⟩

lemma G_eq {G G' : ℝ × ℝ → ℂ} (hG : IsContinuousCompactSupport₈ G) (hG' : IsContinuousCompactSupport₈ G') (h : AbelTransform₂ (fG G false) = AbelTransform₂ (fG G' false))
    (s u : ℝ) (hu : 0 ≤ u) : G (s, u) = G' (s, u) := by
  obtain ⟨c1, s1⟩ := slice hG s
  obtain ⟨c2, s2⟩ := slice hG' s
  have hz := abel_inj (k := fun t => G (s, t) - G' (s, t)) (c1.sub c2) (s1.sub s2) (fun v hv => ?_) u hu
  · exact sub_eq_zero.1 hz
  · have h1 := congrFun (congrFun h s) (Real.arsinh √v)
    rw [Ab_false, Ab_false, Real.sinh_arsinh, Real.sq_sqrt hv] at h1
    have h2 : (∫ t : ℝ, G (s, v + t ^ 2)) = ∫ t : ℝ, G' (s, v + t ^ 2) := by
      simpa using h1
    rw [integral_sub (int1 c1 s1 hv) (int1 c2 s2 hv), h2, sub_self]

lemma fG_congr {G G' : ℝ × ℝ → ℂ} (h : ∀ s u, 0 ≤ u → G (s, u) = G' (s, u)) (b : Bool) : fG G b = fG G' b := by
  funext g
  by_cases hd : 0 < g.val.det
  · have hu := uu_nonneg_of_det_pos₂ hd
    have ht : tl G (ls g) (uu g) = tl G' (ls g) (uu g) :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht => h _ _ (hu.trans (le_of_lt ht))
    cases b <;> simp only [fG, if_pos hd] <;> simp [h _ _ hu, ht]
  · simp only [fG, if_neg hd]

theorem abelInjectivity_of_abelTransformEquality (hS : RealGL2BasicProperties) (hE : AbelTransformEquality) : AbelInjectivity := by
  have hAb : ∀ G, IsContinuousCompactSupport₈ G → ∀ b, AbelTransform₂ (fG G b) = AbelTransform₂ (fG G false) := by
    intro G hG b
    cases b with
    | false => rfl
    | true => funext s r; exact (hE G hG).1 s r
  have h1 : ∀ b f f', HasWeightType₂ (kw b) (kw b) f → HasWeightType₂ (kw b) (kw b) f' → AbelTransform₂ f = AbelTransform₂ f' → f = f' := by
    intro b f f' hf hf' h
    obtain ⟨G, hG, rfl⟩ := exists_eq_fG_of_typ_kw hf
    obtain ⟨G', hG', rfl⟩ := exists_eq_fG_of_typ_kw hf'
    rw [hAb G hG, hAb G' hG'] at h
    exact fG_congr (G_eq hG hG' h) b
  refine ⟨h1, fun f hf h => ?_⟩
  obtain ⟨G, hG, h0⟩ := exists_eq_fG_of_typ_kw (hf false)
  refine ⟨G, hG, fun b => ?_⟩
  cases b with
  | false => exact h0
  | true =>
    refine h1 true _ _ (hf true) (hS.2.2.2.1 G hG true) ?_
    rw [h, h0, hAb G hG true]

end AbelTransformInjectivity
end QuaternionJacquetLanglands
end
end
section
open scoped ComplexConjugate Classical Topology NNReal
open MeasureTheory Filter Matrix Complex Topology
noncomputable section
namespace QuaternionJacquetLanglands.A1
theorem eta_sq : eta * eta = 1 := by
  ext i j; rw [mul_ent]; fin_cases i <;> fin_cases j <;> simp [eta_val]
theorem val_unipotent_mul_diagonal (x s r : ℝ) : (nx x * dg s r).val = !![Real.exp (s / 2 + r), x * Real.exp (s / 2 - r); 0, Real.exp (s / 2 - r)] := by
  ext i j; rw [mul_ent]; fin_cases i <;> fin_cases j <;> simp [val_upperUnipotent, val_diagonalExp]
theorem iwasawa_decomposition_of_det_pos {g : RealGL2} (h : 0 < g.val.det) : ∃ x s r θ : ℝ, g = nx x * dg s r * rot θ := by
  set c := g.val 1 0 with hc
  set d := g.val 1 1 with hdd
  set z : ℂ := ⟨d, -c⟩ with hz
  have hz0 : z ≠ 0 := by
    intro e
    have e1 : d = 0 := congrArg Complex.re e
    have e2 : -c = 0 := congrArg Complex.im e
    have e3 : c = 0 := by linarith
    have := det_eq g
    rw [← hc, ← hdd, e1, e3] at this
    simp at this; linarith
  set ρ := ‖z‖ with hρ
  have hρ0 : 0 < ρ := norm_pos_iff.2 hz0
  have hρ2 : ρ ^ 2 = d ^ 2 + c ^ 2 := by rw [hρ, nsq]; simp [hz]
  have hcos : Real.cos (arg z) = d / ρ := Complex.cos_arg hz0
  have hsin : Real.sin (arg z) = -c / ρ := Complex.sin_arg z
  set φ := arg z with hφ
  set hh : RealGL2 := g * rot (-φ) with hhh
  have h10 : hh.val 1 0 = 0 := by
    rw [hhh, mul_ent, rot_val]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.cos_neg, Real.sin_neg, hcos, hsin, ← hc, ← hdd]
    field_simp; ring
  have h11 : hh.val 1 1 = ρ := by
    rw [hhh, mul_ent, rot_val]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.cos_neg, Real.sin_neg, hcos, hsin, ← hc, ← hdd]
    field_simp; nlinarith
  have hdet : hh.val.det = g.val.det := by
    rw [hhh, det_mul', det_rot, mul_one]
  have hα : 0 < hh.val 0 0 := by
    have := det_eq hh
    rw [h10, h11, hdet] at this
    have h2 : 0 < hh.val 0 0 * ρ := by linarith
    exact (mul_pos_iff_of_pos_right hρ0).1 h2
  set α := hh.val 0 0 with hαd
  set β := hh.val 0 1 with hβ
  refine ⟨β / ρ, Real.log α + Real.log ρ, (Real.log α - Real.log ρ) / 2, φ, ?_⟩
  have e1 : Real.exp ((Real.log α + Real.log ρ) / 2 + (Real.log α - Real.log ρ) / 2) = α := by
    rw [show (Real.log α + Real.log ρ) / 2 + (Real.log α - Real.log ρ) / 2 = Real.log α by ring, Real.exp_log hα]
  have e2 : Real.exp ((Real.log α + Real.log ρ) / 2 - (Real.log α - Real.log ρ) / 2) = ρ := by
    rw [show (Real.log α + Real.log ρ) / 2 - (Real.log α - Real.log ρ) / 2 = Real.log ρ by ring, Real.exp_log hρ0]
  have key : hh = nx (β / ρ) * dg (Real.log α + Real.log ρ) ((Real.log α - Real.log ρ) / 2) := by
    apply Units.ext
    rw [val_unipotent_mul_diagonal, e1, e2, div_mul_cancel₀ _ hρ0.ne']
    ext i j
    fin_cases i <;> fin_cases j
    · exact hαd
    · exact hβ
    · exact h10
    · exact h11
  rw [← key, hhh, rot_neg, inv_mul_cancel_right]
theorem iwasawa_decomposition_real (g : RealGL2) : ∃ (e : Bool) (x s r θ : ℝ), g = (if e then eta else 1) * nx x * dg s r * rot θ := by
  by_cases h : 0 < g.val.det
  · obtain ⟨x, s, r, θ, e⟩ := iwasawa_decomposition_of_det_pos h
    exact ⟨false, x, s, r, θ, by simpa using e⟩
  · have h' : 0 < (eta * g).val.det := by
      rw [det_mul', det_eta]
      have := lt_of_le_of_ne (not_lt.1 h) (det_ne g)
      linarith
    obtain ⟨x, s, r, θ, e⟩ := iwasawa_decomposition_of_det_pos h'
    refine ⟨true, x, s, r, θ, ?_⟩
    simp only [if_true, mul_assoc]
    rw [← mul_assoc (nx x), ← e, ← mul_assoc, eta_sq, one_mul]
def lo (c : ℝ) : RealGL2 := GeneralLinearGroup.mkOfDetNeZero !![1, 0; c, 1] (by simp [det_fin_two_of])
theorem lo_val (c : ℝ) : (lo c).val = !![1, 0; c, 1] := rfl
section D
variable (D : RealGL2 →* ℝ≥0) (hD : ∀ g, D g ≠ 0)
include hD
theorem D_nn {x : ℝ≥0} (h : x * x = 1) : x = 1 := by
  have h1 : (x : ℝ) * x = 1 := by exact_mod_cast h
  have h2 : (0 : ℝ) ≤ x := x.2
  rcases mul_self_eq_one_iff.1 h1 with h3 | h3
  · exact_mod_cast h3
  · linarith
theorem D_unipotent_eq_one (x : ℝ) : D (nx x) = 1 := by
  have e : dg 0 (Real.log 2 / 2) * nx x = nx x * nx x * dg 0 (Real.log 2 / 2) := by
    ext i j; rw [mul_ent, mul_ent, mul_ent]
    have h2 : Real.exp (Real.log 2 / 2) * Real.exp (Real.log 2 / 2) = 2 := by
      rw [← Real.exp_add, show Real.log 2 / 2 + Real.log 2 / 2 = Real.log 2 by ring,
        Real.exp_log (by norm_num)]
    have hp := Real.exp_pos (Real.log 2 / 2)
    have h2' : Real.exp (Real.log 2 / 2) ^ 2 = 2 := by rw [sq]; exact h2
    have h3 : Real.exp (-(Real.log 2 / 2)) = (Real.exp (Real.log 2 / 2))⁻¹ := Real.exp_neg _
    fin_cases i <;> fin_cases j <;> simp [val_upperUnipotent, val_diagonalExp, mul_ent, h3]
    · field_simp; rw [h2']; ring
  have h := congrArg D e
  rw [map_mul, map_mul, map_mul, mul_comm] at h
  have h1 := mul_right_cancel₀ (hD _) h
  have h2 : D (nx x) * D (nx x) = D (nx x) * 1 := by rw [mul_one]; exact h1.symm
  exact mul_left_cancel₀ (hD _) h2
theorem D_lo (c : ℝ) : D (lo c) = 1 := by
  have e : rot (Real.pi / 2) * nx (-c) = lo c * rot (Real.pi / 2) := by
    ext i j; rw [mul_ent, mul_ent]
    fin_cases i <;> fin_cases j <;> simp [val_upperUnipotent, lo_val, rot_val]
  have h := congrArg D e
  rw [map_mul, map_mul, D_unipotent_eq_one D hD, mul_one, mul_comm] at h
  exact (mul_eq_left₀ (hD _)).1 h.symm
theorem D_rot_eq_one {θ : ℝ} (h : 1 + Real.cos θ ≠ 0) : D (rot θ) = 1 := by
  have e : rot θ = nx (Real.sin θ / (1 + Real.cos θ)) * lo (-Real.sin θ) * nx (Real.sin θ / (1 + Real.cos θ)) := by
    have hs := Real.sin_sq_add_cos_sq θ
    ext i j; rw [mul_ent, mul_ent]
    fin_cases i <;> fin_cases j <;> simp [val_upperUnipotent, lo_val, rot_val, mul_ent] <;> field_simp <;>
      first | linear_combination hs | linear_combination (-1) * hs | linear_combination (Real.sin θ) * hs | linear_combination (-Real.sin θ) * hs
  rw [e, map_mul, map_mul, D_unipotent_eq_one D hD, D_lo D hD]; simp
theorem D_rot (θ : ℝ) : D (rot θ) = 1 := by
  by_cases h : 1 + Real.cos θ = 0
  · have hs : Real.sin θ = 0 := by
      have := Real.sin_sq_add_cos_sq θ
      have h2 : Real.cos θ = -1 := by linarith
      rw [h2] at this; nlinarith
    have e : rot θ = rot (Real.pi / 2) * rot (Real.pi / 2) := by
      rw [← rot_add]
      ext i j
      have h2 : Real.cos θ = -1 := by linarith
      fin_cases i <;> fin_cases j <;> simp [rot_val, hs, h2]
    rw [e, map_mul, D_rot_eq_one D hD (by simp)]; simp
  · exact D_rot_eq_one D hD h
theorem D_dg0 (r : ℝ) : D (dg 0 r) = 1 := by
  have e : rot (Real.pi / 2) * dg 0 r = dg 0 (-r) * rot (Real.pi / 2) := by
    ext i j; rw [mul_ent, mul_ent]
    fin_cases i <;> fin_cases j <;> simp [val_diagonalExp, rot_val]
  have e2 : dg 0 r * dg 0 (-r) = 1 := by
    ext i j; rw [mul_ent]
    fin_cases i <;> fin_cases j <;> simp [val_diagonalExp, ← Real.exp_add]
  have h := congrArg D e
  simp only [map_mul, D_rot D hD, one_mul, mul_one] at h
  have h2 := congrArg D e2
  rw [map_mul, map_one, ← h] at h2
  exact D_nn D hD h2
theorem D_all (hc : ∀ s, D (dg s 0) = 1) (g : RealGL2) : D g = 1 := by
  have he : D eta = 1 := by
    refine D_nn D hD ?_
    rw [← map_mul, eta_sq, map_one]
  have hd : ∀ s r, D (dg s r) = 1 := fun s r => by
    have e : dg s r = dg s 0 * dg 0 r := by
      ext i j; rw [mul_ent]
      fin_cases i <;> fin_cases j <;> simp [val_diagonalExp, ← Real.exp_add]
      ring_nf
    rw [e, map_mul, hc, D_dg0 D hD, one_mul]
  obtain ⟨e, x, s, r, θ, rfl⟩ := iwasawa_decomposition_real g
  have : D (if e then eta else 1) = 1 := by cases e <;> simp [he]
  rw [map_mul, map_mul, map_mul, this, D_unipotent_eq_one D hD, hd, D_rot D hD]; simp
end D
theorem mul_scalar_dg_comm (s : ℝ) (y : RealGL2) : y * dg s 0 = dg s 0 * y := by
  ext i j; rw [dg0_mul_ent, mul_ent, dg0_val]
  fin_cases j <;> simp [mul_comm]
theorem hsf (ν μ : Measure RealGL2) [ν.IsHaarMeasure] [μ.IsHaarMeasure] (h : ν = μ) : Measure.haarScalarFactor ν μ = 1 := by
  subst h; exact Measure.haarScalarFactor_self ν
theorem modularCharacter_eq_one (g : RealGL2) : Measure.modularCharacter g = 1 := by
  refine D_all Measure.modularCharacter (fun g => (Measure.modularCharacterFun_pos g).ne') (fun s => ?_) g
  change Measure.modularCharacterFun (dg s 0) = 1
  let μ : Measure RealGL2 := Measure.haar
  rw [Measure.modularCharacterFun_eq_haarScalarFactor μ]
  have : (Measure.map (· * dg s 0) μ) = μ := by
    have : (fun x : RealGL2 => x * dg s 0) = (fun x => dg s 0 * x) := funext fun x => mul_scalar_dg_comm s x
    rw [this]; exact map_mul_left_eq_self μ _
  exact hsf _ _ this
theorem right_inv (μ : Measure RealGL2) [μ.IsHaarMeasure] : μ.IsMulRightInvariant := by
  refine ⟨fun g => ?_⟩
  have h := Measure.modularCharacterFun_eq_haarScalarFactor μ g
  have h1 : Measure.modularCharacterFun g = 1 := modularCharacter_eq_one g
  have := Measure.isMulLeftInvariant_eq_smul (Measure.map (· * g) μ) μ
  rw [← h, h1, one_smul] at this
  exact this
theorem uh (μ : Measure RealGL2) (h : μ.IsHaarMeasure) : SimpleTraceFormula.IsTwoSidedHaarMeasure μ :=
  have := right_inv μ
  SimpleTraceFormula.IsTwoSidedHaarMeasure.of_right μ
end QuaternionJacquetLanglands.A1
end
end
section
open scoped ComplexConjugate Classical Topology
open MeasureTheory Filter Matrix Complex Topology
open SimpleTraceFormula (cv)
noncomputable section
namespace QuaternionJacquetLanglands.A1
variable {μ : Measure RealGL2} [μ.IsHaarMeasure]
theorem cv_eq_setIntegral_tsupport {f f' : RealGL2 → ℂ} (g : RealGL2) : cv μ f f' g = ∫ y in tsupport f, f y * f' (y⁻¹ * g) ∂μ := by
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
  rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
theorem continuous_convolution_of_CC {f f' : RealGL2 → ℂ} (hf : IsContinuousCompactSupport₈ f) (hf' : IsContinuousCompactSupport₈ f') : Continuous (cv μ f f') := by
  have c : Continuous (Function.uncurry fun (g y : RealGL2) => f y * f' (y⁻¹ * g)) :=
    (hf.1.comp continuous_snd).mul (hf'.1.comp ((continuous_inv.comp continuous_snd).mul continuous_fst))
  have := continuous_parametric_integral_of_continuous (μ := μ) c hf.2
  exact this.congr fun g => (cv_eq_setIntegral_tsupport g).symm
theorem hasCompactSupport_convolution_of_CC {f f' : RealGL2 → ℂ} (hf : IsContinuousCompactSupport₈ f) (hf' : IsContinuousCompactSupport₈ f') : HasCompactSupport (cv μ f f') := by
  refine HasCompactSupport.intro (IsCompact.mul hf.2 hf'.2) fun g hg => ?_
  refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
  by_cases hy : y ∈ tsupport f
  · have : y⁻¹ * g ∉ tsupport f' := fun h => hg ⟨y, hy, _, h, by simp⟩
    simp [image_eq_zero_of_notMem_tsupport this]
  · simp [image_eq_zero_of_notMem_tsupport hy]
theorem hasWeightType_convolution {f f' : RealGL2 → ℂ} {m k l : ℤ} (h : HasWeightType₂ m k f) (h' : HasWeightType₂ k l f') : HasWeightType₂ m l (cv μ f f') := by
  refine ⟨⟨continuous_convolution_of_CC h.cc h'.cc, hasCompactSupport_convolution_of_CC h.cc h'.cc⟩, fun g hg => ?_, fun a b g => ?_⟩
  · refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
    by_cases hy : y.val.det < 0
    · simp [h.neg y hy]
    · have hy' : 0 < y.val.det := lt_of_le_of_ne (not_lt.1 hy) (det_ne y).symm
      have : (y⁻¹ * g).val.det < 0 := by
        rw [det_mul', det_inv']
        exact mul_neg_of_pos_of_neg (inv_pos.2 hy') hg
      simp [h'.neg _ this]
  · have e1 : ∀ y, f (rot a * y) = cexp (-((m * a) * I)) * f y := fun y => by
      have := h.wt a 0 y
      rw [rot_zero, mul_one] at this
      rw [this]; simp
    have e2 : ∀ y, f' (y * rot b) = cexp (-((l * b) * I)) * f' y := fun y => by
      have := h'.wt 0 b y
      rw [rot_zero, one_mul] at this
      rw [this]; simp
    simp only [cv]
    rw [← integral_mul_left_eq_self _ (rot a), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have e3 : (rot a * y)⁻¹ * (rot a * g * rot b) = y⁻¹ * g * rot b := by group
    simp only [e3, e1, e2]
    rw [show -(((m : ℂ) * a + l * b) * I) = -((m * a) * I) + -((l * b) * I) by ring, Complex.exp_add]
    ring
end QuaternionJacquetLanglands.A1
end
end
section
open scoped ComplexConjugate Classical
open MeasureTheory Filter Matrix Complex
noncomputable section
namespace QuaternionJacquetLanglands
theorem softR : RealGL2BasicProperties :=
  ⟨A1.lg, A1.uh, A1.iwasawa_decomposition_real, fun _ hG b => A1.typ_fG hG b, fun _ h => A1.isPair_and_smooth_of_smoothPair h, fun _ h => A1.pair_adj h,
    fun _ h => A1.smoothPair_adj h, fun _ s₀ h => A1.pair_sh s₀ h,
    fun _ _ _ h => ⟨A1.hasWeightType_adj h, A1.ab_cc h.cc⟩, fun μ hμ _ _ _ _ _ h h' => by
      have := hμ
      exact A1.hasWeightType_convolution h h'⟩
end QuaternionJacquetLanglands
end
end
section
open scoped ComplexConjugate Classical
open MeasureTheory Filter Matrix Complex
noncomputable section
namespace QuaternionJacquetLanglands.EllipticOrbitalIntegrals
def IsGm (g : RealGL2) (A w : ℝ) : Prop := g.val 0 0 = A ∧ g.val 0 1 = w ∧ g.val 1 0 = -w ∧ g.val 1 1 = A
theorem realGL2_det_eq (g : RealGL2) : g.val.det = g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 := det_fin_two _
theorem det_ne (g : RealGL2) : g.val.det ≠ 0 := by
  have := (Matrix.isUnit_iff_isUnit_det _).1 g.isUnit
  exact this.ne_zero
theorem realGL2_mul_apply_zero_zero (g h : RealGL2) : (g * h).val 0 0 = g.val 0 0 * h.val 0 0 + g.val 0 1 * h.val 1 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]
theorem realGL2_mul_apply_zero_one (g h : RealGL2) : (g * h).val 0 1 = g.val 0 0 * h.val 0 1 + g.val 0 1 * h.val 1 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]
theorem realGL2_mul_apply_one_zero (g h : RealGL2) : (g * h).val 1 0 = g.val 1 0 * h.val 0 0 + g.val 1 1 * h.val 1 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]
theorem realGL2_mul_apply_one_one (g h : RealGL2) : (g * h).val 1 1 = g.val 1 0 * h.val 0 1 + g.val 1 1 * h.val 1 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]
theorem linearPart_re (g : RealGL2) : (pp g).re = (g.val 0 0 + g.val 1 1) / 2 := by simp [pp]
theorem linearPart_im (g : RealGL2) : (pp g).im = (g.val 0 1 - g.val 1 0) / 2 := by simp [pp]
theorem antilinearPart_re (g : RealGL2) : (qq g).re = (g.val 0 0 - g.val 1 1) / 2 := by simp [qq]
theorem antilinearPart_im (g : RealGL2) : (qq g).im = (g.val 0 1 + g.val 1 0) / 2 := by simp [qq]
theorem linearPart_mul₂ (g h : RealGL2) : pp (g * h) = pp g * pp h + conj (qq g) * qq h := by
  apply Complex.ext <;>
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    linearPart_re, linearPart_im, antilinearPart_re, antilinearPart_im, realGL2_mul_apply_zero_zero, realGL2_mul_apply_zero_one, realGL2_mul_apply_one_zero, realGL2_mul_apply_one_one] <;> ring
theorem qq_mul_eq_conj_pp_mul_add (g h : RealGL2) : qq (g * h) = conj (pp g) * qq h + qq g * pp h := by
  apply Complex.ext <;>
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    linearPart_re, linearPart_im, antilinearPart_re, antilinearPart_im, realGL2_mul_apply_zero_zero, realGL2_mul_apply_zero_one, realGL2_mul_apply_one_zero, realGL2_mul_apply_one_one] <;> ring
theorem norm_pp_sq (g : RealGL2) : ‖pp g‖ ^ 2 = ((g.val 0 0 + g.val 1 1) ^ 2 + (g.val 0 1 - g.val 1 0) ^ 2) / 4 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [pp]; ring
theorem norm_qq_sq (g : RealGL2) : ‖qq g‖ ^ 2 = ((g.val 0 0 - g.val 1 1) ^ 2 + (g.val 0 1 + g.val 1 0) ^ 2) / 4 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [qq]; ring
theorem norm_pp_sq_eq_det_add (g : RealGL2) : ‖pp g‖ ^ 2 = g.val.det + ‖qq g‖ ^ 2 := by
  rw [norm_pp_sq, norm_qq_sq, realGL2_det_eq]; ring
theorem inv_val (x : RealGL2) : (x⁻¹).val = (x.val.det)⁻¹ • !![x.val 1 1, -x.val 0 1; -x.val 1 0, x.val 0 0] := by
  have h : (x⁻¹).val = (x.val)⁻¹ := by simp
  rw [h, Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
theorem realGL2_inv_apply_zero_zero (x : RealGL2) : (x⁻¹).val 0 0 = (x.val.det)⁻¹ * x.val 1 1 := by rw [inv_val]; simp
theorem realGL2_inv_apply_zero_one (x : RealGL2) : (x⁻¹).val 0 1 = -((x.val.det)⁻¹ * x.val 0 1) := by rw [inv_val]; simp
theorem realGL2_inv_apply_one_zero (x : RealGL2) : (x⁻¹).val 1 0 = -((x.val.det)⁻¹ * x.val 1 0) := by rw [inv_val]; simp
theorem realGL2_inv_apply_one_one (x : RealGL2) : (x⁻¹).val 1 1 = (x.val.det)⁻¹ * x.val 0 0 := by rw [inv_val]; simp
theorem linearPart_inv₂ (x : RealGL2) : pp x⁻¹ = ((x.val.det)⁻¹ : ℝ) * conj (pp x) := by
  apply Complex.ext <;>
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
    linearPart_re, linearPart_im, realGL2_inv_apply_zero_zero, realGL2_inv_apply_zero_one, realGL2_inv_apply_one_zero, realGL2_inv_apply_one_one] <;> ring
theorem antilinearPart_inv (x : RealGL2) : qq x⁻¹ = -(((x.val.det)⁻¹ : ℝ) * qq x) := by
  apply Complex.ext <;>
  simp only [Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    antilinearPart_re, antilinearPart_im, realGL2_inv_apply_zero_zero, realGL2_inv_apply_zero_one, realGL2_inv_apply_one_zero, realGL2_inv_apply_one_one] <;> ring
theorem pp_eq_of_isGm {g : RealGL2} {A w : ℝ} (h : IsGm g A w) : pp g = A + w * I := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  apply Complex.ext <;> simp [linearPart_re, linearPart_im, h1, h2, h3, h4]
theorem qq_eq_zero_of_isGm {g : RealGL2} {A w : ℝ} (h : IsGm g A w) : qq g = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  apply Complex.ext <;> simp [antilinearPart_re, antilinearPart_im, h1, h2, h3, h4]
theorem det_gm {g : RealGL2} {A w : ℝ} (h : IsGm g A w) : g.val.det = A ^ 2 + w ^ 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [realGL2_det_eq, h1, h2, h3, h4]; ring
theorem zero_le_uu_of_det_pos {x : RealGL2} (hx : 0 < x.val.det) : 0 ≤ uu x := div_nonneg (by positivity) hx.le
theorem pp_conjugate {x g : RealGL2} {A w : ℝ} (hx : 0 < x.val.det) (h : IsGm g A w) :
    pp (x⁻¹ * g * x) = A + w * (1 + 2 * uu x) * I := by
  have hD := hx.ne'
  have e1 : ‖pp x‖ ^ 2 = x.val.det * (1 + uu x) := by rw [norm_pp_sq_eq_det_add, uu]; field_simp
  have e2 : ‖qq x‖ ^ 2 = x.val.det * uu x := by rw [uu]; field_simp
  have m1 : pp x * conj (pp x) = (x.val.det * (1 + uu x) : ℝ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, e1]
  have m2 : qq x * conj (qq x) = (x.val.det * uu x : ℝ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, e2]
  rw [linearPart_mul₂, linearPart_mul₂, qq_mul_eq_conj_pp_mul_add, linearPart_inv₂, antilinearPart_inv, pp_eq_of_isGm h, qq_eq_zero_of_isGm h]
  simp only [map_mul, map_add, map_neg, Complex.conj_ofReal, Complex.conj_I, mul_zero, zero_add, add_zero]
  have d0 : ((x.val.det : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hD
  have e : (((x.val.det)⁻¹ : ℝ) : ℂ) * conj (pp x) * (↑A + ↑w * I) * pp x +
      -((((x.val.det)⁻¹ : ℝ) : ℂ) * conj (qq x)) * (↑A + ↑w * -I) * qq x =
      (((x.val.det)⁻¹ : ℝ) : ℂ) * ((↑A + ↑w * I) * (pp x * conj (pp x)) -
        (↑A + ↑w * -I) * (qq x * conj (qq x))) := by ring
  rw [e, m1, m2]
  push_cast
  field_simp
  ring
theorem norm_qq_conjugate_sq {x g : RealGL2} {A w : ℝ} (hx : 0 < x.val.det) (h : IsGm g A w) :
    ‖qq (x⁻¹ * g * x)‖ ^ 2 = 4 * w ^ 2 * (uu x * (1 + uu x)) := by
  have hD := hx.ne'
  have e1 : ‖pp x‖ ^ 2 = x.val.det * (1 + uu x) := by rw [norm_pp_sq_eq_det_add, uu]; field_simp
  have e2 : ‖qq x‖ ^ 2 = x.val.det * uu x := by rw [uu]; field_simp
  have q : qq (x⁻¹ * g * x) = -(((2 * w * (x.val.det)⁻¹ : ℝ) : ℂ) * I * pp x * qq x) := by
    rw [qq_mul_eq_conj_pp_mul_add, linearPart_mul₂, qq_mul_eq_conj_pp_mul_add, linearPart_inv₂, antilinearPart_inv, pp_eq_of_isGm h, qq_eq_zero_of_isGm h]
    simp only [map_mul, map_add, map_neg, Complex.conj_ofReal, Complex.conj_I, mul_zero, zero_add, add_zero,
      Complex.conj_conj]
    push_cast
    ring
  rw [q, norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, mul_one, mul_pow, mul_pow, e1, e2,
    Real.norm_eq_abs, sq_abs]
  field_simp
  ring
theorem inv_det_mul (x : RealGL2) : (x⁻¹).val.det * x.val.det = 1 := by
  rw [← det_mul, ← Units.val_mul]; simp
theorem det_conj (x g : RealGL2) : (x⁻¹ * g * x).val.det = g.val.det := by
  simp only [Units.val_mul, det_mul]
  have := inv_det_mul x
  linear_combination g.val.det * this
theorem uu_conjugate {x g : RealGL2} {A w : ℝ} (hx : 0 < x.val.det) (h : IsGm g A w) :
    uu (x⁻¹ * g * x) = 4 * w ^ 2 * (uu x * (1 + uu x)) / (A ^ 2 + w ^ 2) := by
  rw [uu, norm_qq_conjugate_sq hx h, det_conj, det_gm h]
theorem ls_inv_mul_mul (x g : RealGL2) : ls (x⁻¹ * g * x) = ls g := by rw [ls, ls, det_conj]
theorem additiveMap_mul_realGL2 (x y : RealGL2) : ls (x * y) = ls x + ls y := by
  rw [ls, ls, ls, Units.val_mul, det_mul, Real.log_mul (det_ne x) (det_ne y)]
theorem eta_mul_apply_row_zero (j) (x : RealGL2) : (eta * x).val 0 j = x.val 0 j := by
  simp [eta, Matrix.mul_apply, Fin.sum_univ_two]
theorem eta_mul_apply_row_one (j) (x : RealGL2) : (eta * x).val 1 j = -x.val 1 j := by
  simp [eta, Matrix.mul_apply, Fin.sum_univ_two]
theorem eta_eta : eta * eta = 1 := by
  apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [eta, Matrix.mul_apply, Fin.sum_univ_two]
theorem eta_inv : eta⁻¹ = eta := inv_eq_of_mul_eq_one_left eta_eta
theorem det_eta (x : RealGL2) : (eta * x).val.det = -x.val.det := by
  rw [realGL2_det_eq, realGL2_det_eq, eta_mul_apply_row_zero, eta_mul_apply_row_zero, eta_mul_apply_row_one, eta_mul_apply_row_one]; ring
theorem ls_eta_mul (x : RealGL2) : ls (eta * x) = ls x := by rw [ls, ls, det_eta, Real.log_neg_eq_log]
theorem gm_eta {g : RealGL2} {A w : ℝ} (h : IsGm g A w) : IsGm (eta * g * eta) A (-w) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [realGL2_mul_apply_zero_zero, realGL2_mul_apply_zero_one, realGL2_mul_apply_one_zero, realGL2_mul_apply_one_one, h1, h2, h3, h4, eta]
theorem conj_eta (x g : RealGL2) : (eta * x)⁻¹ * g * (eta * x) = x⁻¹ * (eta * g * eta) * x := by
  rw [_root_.mul_inv_rev, eta_inv]; group
theorem ell_form (γ : RealGL2) (h : Irreducible γ.val.charpoly) :
    ∃ (y g : RealGL2) (A w : ℝ), w ≠ 0 ∧ IsGm g A w ∧ γ = y * g * y⁻¹ := by
  obtain ⟨a, ha⟩ : ∃ a, a = γ.val 0 0 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ a, a = γ.val 0 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ a, a = γ.val 1 0 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ a, a = γ.val 1 1 := ⟨_, rfl⟩
  have hcp := Matrix.charpoly_fin_two γ.val
  have hdisc : (a - d) ^ 2 + 4 * b * c < 0 := by
    by_contra hn
    push Not at hn
    have hS := Real.sq_sqrt hn
    obtain ⟨S, hS'⟩ : ∃ S, S = √((a - d) ^ 2 + 4 * b * c) := ⟨_, rfl⟩
    rw [← hS'] at hS
    have root : γ.val.charpoly.IsRoot ((a + d + S) / 2) := by
      rw [hcp, Polynomial.IsRoot]
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, Matrix.trace_fin_two, det_fin_two, ← ha, ← hb, ← hc, ← hd]
      linear_combination (1 / 4) * hS
    exact h.not_isRoot_of_natDegree_ne_one
      (by rw [Matrix.charpoly_natDegree_eq_dim]; simp) root
  have hc0 : c ≠ 0 := by
    rintro rfl
    nlinarith [sq_nonneg (a - d)]
  obtain ⟨e, he⟩ : ∃ e, e = (a - d) / 2 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ e, e = (a + d) / 2 := ⟨_, rfl⟩
  have hpos : 0 < -(e ^ 2 + b * c) := by rw [he]; nlinarith
  obtain ⟨w, hw⟩ : ∃ w, w = √(-(e ^ 2 + b * c)) := ⟨_, rfl⟩
  have w0 : 0 < w := hw ▸ Real.sqrt_pos.2 hpos
  have w2 : w ^ 2 = -(e ^ 2 + b * c) := hw ▸ Real.sq_sqrt hpos.le
  let y : RealGL2 := GeneralLinearGroup.mkOfDetNeZero !![1, -e / w; 0, -c / w] (by
    rw [det_fin_two_of]; simp [hc0, w0.ne'])
  let g : RealGL2 := GeneralLinearGroup.mkOfDetNeZero !![A, w; -w, A] (by
    rw [det_fin_two_of]; nlinarith [sq_nonneg A, pow_pos w0 2])
  refine ⟨y, g, A, w, w0.ne', by simp [IsGm, g, GeneralLinearGroup.mkOfDetNeZero], ?_⟩
  rw [eq_mul_inv_iff_mul_eq]
  apply Units.ext
  have e0 : e + A = a := by rw [he, hA]; ring
  have e1 : A - e = d := by rw [he, hA]; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [y, g, GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_two, ← ha, ← hb, ← hc, ← hd]
  all_goals try simp only [← e0, ← e1]
  all_goals have w1 := w0.ne'
  all_goals try field_simp
  all_goals first | ring1 | linear_combination w2 | linear_combination -w2
end QuaternionJacquetLanglands.EllipticOrbitalIntegrals
end
end
section
open scoped ComplexConjugate Classical
open MeasureTheory Filter Matrix Complex
noncomputable section
namespace QuaternionJacquetLanglands.EllipticOrbitalIntegrals
variable {G : ℝ × ℝ → ℂ}
theorem phi_conj {x g : RealGL2} {A w s : ℝ} (hx : 0 < x.val.det) (hg : IsGm g A w) (hw : w ≠ 0) (hs : ls g = s) :
    (fG G true - fG G false) (x⁻¹ * g * x) = ConjugateDifferenceIntegrand (fun u => G (s, u)) A w (uu x) := by
  have hd : 0 < (x⁻¹ * g * x).val.det := by rw [det_conj, det_gm hg]; exact del_pos hw
  have hl : ls (x⁻¹ * g * x) = s := by rw [ls_inv_mul_mul, hs]
  simp only [Pi.sub_apply, fG, if_pos hd, if_true, hl, uu_conjugate hx hg, pp_conjugate hx hg, ConjugateDifferenceIntegrand, ConjugateRadialParameter, Bool.false_eq_true, if_false]
  rfl
theorem slice_cc (hG : IsContinuousCompactSupport₈ G) (s : ℝ) : Continuous (fun u => G (s, u)) ∧ HasCompactSupport (fun u => G (s, u)) := by
  refine ⟨hG.1.comp (by fun_prop), HasCompactSupport.intro (hG.2.isCompact.image continuous_snd) fun u hu => ?_⟩
  exact image_eq_zero_of_notMem_tsupport fun h => hu ⟨_, h, rfl⟩
theorem ls_continuous : Continuous ls := by
  unfold ls
  exact Continuous.log (Units.continuous_val.matrix_det) det_ne
theorem gl_compact (M M' : ℝ) : IsCompact {x : RealGL2 | (∀ i j, |x.val i j| ≤ M) ∧ ∀ i j, |(x⁻¹).val i j| ≤ M'} := by
  have hS : ∀ M : ℝ, IsCompact {a : Matrix (Fin 2) (Fin 2) ℝ | ∀ i j, |a i j| ≤ M} := fun M => by
    have h := isCompact_univ_pi (ι := Fin 2) fun _ => isCompact_univ_pi (ι := Fin 2) fun _ => isCompact_Icc (a := -M) (b := M)
    have e : ({a | ∀ i j, |a i j| ≤ M} : Set (Fin 2 → Fin 2 → ℝ)) =
        Set.univ.pi fun _ : Fin 2 => Set.univ.pi fun _ : Fin 2 => Set.Icc (-M) M := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc, abs_le]
    exact e ▸ h
  have h2 := (hS M).prod ((hS M').image MulOpposite.continuous_op)
  have h3 := Units.isClosedEmbedding_embedProduct.isCompact_preimage h2
  have e : {x : RealGL2 | (∀ i j, |x.val i j| ≤ M) ∧ ∀ i j, |(x⁻¹).val i j| ≤ M'} =
      (Units.embedProduct (Matrix (Fin 2) (Fin 2) ℝ)) ⁻¹' ({a : Matrix (Fin 2) (Fin 2) ℝ | ∀ i j, |a i j| ≤ M} ×ˢ
        (MulOpposite.op '' {a : Matrix (Fin 2) (Fin 2) ℝ | ∀ i j, |a i j| ≤ M'})) := by
    ext x
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, ⟨(x⁻¹).val, h2, rfl⟩⟩
    · rintro ⟨h1, ⟨a, ha, e⟩⟩
      have : a = (x⁻¹).val := MulOpposite.op_injective e
      subst this
      exact ⟨h1, ha⟩
  exact e ▸ h3
theorem split_eta (μ : Measure RealGL2) [μ.IsMulLeftInvariant] [BorelSpace RealGL2] [IsTopologicalGroup RealGL2] {f : RealGL2 → ℂ}
    (hf : Integrable f μ) : ∫ x, f x ∂μ = ∫ x, (if 0 < x.val.det then f x + f (eta * x) else 0) ∂μ := by
  have hS : MeasurableSet {x : RealGL2 | 0 < x.val.det} :=
    (isOpen_lt continuous_const Units.continuous_val.matrix_det).measurableSet
  obtain ⟨S, hSd⟩ : ∃ S, S = {x : RealGL2 | 0 < x.val.det} := ⟨_, rfl⟩
  rw [← hSd] at hS
  have mem : ∀ x, x ∈ S ↔ 0 < x.val.det := fun x => by rw [hSd]; rfl
  have h1 := integral_add_compl hS hf
  have h2 : ∫ x in Sᶜ, f x ∂μ = ∫ x in S, f (eta * x) ∂μ := by
    have h := integral_mul_left_eq_self (μ := μ) (Sᶜ.indicator f) eta
    rw [← integral_indicator hS.compl, ← h, ← integral_indicator hS]
    congr 1
    funext x
    by_cases hx : x ∈ S
    · have : eta * x ∈ Sᶜ := by
        rw [Set.mem_compl_iff, mem, det_eta]
        have := (mem x).1 hx
        linarith
      rw [Set.indicator_of_mem this, Set.indicator_of_mem hx]
    · have : eta * x ∉ Sᶜ := by
        rw [Set.notMem_compl_iff, mem, det_eta]
        have h0 := not_lt.1 ((mem x).not.1 hx)
        have := lt_of_le_of_ne h0 (det_ne x)
        linarith
      rw [Set.indicator_of_notMem this, Set.indicator_of_notMem hx]
  have h3 : ∫ x, (if 0 < x.val.det then f x + f (eta * x) else 0) ∂μ = ∫ x in S, (f x + f (eta * x)) ∂μ := by
    rw [← integral_indicator hS]
    congr 1
    funext x
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, if_pos ((mem x).1 hx)]
    · rw [Set.indicator_of_notMem hx, if_neg ((mem x).not.1 hx)]
  rw [h3, integral_add hf.integrableOn (hf.comp_mul_left eta).integrableOn, ← h2, h1]
def f0 (G : ℝ × ℝ → ℂ) (β : ℝ → ℂ) (g x : RealGL2) : ℂ := β (ls x) * (fG G true - fG G false) (x⁻¹ * g * x)
theorem entries {x : RealGL2} {D R : ℝ} (hx : 0 < x.val.det) (hD : x.val.det ≤ D) (hP : uu x ≤ R) :
    ∀ i j, |x.val i j| ≤ 1 + 2 * D * (1 + 2 * R) := by
  have e1 : ‖pp x‖ ^ 2 = x.val.det * (1 + uu x) := by rw [norm_pp_sq_eq_det_add, uu]; field_simp
  have e2 : ‖qq x‖ ^ 2 = x.val.det * uu x := by rw [uu]; field_simp
  have hs : x.val 0 0 ^ 2 + x.val 0 1 ^ 2 + x.val 1 0 ^ 2 + x.val 1 1 ^ 2 = 2 * x.val.det * (1 + 2 * uu x) := by
    have := norm_pp_sq x
    have := norm_qq_sq x
    nlinarith
  have hb : 2 * x.val.det * (1 + 2 * uu x) ≤ 2 * D * (1 + 2 * R) := by
    have := zero_le_uu_of_det_pos hx
    have : 0 ≤ 1 + 2 * uu x := by linarith
    have h1 : x.val.det * (1 + 2 * uu x) ≤ D * (1 + 2 * uu x) := mul_le_mul_of_nonneg_right hD this
    have h2 : D * (1 + 2 * uu x) ≤ D * (1 + 2 * R) := mul_le_mul_of_nonneg_left (by linarith) (hx.le.trans hD)
    linarith
  have key : ∀ e : ℝ, e ^ 2 ≤ 2 * D * (1 + 2 * R) → |e| ≤ 1 + 2 * D * (1 + 2 * R) := fun e h => by
    nlinarith [sq_abs e, sq_nonneg (|e| - 1)]
  have n1 := sq_nonneg (x.val 0 0)
  have n2 := sq_nonneg (x.val 0 1)
  have n3 := sq_nonneg (x.val 1 0)
  have n4 := sq_nonneg (x.val 1 1)
  intro i j
  apply key
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> linarith
theorem inv_entries {x : RealGL2} {M E : ℝ} (h : ∀ i j, |x.val i j| ≤ M) (hE : |(x.val.det)⁻¹| ≤ E) :
    ∀ i j, |(x⁻¹).val i j| ≤ E * M := by
  have key : ∀ e : ℝ, |e| ≤ M → |(x.val.det)⁻¹ * e| ≤ E * M := fun e he => by
    rw [abs_mul]
    exact mul_le_mul hE he (abs_nonneg _) ((abs_nonneg _).trans hE)
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, realGL2_inv_apply_zero_zero, realGL2_inv_apply_zero_one, realGL2_inv_apply_one_zero, realGL2_inv_apply_one_one, abs_neg]
  · exact key _ (h 1 1)
  · exact key _ (h 0 1)
  · exact key _ (h 1 0)
  · exact key _ (h 0 0)
theorem ls_eta_mul_eta_of_isGm {g : RealGL2} {A w : ℝ} (h : IsGm g A w) : ls (eta * g * eta) = ls g := by
  rw [ls, ls, det_gm h, det_gm (gm_eta h), neg_sq]
theorem uu_lt_of_integrand_ne_zero {x g : RealGL2} {A w s R : ℝ} (hx : 0 < x.val.det) (hg : IsGm g A w) (hw : w ≠ 0) (hs : ls g = s)
    (hR : ∀ P, R ≤ P → G (s, ConjugateRadialParameter A w P) = 0 ∧ TailIntegral (fun u => G (s, u)) (ConjugateRadialParameter A w P) = 0)
    (hne : (fG G true - fG G false) (x⁻¹ * g * x) ≠ 0) : uu x < R := by
  by_contra h
  obtain ⟨h1, h2⟩ := hR _ (not_lt.1 h)
  exact hne (by rw [phi_conj hx hg hw hs, ConjugateDifferenceIntegrand, h1, h2]; simp)
theorem f0_supp (hG : IsContinuousCompactSupport₈ G) {β : ℝ → ℂ} (hβ : HasCompactSupport β) {g : RealGL2} {A w : ℝ} (hg : IsGm g A w) (hw : w ≠ 0) :
    HasCompactSupport (f0 G β g) := by
  obtain ⟨L, hL⟩ := isBounded_iff_forall_norm_le.1 hβ.isCompact.isBounded
  obtain ⟨R, hR0, hR⟩ := van (A := A) (w := w) (slice_cc hG (ls g)).2 hw
  obtain ⟨M, hM⟩ : ∃ M, M = 1 + 2 * Real.exp L * (1 + 2 * R) := ⟨_, rfl⟩
  refine HasCompactSupport.intro (gl_compact M (Real.exp L * M)) fun x hx => ?_
  by_contra hne
  have hb : β (ls x) ≠ 0 := left_ne_zero_of_mul hne
  have hp : (fG G true - fG G false) (x⁻¹ * g * x) ≠ 0 := right_ne_zero_of_mul hne
  have hl : |ls x| ≤ L := by simpa using hL _ (subset_tsupport _ hb)
  have he : Real.exp (ls x) = |x.val.det| := Real.exp_log_eq_abs (det_ne x)
  have hD : |x.val.det| ≤ Real.exp L := he ▸ Real.exp_le_exp.2 (abs_le.1 hl).2
  have hE : |(x.val.det)⁻¹| ≤ Real.exp L := by
    rw [abs_inv, ← he, ← Real.exp_neg]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 hl).1])
  have hent : ∀ i j, |x.val i j| ≤ M := by
    rcases lt_or_gt_of_ne (det_ne x) with hneg | hpos
    · have hpos' : 0 < (eta * x).val.det := by rw [det_eta]; linarith
      have hxe : x = eta * (eta * x) := by rw [← mul_assoc, eta_eta, one_mul]
      have hp' : (fG G true - fG G false) ((eta * x)⁻¹ * (eta * g * eta) * (eta * x)) ≠ 0 := by
        rw [← conj_eta, ← hxe]; exact hp
      have hu := uu_lt_of_integrand_ne_zero (G := G) hpos' (gm_eta hg) (neg_ne_zero.2 hw) (ls_eta_mul_eta_of_isGm hg)
        (fun P hP => by rw [Uf_neg_eq_Uf]; exact hR P hP) hp'
      have hb := entries hpos' (D := Real.exp L) (by rw [det_eta, ← abs_of_neg hneg]; exact hD) hu.le
      rw [← hM] at hb
      intro i j
      have := hb i j
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, eta_mul_apply_row_zero, eta_mul_apply_row_one, abs_neg] at this ⊢ <;> exact this
    · have hu := uu_lt_of_integrand_ne_zero (G := G) hpos hg hw rfl hR hp
      have hb := entries hpos (D := Real.exp L) (by rw [abs_of_pos hpos] at hD; exact hD) hu.le
      rwa [← hM] at hb
  exact hx ⟨hent, inv_entries hent hE⟩
end QuaternionJacquetLanglands.EllipticOrbitalIntegrals
end
end
section
open scoped ComplexConjugate Classical
open MeasureTheory Filter Matrix Complex
open SimpleTraceFormula (TwistedOrbitalIntegral₂ ElementCentralizer)
noncomputable section
namespace QuaternionJacquetLanglands.EllipticOrbitalIntegrals
variable {G : ℝ × ℝ → ℂ}
theorem core (hS : RealGL2BasicProperties) (μ : Measure RealGL2) [hμ : μ.IsHaarMeasure] {κ : ℝ} (hP : Pol μ κ) (hG : IsContinuousCompactSupport₈ G) {β : ℝ → ℂ}
    (hβc : Continuous β) (hβ : HasCompactSupport β) {g : RealGL2} {A w : ℝ} (hg : IsGm g A w) (hw : w ≠ 0) :
    Integrable (f0 G β g) μ ∧ ∫ x, f0 G β g x ∂μ = -(κ * (∫ s, β s) * TailIntegral (fun u => G (ls g, u)) 0) := by
  have := hS.1
  have := hS.2.1 μ hμ
  have cφ : Continuous (fG G true - fG G false) :=
    (hS.2.2.2.1 G hG true).cc.1.sub (hS.2.2.2.1 G hG false).cc.1
  have cf : Continuous (f0 G β g) := (hβc.comp ls_continuous).mul
    (cφ.comp ((continuous_inv.mul continuous_const).mul continuous_id))
  have hint := cf.integrable_of_hasCompactSupport (μ := μ) (f0_supp hG hβ hg hw)
  refine ⟨hint, ?_⟩
  rw [split_eta μ hint]
  obtain ⟨g0, hg0⟩ : ∃ g0, g0 = fun u => G (ls g, u) := ⟨_, rfl⟩
  obtain ⟨c0, s0⟩ := slice_cc hG (ls g)
  rw [← hg0] at c0 s0 ⊢
  have hF : IsContinuousCompactSupport₈ fun p : ℝ × ℝ => β p.1 * ComponentSum g0 A w |p.2| := by
    refine ⟨(hβc.comp continuous_fst).mul ((Hc_cont c0 s0 hw).comp continuous_snd),
      HasCompactSupport.intro (hβ.isCompact.prod (Hc_supp (A := A) s0 hw).isCompact) fun p hp => ?_⟩
    by_cases h1 : p.1 ∈ tsupport β
    · have h2 : p.2 ∉ tsupport fun P => ComponentSum g0 A w |P| := fun h => hp ⟨h1, h⟩
      have h3 : ComponentSum g0 A w |p.2| = 0 := image_eq_zero_of_notMem_tsupport (f := fun P => ComponentSum g0 A w |P|) h2
      show β p.1 * ComponentSum g0 A w |p.2| = 0
      rw [h3, mul_zero]
    · show β p.1 * ComponentSum g0 A w |p.2| = 0
      rw [image_eq_zero_of_notMem_tsupport h1, zero_mul]
  have hpt : ∀ x : RealGL2, (if 0 < x.val.det then f0 G β g x + f0 G β g (eta * x) else 0) =
      if 0 < x.val.det then β (ls x) * ComponentSum g0 A w |uu x| else 0 := fun x => by
    split_ifs with hx
    · rw [f0, f0, ls_eta_mul, conj_eta, hg0, phi_conj hx hg hw rfl, phi_conj hx (gm_eta hg) (neg_ne_zero.2 hw) (ls_eta_mul_eta_of_isGm hg),
        abs_of_nonneg (zero_le_uu_of_det_pos hx), ← hg0, ← conjugateDifferenceIntegrand_add_neg hw (zero_le_uu_of_det_pos hx)]
      ring
    · rfl
  simp_rw [hpt]
  have hP' := hP _ hF
  simp only at hP'
  rw [hP']
  have hin : ∀ s, ∫ u in Set.Ioi (0 : ℝ), β s * ComponentSum g0 A w |u| = β s * -TailIntegral g0 0 := fun s => by
    have : ∫ u in Set.Ioi (0 : ℝ), β s * ComponentSum g0 A w |u| = ∫ u in Set.Ioi (0 : ℝ), β s * ComponentSum g0 A w u :=
      setIntegral_congr_fun measurableSet_Ioi fun u hu => by simp [abs_of_pos (Set.mem_Ioi.1 hu)]
    rw [this, integral_const_mul, integral_componentSum c0 s0 hw]
  simp_rw [hin]
  rw [integral_mul_const]
  ring
theorem inner_t {γ : RealGL2} (ν : Measure (ElementCentralizer γ)) (c : NNReal) (hmap : ν.map (fun t => ls t.1) = c • (volume : Measure ℝ))
    {β : ℝ → ℂ} (hβc : Continuous β) (x : RealGL2) :
    ∫ t : ElementCentralizer γ, β (ls (t.1 * x)) ∂ν = (c : ℝ) * ∫ s, β s := by
  have cl : Continuous fun t : ElementCentralizer γ => ls t.1 := ls_continuous.comp continuous_subtype_val
  have h := integral_map (μ := ν) (f := fun s => β (s + ls x)) cl.aemeasurable
    (hβc.comp (by fun_prop)).aestronglyMeasurable
  simp only [additiveMap_mul_realGL2]
  rw [← h, hmap, integral_smul_nnreal_measure, integral_add_right_eq_self (fun s => β s) (ls x)]
  simp [NNReal.smul_def]
theorem elliptic_orbital_integral_eq (hS : RealGL2BasicProperties) (hQ : SimpleTraceFormula.QuotientIntegralExistence) (μ : Measure RealGL2) [hμ : μ.IsHaarMeasure] {κ : ℝ} (hP : Pol μ κ) (hG : IsContinuousCompactSupport₈ G) {γ : RealGL2}
    (hirr : Irreducible γ.val.charpoly) (ν : Measure (ElementCentralizer γ)) [hν : ν.IsHaarMeasure] (c : NNReal)
    (hmap : ν.map (fun t => ls t.1) = c • (volume : Measure ℝ)) {β : ℝ → ℂ}
    (hβc : Continuous β) (hβ : HasCompactSupport β) :
    ((c : ℝ) : ℂ) * (∫ s, β s) * TwistedOrbitalIntegral₂ (ElementCentralizer γ).subtype ν μ id γ (fG G true - fG G false) =
      -(κ * (∫ s, β s) * tl G (ls γ) 0) := by
  have := hS.1
  have := hS.2.1 μ hμ
  obtain ⟨y, g, A, w, hw, hg, hγ⟩ := ell_form γ hirr
  have cT : IsClosed (ElementCentralizer γ : Set RealGL2) := Set.isClosed_centralizer _
  have := SimpleTraceFormula.LG.sub _ cT
  have := SimpleTraceFormula.IsTwoSidedHaarMeasure.of_comm' ν fun a b => Subtype.ext (SimpleTraceFormula.ProperConjugation.elementCentralizer_comm_of_separable (by norm_num) hirr.separable _ a.2 _ b.2)
  have q5 := (hQ (ElementCentralizer γ) RealGL2 ν μ (ElementCentralizer γ).subtype cT.isClosedEmbedding_subtypeVal).2.2.2.2.1
  have cφ : Continuous (fG G true - fG G false) :=
    (hS.2.2.2.1 G hG true).cc.1.sub (hS.2.2.2.1 G hG false).cc.1
  obtain ⟨F, hF⟩ : ∃ F : RealGL2 → ℂ, F = fun x => β (ls x) * (fG G true - fG G false) (x⁻¹ * γ * x) := ⟨_, rfl⟩
  have cF : Continuous F := hF ▸ (hβc.comp ls_continuous).mul (cφ.comp ((continuous_inv.mul continuous_const).mul continuous_id))
  have hβ' : HasCompactSupport fun s => β (s + ls y) := hβ.comp_homeomorph (Homeomorph.addRight (ls y))
  obtain ⟨h1, h2⟩ := core (G := G) (β := fun s => β (s + ls y)) hS μ hP hG (hβc.comp (by fun_prop)) hβ' hg hw
  have hFf : ∀ x, F x = f0 G (fun s => β (s + ls y)) g (y⁻¹ * x) := fun x => by
    have e1 : ls (y⁻¹ * x) + ls y = ls x := by
      rw [add_comm, ← additiveMap_mul_realGL2, mul_inv_cancel_left]
    have e2 : (y⁻¹ * x)⁻¹ * g * (y⁻¹ * x) = x⁻¹ * γ * x := by rw [hγ]; group
    rw [hF, f0, e1, e2]
  have hFi : Integrable F μ := by
    have := h1.comp_mul_left y⁻¹
    exact this.congr (Eventually.of_forall fun x => (hFf x).symm)
  have hFv : ∫ x, F x ∂μ = ∫ x, f0 G (fun s => β (s + ls y)) g x ∂μ := by
    simp_rw [hFf]
    exact integral_mul_left_eq_self _ y⁻¹
  have q := (q5 F cF.measurable hFi).2
  have hin : ∀ x, ∫ t : ElementCentralizer γ, F ((ElementCentralizer γ).subtype t * x) ∂ν =
      ((c : ℝ) * ∫ s, β s) * (fG G true - fG G false) (x⁻¹ * γ * x) := fun x => by
    have e : ∀ t : ElementCentralizer γ, F ((ElementCentralizer γ).subtype t * x) = β (ls (t.1 * x)) * (fG G true - fG G false) (x⁻¹ * γ * x) := fun t => by
      have hc : t.1 * γ = γ * t.1 := Subgroup.mem_centralizer_singleton_iff.1 t.2
      have e2 : (t.1 * x)⁻¹ * γ * (t.1 * x) = x⁻¹ * γ * x := by
        rw [_root_.mul_inv_rev, mul_assoc, mul_assoc, ← mul_assoc γ, ← hc]; group
      simp only [hF, Subgroup.subtype_apply, e2]
    simp_rw [e]
    rw [integral_mul_const, inner_t ν c hmap hβc]
  simp_rw [hin] at q
  rw [integral_const_mul, hFv, h2, integral_add_right_eq_self (fun s => β s) (ls y)] at q
  have hls : ls γ = ls g := by
    have := ls_inv_mul_mul y⁻¹ g
    rw [inv_inv] at this
    rw [hγ, this]
  rw [hls]
  exact q
end QuaternionJacquetLanglands.EllipticOrbitalIntegrals
namespace QuaternionJacquetLanglands
theorem ellipticOrbitalIntegrals_of_abelTransformEquality (hS : RealGL2BasicProperties) (hQ : SimpleTraceFormula.QuotientIntegralExistence) (hA : AbelTransformEquality) : EllipticOrbitalIntegrals₂ := by
  intro μ hμ κ hP γ ν c hirr hν hmap f hf
  obtain ⟨G, hG, hf⟩ := hf
  rw [hf true, hf false, (hA G hG).2.2 (ls γ)]
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hc : Continuous fun s : ℝ => ((b.normed volume s : ℝ) : ℂ) := Complex.continuous_ofReal.comp b.continuous_normed
  have hs : HasCompactSupport fun s : ℝ => ((b.normed volume s : ℝ) : ℂ) :=
    b.hasCompactSupport_normed.comp_left Complex.ofReal_zero
  have hI : ∫ s : ℝ, ((b.normed volume s : ℝ) : ℂ) = 1 := by
    rw [integral_complex_ofReal, b.integral_normed]; simp
  have := EllipticOrbitalIntegrals.elliptic_orbital_integral_eq hS hQ μ hP hG hirr ν c hmap hc hs
  rw [hI] at this
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp only [mul_one] at this
  rw [this]
  field_simp
end QuaternionJacquetLanglands
end
end
