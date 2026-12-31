import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Assembly.FamilyStatements
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.KleinSystems.Jets

open Complex Matrix Filter Topology
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.D
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {ν : Fin n} {y : Fin n → ℂ} {f f' : Fn n}

theorem analyticAt_matrix_det₄ {m : ℕ} {M : (Fin n → ℂ) → Mat ℂ m} (h : ∀ i j, AnalyticAt ℂ (fun τ => M τ i j) y) :
    AnalyticAt ℂ (fun τ => (M τ).det) y := by
  simp only [det_apply']
  exact Finset.analyticAt_fun_sum _ fun k _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => h _ _)

theorem analyticAt_matrix_inv_apply {m : ℕ} {M : (Fin n → ℂ) → Mat ℂ m} (h : ∀ i j, AnalyticAt ℂ (fun τ => M τ i j) y) (h0 : (M y).det ≠ 0) (i j) :
    AnalyticAt ℂ (fun τ => (M τ)⁻¹ i j) y := by
  have e : ∀ τ, (M τ)⁻¹ i j = (M τ).det⁻¹ * ((M τ).updateRow j (Pi.single i 1)).det := fun τ => by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, adjugate_apply]; rfl
  simp only [e]
  refine ((analyticAt_matrix_det₄ h).inv h0).mul (analyticAt_matrix_det₄ fun s t => ?_)
  simp only [updateRow_apply]
  split_ifs
  exacts [analyticAt_const, h _ _]

variable (Φ ν) in
def ChartDeriv (f : Fn n) : Fn n := fun y => partialDerivAt ν (fun ξ => f (Φ.sec y ξ)) 0
variable (Φ ν) in
def cv (y : Fin n → ℂ) (t : ℂ) : Fin n → ℂ := Φ.sec y (t • Pi.single ν 1)
variable (Φ ν) in
def sv (y : Fin n → ℂ) : Fin n → ℂ := fderiv ℂ (Φ.sec y) 0 (Pi.single ν 1)

section
variable (h : Pre Φ) (hy : y ∈ Φ.T)
include h hy
theorem chartCurve_zero : cv Φ ν y 0 = y := by rw [cv, zero_smul, (h.chart.2 y hy).2.1]
theorem hasDerivAt_chartCurve : HasDerivAt (cv Φ ν y) (sv Φ ν y) 0 := by
  have h1 : HasDerivAt (fun t : ℂ => t • (Pi.single ν 1 : Fin n → ℂ)) (Pi.single ν 1) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const (Pi.single ν (1 : ℂ) : Fin n → ℂ)
  exact HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) (h.chart.2 y hy).1.differentiableAt.hasFDerivAt h1 (by simp)
theorem eventually_chartCurve_mem : ∀ᶠ t in 𝓝 (0 : ℂ), cv Φ ν y t ∈ Φ.T :=
  (hasDerivAt_chartCurve h hy).continuousAt.eventually (h.dom.1.mem_nhds (by rwa [chartCurve_zero h hy]))
theorem chartDeriv_eq_fderiv (hf : DifferentiableAt ℂ f y) : ChartDeriv Φ ν f y = fderiv ℂ f y (sv Φ ν y) := by
  obtain ⟨a, b, -⟩ := h.chart.2 y hy
  have : HasFDerivAt f (fderiv ℂ f y) (Φ.sec y 0) := by rw [b]; exact hf.hasFDerivAt
  exact congrArg (· (Pi.single ν 1)) (this.comp 0 a.differentiableAt.hasFDerivAt).fderiv
theorem hasDerivAt_chartDeriv (hf : DifferentiableAt ℂ f y) : HasDerivAt (fun t => f (cv Φ ν y t)) (ChartDeriv Φ ν f y) 0 := by
  rw [chartDeriv_eq_fderiv h hy hf]
  exact HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hf.hasFDerivAt (hasDerivAt_chartCurve h hy) (chartCurve_zero h hy).symm
theorem chartDeriv_congr (e : ∀ τ ∈ Φ.T, f τ = f' τ) : ChartDeriv Φ ν f y = ChartDeriv Φ ν f' y := by
  obtain ⟨a, b, -⟩ := h.chart.2 y hy
  have : (fun ξ => f (Φ.sec y ξ)) =ᶠ[𝓝 0] fun ξ => f' (Φ.sec y ξ) :=
    (a.continuousAt.eventually (h.dom.1.mem_nhds (by rwa [b]))).mono fun ξ k => e _ k
  simp only [ChartDeriv, partialDerivAt, this.fderiv_eq]
theorem chartDeriv_eq_of_hasDerivAt {c : ℂ} (hf : DifferentiableAt ℂ f y) (e : ∀ τ ∈ Φ.T, f τ = f' τ)
    (k : HasDerivAt (fun t => f' (cv Φ ν y t)) c 0) : ChartDeriv Φ ν f y = c :=
  (hasDerivAt_chartDeriv h hy hf).unique (k.congr_of_eventuallyEq ((eventually_chartCurve_mem h hy).mono fun _ m => e _ m))
theorem chartDeriv_coord (i) : ChartDeriv Φ ν (fun τ => Φ.y τ i) y = (1 : Mat ℂ n) i ν := by
  have : (fun ξ => Φ.y (Φ.sec y ξ) i) =ᶠ[𝓝 0] fun ξ => Φ.y y i + ξ i :=
    (h.chart.2 y hy).2.2.mono fun ξ k => congrFun k i
  simp only [ChartDeriv, partialDerivAt, this.fderiv_eq]
  rw [((hasFDerivAt_apply i (0 : Fin n → ℂ)).const_add _).fderiv]
  simp [Pi.single_apply, one_apply]
theorem chartDeriv_add (a : DifferentiableAt ℂ f y) (b : DifferentiableAt ℂ f' y) : ChartDeriv Φ ν (f + f') y = ChartDeriv Φ ν f y + ChartDeriv Φ ν f' y :=
  (hasDerivAt_chartDeriv h hy (a.add b)).unique ((hasDerivAt_chartDeriv h hy a).add (hasDerivAt_chartDeriv h hy b))
theorem chartDeriv_mul (a : DifferentiableAt ℂ f y) (b : DifferentiableAt ℂ f' y) :
    ChartDeriv Φ ν (f * f') y = ChartDeriv Φ ν f y * f' y + f y * ChartDeriv Φ ν f' y := by
  have := (hasDerivAt_chartDeriv (ν := ν) h hy (a.mul b)).unique ((hasDerivAt_chartDeriv h hy a).mul (hasDerivAt_chartDeriv h hy b))
  rwa [chartCurve_zero h hy] at this
theorem analyticAt_chartCoord (i) : AnalyticAt ℂ (fun τ => Φ.y τ i) y := analyticAt_pi_iff.1 (h.chart.1 y hy) i
end

theorem chartDeriv_const (c : ℂ) : ChartDeriv Φ ν (fun _ => c) = 0 := by funext y; simp [ChartDeriv, partialDerivAt]

theorem analyticAt_partialDeriv₃ {m} {f : Fn m} {y} (hf : AnalyticAt ℂ f y) (k) : AnalyticAt ℂ (pd k f) y :=
  ((ContinuousLinearMap.apply ℂ ℂ (Pi.single k (1 : ℂ) : Fin m → ℂ)).analyticAt _).comp hf.fderiv

theorem analyticOnNhd_chartDeriv (h : Pre Φ) (hf : AnalyticOnNhd ℂ f Φ.T) : AnalyticOnNhd ℂ (ChartDeriv Φ ν f) Φ.T := by
  let J : (Fin n → ℂ) → Mat ℂ n := fun τ => of fun i j => pd j (fun τ => Φ.y τ i) τ
  have e : ∀ τ ∈ Φ.T, J τ * (of fun j ν => sv Φ ν τ j) = 1 := fun τ t => by
    ext i μ
    rw [← chartDeriv_coord h t, chartDeriv_eq_fderiv h t (analyticAt_chartCoord h t i).differentiableAt, fderiv_eq_partialDeriv_dotProduct]; rfl
  refine AnalyticOnNhd.congr h.dom.1 (f := fun τ => ∑ j, pd j f τ * (J τ)⁻¹ j ν) (fun τ t => ?_) fun τ t => ?_
  · exact Finset.analyticAt_fun_sum _ fun j _ => (analyticAt_partialDeriv₃ (hf τ t) j).mul
      (analyticAt_matrix_inv_apply (fun i j => analyticAt_partialDeriv₃ (analyticAt_chartCoord h t i) j) (det_ne_zero_of_right_inverse (e τ t)) _ _)
  · rw [chartDeriv_eq_fderiv h t (hf τ t).differentiableAt, fderiv_eq_partialDeriv_dotProduct]
    simp only [inv_eq_right_inv (e τ t)]; rfl

variable (Φ) in
def RegularFunctionSubring : Subring (Fn n) where
  carrier := {f | ∃ c : Φ.Reg, ∀ y ∈ Φ.T, f y = c.1 y}
  mul_mem' := fun ⟨a, p⟩ ⟨b, q⟩ => ⟨a * b, fun y t => by simp [p y t, q y t]⟩
  add_mem' := fun ⟨a, p⟩ ⟨b, q⟩ => ⟨a + b, fun y t => by simp [p y t, q y t]⟩
  neg_mem' := fun ⟨a, p⟩ => ⟨-a, fun y t => by simp [p y t]⟩
  one_mem' := ⟨1, fun _ _ => rfl⟩
  zero_mem' := ⟨0, fun _ _ => rfl⟩

theorem mem_regularOnBase_of_regular (h : f ∈ Φ.Reg) : f ∈ RegularFunctionSubring Φ := ⟨⟨f, h⟩, fun _ _ => rfl⟩
theorem regularOnBase_congr (h : f ∈ RegularFunctionSubring Φ) (e : ∀ τ ∈ Φ.T, f' τ = f τ) : f' ∈ RegularFunctionSubring Φ :=
  h.imp fun _ k y t => (e y t).trans (k y t)

variable (Φ ν) in
def Gd (f : Fn n) : Prop := f ∈ RegularFunctionSubring Φ ∧ AnalyticOnNhd ℂ f Φ.T ∧ ChartDeriv Φ ν f ∈ RegularFunctionSubring Φ
theorem Gd.add (h : Pre Φ) (a : Gd Φ ν f) (b : Gd Φ ν f') : Gd Φ ν (f + f') := ⟨add_mem a.1 b.1, a.2.1.add b.2.1,
  regularOnBase_congr (add_mem a.2.2 b.2.2) fun τ t => chartDeriv_add h t (a.2.1 τ t).differentiableAt (b.2.1 τ t).differentiableAt⟩
theorem Gd.mul (h : Pre Φ) (a : Gd Φ ν f) (b : Gd Φ ν f') : Gd Φ ν (f * f') := ⟨mul_mem a.1 b.1, a.2.1.mul b.2.1,
  regularOnBase_congr (add_mem (mul_mem a.2.2 b.1) (mul_mem a.1 b.2.2)) fun τ t =>
    chartDeriv_mul h t (a.2.1 τ t).differentiableAt (b.2.1 τ t).differentiableAt⟩
theorem isGoodFunction_const (c : IntegersAwayFrom₂ K₀ Φ.b) : Gd Φ ν fun _ => c :=
  ⟨mem_regularOnBase_of_regular (Φ.Reg.algebraMap_mem c), analyticOnNhd_const, by rw [chartDeriv_const]; exact zero_mem _⟩
theorem isGoodFunction_coordinate (h : Pre Φ) (i) : Gd Φ ν fun τ => Φ.y τ i := by
  refine ⟨mem_regularOnBase_of_regular (Algebra.subset_adjoin (.inr (.inr ⟨i, rfl⟩))), fun τ t => analyticAt_chartCoord h t i,
    regularOnBase_congr (f := if i = ν then 1 else 0) ?_ fun τ t => ?_⟩
  · split_ifs
    exacts [one_mem _, zero_mem _]
  · rw [chartDeriv_coord h t, one_apply, ite_apply]; rfl
theorem chartGood_polynomial (h : Pre Φ) (P : MP (Fin n) (IntegersAwayFrom₂ K₀ Φ.b)) : Gd Φ ν fun τ => MvPolynomial.aeval (Φ.y τ) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.aeval_C]; exact isGoodFunction_const c
  | add p q a b => simp only [map_add]; exact a.add h b
  | mul_X p i a => simp only [map_mul, MvPolynomial.aeval_X]; exact a.mul h (isGoodFunction_coordinate h i)
theorem d_mem : (fun τ => (MvPolynomial.aeval (Φ.y τ) Φ.d)⁻¹) ∈ RegularFunctionSubring Φ := mem_regularOnBase_of_regular (Algebra.subset_adjoin (.inr (.inl rfl)))
theorem a_mem : Φ.a ∈ RegularFunctionSubring Φ := mem_regularOnBase_of_regular (Algebra.subset_adjoin (.inl rfl))
theorem chartGood_family_function (h : Pre Φ) : Gd Φ ν fun τ => (MvPolynomial.aeval (Φ.y τ) Φ.d)⁻¹ := by
  have a := chartGood_polynomial (ν := ν) h Φ.d
  have b := a.2.1.inv fun τ t => (h.dom.2.2 τ t).1
  refine ⟨d_mem, b, regularOnBase_congr (mul_mem (neg_mem a.2.2) (pow_mem d_mem 2)) fun τ t => ?_⟩
  have := (hasDerivAt_chartDeriv (ν := ν) h t (b τ t).differentiableAt).unique ((hasDerivAt_chartDeriv h t (a.2.1 τ t).differentiableAt).inv
    (by rw [chartCurve_zero h t]; exact (h.dom.2.2 τ t).1))
  rw [chartCurve_zero h t] at this
  exact this.trans (by simp [div_eq_mul_inv])

theorem chart_derivative_condition_a (h : Pre Φ) : Gd Φ ν Φ.a := by
  let E : Polynomial (MP (Fin n) (IntegersAwayFrom₂ K₀ Φ.b)) →+* Fn n := Pi.ringHom fun τ =>
    Polynomial.eval₂RingHom (MvPolynomial.aeval (Φ.y τ)).toRingHom (Φ.a τ)
  have eC : ∀ P, E (Polynomial.C P) = fun τ => MvPolynomial.aeval (Φ.y τ) P := fun P => funext fun _ => Polynomial.eval₂_C _ _
  have eX : E Polynomial.X = Φ.a := funext fun _ => Polynomial.eval₂_X _ _
  have k : ∀ B, E B ∈ RegularFunctionSubring Φ ∧ AnalyticOnNhd ℂ (E B) Φ.T ∧ ChartDeriv Φ ν (E B) - E B.derivative * ChartDeriv Φ ν Φ.a ∈ RegularFunctionSubring Φ := by
    intro B
    induction B using Polynomial.induction_on with
    | C P => simpa [eC, Gd] using chartGood_polynomial (ν := ν) h P
    | add p q a b =>
      simp only [map_add]
      refine ⟨add_mem a.1 b.1, a.2.1.add b.2.1, regularOnBase_congr (add_mem a.2.2 b.2.2) fun τ t => ?_⟩
      simp only [Pi.sub_apply, chartDeriv_add h t (a.2.1 τ t).differentiableAt (b.2.1 τ t).differentiableAt, Pi.mul_apply, Pi.add_apply]
      ring
    | monomial m P a =>
      rw [pow_succ, ← mul_assoc]
      generalize Polynomial.C P * Polynomial.X ^ m = p at a
      simp only [Polynomial.derivative_mul, map_add, map_mul, eX, Polynomial.derivative_X, map_one]
      refine ⟨mul_mem a.1 a_mem, a.2.1.mul h.an.1, regularOnBase_congr (mul_mem a.2.2 a_mem) fun τ t => ?_⟩
      simp only [Pi.sub_apply, chartDeriv_mul h t (a.2.1 τ t).differentiableAt (h.an.1 τ t).differentiableAt, Pi.mul_apply, Pi.add_apply,
        Pi.one_apply]
      ring
  obtain ⟨A, u, w, -, e, z⟩ := h.etale
  refine ⟨a_mem, h.an.1, regularOnBase_congr (mul_mem (mul_mem (neg_mem (k A).2.2) (k w).1) d_mem) fun τ t => ?_⟩
  have e1 := congrFun (congrArg E e) τ
  have e2 : ChartDeriv Φ ν (E A) τ = 0 := (chartDeriv_congr h t (f' := fun _ => 0) z).trans (congrFun (chartDeriv_const 0) τ)
  have e3 : E A τ = 0 := z τ t
  simp only [map_add, map_mul, eC, Pi.add_apply, Pi.mul_apply, e3] at e1
  simp only [Pi.mul_apply, Pi.neg_apply, Pi.sub_apply, e2]
  rw [eq_mul_inv_iff_mul_eq₀ (h.dom.2.2 τ t).1, ← e1]; ring

theorem chartDeriv_mem_regularOnBase (h : Pre Φ) (hf : f ∈ RegularFunctionSubring Φ) : AnalyticOnNhd ℂ f Φ.T ∧ ChartDeriv Φ ν f ∈ RegularFunctionSubring Φ := by
  obtain ⟨⟨c, hc⟩, e⟩ := hf
  have : Gd Φ ν c := by
    clear e
    induction hc using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | rfl | ⟨i, rfl⟩
      exacts [chart_derivative_condition_a h, chartGood_family_function h, isGoodFunction_coordinate h i]
    | algebraMap r => exact isGoodFunction_const r
    | add _ _ _ _ a b => exact a.add h b
    | mul _ _ _ _ a b => exact a.mul h b
  exact ⟨this.2.1.congr h.dom.1 fun τ t => (e τ t).symm, regularOnBase_congr this.2.2 fun τ t => chartDeriv_congr h t e⟩

end MumfordTateTateForms.LG.LevelRing.D
