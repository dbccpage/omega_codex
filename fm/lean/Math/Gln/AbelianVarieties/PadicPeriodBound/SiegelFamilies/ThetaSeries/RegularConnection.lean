import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ThetaSeries.HeatEquationInFrame
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Parts.Frame
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.HeatEquation.CommutingDerivatives

open Complex Matrix Filter Topology
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
namespace D
open AH J
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {ν : Fin n} {y : Fin n → ℂ} {Z : Lin n g} {c : Fin g → ℕ}

variable (Φ ν) in
def al (y : Fin n → ℂ) : Mat ℂ g := (-2⁻¹ : ℂ) • (FrameConnectionMatrix Φ ν y).submatrix (ca g) (na g)
theorem psi0 (i) : Φ.Ψ i 0 = Φ.θ i := by funext y z; simp [Raw.Ψ]

theorem heat_equation_chartDeriv (hS : ShapeRow) (s : Std Φ Z c) (h : Pre Φ) (hy : y ∈ Φ.T) : (al Φ ν y).IsSymm ∧ ∃ γ, ∀ i x,
    ChartDeriv Φ ν (fun τ => Φ.Ψ i x τ 0) y = γ * Φ.Ψ i x y 0 + ct (al Φ ν y) (HessianAtOrigin (Φ.Ψ i x y)) := by
  obtain ⟨β, μ, A, Q, a1, a2, a3⟩ := hS _ _ _ Φ Z c s h
  have e := fun τ t i => psi_shape (i := i) (a3 τ t).2.1 (a3 τ t).2.2.1 (a3 τ t).2.2.2.1 (a3 τ t).2.2.2.2.1 ((a3 τ t).2.2.2.2.2.2 i)
  obtain ⟨b0, b1, b2, b3, b4, -⟩ := a3 y hy
  have hW : (Z (sv Φ ν y)).IsSymm := ((s.rng.2 _).1 ⟨_, rfl⟩).1
  have hM : ∀ i j, HasDerivAt (fun t => Z (cv Φ ν y t) i j) (Z (sv Φ ν y) i j) 0 := fun i j =>
    (LinearMap.toContinuousLinearMap ((entryLinearMap ℂ ℂ i j).comp Z)).hasFDerivAt.comp_hasDerivAt (0 : ℂ) (hasDerivAt_chartCurve h hy)
  generalize Z (sv Φ ν y) = W at hW hM
  have c2 := two_mul_pi_mul_I_ne_zero₂
  have ea : al Φ ν y = (4 * Real.pi * I : ℂ)⁻¹ • (A y * W * (A y)ᵀ) := by
    refine mulVec_injective (funext fun w => funext fun k => ?_)
    obtain ⟨x, p1, p2, p3, -⟩ := flat (ν := ν) h hy 0 w
    have q1 : NormalizedPeriodMatrix (Z y) *ᵥ x = 0 := by
      rw [← nonsing_inv_mul_cancel_left _ (NormalizedPeriodMatrix (Z y)) b1.isUnit, ← b3, ← mulVec_mulVec, p1, mulVec_zero]
    have q2 : (A y)ᵀ *ᵥ w = (-(2 * Real.pi * I : ℂ)) • fs x := by
      rw [← p2, b4, add_mulVec, ← mulVec_mulVec, p1, mulVec_zero, zero_add, mulVec_mulVec, ← Matrix.mul_assoc, ← transpose_mul,
        nonsing_inv_mul _ b1.isUnit, transpose_one, Matrix.one_mul, bot_block_standard_frame_mulVec]
    have hu : HasDerivAt (fun t => NormalizedPeriodMatrix (Z (cv Φ ν y t)) *ᵥ x) (W *ᵥ fs x) 0 := hasDerivAt_pi.2 fun i => by
      simp only [periodMatrix_mulVec_eq]
      exact (HasDerivAt.fun_sum fun j _ => (hM i j).mul_const _).add_const _
    have := (hasDerivAt_pi.1 p3 k).unique ((dot_has (u := fun t => A (cv Φ ν y t) k)
      (hasDerivAt_pi.2 fun j => hasDerivAt_chartDeriv h hy ((a2 k j).1 y hy).differentiableAt) hu).congr_of_eventuallyEq
        ((eventually_chartCurve_mem (ν := ν) h hy).mono fun t m => by simp only [(a3 _ m).2.2.2.1, ← mulVec_mulVec]; rfl))
    simp only [chartCurve_zero h hy, q1, dotProduct_zero, mulVec_zero, zero_add] at this
    simp only [al, smul_mulVec, ← mulVec_mulVec, q2, mulVec_smul, Pi.smul_apply, this, smul_eq_mul]
    change _ * (A y *ᵥ W *ᵥ fs x) k = _
    have : (Real.pi : ℂ) ≠ 0 := by simp
    field_simp
    ring
  have sy : (al Φ ν y).IsSymm := by rw [ea]; exact IsSymm.smul (by simp [IsSymm, hW.eq, Matrix.mul_assoc]) _
  refine ⟨sy, ChartDeriv Φ ν μ y / μ y - ct (al Φ ν y) (Q y), fun i x => ?_⟩
  obtain ⟨d, d1, d2⟩ := heat_equation_change_of_frame (M := fun t => Z (cv Φ ν y t)) (B := (A y)⁻¹) (by rw [chartCurve_zero h hy]; exact (s.sieg y hy).1) sy b2
    (ch (β i)) x (μ y) (by
      rw [ea, Matrix.mul_smul, Matrix.smul_mul, smul_inv_smul₀ c4, Matrix.mul_assoc (A y), nonsing_inv_mul_cancel_left _ _ b1.isUnit,
        Matrix.mul_assoc, ← transpose_mul, nonsing_inv_mul _ b1.isUnit, transpose_one, Matrix.mul_one]
      exact hM)
  rw [chartDeriv_eq_of_hasDerivAt h hy (psi_diff h hy i x) (f' := fun τ => μ τ * ThetaSeriesComplexCharacteristic (Z τ) (ch (β i)) x 0) (fun τ t => by rw [e τ t]; simp only [reframe_apply_zero])
    ((hasDerivAt_chartDeriv h hy (a1 y hy).differentiableAt).mul d1)]
  simp only [chartCurve_zero h hy] at d2 ⊢
  rw [e y hy, d2]
  simp only [reframe_apply_zero]
  field_simp
  ring

theorem heat_inj (hS : ShapeRow) (hI : ImmRow) (s : Std Φ Z c) (h : Pre Φ) (hy : y ∈ Φ.T) {α : Mat ℂ g} {γ : ℂ} (sy : α.IsSymm)
    (k : ∀ i, γ * Φ.θ i y 0 + ct α (HessianAtOrigin (Φ.θ i y)) = 0) : α = 0 := by
  obtain ⟨β, μ, A, Q, -, -, a3⟩ := hS _ _ _ Φ Z c s h
  obtain ⟨b0, b1, b2, b3, b4, -, b5⟩ := a3 y hy
  have T0 : ∀ (Ω : Mat ℂ g) b, ThetaSeriesComplexCharacteristic Ω (ch b) 0 0 = nul Ω b := fun Ω b => by simp [ThetaSeriesComplexCharacteristic, sh, hth, thetaConstantWithChar, nul]
  have := hI g (Z y) ((4 * Real.pi * I : ℂ) • ((A y)⁻¹ * α * (A y)⁻¹ᵀ)) (-γ - ct α (Q y)) (s.sieg y hy).1
    (IsSymm.smul (by simp [IsSymm, sy.eq, Matrix.mul_assoc]) _) fun b => by
      obtain ⟨i, rfl⟩ := β.surjective b
      obtain ⟨d, d1, d2⟩ := heat_equation_change_of_frame (M := fun t => Z y + t • (4 * Real.pi * I : ℂ) • ((A y)⁻¹ * α * (A y)⁻¹ᵀ)) (B := (A y)⁻¹)
        (by simpa using (s.sieg y hy).1) sy b2 (ch (β i)) 0 (μ y) fun i j => by
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          exact (hasDerivAt_mul_const _).const_add _
      have e := psi_shape b1 b2 b3 b4 (b5 i) 0
      have := k i
      simp only [zero_smul, add_zero, T0] at d1 d2
      rw [← psi0, e, d2] at this
      simp only [reframe_apply_zero, T0] at this
      rw [d1.deriv]
      refine mul_left_cancel₀ b0 ?_
      linear_combination this
  have := congrArg (fun M => A y * M * (A y)ᵀ) ((smul_eq_zero.1 this).resolve_left c4)
  simpa [Matrix.mul_assoc, ← transpose_mul, mul_nonsing_inv _ b1.isUnit, mul_nonsing_inv_cancel_left _ _ b1.isUnit] using this

variable {f f' : Fn g}
theorem fold_add (a : AnalyticEverywhere f) (b : AnalyticEverywhere f') (L : List (Fin g)) :
    L.foldr pd (fun z => f z + f' z) = fun z => L.foldr pd f z + L.foldr pd f' z := by
  simpa using fold_sum (G := fun j : Bool => cond j f f') (fun j => by cases j <;> assumption) 1 L
theorem lin0 (a : AnalyticEverywhere f) (C : Mat ℂ g) (k m) : pd m (fun z => (C *ᵥ z) k * f z) = fun z => C k m * f z + (C *ᵥ z) k * pd m f z :=
  funext fun z => by rw [partialDeriv_mul (analyticEverywhere_mulVec C k z).differentiableAt (a z).differentiableAt, partialDeriv_mulVec]
theorem lin2 (a : AnalyticEverywhere f) (C : Mat ℂ g) (k l m) : pd m (pd l fun z => (C *ᵥ z) k * f z) 0 = C k l * pd m f 0 + C k m * pd l f 0 := by
  rw [lin0 a, partialDeriv_add ((a 0).differentiableAt.const_mul _) ((analyticEverywhere_mulVec C k 0).fun_mul (a.pd l 0)).differentiableAt,
    partialDeriv_const_mul₂ (a 0).differentiableAt, lin0 (a.pd l)]
  simp

theorem jet_equations (h : Pre Φ) (hy : y ∈ Φ.T) {α : Mat ℂ g} {γ : ℂ} {i}
    (e : ∀ x, ChartDeriv Φ ν (fun τ => Φ.Ψ i x τ 0) y = γ * Φ.Ψ i x y 0 + ct α (HessianAtOrigin (Φ.Ψ i x y))) (m l) :
    let j : List (Fin g) → Fn n := fun L τ => L.foldr pd (Φ.θ i τ) 0
    ChartDeriv Φ ν (j [m]) y = γ * j [m] y + ∑ s : Fin g × Fin g, α s.1 s.2 * j [m, s.1, s.2] y - ∑ k, FrameConnectionMatrix Φ ν y (ca g k) (ca g m) * j [k] y ∧
    ChartDeriv Φ ν (j [m, l]) y = γ * j [m, l] y + ∑ s : Fin g × Fin g, α s.1 s.2 * j [m, l, s.1, s.2] y + FrameConnectionMatrix Φ ν y (na g m) (ca g l) * j [] y
      - ∑ k, (FrameConnectionMatrix Φ ν y (ca g k) (ca g l) * j [m, k] y + FrameConnectionMatrix Φ ν y (ca g k) (ca g m) * j [l, k] y) := by
  intro j
  have a := function_is_analytic h hy i
  have a1 : ∀ k, AnalyticEverywhere fun z => z k * Φ.θ i y z := fun k z => (analyticEverywhere_coordinate k z).mul (a z)
  have a2 : ∀ k m, pd m (fun z => z k * Φ.θ i y z) 0 = if k = m then Φ.θ i y 0 else 0 := fun k m => by
    simpa [one_apply] using congrFun (lin0 a 1 k m) 0
  have key : ∀ L : List (Fin g), _ := fun L => by
    have := partialDeriv_foldr_partialDeriv_slice_comm (G := fun p => Φ.θ i (Φ.sec y p.1) p.2) (fun w => AnalyticAt.comp_of_eq (h.an.2.2 i (y, w) ⟨hy, trivial⟩)
      (((h.chart.2 y hy).1.comp_of_eq analyticAt_fst rfl).prod analyticAt_snd) (by simp [(h.chart.2 y hy).2.1])) ν L
    change ChartDeriv Φ ν (j L) y = L.foldr pd (fun w => ChartDeriv Φ ν (fun τ => Φ.θ i τ w) y) 0 at this
    have s0 : AnalyticEverywhere fun z => γ * Φ.θ i y z := fun z => analyticAt_const.mul (a z)
    have g1 := fun s : Fin g × Fin g => (a.pd s.2).pd s.1
    have g2 : ∀ C : Mat ℂ g, ∀ k, AnalyticEverywhere fun z => (C *ᵥ z) k * (z k * Φ.θ i y z) := fun C k z => (analyticEverywhere_mulVec C k z).mul (a1 k z)
    have g3 : ∀ C : Mat ℂ g, ∀ k, AnalyticEverywhere fun z => (C *ᵥ z) k * pd k (Φ.θ i y) z := fun C k z => (analyticEverywhere_mulVec C k z).mul (a.pd k z)
    have s1 : AnalyticEverywhere fun z => _ + _ := fun z => (s0 z).fun_add (analyticEverywhere_sum_mul g1 (fun s => α s.1 s.2) z)
    rw [funext (theta_heat_equation_in_frame h hy e), fold_add (fun z => (s1 z).fun_add (analyticEverywhere_sum_mul (g2 _) _ z)) (analyticEverywhere_sum_mul (g3 _) _), fold_add s1 (analyticEverywhere_sum_mul (g2 _) _),
      fold_add s0 (analyticEverywhere_sum_mul g1 _), fold_sum g1, fold_sum (g2 _), fold_sum (g3 _)] at this
    exact this
  have d := fun z => (a z).differentiableAt
  constructor
  · rw [key]
    simp [j, lin0 (a1 _), lin0 (a.pd _), partialDeriv_const_mul₂ (d _), sub_eq_add_neg]
  · rw [key]
    simp only [j, List.foldr, lin2 (a1 _), lin2 (a.pd _), funext fun z => partialDeriv_const_mul₂ (c := γ) (d z) l, partialDeriv_const_mul₂ (a.pd l 0).differentiableAt,
      a2, submatrix_apply, ← Finset.mul_sum, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      (connectionMatrix_symplectic_relations h hy l m).1]
    ring

theorem gr_inj (h : Pre Φ) (N : Nrm Φ) (hy : y ∈ Φ.T) {v : Fin g → ℂ} (e : ∀ i, ∑ k, v k * pd k (Φ.θ i y) 0 = 0) : v = 0 := by
  obtain ⟨r, _, N⟩ := N.1
  have z : ∀ j, ∑ k, v k * pd k (fun z => ∑ i, (r j i : ℂ) * Φ.θ i y z) 0 = 0 := fun j => by
    simp only [partialDeriv_sum_mul (function_is_analytic h hy), Finset.mul_sum, mul_left_comm (v _)]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, e, mul_zero, Finset.sum_const_zero]
  rw [← one_mulVec v, ← (N y hy).2.1]
  funext j
  simp only [mul_comm (v _)] at z
  simp only [mulVec, dotProduct, AH.ThetaFrameMatrixD, of_apply, div_mul_eq_mul_div, ← Finset.sum_div, sub_mul, Finset.sum_sub_distrib, mul_assoc,
    ← Finset.mul_sum, z]
  simp

theorem Cm_eqv (hS : ShapeRow) (hI : ImmRow) (s : Std Φ Z c) (h : Pre Φ) (R : Rel Φ Φ.Reg) (N : Nrm Φ) (J : J2 Φ) {y'} (hy : y ∈ Φ.T)
    (hy' : y' ∈ Φ.T) (σ : ℂ →+* ℂ) (hσ : ∀ f ∈ RegularFunctionSubring Φ, σ (f y) = f y') (a b) : σ (FrameConnectionMatrix Φ ν y a b) = FrameConnectionMatrix Φ ν y' a b := by
  obtain ⟨s1, γ, e⟩ := heat_equation_chartDeriv (ν := ν) hS s h hy
  obtain ⟨s2, γ', e'⟩ := heat_equation_chartDeriv (ν := ν) hS s h hy'
  have j := fun i L => hσ _ (jets h R J i L)
  have d := fun i L => hσ _ (chartDeriv_mem_regularOnBase (ν := ν) h (jets h R J i L)).2
  have nz : ∀ t : ℂ, (∀ i, t * Φ.θ i y' 0 = 0) → t = 0 := fun t k => by
    obtain ⟨c, r, e⟩ := R.1
    rw [← mul_one t, ← (e y' hy').2, Finset.mul_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [mul_left_comm, ← (e y' hy').1, k, mul_zero]
  have k0 : ∀ i, (σ γ - γ') * Φ.θ i y' 0 + ct ((al Φ ν y).map σ - al Φ ν y') (HessianAtOrigin (Φ.θ i y')) = 0 := fun i => by
    have p := congrArg σ (e i 0)
    have q := e' i 0
    have j0 := j i []
    have j2 := fun k m => j i [k, m]
    have d0 := d i []
    simp only [List.foldr] at j0 j2 d0
    simp only [psi0, ct, HessianAtOrigin, of_apply, map_add, map_mul, map_sum, j0, j2, d0] at p q
    simp only [ct, HessianAtOrigin, of_apply, Matrix.sub_apply, map_apply, sub_mul, Finset.sum_sub_distrib]
    linear_combination q - p
  have k1 := heat_inj hS hI s h hy' ((s1.map σ).sub s2) k0
  have k2 : σ γ = γ' := sub_eq_zero.1 (nz _ fun i => by have := k0 i; rw [k1] at this; simpa [ct] using this)
  have k3 : ∀ k m, σ (al Φ ν y k m) = al Φ ν y' k m := fun k m => sub_eq_zero.1 (congrFun (congrFun k1 k) m)
  have k4 : ∀ k m, σ (FrameConnectionMatrix Φ ν y (ca g k) (ca g m)) = FrameConnectionMatrix Φ ν y' (ca g k) (ca g m) := fun k m =>
    sub_eq_zero.1 (congrFun (gr_inj h N hy' (v := fun k => σ (FrameConnectionMatrix Φ ν y (ca g k) (ca g m)) - FrameConnectionMatrix Φ ν y' (ca g k) (ca g m)) fun i => by
      have p := congrArg σ (jet_equations h hy (e i) m m).1
      have q := (jet_equations h hy' (e' i) m m).1
      simp only [map_add, map_sub, map_mul, map_sum, j, d, k2, k3] at p
      simp only [sub_mul, Finset.sum_sub_distrib, List.foldr] at p q ⊢
      linear_combination p - q) k)
  refine Fin.addCases (fun k => ?_) (fun k => ?_) a <;> refine Fin.addCases (fun m => ?_) (fun m => ?_) b
  · exact k4 k m
  · simpa [al, map_ofNat, -Fin.natAdd_eq_addNat] using k3 k m
  · refine sub_eq_zero.1 (nz _ fun i => ?_)
    have p := congrArg σ (jet_equations h hy (e i) k m).2
    have q := (jet_equations h hy' (e' i) k m).2
    simp only [map_add, map_sub, map_mul, map_sum, j, d, k2, k3, k4] at p
    simp only [List.foldr] at p q
    linear_combination q - p
  · rw [(connectionMatrix_symplectic_relations h hy k m).2, (connectionMatrix_symplectic_relations h hy' k m).2, map_neg, k4]

theorem fam_of (hS : ShapeRow) {l} (s : Std Φ Z c) (b : Bas Φ l) (R : Rel Φ Φ.Reg) (N : Nrm Φ)
    (C : ∀ ν i j, (fun y => FrameConnectionMatrix Φ ν y i j) ∈ RegularFunctionSubring Φ) (k : Kl Φ) (a : Ap Φ l) : Φ.Fam l := by
  have J := j2_of b R N
  have h := b.pre
  refine ⟨⟨b.b_dvd.1, b.b_dvd.2.1, b.b_dvd.2.2.1⟩, ⟨b.dom.1, b.dom.2.1, fun y t => (b.dom.2.2 y t).1⟩, b.chart, b.an, b.etale, k,
    R.1, R.2.1, R.2.2, quadratic_wronskian h R J, quadratic_logHessian_numerator h R J, fun ν => ?_, fun ν i => ?_, a⟩
  · choose c hc using C ν
    refine ⟨of c, fun y t i j => ?_⟩
    simp only [of_apply, ← fun i j => hc i j y t]
    exact (congrFun (congrFun (Cm_mul h t) i) j).symm
  · have A : ∀ k m, (fun y => al Φ ν y k m) ∈ RegularFunctionSubring Φ := fun k m => mul_mem (neg_mem J.2.2.2) (C ν _ _)
    obtain ⟨c, r, e⟩ := R.1
    obtain ⟨γ, hγ⟩ := sum_mem (t := Finset.univ) fun i _ => mul_mem (mem_regularOnBase_of_regular (r i).2) (sub_mem (chartDeriv_mem_regularOnBase (ν := ν) h (J.1 i)).2
      (sum_mem (t := Finset.univ) fun k _ => sum_mem (t := Finset.univ) fun m _ => mul_mem (A k m) (J.2.2.1 i k m)))
    choose α hα using A
    refine ⟨fun s => α s.1 s.2, γ, fun y t x => ?_⟩
    obtain ⟨-, γ', e'⟩ := heat_equation_chartDeriv (ν := ν) hS s h t
    have e0 := fun i => e' i 0
    simp only [psi0, ct, HessianAtOrigin, of_apply] at e0
    have : γ.1 y = γ' := by
      simp only [← hγ y t, Finset.sum_apply, Pi.mul_apply, Pi.sub_apply, e0, add_sub_cancel_right, mul_left_comm _ γ', (e y t).1,
        ← Finset.mul_sum, (e y t).2, mul_one]
    simp only [Fintype.sum_prod_type, this, ← fun k m => hα k m y t]
    exact e' i x

end D
open D
theorem connRow_of (hI : ImmRow) (hB : BrgRow) (hS : ShapeRow) (hG : GrowRow) (hR : RegRow) : ConnRow := by
  rintro g p _ io Ω l - - - - ⟨K₀, n, Φ, Z, w, s, b, t, rfl, u, N⟩
  have R : Rel Φ Φ.Reg := u.1.mono fun _ h => h.1
  have h := b.pre
  choose e r e0 he using fun j : Fin n × Fin (g + g) × Fin (g + g) => hR _ _ _ Φ Z 0 l s b R (fun y => FrameConnectionMatrix Φ j.1 y j.2.1 j.2.2) 1 w t
    (fun y t => by
      simp only [FrameConnectionMatrix, mul_apply, of_apply]
      exact Finset.analyticAt_fun_sum _ fun k _ => (analyticOnNhd_chartDeriv h (h.an.2.1 _ _) y t).mul (D.analyticAt_matrix_inv_apply (fun i j => h.an.2.1 i j y t) (D.per_det h t) _ _))
    analyticOnNhd_const (fun _ _ => one_ne_zero) fun σ τ τ' hσ _ _ => by
      simp only [Pi.one_apply, div_one]
      refine Cm_eqv hS hI s h R N (j2_of b R N) τ.2 τ'.2 (σ : ℂ →+* ℂ) (fun f ⟨x, hx⟩ => ?_) _ _
      exact (hσ ⟨fun τ => f τ, (hB _ _ _ Φ h.b_ne _).2 ⟨_, x.2, fun τ => hx τ τ.2⟩⟩).1
  have E : MvPolynomial.aeval (Φ.y w) (∏ j, e j) ≠ 0 := by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun j _ => e0 j
  obtain ⟨a1, a2, a3, a5, a6, a4⟩ := hG _ _ _ Φ Z 0 l s b K₀ le_rfl s.fin Φ.b h.b_ne dvd_rfl (Φ.d * ∏ j, e j) (∏ j, e j)
    (fun z => E (by rw [z, map_zero])) fun x => map_mul _ _ _
  refine ⟨_, _, _, Z, w, a1, a2, ⟨t, by rw [map_mul]; exact mul_ne_zero (b.dom.2.2 w t).1 E⟩, rfl, a4 p io w u,
    fam_of hS a1 a2 (a5 R) (a6 N) fun ν i j => ?_⟩
  obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem e (Finset.mem_univ (ν, i, j))
  obtain ⟨q, q1, q2⟩ := a3 _ (mul_mem (r (ν, i, j)).2 (J.pol_mem m)) 1
  refine ⟨⟨q, q1⟩, fun τ t => ?_⟩
  have z : MvPolynomial.aeval (Φ.y τ) (Φ.d * ∏ j, e j) ≠ 0 := t.2
  rw [hm, map_mul, map_mul] at z
  obtain ⟨z1, z2⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul z)
  have := he (ν, i, j) τ t.1
  change FrameConnectionMatrix Φ ν τ i j = q τ
  rw [q2 τ t, hm, map_mul, Pi.mul_apply]
  field_simp
  simpa [mul_comm] using this

end MumfordTateTateForms.LG.LevelRing
