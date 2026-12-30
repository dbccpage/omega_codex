import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.AdelicTopology
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
open Matrix Filter Topology MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.CM
structure Sys (P : Submodule ℂ (G2R → ℂ)) (Φ : (G2R → ℂ) →ₗ[ℂ] (G2R → ℂ)) : Prop where
  gk : IsGK P
  map : IsGKModuleMap (MonoidHom.id _) P ⊤ Φ
  left : ∀ f ∈ P, ∀ θ h, Φ f (rot θ * h) = Φ f h
variable {P Φ} (S : Sys P Φ) {u : G2R → ℂ}
theorem rot_mem (θ) : rot θ ∈ UnitaryMaximalCompact ℝ (Fin 2) := Loc.mem_unitaryMaximalCompact.2 (by
  rw [exp_W]; ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply] <;> nlinarith [Real.sin_sq_add_cos_sq θ])
theorem lieDerivativeGL_smul (c : ℂ) (v : G2R → ℂ) (X) : LieDerivativeGL X (c • v) = c • LieDerivativeGL X v := by
  ext g; simp [lieDerivativeAlong, deriv_const_mul_field]
include S
theorem Sys.sm (h : u ∈ P) : SmoothG u := (S.gk u h).1
theorem Sys.ld (h : u ∈ P) (X) : LieDerivativeGL X u ∈ P := (S.gk u h).2.2.2 X
theorem Sys.der (h : u ∈ P) (X) : Der (matrixExpGL X) (Φ u) (Φ (LieDerivativeGL X u)) := (S.map u h).2.2 X
theorem Sys.map_lieDerivativeGL (h : u ∈ P) (X) : Φ (LieDerivativeGL X u) = LieDerivativeGL X (Φ u) := funext fun g => (S.der h X g).deriv.symm
theorem Sys.map_lieDerivativeGL_conj_rotation_eq_zero (h : u ∈ P) (g : G2R) : Φ (LieDerivativeGL ((g⁻¹).val * RotationGeneratorMatrix * g.val) u) g = 0 := by
  have := S.der h ((g⁻¹).val * RotationGeneratorMatrix * (g⁻¹⁻¹).val) g
  simp only [expG_conj] at this
  simp only [inv_inv, mul_assoc, mul_inv_cancel_left, S.left u h] at this
  rw [mul_assoc]; exact this.unique (hasDerivAt_const _ _)
theorem Sys.wt (h : u ∈ P) {ν : ℂ} (e : Φ (LieDerivativeGL RotationGeneratorMatrix u) = ν • Φ u) (g) (θ : ℝ) :
    Φ u (g * rot θ) = Complex.exp (θ * ν) * Φ u g := by
  have d (s : ℝ) : HasDerivAt (fun t : ℝ => Complex.exp (-(t * ν)) * Φ u (g * rot t)) 0 s := by
    refine ((((hasDerivAt_id s).ofReal_comp.mul_const ν).neg.cexp).fun_mul
      ((S.der h RotationGeneratorMatrix).at (expG_add _) g s)).congr_deriv ?_
    simp [e]; ring
  have := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt) (fun s => (d s).deriv) θ 0
  simp only [expG_zero, mul_one, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul] at this
  rw [← this, ← mul_assoc, ← Complex.exp_add]; simp
theorem Sys.zero (h : u ∈ P) (n : NoFix u) (e : Φ (LieDerivativeGL RotationGeneratorMatrix u) = (0 : ℂ) • Φ u) : Φ u = 0 := by
  ext g
  let U := Submodule.span ℂ ((fun k => SymplecticTransfer.rt k u) '' (UnitaryMaximalCompact ℝ (Fin 2) : Set _))
  have : FiniteDimensional ℂ U := (S.gk u h).2.1
  let r : ℝ → U := fun θ => ⟨_, rightTranslate_mem_span_image u (rot_mem θ)⟩
  have m := FiniteDimensional.mem_span_of_iInf_ker_le_ker (L := fun x => (LinearMap.proj x) ∘ₗ U.subtype)
    (K := (LinearMap.proj g) ∘ₗ Φ ∘ₗ U.subtype) fun v hv => by
      have : v = 0 := Subtype.ext (funext fun x => (Submodule.mem_iInf _).1 hv x)
      simp [this]
  have k : ∀ L ∈ Submodule.span ℂ (Set.range fun x => (LinearMap.proj x : _ →ₗ[ℂ] ℂ) ∘ₗ U.subtype),
      Continuous (fun θ => L (r θ)) ∧ ∫ θ in (0 : ℝ)..2 * Real.pi, L (r θ) = 0 := fun L hL => by
    induction hL using Submodule.span_induction with
    | mem L a =>
      obtain ⟨x, rfl⟩ := a
      exact ⟨(continuous_of_smoothG₃ (S.sm h)).comp (continuous_const.mul (exp_cont RotationGeneratorMatrix)), n x⟩
    | zero => simp [continuous_const]
    | add a b _ _ x y => exact ⟨x.1.add y.1, by
        simp only [LinearMap.add_apply]
        rw [intervalIntegral.integral_add (x.1.intervalIntegrable _ _) (y.1.intervalIntegrable _ _), x.2, y.2,
          add_zero]⟩
    | smul c a _ x => exact ⟨x.1.const_smul c, by simp [x.2]⟩
  have := (k _ m).2
  have e' (θ) : Φ (SymplecticTransfer.rt (rot θ) u) g = Φ u g := by
    rw [(S.map u h).2.1 _ (rot_mem θ)]; simpa [SymplecticTransfer.rt] using S.wt h e g θ
  simpa [r, e', Real.pi_ne_zero] using this
theorem Sys.eig (h : u ∈ P) (h0 : Φ u ≠ 0) : ∃ u' ∈ P, Φ u' ≠ 0 ∧ ∃ ν : ℂ, Φ (LieDerivativeGL RotationGeneratorMatrix u') = ν • Φ u' := by
  let U := Submodule.span ℂ ((fun k => SymplecticTransfer.rt k u) '' (UnitaryMaximalCompact ℝ (Fin 2) : Set _))
  have : FiniteDimensional ℂ U := (S.gk u h).2.1
  have le : U ≤ P := Submodule.span_le.2 (by rintro _ ⟨k, a, rfl⟩; exact (S.gk u h).2.2.1 k a)
  have st (k) (hk : k ∈ UnitaryMaximalCompact ℝ (Fin 2)) : ∀ v ∈ U, SymplecticTransfer.rt k v ∈ U := fun v hv => by
    induction hv using Submodule.span_induction with
    | mem v a =>
      obtain ⟨k', a, rfl⟩ := a
      convert rightTranslate_mem_span_image u (S := (UnitaryMaximalCompact ℝ (Fin 2) : Set _)) (mul_mem hk a) using 1
      ext g; simp [SymplecticTransfer.rt, mul_assoc]
    | zero => exact zero_mem _
    | add a b _ _ x y => exact add_mem x y
    | smul c a _ x => exact Submodule.smul_mem _ c x
  have cl : ∀ v ∈ U.map Φ, LieDerivativeGL RotationGeneratorMatrix v ∈ U.map Φ := by
    rintro _ ⟨v, hv, rfl⟩
    refine (U.map Φ).closed_of_finiteDimensional.mem_of_tendsto (b := 𝓝[≠] (0 : ℝ))
      (f := fun t : ℝ => t⁻¹ • (SymplecticTransfer.rt (rot t) (Φ v) - Φ v)) (tendsto_pi_nhds.2 fun g => ?_) (.of_forall fun t => ?_)
    · simpa [expG_zero, SymplecticTransfer.rt, S.map_lieDerivativeGL (le hv)] using (S.der (le hv) RotationGeneratorMatrix g).tendsto_slope_zero
    · exact Submodule.smul_of_tower_mem _ _ (sub_mem
        ⟨_, st _ (rot_mem t) v hv, (S.map v (le hv)).2.1 _ (rot_mem t)⟩ ⟨v, hv, rfl⟩)
  let T : Module.End ℂ (U.map Φ) :=
    { toFun := fun v => ⟨_, cl v.1 v.2⟩
      map_add' := by
        rintro ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩
        refine Subtype.ext ?_
        show LieDerivativeGL RotationGeneratorMatrix (Φ a + Φ b) = LieDerivativeGL RotationGeneratorMatrix (Φ a) + LieDerivativeGL RotationGeneratorMatrix (Φ b)
        rw [← map_add, ← S.map_lieDerivativeGL (le (add_mem ha hb)), lieDerivativeGL_add (S.sm (le ha)) (S.sm (le hb)), map_add,
          S.map_lieDerivativeGL (le ha), S.map_lieDerivativeGL (le hb)]
      map_smul' := fun c v => Subtype.ext (lieDerivativeGL_smul c v.1 _) }
  have : Nontrivial (U.map Φ) := ⟨⟨⟨Φ u, u, by
    have := rightTranslate_mem_span_image u (S := (UnitaryMaximalCompact ℝ (Fin 2) : Set _)) (one_mem _)
    rwa [show SymplecticTransfer.rt 1 u = u by ext g; simp [SymplecticTransfer.rt]] at this, rfl⟩, 0, fun e => h0 (congrArg Subtype.val e)⟩⟩
  obtain ⟨ν, hν⟩ := T.exists_eigenvalue
  obtain ⟨⟨_, v, hv, rfl⟩, e⟩ := hν.exists_hasEigenvector
  exact ⟨v, le hv, fun z => e.2 (Subtype.ext z), ν,
    (S.map_lieDerivativeGL (le hv) _).trans (congrArg Subtype.val e.apply_eq_smul)⟩
omit S in
theorem singular_value_decomposition (h : G2R) : ∃ θ φ, (rot θ * h * rot φ).val 0 1 = 0 ∧ (rot θ * h * rot φ).val 1 0 = 0 := by
  obtain ⟨ψ, a⟩ := exists_mul_cos_add_mul_sin_eq_zero (h.val 0 0 * h.val 0 1 + h.val 1 0 * h.val 1 1)
    ((h.val 0 0 ^ 2 + h.val 1 0 ^ 2 - h.val 0 1 ^ 2 - h.val 1 1 ^ 2) / 2)
  obtain ⟨φ, rfl⟩ : ∃ φ, ψ = 2 * φ := ⟨ψ / 2, by ring⟩
  rw [Real.cos_two_mul', Real.sin_two_mul] at a
  have o : (h * rot φ).val 0 0 * (h * rot φ).val 0 1 + (h * rot φ).val 1 0 * (h * rot φ).val 1 1 = 0 := by
    simp [exp_W, mul_apply]; linarith
  suffices ∃ θ, (rot θ * (h * rot φ)).val 0 1 = 0 ∧ (rot θ * (h * rot φ)).val 1 0 = 0 by
    obtain ⟨θ, a⟩ := this; exact ⟨θ, φ, by simpa only [mul_assoc] using a⟩
  generalize h * rot φ = g at o
  obtain ⟨θ, b⟩ := exists_mul_cos_add_mul_sin_eq_zero (g.val 1 0) (-g.val 0 0)
  have d := g.det_ne_zero
  rw [det_fin_two] at d
  have s := Real.sin_sq_add_cos_sq θ
  refine ⟨θ, ?_, ?_⟩ <;> simp [exp_W, mul_apply]
  · have x : Real.cos θ * g.val 0 0 + Real.sin θ * g.val 1 0 ≠ 0 := fun x => d (by
      have p : g.val 0 0 = 0 := by linear_combination Real.cos θ * x - Real.sin θ * b - g.val 0 0 * s
      have q : g.val 1 0 = 0 := by linear_combination Real.sin θ * x + Real.cos θ * b - g.val 1 0 * s
      simp [p, q])
    refine mul_left_cancel₀ x ?_
    linear_combination o + (g.val 0 0 * g.val 0 1 + g.val 1 0 * g.val 1 1) * s -
      (Real.cos θ * g.val 1 1 - Real.sin θ * g.val 0 1) * b
  · linarith
theorem Sys.ode (h : u ∈ P) {σ : ℂ} (hσ : σ ^ 2 = 1) {m : ℕ}
    (e : Φ (LieDerivativeGL RotationGeneratorMatrix u) = (2 * σ * (m + 1) * Complex.I) • Φ u)
    (e' : (2 : ℂ) • Φ (LieDerivativeGL HalfCartanMatrixElement u) = (σ * Complex.I) • Φ (LieDerivativeGL SymmetricSwapMatrix u)) : Φ u = 0 := by
  have dg (p : G2R) (h1 : p.val 0 1 = 0) (h2 : p.val 1 0 = 0) : Φ u p = 0 := by
    have d := p.det_ne_zero
    rw [det_fin_two, h1, zero_mul, sub_zero, mul_ne_zero_iff] at d
    let q : ℝ → ℝ := fun t => p.val 0 0 / p.val 1 1 * Real.exp t
    have q0 (t) : q t ≠ 0 := mul_ne_zero (div_ne_zero d.1 d.2) (Real.exp_ne_zero t)
    have dq (t) : HasDerivAt q (q t) t := (Real.hasDerivAt_exp t).const_mul _
    have k (t) : ((q t - (q t)⁻¹ : ℝ) : ℂ) * Φ (LieDerivativeGL HalfCartanMatrixElement u) (p * matrixExpGL HalfCartanMatrixElement t) =
        -(m + 1) * ((q t + (q t)⁻¹ : ℝ) : ℂ) * Φ u (p * matrixExpGL HalfCartanMatrixElement t) := by
      have l := S.map_lieDerivativeGL_conj_rotation_eq_zero h (p * matrixExpGL HalfCartanMatrixElement t)
      have : ((p * matrixExpGL HalfCartanMatrixElement t)⁻¹).val * RotationGeneratorMatrix * (p * matrixExpGL HalfCartanMatrixElement t).val =
          ((q t + (q t)⁻¹) / 2) • RotationGeneratorMatrix + (((q t)⁻¹ - q t) / 2) • SymmetricSwapMatrix := by
        rw [mul_assoc, Units.inv_mul_eq_iff_eq_mul, Units.val_mul, HalfCartanMatrixElement, exp_D]
        have x : Real.exp t = Real.exp (t * (1 / 2)) * (Real.exp (t * (-1 / 2)))⁻¹ := by
          rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
        have := d.1; have := d.2
        ext i j
        fin_cases i <;> fin_cases j <;> simp [mul_apply, h1, h2, RotationGeneratorMatrix, SymmetricSwapMatrix, q, -one_div, x] <;> field_simp <;> ring
      rw [this, LD_add_left (S.sm h), LD_smul_left (S.sm h), LD_smul_left (S.sm h), map_add, map_smul, map_smul, e] at l
      have e' := congrFun e' (p * matrixExpGL HalfCartanMatrixElement t)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at l e'
      push_cast at l ⊢
      linear_combination (q t - (q t : ℂ)⁻¹) / 2 * e' - σ * Complex.I * l +
        ((q t + (q t : ℂ)⁻¹) * (m + 1) * Φ u (p * matrixExpGL HalfCartanMatrixElement t)) * (Complex.I ^ 2 * hσ + Complex.I_sq)
    have D (t : ℝ) : HasDerivAt (fun t => ((q t - (q t)⁻¹ : ℝ) : ℂ) ^ (m + 1) * Φ u (p * matrixExpGL HalfCartanMatrixElement t)) 0 t := by
      have a : HasDerivAt (fun t => q t - (q t)⁻¹) (q t + (q t)⁻¹) t :=
        ((dq t).fun_sub ((dq t).fun_inv (q0 t))).congr_deriv (by have := q0 t; field_simp; ring)
      refine ((a.ofReal_comp.fun_pow (m + 1)).fun_mul ((S.der h HalfCartanMatrixElement).at (expG_add _) p t)).congr_deriv ?_
      rw [pow_succ, mul_assoc _ _ (Φ (LieDerivativeGL HalfCartanMatrixElement u) _), k]; simp; ring
    have c := is_const_of_deriv_eq_zero (fun s => (D s).differentiableAt) (fun s => (D s).deriv) 0
      (-Real.log |p.val 0 0 / p.val 1 1|)
    have z : q (-Real.log |p.val 0 0 / p.val 1 1|) - (q (-Real.log |p.val 0 0 / p.val 1 1|))⁻¹ = 0 := by
      have := div_ne_zero d.1 d.2
      simp only [q, Real.exp_neg, Real.exp_log (abs_pos.2 this)]
      rcases abs_choice (p.val 0 0 / p.val 1 1) with a | a <;> rw [a] <;> field_simp <;> ring
    have k0 := k 0
    simp only [z, expG_zero, mul_one, Complex.ofReal_zero, zero_pow m.succ_ne_zero, zero_mul, mul_eq_zero,
      pow_eq_zero_iff m.succ_ne_zero] at c k0
    refine c.elim (fun c => ?_) id
    rw [c, zero_mul, eq_comm, mul_eq_zero, mul_eq_zero] at k0
    refine k0.resolve_left (not_or.2 ⟨neg_ne_zero.2 (by exact_mod_cast m.succ_ne_zero), ?_⟩)
    have := q0 0
    rw [Complex.ofReal_eq_zero] at c ⊢
    intro x; exact this (by linarith)
  ext g
  obtain ⟨θ, φ, a, b⟩ := singular_value_decomposition g
  have := dg _ a b
  rw [mul_assoc, S.left u h, S.wt h e] at this
  exact (mul_eq_zero.1 this).resolve_left (Complex.exp_ne_zero _)
theorem Sys.ind (n : ∀ f ∈ P, NoFix f) {σ : ℂ} (hσ : σ ^ 2 = 1) (m : ℕ) : ∀ u ∈ P,
    Φ (LieDerivativeGL RotationGeneratorMatrix u) = (2 * σ * m * Complex.I) • Φ u → Φ u = 0 := by
  induction m with
  | zero => exact fun u h e => S.zero h (n u h) (by simpa using e)
  | succ m ih =>
    intro u h e
    push_cast at e
    have a := S.ld h HalfCartanMatrixElement
    have b := S.ld h SymmetricSwapMatrix
    have WA : RotationGeneratorMatrix * HalfCartanMatrixElement - HalfCartanMatrixElement * RotationGeneratorMatrix = (-1 : ℝ) • SymmetricSwapMatrix := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [HalfCartanMatrixElement, RotationGeneratorMatrix, SymmetricSwapMatrix, mul_apply]
    have WB : RotationGeneratorMatrix * SymmetricSwapMatrix - SymmetricSwapMatrix * RotationGeneratorMatrix = (4 : ℝ) • HalfCartanMatrixElement := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [HalfCartanMatrixElement, RotationGeneratorMatrix, SymmetricSwapMatrix, mul_apply]
    have c (X) : Φ (LieDerivativeGL X (LieDerivativeGL RotationGeneratorMatrix u)) = (2 * σ * (m + 1) * Complex.I) • Φ (LieDerivativeGL X u) := by
      rw [S.map_lieDerivativeGL (S.ld h _), e, lieDerivativeGL_smul, S.map_lieDerivativeGL h]
    have := ih ((2 : ℂ) • LieDerivativeGL HalfCartanMatrixElement u + (-(σ * Complex.I)) • LieDerivativeGL SymmetricSwapMatrix u) (add_mem (P.smul_mem _ a) (P.smul_mem _ b)) (by
      rw [lieDerivativeGL_add (S.sm (P.smul_mem _ a)) (S.sm (P.smul_mem _ b)), lieDerivativeGL_smul, lieDerivativeGL_smul, LD_LD_commutator (S.sm h) RotationGeneratorMatrix HalfCartanMatrixElement,
        LD_LD_commutator (S.sm h) RotationGeneratorMatrix SymmetricSwapMatrix, WA, WB, LD_smul_left (S.sm h), LD_smul_left (S.sm h)]
      simp only [map_add, map_smul, c]
      ext g
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      linear_combination (-2 * Φ (LieDerivativeGL SymmetricSwapMatrix u) g) * (Complex.I ^ 2 * hσ + Complex.I_sq))
    refine S.ode h hσ e ?_
    rw [map_add, map_smul, map_smul, neg_smul, add_neg_eq_zero] at this
    exact this
theorem Sys.vanish (n : ∀ f ∈ P, NoFix f) (h : u ∈ P) : Φ u = 0 := by
  by_contra h0
  obtain ⟨v, hv, v0, ν, e⟩ := S.eig h h0
  obtain ⟨g, hg⟩ := Function.ne_iff.1 v0
  have c : g * rot Real.pi = rot Real.pi * g := Units.ext (by
    rw [Units.val_mul, Units.val_mul, exp_W]
    ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply])
  have := S.wt hv e g Real.pi
  rw [c, S.left v hv, eq_comm, mul_eq_right₀ hg, Complex.exp_eq_one_iff] at this
  obtain ⟨k, hk⟩ := this
  have : ν = 2 * k * Complex.I := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) (by rw [hk]; ring)
  obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
  · exact v0 (S.ind n (σ := 1) (by simp) m v hv (by rw [e, this]; simp))
  · exact v0 (S.ind n (σ := -1) (by simp) m v hv (by rw [e, this]; simp))
end AutomorphicRepresentationsGL.CM
