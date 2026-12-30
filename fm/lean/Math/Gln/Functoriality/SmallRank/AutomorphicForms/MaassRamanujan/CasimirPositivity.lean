import Gln.Functoriality.SmallRank.AutomorphicForms.ModelComparison.CasimirLaplacian
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathGeneralLinear.FinitePart
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormDecay.Abstract
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassForms.AdelicLift
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Statements
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.SphericalQuotient
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassForms.ModerateGrowthDecay
section
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
open Matrix Filter Topology MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.CM
section
variable {P : Submodule ℂ (G2R → ℂ)} {Φ : (G2R → ℂ) →ₗ[ℂ] (G2R → ℂ)} {u : G2R → ℂ}
theorem rot_per : Function.Periodic rot (2 * Real.pi) := fun θ => Units.ext (by rw [exp_W, exp_W]; simp)
theorem avg (gk : IsGK P) (h : u ∈ P) : ∃ u0 ∈ P, LieDerivativeGL RotationGeneratorMatrix u0 = 0 ∧ NoFix (u - u0) := by
  let U := Submodule.span ℂ ((fun k => SymplecticTransfer.rt k u) '' (UnitaryMaximalCompact ℝ (Fin 2) : Set _))
  have : FiniteDimensional ℂ U := (gk u h).2.1
  have le : U ≤ P := Submodule.span_le.2 (by rintro _ ⟨k, a, rfl⟩; exact (gk u h).2.2.1 k a)
  let r : ℝ → U := fun θ => ⟨_, rightTranslate_mem_span_image u (rot_mem θ)⟩
  have cu (g) : Continuous fun θ => u (g * rot θ) := (continuous_of_smoothG₃ (gk u h).1).comp (continuous_const.mul (exp_cont RotationGeneratorMatrix))
  have k (L : U →ₗ[ℂ] ℂ) : Continuous fun θ => L (r θ) :=
    L.continuous_of_finiteDimensional.comp ((continuous_pi cu).subtype_mk _)
  let b := Module.finBasis ℂ U
  let u0 : G2R → ℂ := fun g => (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, u (g * rot θ)
  have e : u0 = ∑ i, ((2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, b.coord i (r θ)) • (b i).1 := by
    ext g
    have hh (θ) : u (g * rot θ) = ∑ i, b.coord i (r θ) * (b i).1 g := by
      have := congrFun (congrArg Subtype.val (b.sum_repr (r θ))) g
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
      exact this.symm
    simp only [u0, hh, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [intervalIntegral.integral_finset_sum (f := fun i θ => b.coord i (r θ) * (b i).1 g) fun i _ => ((k _).mul continuous_const).intervalIntegrable _ _,
      Finset.mul_sum]
    simp only [intervalIntegral.integral_mul_const, mul_assoc]
  have iv (g t) : u0 (g * rot t) = u0 g := by
    simp only [u0, mul_assoc g, ← expG_add]
    have p : Function.Periodic (fun θ => u (g * rot θ)) (2 * Real.pi) := fun θ => by simp only [rot_per θ]
    rw [intervalIntegral.integral_comp_add_left (fun θ => u (g * rot θ)), add_zero, p.intervalIntegral_add_eq t 0,
      zero_add]
  refine ⟨u0, e ▸ le (U.sum_mem fun i _ => U.smul_mem _ (b i).2), funext fun g => ?_, fun g => ?_⟩
  · simp only [lieDerivativeAlong, MonoidHom.id_apply, iv]; simp
  · simp only [Pi.sub_apply, iv]
    rw [intervalIntegral.integral_sub ((cu g).intervalIntegrable _ _) intervalIntegrable_const]
    have := Real.pi_ne_zero
    simp [u0]
    field_simp
    simp
theorem zero' (S : Sys P Φ) (n : ∀ f ∈ P, LieDerivativeGL RotationGeneratorMatrix f = 0 → Φ f = 0) (h : u ∈ P) (e : Φ (LieDerivativeGL RotationGeneratorMatrix u) = 0) : Φ u = 0 := by
  obtain ⟨u0, m, a, b⟩ := avg S.gk h
  have := S.zero (sub_mem h m) b (by
    rw [sub_eq_add_neg, ← neg_one_smul ℂ u0, lieDerivativeGL_add (S.sm h) (S.sm (P.smul_mem _ m)), lieDerivativeGL_smul, a]; simp [e])
  rwa [map_sub, n u0 m a, sub_zero] at this
theorem ind' (S : Sys P Φ) (n : ∀ f ∈ P, LieDerivativeGL RotationGeneratorMatrix f = 0 → Φ f = 0) {σ : ℂ} (hσ : σ ^ 2 = 1) (m : ℕ) : ∀ u ∈ P,
    Φ (LieDerivativeGL RotationGeneratorMatrix u) = (2 * σ * m * Complex.I) • Φ u → Φ u = 0 := by
  induction m with
  | zero => exact fun u h e => zero' S n h (by simpa using e)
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
theorem vanish' (S : Sys P Φ) (n : ∀ f ∈ P, LieDerivativeGL RotationGeneratorMatrix f = 0 → Φ f = 0) (h : u ∈ P) : Φ u = 0 := by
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
  · exact v0 (ind' S n (σ := 1) (by simp) m v hv (by rw [e, this]; simp))
  · exact v0 (ind' S n (σ := -1) (by simp) m v hv (by rw [e, this]; simp))
end
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
variable {ν : Measure H} [SFinite ν] {σ J P T} (U : Uni ν σ J P T)
include U
theorem upos (hi : ∀ ψ ∈ σ, eLpNorm ψ 2 ν = 0 → ψ = 0) {f} (h : f ∈ P) (hW : LieDerivativeGL RotationGeneratorMatrix f = 0) {μ : ℂ}
    (e : CasimirGL2 f = -μ • f) (hμ : μ.re ≤ 0) : T (LieDerivativeGL UpperNilpotentMatrix f) = 0 ∧ T (LieDerivativeGL HalfCartanMatrixElement f) = 0 ∧ LieDerivativeGL LowerNilpotentMatrix f = LieDerivativeGL UpperNilpotentMatrix f := by
  let τ0 : σ →ₗ[ℂ] Lp ℂ 2 ν :=
    { toFun := fun ψ => (U.l2 _ ψ.2).2.toLp _
      map_add' := fun a b => MemLp.toLp_add _ _
      map_smul' := fun c a => MemLp.toLp_const_smul _ _ }
  obtain ⟨τ, hτ⟩ := τ0.exists_extend
  have nτ : ∀ ψ ∈ σ, ‖τ ψ‖ₑ = eLpNorm ψ 2 ν := fun ψ m => by
    rw [show τ ψ = τ0 ⟨ψ, m⟩ from LinearMap.congr_fun hτ ⟨ψ, m⟩]; exact Lp.enorm_toLp (U.l2 _ m).2
  have n2 (y) : ∀ ψ ∈ σ, ‖τ (rt y ψ)‖ = ‖τ ψ‖ := fun ψ m => by
    rw [← toReal_enorm, nτ _ (U.inv _ _ m), U.nrm _ m, ← nτ _ m, toReal_enorm]
  have iv (y) {a b} (ha : a ∈ σ) (hb : b ∈ σ) : inner ℂ (τ (rt y a)) (τ (rt y b)) = inner ℂ (τ a) (τ b) := by
    simp only [inner_eq_sum_norm_sq_div_four, ← rightTranslateLinear_apply, ← map_smul, ← map_add, ← map_sub]
    simp only [rightTranslateLinear_apply]
    rw [n2 _ _ (add_mem ha hb), n2 _ _ (sub_mem ha hb), n2 _ _ (add_mem ha (σ.smul_mem _ hb)),
      n2 _ _ (sub_mem ha (σ.smul_mem _ hb))]
  have d (b : Lp ℂ 2 ν) {f} (h : f ∈ P) (X) := U.der (innerₛₗ ℂ b ∘ₗ τ) (C := ‖b‖₊) (fun ψ m => by
    rw [← nτ ψ m]
    exact ENNReal.coe_le_coe.2 (nnnorm_inner_le_nnnorm b (τ ψ))) h X
  have sk {f g} (hf : f ∈ P) (hg : g ∈ P) (X) :
      inner ℂ (τ (T g)) (τ (T (LieDerivativeGL X f))) = -inner ℂ (τ (T (LieDerivativeGL X g))) (τ (T f)) := by
    have a := d (τ (T g)) hf X
    have b := ((d (τ (T f)) hg X).scomp_of_eq (0 : ℝ) (hasDerivAt_neg (0 : ℝ)) (by simp)).star
    refine a.unique ((b.congr_deriv (by simp)).congr_of_eventuallyEq (.of_forall fun t => ?_))
    simp only [LinearMap.comp_apply, innerₛₗ_apply_apply, Function.comp_apply, RCLike.star_def, inner_conj_symm]
    rw [← iv (J (matrixExpGL X (-t))) (U.map g hg).1 (U.inv _ _ (U.map f hf).1), CM.rightTranslate_rightTranslate₃, ← map_mul, ← expG_add,
      neg_add_cancel, expG_zero, map_one, show rt 1 (T f) = T f by ext; simp [rt]]
  have l (X) := (U.gk f h).2.2.2 X
  have mn : LieDerivativeGL LowerNilpotentMatrix f = LieDerivativeGL UpperNilpotentMatrix f := by
    rw [show UpperNilpotentMatrix = LowerNilpotentMatrix + RotationGeneratorMatrix by ext i j; fin_cases i <;> fin_cases j <;> simp [UpperNilpotentMatrix, LowerNilpotentMatrix, RotationGeneratorMatrix], LD_add_left (U.gk f h).1, hW,
      add_zero]
  have : inner ℂ (τ (T f)) (τ (T (CasimirGL2 f))) = -((‖τ (T (LieDerivativeGL HalfCartanMatrixElement f))‖ ^ 2 + ‖τ (T (LieDerivativeGL UpperNilpotentMatrix f))‖ ^ 2 : ℝ) : ℂ) := by
    simp only [CasimirGL2, map_add, map_smul, inner_add_right, inner_smul_right, sk (l _) h]
    simp only [show lieDerivativeAlong (MonoidHom.id _) LowerNilpotentMatrix f = lieDerivativeAlong (MonoidHom.id _) UpperNilpotentMatrix f from mn]
    simp only [inner_self_eq_norm_sq_to_K]
    push_cast
    simp
    ring
  rw [e, map_smul, map_smul, inner_smul_right, inner_self_eq_norm_sq_to_K] at this
  have r := congrArg Complex.re this
  have r2 : μ.re * ‖τ (T f)‖ ^ 2 = ‖τ (T (LieDerivativeGL HalfCartanMatrixElement f))‖ ^ 2 + ‖τ (T (LieDerivativeGL UpperNilpotentMatrix f))‖ ^ 2 := by
    simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, neg_mul, Complex.neg_re, Complex.ofReal_re, neg_inj,
      Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero] at r
    exact r
  have r3 := mul_nonpos_of_nonpos_of_nonneg hμ (sq_nonneg ‖τ (T f)‖)
  have z (X) (a : ‖τ (T (LieDerivativeGL X f))‖ ^ 2 ≤ 0) : T (LieDerivativeGL X f) = 0 := hi _ (U.map _ (l X)).1 (by
    rw [← nτ _ (U.map _ (l X)).1, norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm a (sq_nonneg _))),
      enorm_zero])
  exact ⟨z _ (by nlinarith [sq_nonneg ‖τ (T (LieDerivativeGL HalfCartanMatrixElement f))‖]), z _ (by nlinarith [sq_nonneg ‖τ (T (LieDerivativeGL UpperNilpotentMatrix f))‖]), mn⟩
theorem map_central_derivative_eq_zero (hZ : ∀ t, J (matrixExpGL 1 t) = 1) {f} (h : f ∈ P) : T (LieDerivativeGL 1 f) = 0 := funext fun g => by
  have := (U.map f h).2.2 1 g
  simp only [hZ] at this
  exact this.unique (hasDerivAt_const _ _)
theorem apply_mul_expG_eq_of_casimir_re_nonpos (hi : ∀ ψ ∈ σ, eLpNorm ψ 2 ν = 0 → ψ = 0) (hZ : ∀ t, J (matrixExpGL 1 t) = 1) {f} (h : f ∈ P)
    (hW : LieDerivativeGL RotationGeneratorMatrix f = 0) {μ : ℂ} (e : CasimirGL2 f = -μ • f) (hμ : μ.re ≤ 0) (X t g) : T f (g * J (matrixExpGL X t)) = T f g := by
  obtain ⟨a, b, c⟩ := upos U hi h hW e hμ
  have s := (U.gk f h).1
  have z : T (LieDerivativeGL X f) = 0 := by
    rw [show X = (X 0 0 - X 1 1) • HalfCartanMatrixElement + ((X 0 1) • UpperNilpotentMatrix + ((X 1 0) • LowerNilpotentMatrix + ((X 0 0 + X 1 1) / 2) • (1 : M2))) by
      ext i j; fin_cases i <;> fin_cases j <;> simp [UpperNilpotentMatrix, LowerNilpotentMatrix, HalfCartanMatrixElement] <;> ring]
    simp only [LD_add_left s, LD_smul_left s, map_add, map_smul, a, b, c, map_central_derivative_eq_zero U hZ h, smul_zero, add_zero]
  have d := Der.at (y := fun t => J (matrixExpGL X t)) (fun s t => by rw [expG_add, map_mul]) ((U.map f h).2.2 X) g
  have := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt) (fun s => by rw [(d s).deriv, z]; rfl) t 0
  simpa [expG_zero] using this
end AutomorphicTensorProduct
end
end
section
open NumberField Matrix MeasureTheory Topology Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicTensorProduct
section
open SymplecticTransfer AdelicSymplecticBasics EisensteinContinuation.N ContinuousLinearMap HeckeIntegralRelation LocalHarmonicAnalysis LocalHarmonicAnalysis.RestrictedProductFlath
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (AdelicSymplecticBasics.Pl F)}
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
theorem spec' (φ) (h : MaassForm.IsBoundedCuspFormGL2 (F := F) (S0 := S0) φ) (h0 : φ ≠ 0) : ∃ ρ, ∃ R : MaassForm.GL2HilbertRealisation ρ, R.pr φ ≠ 0 ∧ ∃ ψ ∈ ρ.ρ,
    ∫ g in ρ.m.D, φ g * starRingEnd ℂ (ψ g) ∂ρ.m.μ ≠ 0 := by
  have hB : BorelSpace ↥(SymplecticTransfer.G1 F S0 (Fin 2)) := by
    first | exact ⟨rfl⟩ | exact Subtype.borelSpace _ | infer_instance
  obtain ⟨ρ, ψ, hψ, ne⟩ := discrete_GL2_finitePart φ h h0
  obtain ⟨pr, hp⟩ := exists_equivariant_projection_lTwoClosure ρ.cusp.1 ρ.m.fd
  have c2 : ∀ f, MaassForm.IsBoundedCuspFormGL2 f → f ∈ C2 _ _ ρ.m.μ ρ.m.D := fun f hf => ⟨hf.1, hf.2.2.1, memLp_two_of_continuous_of_bounded ρ.m hf.1 hf.2.1, hf.2.2.2⟩
  obtain ⟨E, ip, P⟩ := exists_smoothTensorDecomposition_cuspRep ρ.cusp
  have sm : ∀ x, MaassForm.IsSmoothVectorGL2 (piL ρ.cusp) x → x ∈ OpenFixedVectors (ur (piL ρ.cusp)) finiteAdelicLiftGL := fun x hx =>
    mem_of_superset (hx.mem_nhds fun y hy => by rw [lift_iff.1 hy, map_one, map_one]; rfl) fun l hl => hl _ (lift_iff.2 rfl)
  refine ⟨ρ, ⟨piL ρ.cusp, pr, fun f y hf => (hp f (c2 f hf)).1 y, fun x hx s => ?_⟩,
    fun z => ne ((hp φ (c2 φ h)).2 z ψ hψ), ψ, hψ, ne⟩
  obtain ⟨q, q1, q2⟩ := fin1 P (cuspFin_iso_multiplicityRep ρ P) hx (sm x s)
  exact ⟨q, q1, fun x' l y s' hl => lift_iff.1 hl ▸ q2 x' (sm x' s') l⟩
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
theorem eq_zero_of_eLpNorm_two_eq_zero (ρ : CuspFin F S0 (Fin 2)) : ∀ ψ ∈ ρ.ρ, eLpNorm ψ 2 (ρ.m.μ.restrict ρ.m.D) = 0 → ψ = 0 := fun ψ m e => by
  have hB : BorelSpace ↥(SymplecticTransfer.G1 F S0 (Fin 2)) := by
    first | exact ⟨rfl⟩ | exact Subtype.borelSpace _ | infer_instance
  have c := ρ.cusp.1.1 m
  have hm : AEStronglyMeasurable ψ (ρ.m.μ.restrict ρ.m.D) := by
    by_contra hn
    rw [eLpNorm_of_not_aestronglyMeasurable hn] at e
    exact ENNReal.top_ne_zero e
  exact WhittakerL2Bounds.zero_of_norm ρ.m.fd c.1 c.2.1 (by rw [← WhittakerL2Bounds.eLpNorm_two_sq₂ _ hm, e]; simp)
end
end AutomorphicTensorProduct
end
end
section
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
open NumberField Matrix Filter Topology MeasureTheory UpperHalfPlane
open scoped MatrixGroups
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.CM MaassForm
open AdelicSymplecticBasics (Fv toV)
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (AdelicSymplecticBasics.Pl F)} (hA : T.HeckeAbs)
def nG (a : RR F S0) (b : SymplecticTransfer.Af F S0) : AdelicGL2NormOne F S0 := ⟨(nn a, nn b), SymplecticTransfer.mem_normOneAdelicGL_iff.2 (by
  simp [abDet, nn_det, semilocalAbs_one, finiteAdelicAbs_one])⟩
theorem nG_add_eq_mul (a a' : RR F S0) (b b') : nG (a + a') (b + b') = nG a b * nG a' b' :=
  Subtype.ext (Prod.ext (nn_add _ _) (nn_add _ _))
theorem nn_cont {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] : Continuous (nn : A → _) := by
  refine cont_gl ?_ ?_ <;> intro i j <;> fin_cases i <;> fin_cases j <;> simp [nn] <;> fun_prop
variable [Subsingleton (InfinitePlace F)]
theorem jR_mul_eq_mul_jR_conj (w : RP F) (g : AutomorphicRepresentationsGL.GA F (Fin 2)) (k) :
    AutomorphicRepresentationsGL.jR w k * g = g * AutomorphicRepresentationsGL.jR w ((g.1.1 w)⁻¹ * k * (g.1.1 w)⁻¹⁻¹) := by
  refine Prod.ext (Prod.ext (funext fun w' => ?_) (Subsingleton.elim _ _)) (by simp [AutomorphicRepresentationsGL.jR])
  obtain rfl := Subsingleton.elim w w'
  simp [AutomorphicRepresentationsGL.jR, mul_assoc]
theorem noN (ρ : CuspFin F S0 (Fin 2)) (w : RP F) {ψ} (m : ψ ∈ ρ.ρ)
    (h : ∀ X t g, ψ (g * RealPlaceInclusion₂ hA w (matrixExpGL X t)) = ψ g) : ψ = 0 := by
  have c := ρ.cusp.1.1 m
  have l1 (t g) : ψ (RealPlaceInclusion₂ hA w (matrixExpGL UpperNilpotentMatrix t) * g) = ψ g := by
    obtain ⟨g, rfl⟩ : ∃ g', pE o2 hA g' = g := ⟨_, pE_EE_symm o2 hA g⟩
    rw [← h (((g.1.1 w)⁻¹).val * UpperNilpotentMatrix * ((g.1.1 w)⁻¹⁻¹).val) t (pE o2 hA g), expG_conj]
    simp only [RealPlaceInclusion₂, MonoidHom.comp_apply]
    rw [← map_mul, ← map_mul, jR_mul_eq_mul_jR_conj]
  have l2 (x : InfinitePlace F → ℝ) (g) : ψ (nG (x, 0) 0 * g) = ψ g := by
    rw [← l1 (x w.1) g]
    congr 2
    have := liftR_sl_JJ (S0 := S0) hA w (matrixExpGL UpperNilpotentMatrix (x w.1)) (by rw [exp_N]; simp)
    refine Subtype.ext (Prod.ext (Units.ext (Matrix.ext fun i j => ((this.2 i j).trans ?_).symm))
      (Eq.trans ?_ this.1.symm))
    · simp only [sl, exp_N]
      refine Prod.ext (funext fun w' => ?_) ?_
      · obtain rfl := Subsingleton.elim w.1 w'
        fin_cases i <;> fin_cases j <;> simp [nG, nn]
      · fin_cases i <;> fin_cases j <;> simp [nG, nn]
    · exact Units.ext (by simp [nG, nn, one_fin_two])
  have l3 (a b g) : ψ (nG a b * g) = ψ g := by
    have := (dense_fin (F := F) (S0 := S0)).equalizer (g := fun p => ψ (nG (a.1, p.1) p.2 * g)) (h := fun _ => ψ g)
      (c.1.comp (Continuous.mul (Continuous.subtype_mk ((nn_cont.comp (by fun_prop)).prodMk
        (nn_cont.comp continuous_snd)) _) continuous_const)) continuous_const (funext fun q => by
        have e : nG (a.1, fun v : S0 => toV v.1 q) (toFiniteAdelesAway F S0 q) =
            nG (a.1 - (toSemilocalRing F S0 q).1, 0) 0 * nG (toSemilocalRing F S0 q) (toFiniteAdelesAway F S0 q) := by
          rw [← nG_add_eq_mul, zero_add]; congr 1; exact Prod.ext (by simp) (by simp; rfl)
        show ψ (_ * g) = ψ g
        rw [e, mul_assoc, l2]
        exact c.2.1 (nG _ _) (SymplecticTransfer.mem_ΓL.2 ⟨nn q, Prod.ext (nn_map (toSemilocalRing F S0) q) (nn_map (toFiniteAdelesAway F S0) q)⟩) g)
    exact congrFun this (a.2, b)
  obtain ⟨ν, E, q⟩ := LocalHarmonicAnalysis.CuspFormDecay.exists_quotientMeasure_radicalGL (F := F) (S0 := S0) (0 : Fin 2)
  ext g
  have := c.2.2.2 _ ⟨0, ⟨1, by decide⟩, rfl⟩ ν E q g
  have e (u : (adelicUnipotentRadicalGL F S0 (Fin 2) wt0).subgroupOf (AdelicGL2NormOne F S0)) : ψ (u.1 * g) = ψ g := by
    obtain ⟨r1, r2⟩ := SymplecticTransfer.mem_adelicRadicalGL_iff.1 u.2
    rw [show u.1 = nG (u.1.1.1.val 0 1) (u.1.1.2.val 0 1) from Subtype.ext (Prod.ext (rad_nn r1) (rad_nn r2)), l3]
  erw [funext e, setIntegral_const] at this
  have e1 : ν.real E = 1 := congrArg ENNReal.toReal q.2.2.1
  erw [e1, one_smul] at this
  exact this
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
theorem casimir_eigenvalue_pos (ρ : CuspFin F S0 (Fin 2)) (x : HilbertCompletionVector ρ) {lam : ℂ} (h0 : x.Λ ≠ 0) (hw : x.IsWeightZeroVector lam) (w : RP F)
    {P} (gk : IsGK P) (hM : Maps (AutomorphicRepresentationsGL.jR w) P (C0 o2 hA ρ).1) {μ : ℂ} (hμ : ∀ f ∈ P, CasimirGL2 f = -μ • f)
    {z : ℂ} (hz : ∀ f ∈ P, LieDerivativeGL 1 f = z • f) : μ.im = 0 ∧ 0 < μ.re ∧ z = 0 := by
  have hB : BorelSpace ↥(SymplecticTransfer.G1 F S0 (Fin 2)) := by
    first | exact ⟨rfl⟩ | exact Subtype.borelSpace _ | infer_instance
  obtain ⟨T, ℓ, C, U, eℓ, bd, f, hf, nz⟩ := setup hA ρ x h0 w gk hM
  have fm : IsFiniteMeasure (ρ.m.μ.restrict ρ.m.D) := ⟨by simpa using LocalHarmonicAnalysis.symplectic_finite_volume F S0 ρ.m⟩
  have : SigmaFinite (ρ.m.μ.restrict ρ.m.D) := @IsFiniteMeasure.toSigmaFinite _ _ _ fm
  have : SFinite (ρ.m.μ.restrict ρ.m.D) := @instSFiniteOfSigmaFinite _ _ _ this
  have key (ψ) (m : ψ ∈ ρ.ρ) : ∃ c : ℍ → ℂ, ∀ (g : G2R) h,
      ℓ (rt (RealPlaceInclusion₂ hA w g⁻¹) ψ) = star (c (sl g h • I)) := by
    obtain ⟨c, a, b, d⟩ := hw ⟨ψ, m⟩
    exact ⟨c, fun g h => by rw [← d _ _ (liftR_sl_JJ hA w g h), map_inv, eℓ _ (U.inv _ _ m)]; rfl⟩
  have S := U.sys ℓ bd fun ψ m θ => by
    obtain ⟨c, d⟩ := key ψ m
    have s := Real.sin_sq_add_cos_sq θ
    have a := d (rot (-θ)) (by rw [exp_W]; simp; linarith)
    have b := d 1 (by simp)
    rw [show (rot (-θ))⁻¹ = rot θ by rw [rot, expG_neg, inv_inv]] at a
    rw [inv_one, map_one, show rt 1 ψ = ψ by ext; simp [rt]] at b
    rw [a, b]
    rw [rotation_smul_I (exp_W (-θ)), rotation_smul_I (c := 1) (s := 0) (by simp [one_fin_two])]
  have hi : ∀ ψ ∈ ρ.ρ, eLpNorm ψ 2 (ρ.m.μ.restrict ρ.m.D) = 0 → ψ = 0 := eq_zero_of_eLpNorm_two_eq_zero ρ
  obtain ⟨u, hu, hW, un⟩ : ∃ u ∈ P, LieDerivativeGL RotationGeneratorMatrix u = 0 ∧ phi (RealPlaceInclusion₂ hA w) ℓ T u ≠ 0 := by
    by_contra! n
    exact nz (vanish' S n hf)
  have t0 : T u ≠ 0 := fun e => un (funext fun g => by
    show ℓ (rt _ (T u)) = 0
    rw [e, ← rightTranslateLinear_apply, map_zero, map_zero])
  refine ⟨?_, not_le.1 fun le => t0 (noN hA ρ w (U.map u hu).1
    (apply_mul_expG_eq_of_casimir_re_nonpos U hi (JJ_apply_one_parameter hA w) hu hW (hμ u hu) le)), ?_⟩
  · have := congrArg Complex.im (U.real hu (fun e => t0 (hi _ (U.map u hu).1 e)) (hμ u hu))
    simp at this; linarith
  · have := map_central_derivative_eq_zero U (JJ_apply_one_parameter hA w) hu
    rw [hz u hu, map_smul] at this
    exact (smul_eq_zero.1 this).resolve_right t0
theorem central_derivative_principalSeries {e : Fin 2 → ℕ} {u : Fin 2 → ℂ} {f} (h : f ∈ principalSeriesKFinite fun a => chR (e a) (u a)) :
    LieDerivativeGL 1 f = (u 0 + u 1) • f := funext fun g => by
  have a := hasDerivAt_lieDerivativeGL h.1 1 g
  have c (t) : g * matrixExpGL 1 t = matrixExpGL 1 t * g := by
    have := expG_conj g 1 t
    rw [mul_one, Units.mul_inv] at this
    conv_rhs => rw [this]
    simp
  have d : LeftEq f 1 _ := one_fin_two (α := ℝ) ▸ leftEq_diagonal_of_mem_prin h 1 1
  simp only [c, d _ g] at a
  refine a.unique ?_
  have b (c : ℂ) : HasDerivAt (fun t : ℝ => Complex.exp (t * c) * f g) (c * f g) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const c).cexp).mul_const (f g)
  refine (b _).congr_deriv ?_
  simp
theorem noFix_of_mem_prin_of_odd {e : Fin 2 → ℕ} {u : Fin 2 → ℂ} {f} (h : f ∈ principalSeriesKFinite fun a => chR (e a) (u a))
    (o : Odd (e 0 + e 1)) : NoFix f := fun g => by
  have a (g) : f (g * rot Real.pi) = -f g := by
    have c : g * rot Real.pi = rot Real.pi * g := Units.ext (by
      rw [Units.val_mul, Units.val_mul, exp_W]
      ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply])
    rw [c, h.2.2 _ _ (by intro i j; rw [exp_W]; fin_cases i <;> fin_cases j <;> simp), exp_W]
    simp [chR, ← pow_add, o.neg_one_pow]
  have cu : Continuous fun θ => f (g * rot θ) := (continuous_of_smoothG₃ h.1).comp (continuous_const.mul (exp_cont RotationGeneratorMatrix))
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := Real.pi) (cu.intervalIntegrable _ _)
    (cu.intervalIntegrable _ _)]
  have := intervalIntegral.integral_comp_add_right (a := 0) (b := Real.pi) (fun θ => f (g * rot θ)) Real.pi
  simp only [expG_add, ← mul_assoc, a, zero_add, ← two_mul, intervalIntegral.integral_neg] at this
  rw [← this, add_neg_cancel]
theorem maass (ρ : CuspFin F S0 (Fin 2)) (x : HilbertCompletionVector ρ) {lam : ℂ} (h0 : x.Λ ≠ 0) (hw : x.IsWeightZeroVector lam) :
    ∃ e u, RankinSelbergTheory.MaassInf (C0 o2 hA ρ) e u (-u) ∧ lam = 1 / 4 - u ^ 2 ∧ lam.im = 0 ∧ 0 < lam.re := by
  obtain ⟨w0⟩ : Nonempty (InfinitePlace F) := inferInstance
  let w : RP F := ⟨w0, IsTotallyReal.isReal w0⟩
  obtain ⟨β, a, ε, hc, -, -, hM⟩ := (LocalHarmonicAnalysis.parR_iff (C0 o2 hA ρ) w _).2 rfl
  obtain ⟨n, m⟩ := main hA ρ x h0 hw w (isLieKModule_realStandardModule β a ε) hM
  by_cases e : β.blk 0 = β.blk 1
  · refine (n fun f hf => ?_).elim
    have : Fintype.card (β.B (β.blk 0)) = 2 := by
      rw [Fintype.card_subtype, Finset.filter_true_of_mem (by simp [Fin.forall_fin_two, e])]; simp
    rw [hc] at this
    rcases ha : a (β.blk 0) with ⟨c | c, y⟩
    · simp [ha, SymmetricPowerDeduction.RI.dim] at this
    · exact std_nofix e ha hf
  have inj : Function.Injective β.blk := fun i j => by
    fin_cases i <;> fin_cases j <;> simp [e, Ne.symm e]
  have : ∀ i, ∃ c y, a (β.blk i) = (.inl c, y) := fun i => by
    have : Fintype.card (β.B (β.blk i)) = 1 :=
      Fintype.card_eq_one_iff.2 ⟨⟨i, rfl⟩, fun j => Subtype.ext (inj j.2)⟩
    rw [hc] at this
    rcases ha : a (β.blk i) with ⟨c | c, y⟩
    · exact ⟨c, y, rfl⟩
    · simp [ha, SymmetricPowerDeduction.RI.dim] at this
  choose c y hy using this
  obtain ⟨u, ch⟩ : ∃ u : Fin 2 → ℂ, realInducingCharacter β a ε = fun i => chR (c i).1.toNat (u i) :=
    ⟨fun i => y i + (c i).2 * Complex.I, funext fun i => by simp only [realInducingCharacter, hy]⟩
  have le := std_le β a ε
  rw [ch] at le
  have cs : ∀ f ∈ realStandardModule β a ε, CasimirGL2 f = -(1 / 4 - ((u 0 - u 1) / 2) ^ 2) • f := fun f hf => by
    rw [cas_eq_smul_of_mem_prin (le hf), neg_sub]
  have l := m _ cs
  obtain ⟨p1, p2, p3⟩ := casimir_eigenvalue_pos hA ρ x h0 hw w (isLieKModule_realStandardModule β a ε) hM cs fun f hf => central_derivative_principalSeries (le hf)
  have cc : (c 1).1 = (c 0).1 := by
    by_contra ne
    refine n fun f hf => noFix_of_mem_prin_of_odd (le hf) ?_
    revert ne; cases (c 1).1 <;> cases (c 0).1 <;> simp
  have uu : u 1 = -u 0 := by linear_combination p3
  refine ⟨(c 0).1.toNat, u 0, ⟨fun w' => ?_, fun w' => ?_⟩, by rw [l, uu]; ring, l ▸ p1, l ▸ p2⟩
  · obtain rfl := Subsingleton.elim w w'
    refine ⟨_, le.trans (fun f hf => Submodule.subset_span ?_), isLieKModule_realStandardModule β a ε, hM⟩
    convert (show f ∈ principalSeriesKFinite _ from hf) using 3 with i
    fin_cases i <;> simp [cc, uu]
  · exact absurd (IsTotallyReal.isReal w'.1) (InfinitePlace.not_isReal_iff_isComplex.2 w'.2)
end AutomorphicTensorProduct
end
end
section
open NumberField IsDedekindDomain UpperHalfPlane Matrix MeasureTheory Topology CongruenceSubgroup Filter
open scoped MatrixGroups TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicTensorProduct
open MaassForm SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.HeckeIntegralRelation AutomorphicRepresentationsGL.CM
theorem hecke_of {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F} {ρ ρ' : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin 2) v)}
    {z : Fin 2 → ℂ} (hQ : AutomorphicComparison.Quo ((f2 v).InducedFamilySpace z) ρ) (s : ρ.Sph) (h : AutomorphicRepresentationsGL.IsIsomorphicRep (AutomorphicRepresentationsGL.reidx o2.toEquiv ρ) ρ') :
    AutomorphicRepresentationsGL.HeckeM ρ' fun a => (qv v : ℂ) ^ (-z a) := by
  obtain ⟨e0, he0⟩ := h
  let e : ρ.Y ≃ₗ[ℂ] ρ'.Y := e0
  have he : ∀ g y, e (ρ.π g y) = ρ'.π g (e y) := he0
  obtain ⟨T, T1, T2⟩ := hQ
  obtain ⟨y, y0, hk⟩ := s
  have : AutomorphicComparison.IsSubquotientRep ((f2 v).InducedFamilySpace z) ρ' := ⟨_, le_rfl, (f2 v).isRightInvariantSpace_inducedFamilySpace z, e.toLinearMap ∘ₗ T, by
    rw [Submodule.map_comp]; exact Submodule.map_eq_top_iff.2 T1, fun g f hf =>
    (congrArg e (T2 g f hf)).trans (he _ _)⟩
  exact ⟨⟨e y, fun h => y0 (e.injective (h.trans (map_zero e).symm)), fun k h => by rw [← he, hk k h]⟩,
    z, this, fun _ => rfl⟩
variable {S0 : Finset (AdelicSymplecticBasics.Pl RatAsTotallyRealField.K)}
theorem core (M : MaassRamanujanSelberg) (ρ : CuspFin RatAsTotallyRealField.K S0 (Fin 2)) {φ lam} (hb : IsBoundedCuspFormGL2 φ) (h0 : IsWeightZeroEigenfunction lam φ)
    (hn : ∃ ψ ∈ ρ.ρ, ∫ g in ρ.m.D, φ g * starRingEnd ℂ (ψ g) ∂ρ.m.μ ≠ 0) : (∃ x : ℝ, 1 / 4 ≤ x ∧ lam = x) ∧
    ∀ v α, AutomorphicRepresentationsGL.HeckeM ((C0 o2 AutomorphicRepresentationsGL.heckeAbs ρ).loc v) α → ∀ i, ‖α i‖ = 1 := by
  obtain ⟨x, h1, h2⟩ := exists_hilbertCompletionVector_weightZero (LocalHarmonicAnalysis.symplectic_finite_volume _ _) hb h0 hn
  obtain ⟨e, u, m, rfl, i, r⟩ := maass AutomorphicRepresentationsGL.heckeAbs ρ x h1 h2
  have i' : u.re = 0 ∨ u.im = 0 := by simpa [sq, mul_comm, ← two_mul] using i.symm
  have r' : u.re * u.re - u.im * u.im < 1 / 4 := by simpa [sq] using r
  obtain ⟨a, b⟩ := M _ e u (-u) ⟨0, rfl, cen_ext _ _ _⟩ m (by simp) (by
    rcases i' with a | a
    · simp [a]
    · simp only [sub_neg_eq_add, Complex.add_re, abs_lt]
      rw [a] at r'
      constructor <;> nlinarith) (by simpa using i')
  have a : u.re = 0 := by simpa using a
  refine ⟨⟨1 / 4 + u.im ^ 2, by nlinarith [sq_nonneg u.im], ?_⟩, b⟩
  apply Complex.ext <;> simp [sq, a]
theorem bound (M : MaassRamanujanSelberg) {p : ℕ} (hp : p.Prime)
    (v : Pf RatAsTotallyRealField.K S0) (hv : ‖(p : Fv RatAsTotallyRealField.K v.1)‖ = (p : ℝ)⁻¹) {φ : AdelicGL2NormOne RatAsTotallyRealField.K S0 → ℂ} {lam} (h0 : IsWeightZeroEigenfunction lam φ) (hφ : IsBoundedCuspFormGL2 φ)
    (ne : φ ≠ 0) (J : Subgroup (GL (Fin 2) (Af RatAsTotallyRealField.K S0)))
    (hJ : IsOpen (J : Set (GL (Fin 2) (Af RatAsTotallyRealField.K S0))))
    (sm : ∀ l ∈ J, ∀ y, IsNormOneLift l y → rt y φ = φ) (hK : ∀ k ∈ IntegralGLSubgroup v.1 (Fin 2), localToFiniteAdelicGL₂ v k ∈ J) (c : ℂ)
    (hT : ∀ y : Option (Fin p) → AdelicGL2NormOne RatAsTotallyRealField.K S0, (∀ i, IsNormOneLift (localToFiniteAdelicGL₂ v (al _ p hp i)) (y i)) →
      ∑ i, rt (y i) φ = c • φ) : ‖c‖ ≤ 2 * Real.sqrt p := by
  have hF := stArith.1
  have flath := LocalHarmonicAnalysis.RestrictedProductFlath.flathGL2_finitePart (F := RatAsTotallyRealField.K) (S0 := S0)
  obtain ⟨ρ, R, hx, hn⟩ := spec' φ hφ ne
  have fx : ∀ l ∈ J, ∀ y, IsNormOneLift l y → R.B.ρ y (R.pr φ) = R.pr φ := fun l hl y hy => by
    rw [← R.eqv φ y hφ, sm l hl y hy]
  have ls := locallySmooth_of_fixed_by_open R.B _ J hJ fx
  obtain ⟨q, hq, e1⟩ := R.fin _ hx ls
  obtain ⟨cc, hc⟩ := flath ρ v
  obtain ⟨q', hq', e2⟩ := hc _ hq
  have act : ∀ g y, IsNormOneLift (localToFiniteAdelicGL₂ v g) y → cc.π g (q' (q (R.pr φ))) = q' (q (R.pr (rt y φ))) :=
    fun g y hy => ((congrArg (fun x => q' (q x)) (R.eqv φ y hφ)).trans
      ((congrArg q' (e1 _ _ y ls hy)).trans (e2 g _ _ (finitePlaceEmbeddingGL_spec v g)))).symm
  have hk : ∀ k ∈ IntegralGLSubgroup v.1 (Fin 2), cc.π k (q' (q (R.pr φ))) = q' (q (R.pr φ)) := fun k hk => by
    obtain ⟨y, hy⟩ := exists_lift (localToFiniteAdelicGL₂ v k)
    rw [act k y hy, sm _ (hK k hk) y hy]
  have hT' : ∑ i, cc.π (al _ p hp i) (q' (q (R.pr φ))) = c • q' (q (R.pr φ)) := by
    choose y hy using fun i => exists_lift (localToFiniteAdelicGL₂ v (al (Fv RatAsTotallyRealField.K v.1) p hp i))
    have := congrArg (fun f => q' (q (R.pr f))) (hT y hy)
    simp only [map_sum, map_smul] at this
    exact (Finset.sum_congr rfl fun i _ => act _ _ (hy i)).trans this
  obtain ⟨z, hQ⟩ := sphQuo' hF hp hv (AutomorphicComparison.localComponentRep cc) ⟨cc.smooth, cc.irr⟩ hq' hk hT'
  refine stBound _ hF p hp v.1 hv (AutomorphicComparison.localComponentRep cc) (f2 v.1) z _ c Function.injective_id (fun _ _ => rfl) (fun i => ?_)
    hQ hq' hk hT'
  have := (core M ρ hφ h0 hn).2 v.1 _ (hecke_of (ρ := AutomorphicComparison.localComponentRep cc) hQ ⟨_, hq', hk⟩
    ((LocalHarmonicAnalysis.locAll.1 _ _ (C0 o2 AutomorphicRepresentationsGL.heckeAbs ρ) v.1).2.2.1 _ (C0_loc o2 AutomorphicRepresentationsGL.heckeAbs ρ v cc))) i
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (residueCard_pos₃ _), ← Real.rpow_zero (qv v.1),
    Real.rpow_right_inj (residueCard_pos₃ _) (one_lt_residueCard₇ _).ne'] at this
  simpa using this
theorem ram (M : MaassRamanujanSelberg) : Ramanujan := by
  intro N χ lam f p hp a h0 hpN hf ha
  obtain ⟨v, v₀, hne, hv, ho, hN⟩ := (stArith.2 _ stArith.1).2.2 p hp
  obtain ⟨w⟩ : Nonempty (InfinitePlace RatAsTotallyRealField.K) := inferInstance
  obtain ⟨δ, c, d⟩ := exists_delta hp hpN
  have hi := inv_of (S0 := {v₀}) (w := w) stArith stArith.1 (lev_one h0) hf.toIsMaass
  let v' : Pf RatAsTotallyRealField.K {v₀} := ⟨v, by simpa using hne⟩
  have b := bound M hp v' hv (isWeightZeroEigenfunction_adelicLift (w := w) stArith stArith.1 (lev_one h0) hf.toIsMaass)
    (cb2 (w := w) stArith stCuspQ stArith.1 (lev_one h0) hf.toIsMaass)
    (ad_ne stArith stArith.1 (lev_one h0) hf.toIsMaass) (KlA {v₀} {1} N) (isOpen_adelicLevelSubgroup h0)
    (fun l hl y hy => funext fun g => (ad_lift hi hy g.1).trans
      (ad_right hi (one_prod_mem_positiveLevelSubgroup hl) (by rw [rR_one_prod_eq_one, one_smul]) _))
    (fun k hk => mem_adelicLevelSubgroup.2 fun u => by
      by_cases e : u = v'
      · subst e; rw [(finitePlaceEmbeddingGL_spec _ k).1]; exact Kl_unr (hN N hpN) hk
      · rw [(finitePlaceEmbeddingGL_spec v' k).2 u e]; exact one_mem _)
    (Real.sqrt p * a) fun y hy => funext fun g => by
      rw [Finset.sum_apply]
      exact (Finset.sum_congr rfl fun i _ => ad_lift hi (hy i) g.1).trans
        (ad_hecke hp (v := v') hv ho (hN N hpN) c d stArith.1 h0 hf ha g.1)
  have s : 0 < Real.sqrt p := Real.sqrt_pos.2 (by exact_mod_cast hp.pos)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg s.le, mul_comm] at b
  exact le_of_mul_le_mul_right b s
theorem sel (M : MaassRamanujanSelberg) : Selberg := by
  intro Γ lam f hΓ hf
  have ar := stArith
  obtain ⟨N, hL⟩ := lev_cong hΓ
  obtain ⟨w⟩ : Nonempty (InfinitePlace RatAsTotallyRealField.K) := inferInstance
  have c := cb2 (S0 := ∅) (w := w) ar stCuspQ ar.1 hL hf
  obtain ⟨ρ, hρ⟩ := LocalHarmonicAnalysis.RestrictedProductFlath.discrete_GL2_finitePart _ c (ad_ne ar ar.1 hL hf)
  exact (core M ρ c (isWeightZeroEigenfunction_adelicLift ar ar.1 hL hf) hρ).1
theorem e8 : E8 := fun M => ⟨⟨sel M, ram M⟩, selbergMod (sel M), ramanujanMod (ram M)⟩
end AutomorphicTensorProduct
end
end
