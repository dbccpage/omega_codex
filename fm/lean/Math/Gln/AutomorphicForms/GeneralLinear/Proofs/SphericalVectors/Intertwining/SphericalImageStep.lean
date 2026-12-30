import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalIntertwining.Operator.Existence
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalIntertwining.Operator.TorusConjugation
import Gln.AutomorphicForms.GeneralLinear.SphericalVectors.UnramifiedPrincipalSeries

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IntertwiningSphericalImageStep
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.LocalIntertwining GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SphericalVectors
open GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc (q_gt)
open GeneralLinearForms.Proofs₂.IntertwiningWhittakerValue (val_simpleRootElement unipotent_simpleRootElement simpleRootElement_continuous inv_simpleRootElement chr_val)
open GeneralLinearForms.Proofs₂.LocalIntertwiningExistence (lI_mem_Kl_of_norm_le stab vol)
open GeneralLinearForms.Proofs₂.LocalIntertwiningEquivariance (simpleReflection_val_eq_swap sI_inv_eq_self perm_toMatrix_apply_eq_ite)

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem uI_mem_Kl_one (C : AdelicGLComponentProperties k n) (i : ℕ) {w : v.adicCompletion k} (h1 : ‖w‖ ≤ 1) : (uI i w : GL (Fin n) _) ∈ PrincipalCongruenceSubgroup₉ v n 1 := by
  have hb : ∀ (x : v.adicCompletion k), ‖x‖ ≤ 1 → ∀ a b : Fin n, ‖(uI i x : GL (Fin n) (v.adicCompletion k)).val a b‖ ≤ 1 := by
    intro x hx a b
    rw [val_simpleRootElement, of_apply]
    split_ifs <;> simp [hx]
  refine ⟨(C.ko v _).2 fun a b => ⟨hb w h1 a b, ?_⟩, fun a b => ?_⟩
  · have : (uI i w : GL (Fin n) (v.adicCompletion k)).inv = (uI i (-w) : GL (Fin n) (v.adicCompletion k)).val := by
      rw [← inv_simpleRootElement]; rfl
    rw [this]; exact hb _ (by rwa [norm_neg]) a b
  · rw [val_simpleRootElement, Matrix.sub_apply, of_apply, Matrix.one_apply]
    split_ifs <;> simp [h1]

theorem sI_mem_Kl_one (C : AdelicGLComponentProperties k n) {i : ℕ} (hi : i + 1 < n) : (sI i : GL (Fin n) (v.adicCompletion k)) ∈ PrincipalCongruenceSubgroup₉ v n 1 := by
  have hb : ∀ a b : Fin n, ‖(sI i : GL (Fin n) (v.adicCompletion k)).val a b‖ ≤ 1 := by
    intro a b
    rw [simpleReflection_val_eq_swap hi, perm_toMatrix_apply_eq_ite]
    split_ifs <;> simp
  refine ⟨(C.ko v _).2 fun a b => ⟨hb a b, ?_⟩, fun a b => ?_⟩
  · have : (sI i : GL (Fin n) (v.adicCompletion k)).inv = (sI i : GL (Fin n) (v.adicCompletion k)).val := by
      conv_rhs => rw [← sI_inv_eq_self hi]
      rfl
    rw [this]; exact hb a b
  · rw [simpleReflection_val_eq_swap hi, Matrix.sub_apply, perm_toMatrix_apply_eq_ite, Matrix.one_apply]
    split_ifs <;> simp

theorem main : AdelicAnalysis.St_bas → LocalZetaFunction.ScaledCharacterConductor → ReductionTheory.St_mat → GodementJacquet.AdicCompletionProperMeasure → LocalZetaFunction.LocallyConstantOfHasLevel → LocalZetaFunction.CongruenceSubgroupConjugate → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → NumberFieldPlaces.St_q1 → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → GodementJacquet.St_nu → LocalZetaFunction.UnipotentSubgroupsCompact → RecurrencesAndSeparation.CoefficientTranslationLinearity → LocalIntertwining.LocalWhittakerFunctionProperties → LocalIntertwining.FamilyWhittakerIsLaurentPolynomial → ReductionTheory.ReductionTheoryDef3 → LocalIntertwining.ReflectionMatrixIdentities → LocalIntertwining.St_N → St_S → IntertwinerSphericalValueAtOne := by
  intro bas _ _ lcF ljC _ cmp _ _ _ _ _ _ _ _ _ _ _ mx N hS k _ _ v n μ _ hM β hβ a b hab
  have Bs := bas k
  have C := cmp k n
  have pr : ProperSpace (v.adicCompletion k) := (lcF k v).1
  have hq := q_gt v
  have hi : a.val + 1 < n := hab ▸ b.isLt
  obtain ⟨hFy, hS1, -⟩ := hS k v n
  have hF := hFy.1 β hβ
  have h11 := hS1 β hβ
  set F := Sph v β with hFd
  have ga : (List.ofFn β).getD a.val 1 = β a := by
    rw [List.getD_eq_getElem _ _ (by simp)]; simp
  have gb : (List.ofFn β).getD (a.val + 1) 1 = β b := by
    rw [List.getD_eq_getElem _ _ (by simpa using hi)]; simp [hab]
  have h0 : (0 : ℂ) ∉ List.ofFn β := by
    intro h; obtain ⟨j, hj⟩ := (List.mem_ofFn' _ _).1 h; exact hβ j hj
  set χ := β a / β b with hχd
  have hχ : χ ≠ 0 := div_ne_zero (hβ a) (hβ b)
  obtain ⟨j₀, hN⟩ := N k v n μ a.val 1 1 hM hi one_ne_zero
  have hN := hN (List.ofFn β) F (by simp) h0 hF
  rw [ga, gb] at hN
  have hG : Continuous fun y : v.adicCompletion k => F (sI a.val * uI a.val y * 1) :=
    (ljC k v n 1 F one_ne_zero hF.2).continuous.comp ((continuous_const.mul (simpleRootElement_continuous a.val)).mul continuous_const)
  have h1 : ∀ (z : v.adicCompletion k) (l : ℤ), ‖z‖ = (q v : ℝ) ^ l → 0 < l → F (sI a.val * uI a.val z * 1) = χ ^ l * ((‖z‖⁻¹ : ℝ) : ℂ) * F 1 := by
    intro z l hz hl
    have hp : (0 : ℝ) < (q v : ℝ) ^ l := by positivity
    have z0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; exact hp.ne hz
    have hn : ‖z⁻¹‖ = (q v : ℝ) ^ (-l) := by rw [norm_inv, hz, _root_.zpow_neg]
    have hle : ‖z⁻¹‖ ≤ 1 := by rw [hn]; exact zpow_le_one_of_nonpos₀ hq.le (by omega)
    have hκ : (lI a.val z⁻¹ : GL (Fin n) _) ∈ PrincipalCongruenceSubgroup₉ v n 1 := lI_mem_Kl_of_norm_le C a.val hle (by simpa using hle)
    let τ : Fin n → (v.adicCompletion k)ˣ := fun j => if j.val = a.val then Units.mk0 (-z⁻¹) (neg_ne_zero.2 (inv_ne_zero z0)) else if j.val = a.val + 1 then Units.mk0 z z0 else 1
    have hτ : ∀ j, (τ j).val = if j.val = a.val then -z⁻¹ else if j.val = a.val + 1 then z else 1 := by
      intro j; simp only [τ]; split_ifs <;> simp
    have e1 := ((mx _ n a.val z 0 hi z0).1 τ hτ).1
    have e2 : sI a.val * uI a.val z * 1 = uI a.val z⁻¹ * dg τ * (1 * lI a.val z⁻¹) := by
      rw [e1]; group
    rw [e2, hF.1 _ τ _ (unipotent_simpleRootElement a.val _), chr_val (List.ofFn β) hi hz τ hτ, ga, gb]
    have := hF.2 _ hκ 1
    simp only [MonoidHom.id_apply] at this
    rw [this]
  have hs := stab Bs μ (vol lcF Bs μ hM) _ hG χ (F 1) hχ 0 h1
  have h3 := hN (max j₀ 0) (le_max_left _ _)
  rw [hs _ (le_max_right _ _)] at h3
  rw [← h3]
  have hI : ∫ y in {y : v.adicCompletion k | ‖y‖ ≤ (q v : ℝ) ^ (0 : ℤ)}, F (sI a.val * uI a.val y * 1) ∂μ = 1 := by
    have hm : MeasurableSet {y : v.adicCompletion k | ‖y‖ ≤ (q v : ℝ) ^ (0 : ℤ)} := (isClosed_le continuous_norm continuous_const).measurableSet
    rw [setIntegral_congr_fun (g := fun _ => (1 : ℂ)) hm]
    · rw [setIntegral_const]
      have : μ.real {y : v.adicCompletion k | ‖y‖ ≤ (q v : ℝ) ^ (0 : ℤ)} = 1 := by
        rw [Measure.real, zpow_zero, hM]; rfl
      rw [this, one_smul]
    · intro y hy
      have hy' : ‖y‖ ≤ 1 := by simpa using hy
      have t1 := hF.2 _ (uI_mem_Kl_one C a.val hy') (sI a.val)
      have t2 := hF.2 _ (sI_mem_Kl_one C hi) 1
      simp only [MonoidHom.id_apply] at t1 t2
      show F (sI a.val * uI a.val y * 1) = 1
      rw [mul_one, t1, ← one_mul (sI a.val), t2, h11]
  rw [hI, h11]
  have hq0 : (q v : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (q v : ℝ) ≠ 0)
  have hb0 := hβ b
  rw [hχd]
  simp only [zero_add, zpow_one]
  field_simp
  ring

end GeneralLinearForms.Proofs₂.IntertwiningSphericalImageStep
