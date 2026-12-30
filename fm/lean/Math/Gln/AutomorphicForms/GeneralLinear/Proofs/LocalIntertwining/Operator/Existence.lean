import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalIntertwining.Operator.BallStabilisation
import Gln.AutomorphicForms.GeneralLinear.LocalIntertwining.WhittakerFunctions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalIntertwiningExistence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.LocalIntertwining GeneralLinearForms.AdelicAnalysis
open GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc (q_gt)
open GeneralLinearForms.Proofs₂.IntertwiningWhittakerValue (ball_succ val_simpleRootElement simpleRootElement_mul_simpleRootElement unipotent_simpleRootElement simpleRootElement_continuous norm_ex chr_val)

section
variable {R : Type} [CommRing R] {n : ℕ}

theorem lI_val_eq_of (i : ℕ) (y : R) : (lI i y : GL (Fin n) R).val = of fun a b : Fin n => if a = b then 1 else if a.val = i + 1 ∧ b.val = i then y else 0 := by
  have hu : IsUnit (of fun a b : Fin n => if a = b then (1 : R) else if a.val = i + 1 ∧ b.val = i then y else 0) := by
    have : (of fun a b : Fin n => if a = b then (1 : R) else if a.val = i + 1 ∧ b.val = i then y else 0) = (uI i y : GL (Fin n) R).valᵀ := by
      ext a b
      rw [val_simpleRootElement]
      simp only [of_apply, transpose_apply, eq_comm (a := a) (b := b), and_comm]
    rw [this, Matrix.isUnit_transpose]
    exact (uI i y : GL (Fin n) R).isUnit
  unfold lI mkG
  rw [dif_pos hu]; rfl

theorem lI_val_eq_transpose_uI (i : ℕ) (y : R) : (lI i y : GL (Fin n) R).val = (uI i y : GL (Fin n) R).valᵀ := by
  ext a b
  rw [val_simpleRootElement, lI_val_eq_of]
  simp only [of_apply, transpose_apply, eq_comm (a := a) (b := b), and_comm]

theorem lI_inv_eq_lI_neg (i : ℕ) (y : R) : (lI i y : GL (Fin n) R)⁻¹ = lI i (-y) := by
  refine inv_eq_of_mul_eq_one_right (Units.ext ?_)
  rw [Units.val_mul, lI_val_eq_transpose_uI, lI_val_eq_transpose_uI, ← Matrix.transpose_mul, ← Units.val_mul, simpleRootElement_mul_simpleRootElement, neg_add_cancel, val_simpleRootElement]
  ext a b
  by_cases h : a = b <;> simp [h, eq_comm]
end

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem lI_mem_Kl_of_norm_le (C : AdelicGLComponentProperties k n) (i : ℕ) {w t : v.adicCompletion k} (h1 : ‖w‖ ≤ 1) (h2 : ‖w‖ ≤ ‖t‖) : (lI i w : GL (Fin n) _) ∈ PrincipalCongruenceSubgroup₉ v n t := by
  have hb : ∀ (x : v.adicCompletion k), ‖x‖ ≤ 1 → ∀ a b : Fin n, ‖(lI i x : GL (Fin n) (v.adicCompletion k)).val a b‖ ≤ 1 := by
    intro x hx a b
    rw [lI_val_eq_of, of_apply]
    split_ifs <;> simp [hx]
  refine ⟨(C.ko v _).2 fun a b => ⟨hb w h1 a b, ?_⟩, fun a b => ?_⟩
  · have : (lI i w : GL (Fin n) (v.adicCompletion k)).inv = (lI i (-w) : GL (Fin n) (v.adicCompletion k)).val := by
      rw [← lI_inv_eq_lI_neg]; rfl
    rw [this]; exact hb _ (by rwa [norm_neg]) a b
  · rw [lI_val_eq_of, Matrix.sub_apply, of_apply, Matrix.one_apply]
    split_ifs <;> simp [h2]

theorem getD_ne {L : List ℂ} (h : (0 : ℂ) ∉ L) (i : ℕ) : L.getD i 1 ≠ 0 := by
  by_cases hi : i < L.length
  · rw [List.getD_eq_getElem _ _ hi]
    intro h0; exact h (h0 ▸ List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]; exact one_ne_zero

theorem main : AdelicAnalysis.St_bas → LocalZetaFunction.ScaledCharacterConductor → ReductionTheory.St_mat → GodementJacquet.AdicCompletionProperMeasure → LocalZetaFunction.LocallyConstantOfHasLevel → LocalZetaFunction.CongruenceSubgroupConjugate → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → NumberFieldPlaces.St_q1 → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → GodementJacquet.St_nu → LocalZetaFunction.UnipotentSubgroupsCompact → RecurrencesAndSeparation.CoefficientTranslationLinearity → LocalIntertwining.LocalWhittakerFunctionProperties → LocalIntertwining.FamilyWhittakerIsLaurentPolynomial → ReductionTheory.ReductionTheoryDef3 → LocalIntertwining.ReflectionMatrixIdentities → LocalIntertwining.St_N := by
  intro bas _ _ lcF ljC kcj cmp _ _ _ _ _ _ _ _ _ _ _ mx k _ _ v n μ _ i t g hM hi ht
  have Bs := bas k
  have C := cmp k n
  have pr : ProperSpace (v.adicCompletion k) := (lcF k v).1
  have hq := q_gt v
  obtain ⟨t', t0, -, hk⟩ := kcj k v n t g⁻¹ ht
  obtain ⟨e, he⟩ := norm_ex Bs t0
  refine ⟨max (-e) 0, fun L F hL h0 hF => ?_⟩
  set χ := L.getD i 1 / L.getD (i + 1) 1 with hχd
  have hχ : χ ≠ 0 := div_ne_zero (getD_ne h0 _) (getD_ne h0 _)
  have hG : Continuous fun y : v.adicCompletion k => F (sI i * uI i y * g) :=
    (ljC k v n t F ht hF.2).continuous.comp ((continuous_const.mul (simpleRootElement_continuous i)).mul continuous_const)
  have h1 : ∀ (z : v.adicCompletion k) (l : ℤ), ‖z‖ = (q v : ℝ) ^ l → max (-e) 0 < l → F (sI i * uI i z * g) = χ ^ l * ((‖z‖⁻¹ : ℝ) : ℂ) * F g := by
    intro z l hz hl
    have hp : (0 : ℝ) < (q v : ℝ) ^ l := by positivity
    have z0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; exact hp.ne hz
    have hn : ‖z⁻¹‖ = (q v : ℝ) ^ (-l) := by rw [norm_inv, hz, _root_.zpow_neg]
    have hκ : (lI i z⁻¹ : GL (Fin n) _) ∈ PrincipalCongruenceSubgroup₉ v n t' := by
      refine lI_mem_Kl_of_norm_le C i ?_ ?_
      · rw [hn]; exact zpow_le_one_of_nonpos₀ hq.le (by have := le_max_right (-e) 0; omega)
      · rw [hn, he]; exact (zpow_le_zpow_iff_right₀ hq).2 (by have := le_max_left (-e) 0; omega)
    let τ : Fin n → (v.adicCompletion k)ˣ := fun j => if j.val = i then Units.mk0 (-z⁻¹) (neg_ne_zero.2 (inv_ne_zero z0)) else if j.val = i + 1 then Units.mk0 z z0 else 1
    have hτ : ∀ j, (τ j).val = if j.val = i then -z⁻¹ else if j.val = i + 1 then z else 1 := by
      intro j; simp only [τ]; split_ifs <;> simp
    have e1 := ((mx _ n i z 0 hi z0).1 τ hτ).1
    have e2 : sI i * uI i z * g = uI i z⁻¹ * dg τ * (g * (g⁻¹ * lI i z⁻¹ * g⁻¹⁻¹)) := by
      rw [e1, inv_inv]; group
    rw [e2, hF.1 _ τ _ (unipotent_simpleRootElement i _), chr_val L hi hz τ hτ]
    have := hF.2 _ (hk _ hκ) g
    simp only [MonoidHom.id_apply] at this
    rw [this]
  have hs := stab Bs μ (vol lcF Bs μ hM) _ hG χ (F g) hχ _ h1
  have hex : ∃ ℓ, ∃ j₀, IsNormalisedIntertwiningValue v μ i χ F g j₀ ℓ := ⟨_, _, hs⟩
  obtain ⟨j₁, h2⟩ := Classical.epsilon_spec hex
  have h3 := h2 (max j₁ (max (-e) 0)) (le_max_left _ _)
  rw [hs _ (le_max_right _ _)] at h3
  intro j hj
  rw [hs j hj]
  exact h3

end GeneralLinearForms.Proofs₂.LocalIntertwiningExistence
