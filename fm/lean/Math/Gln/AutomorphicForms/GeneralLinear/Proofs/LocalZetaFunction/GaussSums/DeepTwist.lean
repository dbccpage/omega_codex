import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.GaussSums.TwistTranslation
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.ModuliAndShifts

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.DeepTwistGaussSums
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.MirabolicExpansion GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.EisensteinSums GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.Proofs₂.GodementJacquetDualZetaIntegral (ball_kl norm_matrix_le_iff_entries)
open GeneralLinearForms.Proofs₂.SupportCuttingStep (add_bd sub_bd)
open GeneralLinearForms.Proofs₂.TorusLaurentExpansion (norm_sum_le_adicCompletion₂ ev_add psi_one)

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem mul_ev (hb : AdeleComponentProperties k) (l : Pl k) (D : Ad k) (z : l.adicCompletion k) : D * ev l z = ev l (pv l D * z) := by
  refine hb.ext _ _ ?_ fun v => ?_
  · rw [map_mul, (hb.ev l _).1, (hb.ev l _).1, mul_zero]
  · rw [map_mul]
    rcases eq_or_ne v l with rfl | hv
    · rw [(hb.ev _ _).2.1, (hb.ev _ _).2.1]
    · rw [(hb.ev _ _).2.2 v hv, (hb.ev _ _).2.2 v hv, mul_zero]

theorem norm_scaled_entry_le_one (hb : St_bas) (hp : St_psi) (hc : AdelicGLComponentProperties k 1) {T : Finset (Pl k)} {N a D : (Ad k)ˣ} {χ} (hD : TwistingDatum T N a χ) (hDf : IsDif D) (l : Pl k)
    [ProperSpace (l.adicCompletion k)] (μ : Measure (l.adicCompletion k)) [μ.IsAddHaarMeasure] (hN : ‖pv l N.val‖ < 1)
    (y : Mx n (l.adicCompletion k)) (hF : LocalMatrixFourierTransform₂ l μ (DetCharacterTestFunction χ l (pv l N.val)) y ≠ 0) (a' b' : Fin n) :
    ‖(pv l D.val)⁻¹ * pv l N.val * (y a' b' + pv l a.val * (1 : Matrix (Fin n) (Fin n) (l.adicCompletion k)) a' b')‖ ≤ 1 := by
  refine (hDf.2.2 l _).1 fun s hs => ?_
  have d0 := idele_component_ne_zero_twist l D
  let w : Mx n (l.adicCompletion k) := fun i j => if i = a' then (if j = b' then pv l N.val * s else 0) else 0
  have hw : ∀ i j, ‖w i j‖ ≤ ‖pv l N.val‖ := fun i j => by
    show ‖if i = a' then (if j = b' then pv l N.val * s else 0) else 0‖ ≤ _
    split_ifs
    · rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hs
    · rw [norm_zero]; exact norm_nonneg _
    · rw [norm_zero]; exact norm_nonneg _
  have h1 := fourier_characterTestFunction_eq_mul_conj hb hp hc hD l μ hN w y hw
  have h2 : conj (psi (ev l (pv l a.val * ∑ i, w i i + ∑ a, ∑ b, w a b * y a b))) = 1 := (mul_eq_left₀ hF).1 h1.symm
  have h3 : psi (ev l (pv l a.val * ∑ i, w i i + ∑ a, ∑ b, w a b * y a b)) = 1 := by
    have := congrArg conj h2
    rwa [Complex.conj_conj, map_one] at this
  have s1 : ∑ i, w i i = (1 : Matrix (Fin n) (Fin n) (l.adicCompletion k)) a' b' * (pv l N.val * s) := by
    simp only [w, Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.one_apply, ite_mul, one_mul, zero_mul]
  have s2 : ∑ a, ∑ b, w a b * y a b = pv l N.val * s * y a' b' := by
    simp [w, ite_mul]
  rw [mul_ev (hb k), ← h3, s1, s2]
  congr 2
  field_simp
  ring

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_psi → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.ZetaIntegrandIntegrable → St_mod → ModulusWithGivenComponent → LevelIffLocalLevel → DeeplyRamifiedTwistTransform := by
  intro hb hp _ _ hc _ hlc _ _ _ _ k _ _ l n μ _ T N a D M χ _ hD hDf hND hN hM
  have : ProperSpace (l.adicCompletion k) := (hlc k l).1
  refine ⟨Tch_mem_TsF hb hp (hc k 1) hD l hN, -(Units.map (pv l).toMonoidHom a), fun y hF => ?_⟩
  have a0 := idele_component_ne_zero_twist l a
  have t0 := idele_component_ne_zero_twist l N
  have d0 := idele_component_ne_zero_twist l D
  have nd0 := idele_component_ne_zero_twist l (N * D)
  have hx : ∀ i j, ‖(fun i j => -(pv l a.val)⁻¹ * y i j : Mx n (l.adicCompletion k)) i j - (1 : Matrix (Fin n) (Fin n) (l.adicCompletion k)) i j‖ ≤ ‖pv l (N * D).val‖ := fun i j => by
    have h1 := norm_scaled_entry_le_one hb hp (hc k 1) hD hDf l μ hN y hF i j
    have e : -(pv l a.val)⁻¹ * y i j - (1 : Matrix (Fin n) (Fin n) (l.adicCompletion k)) i j =
        -((pv l a.val * pv l N.val ^ 2)⁻¹ * pv l (N * D).val * ((pv l D.val)⁻¹ * pv l N.val * (y i j + pv l a.val * (1 : Matrix (Fin n) (Fin n) (l.adicCompletion k)) i j))) := by
      rw [Units.val_mul, map_mul]
      field_simp
      ring
    show ‖-(pv l a.val)⁻¹ * y i j - (1 : Matrix (Fin n) (Fin n) (l.adicCompletion k)) i j‖ ≤ _
    rw [e, norm_neg, norm_mul, norm_mul, norm_inv, norm_mul, norm_pow, norm_pv_mul_norm_pv_sq_eq_one hD l, inv_one, one_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) h1
  have hu := unit_near (hb k) l _ nd0 hND _ hx
  have mem : hu.unit ∈ PrincipalCongruenceSubgroup₉ l n (pv l (N * D).val) := (ball_kl (hb k) l _ hND hu.unit).1 ((norm_matrix_le_iff_entries _ _ (norm_nonneg _)).2 hx)
  refine ⟨hu.unit, ⟨mem.1, fun i j => (mem.2 i j).trans hM⟩, fun i j => ?_⟩
  show y i j = -(pv l a.val) * (-(pv l a.val)⁻¹ * y i j)
  field_simp

end GeneralLinearForms.Proofs₂.DeepTwistGaussSums
