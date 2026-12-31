import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.GodementJacquet.CoefficientFubini

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetCoefficients
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanParameters

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {n : ℕ} (μ : Measure 𝕜)

theorem continuous_det_unit : Continuous (dt : GL (Fin n) 𝕜 → 𝕜ˣ) :=
  Units.continuous_iff.2 ⟨Continuous.matrix_det Units.continuous_val, Continuous.matrix_det Units.continuous_coe_inv⟩

theorem wt_cont (hpos : ∀ x : 𝕜, x ≠ 0 → 0 < md x) (Ψ : 𝓢(Mx n 𝕜, ℂ)) (κ : 𝕜ˣ → ℂ) (hκ : Continuous κ) (ρ : ℝ) :
    Continuous fun x : GL (Fin n) 𝕜 => Ψ x.val * κ (dt x) * ((md (dt x).val ^ ρ : ℝ) : ℂ) :=
  ((Ψ.continuous.comp (show Continuous fun x : GL (Fin n) 𝕜 => (x.val : Mx n 𝕜) from Units.continuous_val)).mul (hκ.comp continuous_det_unit)).mul
    (Complex.continuous_ofReal.comp ((continuous_modulus₄.comp (Units.continuous_val.comp continuous_det_unit)).rpow_const fun x => Or.inl (hpos _ (dt x).ne_zero).ne'))

theorem wt_int (hgi : ArchimedeanWhittakerIntegrals.St_gi) (hμ : μ.IsAddHaarMeasure) (Ψ : 𝓢(Mx n 𝕜, ℂ)) (κ : 𝕜ˣ → ℂ) (hκ : IsRapidDecayAtZeroAndInfinity κ) (ρ : ℝ) :
    IGc μ fun x : GL (Fin n) 𝕜 => Ψ x.val * κ (dt x) * ((md (dt x).val ^ ρ : ℝ) : ℂ) := by
  obtain ⟨σ, -, -, -, h⟩ := hgi 𝕜 μ hμ n (GL (Fin n) 𝕜) (MonoidHom.id _) (fun _ => 1)
    ⟨0, fun g => ⟨continuous_const, 1, fun x C _ _ => by simp⟩⟩ ρ Ψ 1
  simpa using (h κ hκ).1

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {ι : Type} [Fintype ι]

theorem continuous_mulSingle_gl (i : ι) : Continuous (fun x : GL (Fin n) 𝕜 => MonoidHom.mulSingle (fun _ : ι => GL (Fin n) 𝕜) i x) := by
  refine continuous_pi fun l => ?_
  by_cases h : l = i
  · subst h; simp only [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same]; exact continuous_id
  · simpa [Pi.mulSingle_apply, h] using continuous_const

theorem bd (v v' : AdelicBoundedContinuous k n) (g h : G k n) : ‖v g * conj (v' h)‖ ≤ ‖v‖ * ‖v'‖ := by
  rw [norm_mul, RCLike.norm_conj]
  exact mul_le_mul (v.norm_coe_le_norm _) (v'.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)

theorem swapI [SigmaFinite μ] [IsFiniteMeasure (mu0 k n)] (φ : GL (Fin n) 𝕜 → ℂ) (hφc : Continuous φ) (hφ : IGc μ φ) (v v' : AdelicBoundedContinuous k n)
    (τ : GL (Fin n) 𝕜 → G k n) (hτ : Continuous τ) :
    GeneralLinearIntegral μ (fun x => φ x * ip (fun h => v (h * τ x)) v') = ∫ h, GeneralLinearIntegral μ (fun x => φ x * v (h * τ x)) * conj (v' h) ∂mu0 k n := by
  have := fubini_bounded_coefficient μ (mu0 k n) φ hφc hφ (fun p => v (p.1 * τ p.2) * conj (v' p.1))
    ((v.continuous.comp (continuous_fst.mul (hτ.comp continuous_snd))).mul (Complex.continuous_conj.comp (v'.continuous.comp continuous_fst)))
    (‖v‖ * ‖v'‖) (fun p => bd v v' _ _)
  unfold ip
  rw [this]
  refine integral_congr_ae (Eventually.of_forall fun h => ?_)
  beta_reduce
  rw [← group_integral_mul_const]
  exact congrArg (GeneralLinearIntegral μ) (funext fun x => by ring)

theorem functionalEquationKernel_matrixCoefficient (hgi : ArchimedeanWhittakerIntegrals.St_gi) (hch : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules) (hfm : ArchimedeanWhittakerIntegrals.MatrixSchwartzFourierInversion) (hSD : IsSelfDualMeasure μ) [IsFiniteMeasure (mu0 k n)] (A : UniformInfinitePlaces k 𝕜 ι) (v v' : AdelicBoundedContinuous k n) (i : ι)
    (kL kR : 𝕜ˣ → ℂ) (hkL : IsRapidDecayAtZeroAndInfinity kL) (hkR : IsRapidDecayAtZeroAndInfinity kR) (hFE : FEk μ (jA A i) kL kR v) :
    FEk μ (MonoidHom.mulSingle (fun _ : ι => GL (Fin n) 𝕜) i) kL kR (fun x => ip (fun g => v (g * pj A x)) v') := by
  intro a Ψ g
  haveI := hSD.1
  obtain ⟨-, hpos, -⟩ := hch 𝕜
  obtain ⟨Ψ', hΨ', -⟩ := hfm 𝕜 μ hSD n Ψ
  have hL := ((hch 𝕜).2.2.2.2.2.2.2 kL hkL).2.2.1 a
  have hR := ((hch 𝕜).2.2.2.2.2.2.2 kR hkR).2.2.2.1 a
  have sL := swapI μ _ (wt_cont hpos Ψ _ hL.1 (((n : ℝ) - 1) / 2)) (wt_int μ hgi hSD.1 Ψ _ hL _) v v' (fun x => pj A g * jA A i x)
    (continuous_const.mul (continuous_place_embedding A i))
  have sR := swapI μ _ (wt_cont hpos Ψ' _ hR.1 (((n : ℝ) + 1) / 2)) (wt_int μ hgi hSD.1 Ψ' _ hR _) v v' (fun x => pj A g * jA A i x⁻¹)
    (continuous_const.mul ((continuous_place_embedding A i).comp continuous_inv))
  have eL : GeneralLinearIntegral μ (fun x => Ψ x.val * (fun x => ip (fun g => v (g * pj A x)) v') (g * MonoidHom.mulSingle (fun _ : ι => GL (Fin n) 𝕜) i x) * kL (a * dt x) *
      (md (dt x).val ^ (((n : ℝ) - 1) / 2) : ℝ)) = GeneralLinearIntegral μ (fun x => Ψ x.val * kL (a * dt x) * ((md (dt x).val ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) *
        ip (fun h => v (h * (pj A g * jA A i x))) v') :=
    congrArg (GeneralLinearIntegral μ) (funext fun x => by beta_reduce; rw [prod_place_embedding_mul_mulSingle]; ring)
  have eR : GeneralLinearIntegral μ (fun y => MatrixFourierTransform₂ μ Ψ y.val * (fun x => ip (fun g => v (g * pj A x)) v') (g * MonoidHom.mulSingle (fun _ : ι => GL (Fin n) 𝕜) i y⁻¹) * kR (a / dt y) *
      (md (dt y).val ^ (((n : ℝ) + 1) / 2) : ℝ)) = GeneralLinearIntegral μ (fun x => Ψ' x.val * kR (a / dt x) * ((md (dt x).val ^ (((n : ℝ) + 1) / 2) : ℝ) : ℂ) *
        ip (fun h => v (h * (pj A g * jA A i x⁻¹))) v') :=
    congrArg (GeneralLinearIntegral μ) (funext fun x => by
      beta_reduce; rw [prod_place_embedding_mul_mulSingle]
      linear_combination (-(kR (a / dt x) * ((md (dt x).val ^ (((n : ℝ) + 1) / 2) : ℝ) : ℂ) * ip (fun h => v (h * (pj A g * jA A i x⁻¹))) v')) * hΨ' x.val)
  rw [eL, eR, sL, sR]
  refine integral_congr_ae (Eventually.of_forall fun h => ?_)
  beta_reduce
  congr 1
  have := hFE a Ψ (h * pj A g)
  calc _ = GeneralLinearIntegral μ (fun x => Ψ x.val * v (h * pj A g * jA A i x) * kL (a * dt x) * (md (dt x).val ^ (((n : ℝ) - 1) / 2) : ℝ)) :=
        congrArg (GeneralLinearIntegral μ) (funext fun x => by rw [mul_assoc h]; ring)
    _ = _ := this
    _ = _ := congrArg (GeneralLinearIntegral μ) (funext fun x => by
      rw [mul_assoc h]
      linear_combination (-(kR (a / dt x) * ((md (dt x).val ^ (((n : ℝ) + 1) / 2) : ℝ) : ℂ) * v (h * (pj A g * jA A i x⁻¹)))) * hΨ' x.val)

theorem main : ArchimedeanWhittakerIntegrals.St_gi → ArchimedeanWhittakerIntegrals.St_kl → ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanWhittakerIntegrals.MatrixSchwartzFourierInversion → ClassAdmissibility.ClassInnerProductProperties → ConverseTheoremPreliminaries.SliceMeasureIntegration → MatrixCoefficientProperties := by
  intro hgi hkl hch hfm hipT hslz k _ _ _ _ 𝕜 _ _ _ ι _ A μ hSD f M 𝒰 L hCS hIsL
  haveI := (hslz k f.n f.pos).1
  refine ⟨prod_place_embedding_inv A, prod_place_embedding_one A, fun v hv hv0 => ?_, fun v hv v' hv' => ?_⟩
  · have hCl := ((hCS.2 v hv).1.resolve_left hv0)
    exact (hipT k f v v hCl hCl).2.2
  have hc : Continuous (fun x : ι → GL (Fin f.n) 𝕜 => ip (fun g => v (g * pj A x)) v') := by
    unfold ip
    refine continuous_of_dominated (bound := fun _ => ‖v‖ * ‖v'‖) (fun x => ?_) (fun x => Eventually.of_forall fun g => bd v v' _ _)
      (integrable_const _) (Eventually.of_forall fun g => ?_)
    · exact ((v.continuous.comp (continuous_id.mul continuous_const)).mul (Complex.continuous_conj.comp v'.continuous)).aestronglyMeasurable
    · exact (v.continuous.comp (continuous_const.mul (continuous_prod_place_embedding A))).mul continuous_const
  have hb : ∀ x : ι → GL (Fin f.n) 𝕜, ‖ip (fun g => v (g * pj A x)) v'‖ ≤ ‖v‖ * ‖v'‖ * (mu0 k f.n).real Set.univ := fun x =>
    norm_integral_le_of_norm_le_const (Eventually.of_forall fun g => bd v v' _ _)
  refine ⟨hc, ⟨_, hb⟩, fun i => ⟨⟨0, fun g => ⟨hc.comp (continuous_const.mul (continuous_mulSingle_gl i)), _, fun x C _ _ => by
    rw [pow_zero, mul_one]; exact hb _⟩⟩, fun i' k₀ hk₀ => ?_⟩⟩
  obtain ⟨c, -, hK⟩ := hkl 𝕜 μ hSD.1
  obtain ⟨hkL, hkR, -⟩ := hK i' k₀ hk₀ (L i)
  refine functionalEquationKernel_matrixCoefficient μ hgi hch hfm hSD A v v' i _ _ hkL hkR ?_
  rcases (hCS.2 v hv).1 with h0 | hCl
  · intro a Ψ g
    simp [h0]
  · exact ((hIsL.2 v hCl i).1).2 i' k₀ hk₀
end GeneralLinearForms.Proofs₂.GodementJacquetCoefficients
