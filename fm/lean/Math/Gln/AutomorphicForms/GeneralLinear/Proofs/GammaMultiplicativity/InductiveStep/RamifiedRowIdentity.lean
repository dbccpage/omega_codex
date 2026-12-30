import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.InductiveStep.RamifiedSeriesRelation
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.Stages.VanishingCaseRamified

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.InductiveStepRamified
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LabelledPrincipalSeries
open GeneralLinearForms.Proofs₂.SupportCuttingStep GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS GeneralLinearForms.Proofs₂.GammaInductiveStep

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

variable {ϖ : (v.adicCompletion k)ˣ} {t : v.adicCompletion k}

theorem det_lo {i l : ℕ} (h : i + l = n) (z : GL (Fin l) (v.adicCompletion k)) : GeneralLinearGroup.det (lo h z) = GeneralLinearGroup.det z :=
  Units.ext (lo_det h z)

theorem localCharacter_mul_inv (ξ η : CharactersOfLevelTrivialAt v ϖ t) (τ : (v.adicCompletion k)ˣ) : cx v (ξ * η⁻¹).1 τ = cx v ξ.1 τ * cx v η.1⁻¹ τ := by
  unfold cx; simp

theorem characterInvGammaFactor_mul_inv (η : CharactersOfLevelTrivialAt v ϖ t) (x : CharactersOfLevelTrivialAt v ϖ t × ℂ) : characterInvGammaFactor v 1 (x.1 * η⁻¹, x.2) = characterInvGammaFactor v η x := by
  unfold characterInvGammaFactor
  simp only [mul_inv_eq_one]

theorem characterInvGammaFactor_ne_zero (η : CharactersOfLevelTrivialAt v ϖ t) (x : CharactersOfLevelTrivialAt v ϖ t × ℂ) : characterInvGammaFactor v η x ≠ 0 := by
  unfold characterInvGammaFactor; split_ifs
  · exact invGammaLaurentSeries_ne_zero _ _
  · exact one_ne_zero

theorem La_twl_uni_mul_dia_mul (hm : St_mat) {i l : ℕ} (h : i + (l + 1) = n) {F' : GL (Fin n) (v.adicCompletion k) → ℂ} (x : CharactersOfLevelTrivialAt v ϖ t × ℂ) (η : CharactersOfLevelTrivialAt v ϖ t)
    (hu : ∀ (r : Blk (l + 1) 1 → v.adicCompletion k) g, F' (lo h (uni r) * g) = F' g)
    (ht : ∀ τ g, F' (ai n i τ * g) = cx v x.1.1 τ * chU v [x.2] 0 τ * ((‖τ.val‖ ^ (((n : ℝ) - 1) / 2 - i) : ℝ) : ℂ) * F' g)
    (g : GL (Fin n) (v.adicCompletion k)) (r : Blk (l + 1) 1 → v.adicCompletion k) (τ : (v.adicCompletion k)ˣ) (y : GL (Fin (l + 1)) (v.adicCompletion k)) :
    NormalizedBlockRestriction v h (auxiliaryLocalDatum₂ v η F') g (uni r * blockScalarDiagonal 1 τ * y) = cx v (x.1 * η⁻¹).1 τ * chU v [x.2] 0 τ * ((‖τ.val‖ ^ ((l : ℝ) / 2) : ℝ) : ℂ) * NormalizedBlockRestriction v h (auxiliaryLocalDatum₂ v η F') g y := by
  have d1 : GeneralLinearGroup.det (lo h (uni r)) = 1 := ((hm _ n).z0 _).2.2.2.2.2.2 (lo_uni h r).1
  have d2 : GeneralLinearGroup.det (lo h (blockScalarDiagonal 1 τ : GL (Fin (l + 1)) (v.adicCompletion k))) = τ := by
    rw [det_lo, GeneralLinearForms.Proofs₂.TorusLaurentExpansion.det_partialScalar₃ hm (by omega), pow_one]
  have u1 : nd (uni r : GL (Fin (l + 1)) (v.adicCompletion k)) = 1 := by
    rw [← nd_lo_eq_nd h, nd, d1]; simp
  have u2 : nd (blockScalarDiagonal 1 τ : GL (Fin (l + 1)) (v.adicCompletion k)) = ‖τ.val‖ := by
    rw [nd, GeneralLinearForms.Proofs₂.TorusLaurentExpansion.det_partialScalar₃ hm (by omega), pow_one]
  have τ0 : 0 < ‖τ.val‖ := norm_pos_iff.2 τ.ne_zero
  have a1 : lo h (blockScalarDiagonal 1 τ : GL (Fin (l + 1)) (v.adicCompletion k)) = ai n i τ := lowerBlock_diagonal_eq h τ
  show ((nd (uni r * blockScalarDiagonal 1 τ * y) ^ ((i : ℝ) / 2) : ℝ) : ℂ) * (F' (lo h (uni r * blockScalarDiagonal 1 τ * y) * g) * cx v η.1⁻¹ (GeneralLinearGroup.det (lo h (uni r * blockScalarDiagonal 1 τ * y) * g))) =
    cx v (x.1 * η⁻¹).1 τ * chU v [x.2] 0 τ * ((‖τ.val‖ ^ ((l : ℝ) / 2) : ℝ) : ℂ) * (((nd y ^ ((i : ℝ) / 2) : ℝ) : ℂ) * (F' (lo h y * g) * cx v η.1⁻¹ (GeneralLinearGroup.det (lo h y * g))))
  have e : lo h (uni r * blockScalarDiagonal 1 τ * y) * g = lo h (uni r) * (lo h (blockScalarDiagonal 1 τ) * (lo h y * g)) := by rw [lo_mul, lo_mul]; simp only [mul_assoc]
  rw [e, map_mul GeneralLinearGroup.det, map_mul GeneralLinearGroup.det (lo h (blockScalarDiagonal 1 τ)), d1, d2, one_mul, map_mul (cx v η.1⁻¹), hu, a1, ht, normDet_mul₃, normDet_mul₃, u1, u2, one_mul,
    Real.mul_rpow τ0.le (normDet_pos₃ y).le, localCharacter_mul_inv]
  have key : ‖τ.val‖ ^ ((i : ℝ) / 2) * ‖τ.val‖ ^ (((n : ℝ) - 1) / 2 - i) = ‖τ.val‖ ^ ((l : ℝ) / 2) := by
    rw [← Real.rpow_add τ0]; congr 1; rw [← h]; push_cast; ring
  have key' := congrArg (fun r : ℝ => (r : ℂ)) key
  simp only [ofReal_mul] at key' ⊢
  linear_combination (cx v x.1.1 τ * cx v η.1⁻¹ τ * chU v [x.2] 0 τ * ((nd y ^ ((i : ℝ) / 2) : ℝ) : ℂ) * F' (lo h y * g) * cx v η.1⁻¹ (GeneralLinearGroup.det (lo h y * g))) * key'

theorem rowSeriesRelation_twist (hrow : FirstRowFactorAnyCharacter) (hm : St_mat) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (hL : IsUniformiserAndLevel v ϖ t) {i l : ℕ} (h : i + (l + 1) = n) (h' : i + 1 + l = n)
    {F' : GL (Fin n) (v.adicCompletion k) → ℂ} (x : CharactersOfLevelTrivialAt v ϖ t × ℂ) (x0 : x.2 ≠ 0) (η : CharactersOfLevelTrivialAt v ϖ t)
    (hu : ∀ (r : Blk (l + 1) 1 → v.adicCompletion k) g, F' (lo h (uni r) * g) = F' g)
    (ht : ∀ τ g, F' (ai n i τ * g) = cx v x.1.1 τ * chU v [x.2] 0 τ * ((‖τ.val‖ ^ (((n : ℝ) - 1) / 2 - i) : ℝ) : ℂ) * F' g) (c : ℤ → ℂ) :
    RowSeriesRelation μ h h' (auxiliaryLocalDatum₂ v η F') c (characterInvGammaFactor v η x) := by
  intro s s0 s1
  filter_upwards [hrow k v μ ϖ t (x.1 * η⁻¹, x.2) l s hL x0 s0 s1] with R ⟨C, a, C0, hR⟩
  refine ⟨C, a, C0, fun g hl hs => ?_⟩
  have := hR (NormalizedBlockRestriction v h (auxiliaryLocalDatum₂ v η F') g) hl (fun r τ y => La_twl_uni_mul_dia_mul hm h x η hu ht g r τ y)
  rw [La_La_one_eq_La h h', characterInvGammaFactor_mul_inv] at this
  unfold sr at this
  simp only [hs, La_apply_one] at this
  rw [← this, ← ls_mul_const_mul]
  congr 1; funext e; ring

end GeneralLinearForms.Proofs₂.InductiveStepRamified
