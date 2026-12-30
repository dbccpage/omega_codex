import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.SphericalSquareEstimates
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.LipschitzBounds.CauchySchwarz
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.LipschitzBounds.LinearPath

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.SquareNormLipschitzBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

theorem e_uniq {C : Type} [Ring C] (e₁ e₂ : C ≃+* ℝ) : e₁ = e₂ := by
  have h : (e₂ : C →+* ℝ).comp (e₁.symm : ℝ →+* C) = RingHom.id ℝ := Subsingleton.elim _ _
  refine RingEquiv.ext fun x => ?_
  have h' : (e₂ : C →+* ℝ) ((e₁.symm : ℝ →+* C) (e₁ x)) = e₁ x := RingHom.congr_fun h (e₁ x)
  rw [RingEquiv.coe_toRingHom, RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply] at h'
  exact h'.symm

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem j_cont [IsTotallyReal k] (hg : RealPlaceAdelicEmbedding) (τ : k →+* ℂ) (e : (InfinitePlace.mk τ).Completion ≃+* ℝ) :
    Continuous (infinitePlaceEmbedding _ e : GL (Fin n) ℝ →* G k n) := by
  obtain ⟨e', ι, h1, h2⟩ := hg k τ
  obtain rfl : e' = e := e_uniq _ _
  rw [← (h1 n).1]
  exact (h2.hm n).1

theorem wd_left (j : GL (Fin n) ℝ →* G k n) (u : G k n → ℂ) (g : G k n) (y : GL (Fin n) ℝ) (p : Fin n × Fin n) :
    wd [p] (fun x => u (g * j x)) y = wj j [p] u (g * j y) := by
  show elementaryLieDerivative (MonoidHom.id _) p.1 p.2 (fun x => u (g * j x)) y = elementaryLieDerivative (MonoidHom.id _) p.1 p.2 (fun x => u (g * j y * j x)) 1
  simp only [elementaryLieDerivative, lie, MonoidHom.id_apply, one_mul, map_mul, mul_assoc]

theorem smooth_translate_of_smoothAt₂ (j : GL (Fin n) ℝ →* G k n) (u : G k n → ℂ) (hu : SmoothAt j u) (g : G k n) : IsSmoothOnRealGroup fun x => u (g * j x) := by
  intro y
  obtain ⟨Φ, h1, h2⟩ := hu (g * j y)
  refine ⟨Φ, h1, fun h => ?_⟩
  rw [← h2 h, MonoidHom.id_apply]
  show u (g * j (y * h)) = _
  rw [map_mul, mul_assoc]

theorem wordDerivative_empty (j : GL (Fin n) ℝ →* G k n) (u : G k n → ℂ) : wj j [] u = u := by
  funext g
  show u (g * j 1) = u g
  rw [map_one, mul_one]

theorem n2E [AdeleTopologyProperties k] [IsFiniteMeasure (mu0 k n)] (F : G k n → ℂ) (hF : IsBoundedAutomorphicScalarFixed F) :
    ∫⁻ g, ENNReal.ofReal (‖F g‖ ^ 2) ∂mu0 k n = ENNReal.ofReal (n2 F) := by
  obtain ⟨hc, ⟨b, hb⟩, -, -⟩ := hF
  refine (ofReal_integral_eq_lintegral_ofReal ?_ (Eventually.of_forall fun g => by positivity)).symm
  refine Integrable.of_bound (hc.norm.pow 2).aestronglyMeasurable (b ^ 2) (Eventually.of_forall fun g => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hb g) 2

theorem trE [AdeleTopologyProperties k] (hs : SliceMeasureIntegration) (hn : 0 < n) (F : G k n → ℂ) (hF : IsBoundedAutomorphicScalarFixed F) (y : G k n) :
    ∫⁻ g, ENNReal.ofReal (‖F (g * y)‖ ^ 2) ∂mu0 k n = ∫⁻ g, ENNReal.ofReal (‖F g‖ ^ 2) ∂mu0 k n := by
  obtain ⟨hc, -, hq, hz⟩ := hF
  exact ((((hs k n hn).2 (fun g => ENNReal.ofReal (‖F g‖ ^ 2)) (hc.norm.pow 2).measurable.ennreal_ofReal
    (fun γ g hγ => by simp only [hq γ g hγ])).1 (fun x g => by simp only [hz x g])).2 y)

end GeneralLinearForms.GodementJacquet.SquareNormLipschitzBound
