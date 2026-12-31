import Gln.AutomorphicForms.GeneralLinear.Proofs.SphericalVectors.Archimedean.MeanFubini

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanSphericalMean
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.SphericalVectors GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem co_m (hp : St_psi) (ha : St_avg) (ν : Measure (GL (Fin n) 𝕜)) [IsProbabilityMeasure ν] (j : GL (Fin n) 𝕜 →* G k n)
    (hj : Continuous j) (hw : Continuous (bK : GL (Fin n) 𝕜 → ℂ)) (h2 : ∀ᵐ o ∂ν, ‖bK o‖ ≤ 2) {F : G k n → ℂ} {C : ℝ}
    (hF : Continuous F) (hb : ∀ g, ‖F g‖ ≤ C) (c : k) (l : ℕ) :
    Continuous (coF c F l) ∧ (∀ g, ‖coF c F l g‖ ≤ C) ∧ coF c (mK ν j F) l = mK ν j (coF c F l) := by
  induction l with
  | zero => exact ⟨hF, hb, rfl⟩
  | succ l ih =>
    have n1 : ∀ x : Fin (n - 1 - l) → Ad k, ‖conj (psi (algebraMap k _ c * lastEntry x))‖ = 1 := fun x => by
      rw [RCLike.norm_conj, (hp k).2.1]
    refine ⟨GeneralLinearForms.Proofs₂.FourierCoefficientContinuity.step_cont' hp ha c _ ih.1, fun g => (ha k _).le _ C fun x => ?_, ?_⟩
    · rw [norm_mul, n1, mul_one]; exact ih.2.1 _
    · show step c _ (coF c (mK ν j F) l) = _
      rw [ih.2.2]
      funext g
      exact fubini_avg_compact_mean_eq_integral_avg ha ν j hj hw h2 ih.1 ih.2.1 GeneralLinearForms.Proofs₂.FourierCoefficientFourthPart.cont_col (GeneralLinearForms.Proofs₂.HolomorphicFourierStep.cont_chi hp c _)
        (fun x => (n1 x).le) g

theorem main : EigenvectorFromZeros.AdelicBasicFactsHold → AdelicAnalysis.St_cmp → JacquetFunctionals.St_k2 → CompactWeightProperties → ArchimedeanWeightedMeanProperties := by
  intro K _ _ hB k _ _ _ 𝕜 _ ι _ A n ν i _ hν F C hF hb
  obtain ⟨hw, hu, hk, _⟩ := hB 𝕜 n ν hν
  have := hν.1
  have h2 : ∀ᵐ o ∂ν, ‖bK o‖ ≤ 2 := hν.2.1.mono fun o ho => (hu o ho).1
  have hj := GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.continuous_place_embedding (n := n) A i
  refine ⟨cont ν _ hj hw h2 hF hb, norm_weightedMean_le₂ ν _ h2 hb, fun κ h1 hd g => fx ν _ hj hw hF (hν.2.2 κ h1).1
    (fun o => (hk κ o h1 hd).1) g, fun hc => ⟨fun γ g hγ => ?_, fun r h0 hr g => ?_⟩, fun c p g => ?_⟩
  · unfold mK
    congr 1; funext o
    rw [mul_assoc, hc.1 γ _ hγ]
  · have e := fubini_avg_compact_mean_eq_integral_avg K.avg ν _ hj hw h2 hF hb (GeneralLinearForms.Proofs₂.FourierCoefficientFourthPart.cont_uni (k := k) (n := n) (i := r))
      (χ := fun _ => 1) continuous_const (fun _ => by simp) g
    simp only [mul_one] at e
    rw [e]
    simp only [hc.2 r h0 hr, mul_zero, integral_zero]
  · exact congrFun (co_m K.psi K.avg ν _ hj hw h2 hF hb c (n - 1 - p)).2.2 g

end GeneralLinearForms.Proofs₂.ArchimedeanSphericalMean
