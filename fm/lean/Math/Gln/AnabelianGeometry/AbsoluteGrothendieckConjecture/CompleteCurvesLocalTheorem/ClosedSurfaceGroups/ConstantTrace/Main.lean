import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.ConstantTrace.ClosedForm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFieldsAndJets
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.FunctionsAndSplittings
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.EigensectionIsomorphism.HolomorphicClosure

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.Tr
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.S0 AbsoluteGrothendieck.TransportRankOne.Fl AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.GaussPointSenTheory.SenOperator MvPowerSeries
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def ConstantTracePrimitives : Prop := 3 ≤ p → ∀ (d e R : ℕ) act c up U T δ S lam, ClosedSurfaceClasses.IsFreeSenModuleWithJetCondition p d e R act c up U T δ S lam →
    ∀ w : ℂ_[p], (∀ ζ : Fin (d + 1 + e) → ℂ_[p], IsPrimePowerTorsionPoint p ζ → evZ p ζ T.trace = w) →
    ∀ (G : GaussField₂ p (d + 1)) (β : (Fin (d + 1 + e) → ℤ_[p]) → G.CC), β = beta p G.io G.θ c →
    ∃ gg : Fin (d + 1) → PowerSeries G.CC, PointsSpecialisationsForms.IsEulerPrimitiveFamily G (onS G.io β T.trace) gg ∧ ∀ k, Hol β (gg k) ∧
      ∀ ψ : AddChar (Fin (d + 1 + e) → ℤ_[p]) G.CC, Tors β ψ → val β ψ (gg k) = 0

theorem constantTracePrimitives_holds₂ : ConstantTracePrimitives p := by
  intro hp d e R act c up U T δ S lam hB w hw G β hβ
  obtain ⟨hHT, H0, H1, n1, c1, hG, hSA⟩ := id hB
  obtain ⟨t, u, hL⟩ := hSA.2.2.2.2.1
  obtain ⟨a, a', ha, he, hcl⟩ := tr_cform (torsionTranslationRingHom_main p) (divisionLeadingForm_holds₂ p) hp hB hL hw
  obtain ⟨⟨J, hJ, hJC⟩, -, hlin, hon⟩ := W71.restrictionToSigmaRingHom_holds p d e c up G.CC G.io G.θ
  obtain ⟨ht, hu, hE⟩ := hon act t u hHT hL
  have hlin := hlin hHT.2.2.1
  rw [← hβ] at hJ hlin ht hu hE
  obtain ⟨hA, hV, -, -, -, -, -, -, -, hH⟩ := W71.discFunctionProperties_holds₃ p G.CC G.io _ β G.io_norm hlin
  have hFF : ∀ x, β x ∈ G.FF := fun x => by
    rw [hβ]; exact sum_mem fun j _ => mul_mem (sz_theta_mem G j) (gaussField_io_mem G _)
  have hmul : ∀ f g, Hol β f → Hol β g → Hol β (f * g) := fun f g hf hg r hr =>
    (hA r hr f g (hf r hr) (hg r hr)).2.1
  have htH : ∀ k, Hol β (onS G.io β (t k)) := fun k =>
    (hH _ (tr_ev_t (torsionTranslationRingHom_main p) hHT hL (ζ := fun _ => 1) ⟨0, fun _ => one_pow _⟩ k).1).1
  refine ⟨fun k => onS G.io β (t k) * onS G.io β (a k), ⟨fun n => ?_, fun k => ?_, fun L x0 F hL' D hD k n => ?_⟩,
    fun k => ⟨hmul _ _ (htH k) (hH _ (ha k)).1, fun ψ hψ => ?_⟩⟩
  · exact ConvergesOnOpenPolydisc₂.In_onS G.FF G.io β (fun _ => hFF _) _ (fun _ => gaussField_io_mem G _) _
  · simp [ht]
  · have h1 := congrArg (PowerSeries.coeff n) ((Der.coefficientwiseDerivation_restriction G β hL' hD hFF T.trace c hβ).2 k)
    rw [CoefficientwiseDerivation₂, PowerSeries.coeff_mk] at h1
    have h2 : auxiliaryDerivationDatum p (c k) T.trace = a k + senDerivation₂ p d e c t (a k) + ∑ l, u l * auxiliaryDerivationDatum p (c k) (a' l) := by
      rw [he, sz_E_eq]
      simp only [dth_map_add, dth_map_sum, dth_mul_leibniz, dth_C_eq_zero, dth_t_coordinate_eq_ite hHT hL, dth_u_coordinate_eq_zero hHT hL, hcl _ k, mul_zero,
        add_zero, zero_add, Finset.sum_add_distrib, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      ring
    have h3 : onS G.io β (auxiliaryDerivationDatum p (c k) T.trace) =
        onS G.io β (a k) + PowerSeries.X * PowerSeries.derivative (R := G.CC) (onS G.io β (a k)) := by
      rw [h2, ← hJ, map_add, map_add, map_sum, hJ, hJ, hE,
        Finset.sum_eq_zero fun l _ => by rw [map_mul, hJ (u l), hu, zero_mul], add_zero]
    have h4 : PowerSeries.C (G.θ k) * PowerSeries.X * onS G.io β (auxiliaryDerivationDatum p (c k) T.trace) =
        PowerSeries.X * PowerSeries.derivative (R := G.CC) (onS G.io β (t k) * onS G.io β (a k)) := by
      rw [h3, ht]
      simp only [Derivation.leibniz, PowerSeries.derivative_C, PowerSeries.derivative_X, smul_eq_mul]
      ring
    rw [h1, h4]
    cases n with
    | zero => simp
    | succ n => rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]; push_cast; ring
  · obtain ⟨-, -, h3, -, h4, -⟩ := hV ψ hψ
    rw [(h3 _ _ (htH k) (hH _ (ha k)).1).2, ht, (h3 _ _ (W72.Iso.hol_C_of_lin hlin _) (W72.Iso.holomorphicClosure_hol_X hlin)).2, h4, mul_zero,
      zero_mul]

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.Tr
