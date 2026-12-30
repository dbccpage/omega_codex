import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.GodementJacquet.LeftSide
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.GlobalGodementJacquet

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetCentralCharacter
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS GeneralLinearForms.Proofs₂.GodementJacquetDualZetaIntegral GeneralLinearForms.Proofs₂.GodementJacquetLeftSide

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}

theorem diagonalElement_comm₂ {A : Type} [CommRing A] (t : Aˣ) (g : GL (Fin n) A) : blockScalarDiagonal n t * g = g * blockScalarDiagonal n t := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul]
  ext a b
  simp [blockScalarDiagonal, diagonal_mul, mul_diagonal, mul_comm]

theorem pi0_cen (φ : G k n → ℂ) (ω : (Ad k)ˣ → ℂ) (hω : ∀ z y, φ (blockScalarDiagonal n z * y) = ω z * φ y) (z : (Ad k)ˣ) (y : G k n) :
    TranslatedInnerProduct φ φ (blockScalarDiagonal n z * y) = ω z * TranslatedInnerProduct φ φ y := by
  unfold TranslatedInnerProduct per
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun h => ?_)
  beta_reduce
  rw [show h * (blockScalarDiagonal n z * y) = blockScalarDiagonal n z * (h * y) by rw [← mul_assoc, ← diagonalElement_comm₂, mul_assoc], hω]
  ring

theorem step4 (hbit : St_bit) (hmodv : ModulusWithGivenComponent) (heM : ClassAdmissibility.St_eM) (hunim : ReductionTheory.ReductionTheoryDef5) (hP : CharacterTrivialOnUnitIdeles) (hc : St_cmp) (Bs : AdeleComponentProperties k) (hl : IdeleLogNormProperties k)
    (V T : Finset (Pl k)) (hd : Disjoint V T) (M N : (Ad k)ˣ) (hMv : ∀ u ∈ V, ‖pv u M.val‖ < 1)
    (χ : (Ad k)ˣ →* ℂ) (e ζ : Pl k → ℂ) (hχ : IsChar χ) (htr : IsTrivialAtInfinityAndOn₂ ∅ χ) (hcv : ∀ u ∈ V, IsUnramifiedWithValueAt χ u (ζ u)) (hun : ∀ u ∉ V ∪ T, IsUnramifiedWithValueAt χ u (e u))
    (μ : ∀ u : Pl k, Measure (u.adicCompletion k)) (al : ∀ l : Pl k, (l.adicCompletion k)ˣ) (hal : ∀ u ∈ V, al u = 1)
    (hN : ∀ l ∈ T, ‖pv l N.val‖ ≤ 1) (hΨ : ∀ l ∈ T, (PsT N χ μ l : Mx n _ → ℂ) ∈ TsF (l.adicCompletion k) n) (hT : ∀ l ∈ T, (DetCharacterTestFunction χ l (pv l N.val) : Mx n _ → ℂ) ∈ TsF (l.adicCompletion k) n)
    (hs : ∀ l ∈ T, ∀ y : Mx n (l.adicCompletion k), PsT N χ μ l y ≠ 0 → ∃ κ ∈ PrincipalCongruenceSubgroup₉ l n (pv l M.val), ∀ i j, y i j = (al l).val * κ.val i j)
    (r : Pl k → ℂ) :
    ∃ c₁ : ℂ, ∀ (b' : (Fin (n * n) → EE k) → ℂ) (φ : G k n → ℂ), Lev Set.univ M (TranslatedInnerProduct φ φ) → (∀ u ∉ V ∪ T, ‖pv u M.val‖ = 1) → ∀ w : ℂ, IntegrableOn (fun y => GeneralLinearForms.Proofs₂.GodementJacquetDualZetaIntegral.H0 (V ∪ T) (DualLocalTestFunction V T M N χ μ r) al b' y * (conj (TranslatedInnerProduct φ φ y) * conj (χ (GeneralLinearGroup.det y))) * exp (w * lnd y)) (IntegralAwayFrom (V ∪ T)) Measure.haar →
      ∫ y in IntegralAwayFrom (V ∪ T), GeneralLinearForms.Proofs₂.GodementJacquetDualZetaIntegral.H0 (V ∪ T) (DualLocalTestFunction V T M N χ μ r) al b' y * (conj (TranslatedInnerProduct φ φ y) * conj (χ (GeneralLinearGroup.det y))) * exp (w * lnd y) ∂Measure.haar = c₁ * LocalZetaFunction.B0 ∅ M μ b' φ w := by
  have C := hc k n
  obtain ⟨c, hcm⟩ := integral_fT_mul_eq_mul_setIntegral hbit hmodv heM hunim Bs C T M N al (PsT N χ μ) χ hN hΨ hT hs
  refine ⟨c * ∏ u ∈ V, r u, fun b' φ hφ hMP w hi => ?_⟩
  have pw : (IntegralAwayFrom (V ∪ T)).indicator (fun y => GeneralLinearForms.Proofs₂.GodementJacquetDualZetaIntegral.H0 (V ∪ T) (DualLocalTestFunction V T M N χ μ r) al b' y * (conj (TranslatedInnerProduct φ φ y) * conj (χ (GeneralLinearGroup.det y))) * exp (w * lnd y)) =
      fun y => fT T al (PsT N χ μ) χ y * RwV V T M μ b' φ (∏ u ∈ V, r u) w y := by
    funext y
    by_cases hK : y ∈ IntegralAwayFrom (V ∪ T)
    · rw [Set.indicator_of_mem hK, H0_eqV Bs C V T hd M N hMv χ μ r al hal b' y]
      by_cases hA : y ∈ AvV V n M
      · rw [RwV, Set.indicator_of_mem (show y ∈ IntegralAwayFrom (V ∪ T) ∩ AvV V n M from ⟨hK, hA⟩), ← keyV Bs hc hP V T M N χ e ζ hχ htr hcv hun μ al hs y hK hA,
          Finset.prod_congr rfl (fun u hu => by rw [if_pos (hA u hu), mul_one] : ∀ u ∈ V, (r u * if gv u y ∈ PrincipalCongruenceSubgroup₉ u n (pv u M.val) then 1 else 0) = r u), DualZetaIntegrand₂, Finset.prod_empty]
        ring
      · rw [RwV, Set.indicator_of_notMem (fun h => hA h.2)]
        obtain ⟨u, hu, hu'⟩ : ∃ u ∈ V, gv u y ∉ PrincipalCongruenceSubgroup₉ u n (pv u M.val) := by
          by_contra hh; push Not at hh; exact hA hh
        rw [Finset.prod_eq_zero hu (by rw [if_neg hu', mul_zero])]
        ring
    · rw [Set.indicator_of_notMem hK, RwV, Set.indicator_of_notMem (fun h => hK h.1), mul_zero]
  rw [← integral_indicator (measurableSet_integrationDomain Bs C _), pw, hcm _ (level_dual_godementJacquet_integral Bs hl V T hd M μ b' φ hφ _ w) (by rw [← pw]; exact (integrable_indicator_iff (measurableSet_integrationDomain Bs C _)).2 hi)]
  rw [RwV, setIntegral_indicator ((measurableSet_integrationDomain Bs C _).inter (AvV_meas Bs C V M)), set_eqV Bs V T M hMP, integral_const_mul, mul_assoc]
  rfl

end GeneralLinearForms.Proofs₂.GodementJacquetCentralCharacter
