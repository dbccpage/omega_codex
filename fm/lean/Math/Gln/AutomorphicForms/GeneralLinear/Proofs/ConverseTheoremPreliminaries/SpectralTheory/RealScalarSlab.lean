import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.CuspFormCompleteness
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.DeterminantSlices.PeriodTranslation
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Ideles.CircleHomomorphisms

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CentralOneParameterSubgroup
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.Proofs₂.DeterminantSlices

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem realScalar_add (hl : IdeleLogNormProperties k) (s t : ℝ) : centralRealScalar k m (s + t) = centralRealScalar k m s * centralRealScalar k m t := by
  unfold centralRealScalar; rw [add_div, hl.zr'.2, GeneralLinearForms.Proofs₂.TwistCentralCharacter.partialScalar_mul₆]

theorem realScalar_zero (hl : IdeleLogNormProperties k) : centralRealScalar k m 0 = 1 := by
  have h := realScalar_add (m := m) hl 0 0
  rw [add_zero] at h
  exact left_eq_mul.1 h

theorem continuous_realScalar (hl : IdeleLogNormProperties k) : Continuous (centralRealScalar k m) :=
  (GeneralLinearForms.Proofs₂.IdeleCharacters.continuous_scalarBlock m m).comp (hl.zr'.1.comp (continuous_id.div_const _))

theorem main : St_base → ReductionTheory.St_sl → SliceMeasureIntegration := by
  intro hb hs k _ _ _ m hm
  have hl := hb.ln k
  have hM' := hb.mat k m
  have hM := hb.mat (Ad k) m
  have ho := hb.om k m
  have hr := hb.right
  have : SigmaFinite (qm k m m) := (hb.qm k m m).2.1
  have hL : Measurable (lnd : G k m → ℝ) := measurable_logNormDet₂ ho
  have hS : MeasurableSet {g : G k m | lnd g ∈ Set.Icc (0 : ℝ) 1} := hL measurableSet_Icc
  have sl := slice (qm k m m) lnd hL (fun (γ : GL (Fin m) k) g => rat γ * g) (fun t g => centralRealScalar k m t * g)
    (fun γ g => by rw [ho.lnd.2.1, ho.lnd.2.2, zero_add]) (fun t g => by rw [ho.lnd.2.1, lnd_zz_eq_self hl hM hm, add_comm])
    (fun t f hf h => lintegral_central_mul_invariant hr t f hf h)
  refine ⟨?_, fun f hf hi => ⟨fun hz => ⟨fun ρ hρ => ?_, fun y => ?_⟩, fun a b => ?_⟩⟩
  · obtain ⟨B, hB⟩ := hs k m hm
    have h1 := (hB 0 1 (fun _ => 1) measurable_const (fun _ _ _ => rfl) (by simp) (by simp)).2.1
    have h2 := h1.2
    rw [hasFiniteIntegral_const_iff] at h2
    have h3 : IsFiniteMeasure ((qm k m m).restrict {g : G k m | lnd g ∈ Set.Icc (0 : ℝ) 1}) := by simpa using h2
    exact h3
  · refine (sl (fun p => f p.1 * ρ p.2) ((hf.comp measurable_fst).mul (hρ.comp measurable_snd))
      (fun γ g x => by simp only [hi γ g (hM'.z0 γ).2.2.2.2.1]) (fun t g x => by simp only [centralRealScalar, hz])).trans ?_
    simp only [lintegral_const_mul _ hρ]
    rw [lintegral_mul_const _ hf, mul_comm]
    rfl
  · set y' : G k m := y * centralRealScalar k m (-lnd y) with hy'
    have ly : ∀ g : G k m, lnd (g * y') = lnd g := fun g => by
      rw [hy', ho.lnd.2.1, ho.lnd.2.1, lnd_zz_eq_self hl hM hm]; ring
    rw [mu0, ← lintegral_indicator hS, ← lintegral_indicator hS,
      ← (hr k m m ({g : G k m | lnd g ∈ Set.Icc (0 : ℝ) 1}.indicator f) (hf.indicator hS) (fun γ g hγ => by
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, ho.lnd.2.1, ho.lnd.2.2, zero_add, hi γ g hγ])).1 y']
    refine lintegral_congr fun g => ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, ly]
    split_ifs
    · rw [hy', ← mul_assoc, centralRealScalar, ← GeneralLinearForms.Proofs₂.TwistCentralCharacter.scalarMatrix_comm₃, hz]
    · rfl
  · have hc : Continuous fun p : G k m × ℝ => centralRealScalar k m (p.2 - lnd p.1) * p.1 :=
      ((continuous_realScalar hl).comp (continuous_snd.sub (ho.lnd.1.comp continuous_fst))).mul continuous_fst
    have h1 := sl ((Prod.snd ⁻¹' Set.Icc a b).indicator fun p : G k m × ℝ => f (centralRealScalar k m (p.2 - lnd p.1) * p.1))
      ((hf.comp hc.measurable).indicator (measurable_snd measurableSet_Icc))
      (fun γ g x => by
        simp only [Set.indicator_apply, Set.mem_preimage, ho.lnd.2.1, ho.lnd.2.2, zero_add]
        rw [← mul_assoc, centralRealScalar, GeneralLinearForms.Proofs₂.TwistCentralCharacter.scalarMatrix_comm₃, mul_assoc, hi γ _ (hM'.z0 γ).2.2.2.2.1, GeneralLinearForms.Proofs₂.TwistCentralCharacter.scalarMatrix_comm₃])
      (fun t g x => by
        simp only [Set.indicator_apply, Set.mem_preimage, ho.lnd.2.1, lnd_zz_eq_self hl hM hm]
        rw [← mul_assoc, ← realScalar_add hl]
        congr 4
        ring)
    rw [← lintegral_indicator (show MeasurableSet {g : G k m | lnd g ∈ Set.Icc a b} from hL measurableSet_Icc)]
    refine Eq.trans (lintegral_congr fun g => ?_) (h1.symm.trans (lintegral_congr fun g => ?_))
    · rw [← lintegral_indicator measurableSet_Icc]
      refine lintegral_congr fun x => ?_
      simp only [Set.indicator_apply, Set.mem_preimage, centralRealScalar]
    · simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_ofPred_eq, sub_self, realScalar_zero hl, one_mul]

end GeneralLinearForms.Proofs₂.CentralOneParameterSubgroup
