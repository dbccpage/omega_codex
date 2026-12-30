import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.DualZetaIntegral.DualLocalFunctions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetDualZetaIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}

def DualZetaIntegrand₂ (S' : Finset (Pl k)) (M : (Ad k)ˣ) (μ : ∀ u : Pl k, Measure (u.adicCompletion k)) (b' : (Fin (n * n) → EE k) → ℂ) (φ : G k n → ℂ) (w : ℂ) (y : G k n) : ℂ :=
  (∏ u ∈ S', LocalMatrixFourierTransform₂ u (μ u) (IK u (pv u M.val)) (gv u y).valᵀ) * b' (MatrixZetaIntegrals.vec (glInfiniteComponent y).valᵀ) * conj (TranslatedInnerProduct φ φ y) * exp (w * lnd y)

def ReducedDualIntegrand (v : Pl k) (S T : Finset (Pl k)) (M : (Ad k)ˣ) (μ : ∀ u : Pl k, Measure (u.adicCompletion k)) (b' : (Fin (n * n) → EE k) → ℂ) (φ : G k n → ℂ) (r w : ℂ) : G k n → ℂ :=
  (IntegralAwayFrom (S ∪ T) ∩ CongruenceSetAt v n (pv v M.val)).indicator fun y => r * DualZetaIntegrand₂ (S.erase v) M μ b' φ w y

theorem lev_R (Bs : AdeleComponentProperties k) (hl : IdeleLogNormProperties k) (v : Pl k) (S T : Finset (Pl k)) (hv : v ∈ S) (hd : Disjoint S T) (M : (Ad k)ˣ) (μ : ∀ u : Pl k, Measure (u.adicCompletion k))
    (b' : (Fin (n * n) → EE k) → ℂ) (φ : G k n → ℂ) (hφ : Lev Set.univ M (TranslatedInnerProduct φ φ)) (r w : ℂ) : Lev T M (ReducedDualIntegrand v S T M μ b' φ r w) := by
  intro κ y hκ
  have hg : ∀ u ∉ T, gv u (y * κ) = gv u y := fun u hu => by rw [map_mul, hκ.2.1 u (by simpa using hu), mul_one]
  have hinf : glInfiniteComponent (y * κ) = glInfiniteComponent y := by
    rw [map_mul, (Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 hκ.1)) : glInfiniteComponent κ = 1), mul_one]
  have hU : Near Set.univ 0 M κ := GeneralLinearForms.Proofs₂.L_c69.near_univ hκ fun _ _ => le_rfl
  have hln : lnd (y * κ) = lnd y := by rw [logNormDet_mul₆ hl, GeneralLinearForms.Proofs₂.DetTwistProof.lnd_eq_zero_of_near Bs hl κ hU, add_zero]
  have hvT : v ∉ T := Finset.disjoint_left.1 hd hv
  have hm : (y * κ ∈ IntegralAwayFrom (S ∪ T) ∩ CongruenceSetAt v n (pv v M.val)) ↔ (y ∈ IntegralAwayFrom (S ∪ T) ∩ CongruenceSetAt v n (pv v M.val)) := by
    refine and_congr (forall₂_congr fun u hu => ?_) ?_
    · rw [hg u fun h => hu (Finset.mem_union_right _ h)]
    · show gv v (y * κ) ∈ PrincipalCongruenceSubgroup₉ v n (pv v M.val) ↔ gv v y ∈ PrincipalCongruenceSubgroup₉ v n (pv v M.val)
      rw [hg v hvT]
  have hY : DualZetaIntegrand₂ (S.erase v) M μ b' φ w (y * κ) = DualZetaIntegrand₂ (S.erase v) M μ b' φ w y := by
    unfold DualZetaIntegrand₂
    rw [hinf, hln, hφ κ y hU]
    congr 3
    exact Finset.prod_congr rfl fun u hu => by rw [hg u (Finset.disjoint_left.1 hd (Finset.mem_of_mem_erase hu))]
  simp only [ReducedDualIntegrand, Set.indicator_apply, hY]
  exact if_congr hm rfl rfl

theorem step4 (hbit : St_bit) (hmodv : ModulusWithGivenComponent) (heM : ClassAdmissibility.St_eM) (hunim : ReductionTheory.ReductionTheoryDef5) (hP : CharacterTrivialOnUnitIdeles) (hc : St_cmp) (Bs : AdeleComponentProperties k) (hl : IdeleLogNormProperties k)
    (v : Pl k) (S T : Finset (Pl k)) (hv : v ∈ S) (hd : Disjoint S T) (M N : (Ad k)ˣ) (hMv : ‖pv v M.val‖ < 1) (hMP : ∀ u ∉ S ∪ T, ‖pv u M.val‖ = 1)
    (χ : (Ad k)ˣ →* ℂ) (e : Pl k → ℂ) (ζ : ℂ) (hχ : IsChar χ) (htr : IsTrivialAtInfinityAndOn₂ (S.erase v) χ) (hcv : IsUnramifiedWithValueAt χ v ζ) (hun : ∀ u ∉ S ∪ T, IsUnramifiedWithValueAt χ u (e u))
    (μ : ∀ u : Pl k, Measure (u.adicCompletion k)) (al : ∀ l : Pl k, (l.adicCompletion k)ˣ) (hal : ∀ u ∈ S, al u = 1)
    (hN : ∀ l ∈ T, ‖pv l N.val‖ ≤ 1) (hΨ : ∀ l ∈ T, (PsT N χ μ l : Mx n _ → ℂ) ∈ TsF (l.adicCompletion k) n) (hT : ∀ l ∈ T, (DetCharacterTestFunction χ l (pv l N.val) : Mx n _ → ℂ) ∈ TsF (l.adicCompletion k) n)
    (hs : ∀ l ∈ T, ∀ y : Mx n (l.adicCompletion k), PsT N χ μ l y ≠ 0 → ∃ κ ∈ PrincipalCongruenceSubgroup₉ l n (pv l M.val), ∀ i j, y i j = (al l).val * κ.val i j)
    (b' : (Fin (n * n) → EE k) → ℂ) (φ : G k n → ℂ) (hφ : Lev Set.univ M (TranslatedInnerProduct φ φ)) (r : ℂ) :
    ∃ c₁ : ℂ, ∀ w : ℂ, IntegrableOn (fun y => H0 (S ∪ T) (DualLocalFunction v T M N χ μ r) al b' y * (conj (TranslatedInnerProduct φ φ y) * conj (χ (GeneralLinearGroup.det y))) * exp (w * lnd y)) (IntegralAwayFrom (S ∪ T)) Measure.haar →
      ∫ y in IntegralAwayFrom (S ∪ T), H0 (S ∪ T) (DualLocalFunction v T M N χ μ r) al b' y * (conj (TranslatedInnerProduct φ φ y) * conj (χ (GeneralLinearGroup.det y))) * exp (w * lnd y) ∂Measure.haar = c₁ * B0 (S.erase v) M μ b' φ w := by
  have C := hc k n
  obtain ⟨c, hcm⟩ := integral_fT_mul_eq_mul_setIntegral hbit hmodv heM hunim Bs C T M N al (PsT N χ μ) χ hN hΨ hT hs
  refine ⟨c * r, fun w hi => ?_⟩
  have pw : (IntegralAwayFrom (S ∪ T)).indicator (fun y => H0 (S ∪ T) (DualLocalFunction v T M N χ μ r) al b' y * (conj (TranslatedInnerProduct φ φ y) * conj (χ (GeneralLinearGroup.det y))) * exp (w * lnd y)) =
      fun y => fT T al (PsT N χ μ) χ y * ReducedDualIntegrand v S T M μ b' φ r w y := by
    funext y
    by_cases hK : y ∈ IntegralAwayFrom (S ∪ T)
    · rw [Set.indicator_of_mem hK, H0_eq Bs C v S T hv hd M N hMv χ μ r al hal b' y]
      by_cases hA : gv v y ∈ PrincipalCongruenceSubgroup₉ v n (pv v M.val)
      · rw [ReducedDualIntegrand, Set.indicator_of_mem (show y ∈ IntegralAwayFrom (S ∪ T) ∩ CongruenceSetAt v n (pv v M.val) from ⟨hK, hA⟩), ← key Bs hc hP v S T M N χ e ζ hχ htr hcv hun μ al hs y hK hA, if_pos hA, DualZetaIntegrand₂]
        ring
      · rw [ReducedDualIntegrand, Set.indicator_of_notMem (fun h => hA h.2), if_neg hA]
        ring
    · rw [Set.indicator_of_notMem hK, ReducedDualIntegrand, Set.indicator_of_notMem (fun h => hK h.1), mul_zero]
  rw [← integral_indicator (measurableSet_integrationDomain Bs C _), pw, hcm _ (lev_R Bs hl v S T hv hd M μ b' φ hφ r w) (by rw [← pw]; exact (integrable_indicator_iff (measurableSet_integrationDomain Bs C _)).2 hi)]
  rw [ReducedDualIntegrand, setIntegral_indicator ((measurableSet_integrationDomain Bs C _).inter (measurableSet_Av Bs C v M)), set_eq Bs v S T hd M hMP, integral_const_mul, mul_assoc]
  rfl

end GeneralLinearForms.Proofs₂.GodementJacquetDualZetaIntegral
