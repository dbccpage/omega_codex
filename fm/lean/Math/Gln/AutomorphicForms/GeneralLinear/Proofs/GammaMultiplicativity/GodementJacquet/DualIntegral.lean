import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.GodementJacquet.DualLocalFunctions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetLeftSide
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS GeneralLinearForms.Proofs₂.GodementJacquetDualZetaIntegral

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem AvV_meas (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (V : Finset (Pl k)) (M : (Ad k)ˣ) : MeasurableSet (AvV V n M : Set (G k n)) := by
  have : (AvV V n M : Set (G k n)) = ⋂ u ∈ V, {y : G k n | gv u y ∈ PrincipalCongruenceSubgroup₉ u n (pv u M.val)} := by ext y; simp [AvV]
  rw [this]
  exact Finset.measurableSet_biInter V fun u _ => (isOpen_preimage_congruenceSubgroup Bs C u M).measurableSet

theorem set_eqV (Bs : AdeleComponentProperties k) (V T : Finset (Pl k)) (M : (Ad k)ˣ) (hM : ∀ u ∉ V ∪ T, ‖pv u M.val‖ = 1) :
    CongruenceSetAtPlaces n T M ∩ (IntegralAwayFrom (V ∪ T) ∩ AvV V n M) = CongruenceSetAwayFrom n ∅ M := by
  ext y
  constructor
  · rintro ⟨h1, h2, h3⟩ u _
    by_cases huv : u ∈ V
    · exact h3 u huv
    by_cases huT : u ∈ T
    · exact h1 u huT
    have huP : u ∉ V ∪ T := by simp [huv, huT]
    exact mem_congruenceSubgroup_of_norm_eq_one₂ Bs u _ (hM u huP) _ (h2 u huP)
  · intro h
    exact ⟨fun l _ => h l (by simp), fun u _ => (h u (by simp)).1, fun u _ => h u (by simp)⟩

theorem dualLocalTestFunction_mem_TsF (hik : CongruenceIndicatorIsTestFunction) (hfvT : TransformOfTestFunctionIsTest) (V T : Finset (Pl k)) (M N : (Ad k)ˣ) (hMS : ∀ u ∈ V, ‖pv u M.val‖ < 1) (χ : (Ad k)ˣ →* ℂ)
    (μ : ∀ u : Pl k, Measure (u.adicCompletion k)) (hμ : ∀ u, (μ u).IsAddHaarMeasure) (hT : ∀ l ∈ T, (DetCharacterTestFunction χ l (pv l N.val) : Mx n _ → ℂ) ∈ TsF (l.adicCompletion k) n) (r : Pl k → ℂ) :
    ∀ u ∈ V ∪ T, (DualLocalTestFunction V T M N χ μ r u : Mx n _ → ℂ) ∈ TsF (u.adicCompletion k) n := by
  intro u hu
  have := hμ u
  by_cases huv : u ∈ V
  · rw [dualLocalTestFunction_V V T M N χ μ r u huv]
    obtain ⟨h1, h2⟩ : (IK u (pv u M.val) : Mx n _ → ℂ) ∈ TsF (u.adicCompletion k) n := (hik k u n (μ u) (pv u M.val) (idele_component_ne_zero_congruence u M) (hMS u huv)).1
    exact ⟨h1.comp (r u * ·), h2.mul_left⟩
  · have huT := (Finset.mem_union.1 hu).resolve_left huv
    rw [dualLocalTestFunction_T V T M N χ μ r u huv huT]
    exact hfvT k u n (μ u) _ (hT u huT)

variable [AdeleTopologyProperties k]

def RwV (V T : Finset (Pl k)) (M : (Ad k)ˣ) (μ : ∀ u : Pl k, Measure (u.adicCompletion k)) (b' : (Fin (n * n) → EE k) → ℂ) (φ : G k n → ℂ) (r w : ℂ) : G k n → ℂ :=
  (IntegralAwayFrom (V ∪ T) ∩ AvV V n M).indicator fun y => r * DualZetaIntegrand₂ ∅ M μ b' φ w y

theorem level_dual_godementJacquet_integral (Bs : AdeleComponentProperties k) (hl : IdeleLogNormProperties k) (V T : Finset (Pl k)) (hd : Disjoint V T) (M : (Ad k)ˣ) (μ : ∀ u : Pl k, Measure (u.adicCompletion k))
    (b' : (Fin (n * n) → EE k) → ℂ) (φ : G k n → ℂ) (hφ : Lev Set.univ M (TranslatedInnerProduct φ φ)) (r w : ℂ) : Lev T M (RwV V T M μ b' φ r w) := by
  intro κ y hκ
  have hg : ∀ u ∉ T, gv u (y * κ) = gv u y := fun u hu => by rw [map_mul, hκ.2.1 u (by simpa using hu), mul_one]
  have hinf : glInfiniteComponent (y * κ) = glInfiniteComponent y := by
    rw [map_mul, (Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 hκ.1)) : glInfiniteComponent κ = 1), mul_one]
  have hU : Near Set.univ 0 M κ := GeneralLinearForms.Proofs₂.L_c69.near_univ hκ fun _ _ => le_rfl
  have hln : lnd (y * κ) = lnd y := by rw [logNormDet_mul₆ hl, GeneralLinearForms.Proofs₂.DetTwistProof.lnd_eq_zero_of_near Bs hl κ hU, add_zero]
  have hm : (y * κ ∈ IntegralAwayFrom (V ∪ T) ∩ AvV V n M) ↔ (y ∈ IntegralAwayFrom (V ∪ T) ∩ AvV V n M) := by
    refine and_congr (forall₂_congr fun u hu => ?_) (forall₂_congr fun u hu => ?_)
    · rw [hg u fun h => hu (Finset.mem_union_right _ h)]
    · rw [hg u (Finset.disjoint_left.1 hd hu)]
  have hY : DualZetaIntegrand₂ ∅ M μ b' φ w (y * κ) = DualZetaIntegrand₂ ∅ M μ b' φ w y := by
    unfold DualZetaIntegrand₂
    rw [hinf, hln, hφ κ y hU]
    simp
  simp only [RwV, Set.indicator_apply, hY]
  exact if_congr hm rfl rfl

theorem step4V (hbit : St_bit) (hmodv : ModulusWithGivenComponent) (heM : ClassAdmissibility.St_eM) (hunim : ReductionTheory.ReductionTheoryDef5) (hP : CharacterTrivialOnUnitIdeles) (hc : St_cmp) (Bs : AdeleComponentProperties k) (hl : IdeleLogNormProperties k)
    (V T : Finset (Pl k)) (hd : Disjoint V T) (M N : (Ad k)ˣ) (hMv : ∀ u ∈ V, ‖pv u M.val‖ < 1) (hMP : ∀ u ∉ V ∪ T, ‖pv u M.val‖ = 1)
    (χ : (Ad k)ˣ →* ℂ) (e ζ : Pl k → ℂ) (hχ : IsChar χ) (htr : IsTrivialAtInfinityAndOn₂ ∅ χ) (hcv : ∀ u ∈ V, IsUnramifiedWithValueAt χ u (ζ u)) (hun : ∀ u ∉ V ∪ T, IsUnramifiedWithValueAt χ u (e u))
    (μ : ∀ u : Pl k, Measure (u.adicCompletion k)) (al : ∀ l : Pl k, (l.adicCompletion k)ˣ) (hal : ∀ u ∈ V, al u = 1)
    (hN : ∀ l ∈ T, ‖pv l N.val‖ ≤ 1) (hΨ : ∀ l ∈ T, (PsT N χ μ l : Mx n _ → ℂ) ∈ TsF (l.adicCompletion k) n) (hT : ∀ l ∈ T, (DetCharacterTestFunction χ l (pv l N.val) : Mx n _ → ℂ) ∈ TsF (l.adicCompletion k) n)
    (hs : ∀ l ∈ T, ∀ y : Mx n (l.adicCompletion k), PsT N χ μ l y ≠ 0 → ∃ κ ∈ PrincipalCongruenceSubgroup₉ l n (pv l M.val), ∀ i j, y i j = (al l).val * κ.val i j)
    (b' : (Fin (n * n) → EE k) → ℂ) (φ : G k n → ℂ) (hφ : Lev Set.univ M (TranslatedInnerProduct φ φ)) (r : Pl k → ℂ) :
    ∃ c₁ : ℂ, ∀ w : ℂ, IntegrableOn (fun y => GeneralLinearForms.Proofs₂.GodementJacquetDualZetaIntegral.H0 (V ∪ T) (DualLocalTestFunction V T M N χ μ r) al b' y * (conj (TranslatedInnerProduct φ φ y) * conj (χ (GeneralLinearGroup.det y))) * exp (w * lnd y)) (IntegralAwayFrom (V ∪ T)) Measure.haar →
      ∫ y in IntegralAwayFrom (V ∪ T), GeneralLinearForms.Proofs₂.GodementJacquetDualZetaIntegral.H0 (V ∪ T) (DualLocalTestFunction V T M N χ μ r) al b' y * (conj (TranslatedInnerProduct φ φ y) * conj (χ (GeneralLinearGroup.det y))) * exp (w * lnd y) ∂Measure.haar = c₁ * LocalZetaFunction.B0 ∅ M μ b' φ w := by
  have C := hc k n
  obtain ⟨c, hcm⟩ := integral_fT_mul_eq_mul_setIntegral hbit hmodv heM hunim Bs C T M N al (PsT N χ μ) χ hN hΨ hT hs
  refine ⟨c * ∏ u ∈ V, r u, fun w hi => ?_⟩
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

end GeneralLinearForms.Proofs₂.GodementJacquetLeftSide
