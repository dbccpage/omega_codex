import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.Admissibility.SatakeOfTranslates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GlobalSupportCutting
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.Proofs₂.LocalZetaSatakeTranslateSums

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem column_zero_eq_one (hmat : ReductionTheory.St_mat) (R : Type) [CommRing R] (N l : ℕ) : (col l (0 : Fin l → R) : GL (Fin N) R) = 1 := by
  have := ((hmat R N).col l (0 : Fin l → R) 0).2.1
  rw [add_zero] at this
  exact (left_eq_mul.1 this)

theorem jCol (hbas : AdelicAnalysis.St_bas) (hcmp : AdelicAnalysis.St_cmp) (hmat : ReductionTheory.St_mat) (v : Pl k) (N l : ℕ) (x : Fin l → v.adicCompletion k) : (finitePlaceEmbedding v (col l x) : G k N) = col l fun i => ev v (x i) := by
  obtain ⟨j1, j2, j3⟩ := (hcmp k N).jF v (col l x)
  refine (hcmp k N).ext _ _ ?_ fun w => ?_
  · rw [j1]
    show _ = GeneralLinearGroup.map pinf _
    rw [((hmat (Ad k) N).map _ pinf).1]
    have : (⇑pinf ∘ fun i => ev v (x i)) = (0 : Fin l → EE k) := by funext i; exact ((hbas k).ev v (x i)).1
    rw [this, column_zero_eq_one hmat]
  · show _ = GeneralLinearGroup.map (pv w) _
    rw [((hmat (Ad k) N).map _ (pv w)).1]
    by_cases hw : w = v
    · subst hw
      have : (⇑(pv w) ∘ fun i => ev w (x i)) = x := by funext i; exact ((hbas k).ev w (x i)).2.1
      rw [this, j2]
    · have : (⇑(pv w) ∘ fun i => ev v (x i)) = (0 : Fin l → w.adicCompletion k) := by funext i; exact ((hbas k).ev v (x i)).2.2 w hw
      rw [this, column_zero_eq_one hmat, j3 w hw]

theorem main : AdelicAnalysis.St_bas → ReductionTheory.St_mat → ScaledCharacterConductor → St_cs → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → St_mod → ModulusWithGivenComponent → LevelIffLocalLevel → AdelicAnalysis.St_psi → AdelicAnalysis.St_avg → MirabolicExpansion.St_co1 → AdelicAnalysis.AllIdeleLogNormProperties → RecurrencesAndSeparation.CoefficientTranslationLinearity → CongruenceSubgroupConjugate → LocallyConstantOfHasLevel → AdelicUnipotentAveraging := by
  intro hbas hmat hchrc hcs hcmp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k _ _ v n c t hc ht
  obtain ⟨ρ, hρ⟩ := hchrc k v c hc
  obtain ⟨m, t', ε', ht', hε', hU, hS, h⟩ := hcs k v n _ ρ t hρ ht
  refine ⟨m, t', ε', ht', hε', ⟨hU, hS⟩, fun F hI hL => ?_⟩
  have hj : ∀ x : GL (Fin (n + 1)) (v.adicCompletion k), gv v (finitePlaceEmbedding v x) = x := fun x => ((hcmp k (n + 1)).jF v x).2.1
  have loc : ∀ b : G k (n + 1), gv v b = 1 → HasLevelAlong v (MonoidHom.id _) t' (WhittakerRays.act m fun x => F (b * finitePlaceEmbedding v x)) ∧ Van 1 ε' (WhittakerRays.act m fun x => F (b * finitePlaceEmbedding v x)) := by
    intro b hb
    refine (h (fun x => F (b * finitePlaceEmbedding v x)) (fun x g => ?_) (fun κ hκ g => ?_)).2
    · show F (b * finitePlaceEmbedding v (col n x * g)) = F (b * finitePlaceEmbedding v g)
      have hcm : b * finitePlaceEmbedding v (col n x) = finitePlaceEmbedding v (col n x) * b := by
        obtain ⟨j1, j2, j3⟩ := (hcmp k (n + 1)).jF v (col n x)
        refine (hcmp k (n + 1)).ext _ _ (by rw [map_mul, map_mul, j1, mul_one, one_mul]) fun w => ?_
        rw [map_mul, map_mul]
        by_cases hw : w = v
        · subst hw; rw [hb, mul_one, one_mul]
        · rw [j3 w hw, mul_one, one_mul]
      rw [map_mul, ← mul_assoc, hcm, jCol hbas hcmp hmat, mul_assoc, hI]
    · show F (b * finitePlaceEmbedding v (g * κ)) = F (b * finitePlaceEmbedding v g)
      rw [map_mul, ← mul_assoc]; exact hL κ hκ _
  have eq : ∀ b : G k (n + 1), ∀ x, aJ v m F (b * finitePlaceEmbedding v x) = WhittakerRays.act m (fun x => F (b * finitePlaceEmbedding v x)) x := by
    intro b x
    rw [aJE]
    unfold WhittakerRays.act
    rw [Finsupp.sum]
    exact Finset.sum_congr rfl fun y _ => by show _ = m y * F (b * finitePlaceEmbedding v (x * y)); rw [map_mul, mul_assoc]
  have dec : ∀ g : G k (n + 1), gv v (g * finitePlaceEmbedding v (gv v g)⁻¹) = 1 ∧ g = g * finitePlaceEmbedding v (gv v g)⁻¹ * finitePlaceEmbedding v (gv v g) := fun g =>
    ⟨by rw [map_mul, hj, mul_inv_cancel], by rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]⟩
  refine ⟨fun κ hκ g => ?_, fun g hg => ?_⟩
  · obtain ⟨d1, d2⟩ := dec g
    conv_lhs => rw [d2, mul_assoc, ← map_mul, eq]
    conv_rhs => rw [d2, eq]
    exact (loc _ d1).1 κ hκ _
  · obtain ⟨d1, d2⟩ := dec g
    rw [d2, eq]
    exact (loc _ d1).2 _ hg

end GeneralLinearForms.Proofs₂.GlobalSupportCutting
