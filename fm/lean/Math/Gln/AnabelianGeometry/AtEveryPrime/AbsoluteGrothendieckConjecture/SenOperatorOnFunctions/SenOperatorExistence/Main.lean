import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.SenOperatorExistence.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.DerivativeOnFunctions
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.SenOperatorExistence.DirectSum
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.SenOperatorExistence.Vanishing


namespace AbsoluteGrothendieck.SenOperatorOnFunctions.SenOperatorExistence
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem ext_main_atEveryPrime : SenOperatorOnFunctionsExistsAtEveryPrime p := by
  intro hp X a
  classical
  let G : Submodule ℂ_[p] ((X → ℂ_[p]) × (X → ℂ_[p])) :=
    { carrier := {q | ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (H : Subgroup (padicInertiaSubgroup p))
          (ν : X → I → ℤ_[p]) (B : padicInertiaSubgroup p → Matrix I I ℤ_[p]) (Θ : I → I → ℂ_[p]) (d : I → ℂ_[p]),
          Dat p a H ν B ∧ isSenDerivMatrix p H (repMatrixComplexPadic p B) Θ ∧
            q = (co p d ν, co p (fun i' => ∑ i, d i * Θ i i') ν)}
      add_mem' := by
        rintro q1 q2 ⟨I1, _, _, H1, ν1, B1, Θ1, d1, hD1, hΘ1, rfl⟩
          ⟨I2, _, _, H2, ν2, B2, Θ2, d2, hD2, hΘ2, rfl⟩
        obtain ⟨B, Θ, hD, hΘ, he⟩ := exists_senDerivMatrix_directSum_atEveryPrime p hp hD1 hD2 hΘ1 hΘ2 d1 d2
        refine ⟨I1 ⊕ I2, inferInstance, inferInstance, H1 ⊓ H2, _, B, Θ, Sum.elim d1 d2, hD, hΘ, ?_⟩
        rw [he, ext_co_sum, ext_co_sum]
        rfl
      zero_mem' := by
        have hO : IsOpen ((⊤ : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
          rw [Subgroup.coe_top]; exact isOpen_univ
        have hR : isContinuousPadicRep p ⊤ fun _ => (0 : Matrix Empty Empty ℤ_[p]) :=
          ⟨fun _ _ _ _ => Subsingleton.elim _ _, fun _ => Filter.Eventually.of_forall fun _ _ i => i.elim⟩
        obtain ⟨Θ, hΘ⟩ := continuousRep_has_derivative_atEveryPrime p Empty ⊤ _ hp hO hR
        refine ⟨Empty, inferInstance, inferInstance, ⊤, fun _ i => i.elim, _, Θ, fun i => i.elim,
          ⟨hO, hR, fun _ _ _ i => i.elim⟩, hΘ, ?_⟩
        refine Prod.ext ?_ ?_ <;> funext y <;> simp [co]
      smul_mem' := by
        rintro c q ⟨I, _, _, H, ν, B, Θ, d, hD, hΘ, rfl⟩
        refine ⟨I, inferInstance, inferInstance, H, ν, B, Θ, c • d, hD, hΘ, ?_⟩
        refine Prod.ext ?_ ?_ <;> funext y
        · simp only [co, Prod.smul_mk, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
        · simp only [co, Prod.smul_mk, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul,
            mul_assoc] }
  have hG : ∀ (q : (X → ℂ_[p]) × (X → ℂ_[p])) (_ : q ∈ G) (_ : q.1 = 0), q.2 = 0 := by
    rintro q ⟨I, _, _, H, ν, B, Θ, d, hD, hΘ, rfl⟩ h0
    exact senDeriv_function_eq_zero_of_eq_zero_atEveryPrime p hp hD hΘ h0
  obtain ⟨T, hT⟩ := LinearMap.exists_extend G.toLinearPMap.toFun
  refine ⟨T, ?_⟩
  intro I _ _ H ν B Θ hD hΘ d
  have hq : (co p d ν, co p (fun i' => ∑ i, d i * Θ i i') ν) ∈ G :=
    ⟨I, inferInstance, inferInstance, H, ν, B, Θ, d, hD, hΘ, rfl⟩
  let x : G.map (LinearMap.fst ℂ_[p] _ _) := ⟨co p d ν, Submodule.mem_map.mpr ⟨_, hq, rfl⟩⟩
  have hm := Submodule.mem_graph_toLinearPMap hG x
  have hsub := hG _ (G.sub_mem hq hm) (sub_self (co p d ν))
  have hsub' : co p (fun i' => ∑ i, d i * Θ i i') ν - G.toLinearPMap x = 0 := hsub
  have e1 : T (co p d ν) = G.toLinearPMap x := LinearMap.congr_fun hT x
  rw [e1]
  exact (sub_eq_zero.mp hsub').symm

end

end AbsoluteGrothendieck.SenOperatorOnFunctions.SenOperatorExistence
