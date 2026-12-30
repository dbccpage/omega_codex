import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.MagnusExpansion.GroupAlgebraCoordinates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.NormBounds.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.SenOperatorExistence.Representation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.VertexGaloisAction.TwistRestriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Restriction.Main
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.MagnusBasis
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.SenOperatorOnFunctions.MagnusCoordinates AbsoluteGrothendieck.SenOperatorOnFunctions.FunctionNormBounds Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def completedGroupRingCoordinatesExist : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F), IsOpen (H0 : Set (padicInertiaSubgroup p)) → ProP p F → isJointlyContinuousAction p H0 F ρ →
    ∀ (V : Subgroup F) [V.Normal] [Fintype (F ⧸ V)] [DecidableEq (F ⧸ V)], IsOpen (V : Set F) →
    ∀ (R : ℕ) (b : Fin R → (⊤ : Subgroup V)) (μ : V → List (Fin R) → ℤ_[p]), IsFreeProPBasis p ⊤ R b → IsMagnusSeries₂ p b μ →
    ∀ j : ℕ, ∃ (ν : F → (F ⧸ V) × W0 R j → ℤ_[p]) (H : Subgroup (padicInertiaSubgroup p)) (B : padicInertiaSubgroup p → Matrix _ _ ℤ_[p]),
      (∀ (v : V) (q q' : F ⧸ V) w, ν (v * q.out) (q', w) = if q = q' then μ v w.1 else 0) ∧
      H ≤ H0 ∧ Dat p (ac p ρ) H ν B ∧ (∀ d, co p d ν ∈ Pol p V (j + 1)) ∧
      ∀ f ∈ Pol p V (j + 1), ∃ d, f = co p d ν ∧ ∀ C : ℝ, (∀ y, ‖f y‖ ≤ C) → ∀ i, ‖d i‖ ≤ C

theorem nr_nu_of (hM : AbsoluteGrothendieck.SenOperatorOnFunctions.MagnusExpansion p) (hR : InertiaRepresentingMatricesExist p) : completedGroupRingCoordinatesExist p := by
  intro H0 F _ _ _ _ _ _ ρ hH0 hPF hAct V _ _ _ hV R b μ hF hμ j
  obtain ⟨H, hHo, hHH0, hK⟩ := AbsoluteGrothendieck.ClosedSurfaceGroups.VertexGaloisAction.keeps_open p ρ hH0 hAct V hV
  have hPV : ProP p V := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.proP_subgroup_of_isOpen p hPF hV
  have hmul : ∀ σ ∈ H, ∀ τ ∈ H, ∀ y, ac p ρ (σ * τ) y = ac p ρ σ (ac p ρ τ y) := by
    intro σ hσ τ hτ y
    have hσ0 : σ ∈ H0 := hHH0 hσ
    have hτ0 : τ ∈ H0 := hHH0 hτ
    have h1 : σ * τ ∈ H0 := H0.mul_mem hσ0 hτ0
    simp only [ac, dif_pos h1, dif_pos hσ0, dif_pos hτ0]
    rw [show (⟨σ * τ, h1⟩ : H0) = ⟨σ, hσ0⟩ * ⟨τ, hτ0⟩ from rfl, map_mul, MulAut.mul_apply]
  have hcont : ∀ y i, Tendsto (fun σ => cosetMagnusCoordinate p V μ j (ac p ρ σ y) i)
      (𝓝[(H : Set (padicInertiaSubgroup p))] 1) (𝓝 (cosetMagnusCoordinate p V μ j y i)) := by
    intro y i
    have h1 : ContinuousOn (fun σ => ac p ρ σ y) (H0 : Set (padicInertiaSubgroup p)) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : (H0 : Set (padicInertiaSubgroup p)).domRestrict (fun σ => ac p ρ σ y) = fun σ : H0 => ρ σ y := by
        funext σ; show ac p ρ (σ : padicInertiaSubgroup p) y = ρ σ y; simp only [ac]; rw [dif_pos (show (σ : padicInertiaSubgroup p) ∈ H0 from σ.2)]; rfl
      rw [this]
      exact hAct.comp (continuous_id.prodMk continuous_const)
    have h2 := (h1 1 H0.one_mem).mono (show (H : Set (padicInertiaSubgroup p)) ⊆ H0 from hHH0)
    have h3 : ac p ρ 1 y = y := by
      simp only [ac, dif_pos H0.one_mem]
      rw [show (⟨1, H0.one_mem⟩ : H0) = 1 from rfl, map_one, MulAut.one_apply]
    rw [ContinuousWithinAt, h3] at h2
    exact ((cosetMagnusCoordinate_cont p V μ j hV hμ.1 i).tendsto y).comp h2
  have hfin : ∀ σ ∈ H, ∀ i, ∃ d : (F ⧸ V) × W0 R j → ℂ_[p], ∀ y,
      padicIntToComplexPadic p (cosetMagnusCoordinate p V μ j (ac p ρ σ y) i) = co p d (cosetMagnusCoordinate p V μ j) y := by
    intro σ hσ i
    have hσ0 : σ ∈ H0 := hHH0 hσ
    have hac : ∀ y, ac p ρ σ y = ρ ⟨σ, hσ0⟩ y := fun y => by simp only [ac, dif_pos hσ0]
    have htc : Continuous fun y => ρ ⟨σ, hσ0⟩ y := hAct.comp (continuous_const.prodMk continuous_id)
    have polarization_condition : (fun y => padicIntToComplexPadic p (cosetMagnusCoordinate p V μ j (ρ ⟨σ, hσ0⟩ y) i)) ∈ Pol p V (j + 1) := by
      refine ⟨(cosetMagnusCoordinate_pol p V μ j hV hμ i).1.comp htc, ?_⟩
      intro l hl hlen y
      show dif l (fun z => padicIntToComplexPadic p (cosetMagnusCoordinate p V μ j (ρ ⟨σ, hσ0⟩ (z * y)) i)) = 0
      simp only [map_mul]
      rw [AbsoluteGrothendieck.SenOperatorTraceBound.SenBoundCocycle.co_dif_hom (ρ ⟨σ, hσ0⟩) l (fun w => padicIntToComplexPadic p (cosetMagnusCoordinate p V μ j (w * ρ ⟨σ, hσ0⟩ y) i))]
      refine (cosetMagnusCoordinate_pol p V μ j hV hμ i).2 _ ?_ (by simp [hlen]) _
      intro v hv
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
      exact (hK ⟨σ, hσ0⟩ hσ u).2 (hl u hu)
    obtain ⟨d, hd, -⟩ := cosetMagnusCoordinate_exp p V μ j hM hV hPV hF hμ _ polarization_condition
    exact ⟨d, fun y => by rw [hac]; exact congrFun hd y⟩
  obtain ⟨B, hB⟩ := hR F ((F ⧸ V) × W0 R j) (ac p ρ) H (cosetMagnusCoordinate p V μ j) hHo hmul
    (cosetMagnusCoordinate_span p V μ j hM hV hPV hF hμ) hcont hfin
  exact ⟨cosetMagnusCoordinate p V μ j, H, B, cosetMagnusCoordinate_coset p V μ j, hHH0, hB, cosetMagnusCoordinate_co_pol p V μ j hV hμ,
    fun f hf => cosetMagnusCoordinate_exp p V μ j hM hV hPV hF hμ f hf⟩

theorem nr_nu : completedGroupRingCoordinatesExist p := nr_nu_of p (MagnusCoordinates.magnusExpansion_holds₂ p) (SenOperatorExistence.representingMatricesExist_holds p)

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.MagnusBasis
