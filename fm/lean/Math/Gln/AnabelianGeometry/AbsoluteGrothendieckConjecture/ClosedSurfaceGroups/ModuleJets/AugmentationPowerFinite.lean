import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.Assembly.Part01

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ModuleJets
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
open AbsoluteGrothendieck.SenOperatorOnFunctions.MagnusCoordinates AbsoluteGrothendieck.SenOperatorOnFunctions.FunctionNormBounds
noncomputable section
variable (p : ℕ) [Fact p.Prime] {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
  [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)

theorem exists_dat_cosetMagnusCoordinate (hAct : isJointlyContinuousAction p H0 F ρ) (V : Subgroup F) [V.Normal] [Fintype (F ⧸ V)] [DecidableEq (F ⧸ V)]
    (hV : IsOpen (V : Set F)) (hPV : ProP p V) {H : Subgroup (padicInertiaSubgroup p)} (hHo : IsOpen (H : Set (padicInertiaSubgroup p)))
    (hHH0 : H ≤ H0) (hK : actionPreservesSubgroup p ρ H V) {R : ℕ} {b : Fin R → (⊤ : Subgroup V)} {μ : V → List (Fin R) → ℤ_[p]}
    (hF : IsFreeProPBasis p ⊤ R b) (hμ : IsMagnusSeries₂ p b μ) (j : ℕ) :
    ∃ B, Dat p (ac p ρ) H (cosetMagnusCoordinate p V μ j) B := by
  have hM := magnusExpansion_holds₂ p
  have hR := SenOperatorExistence.representingMatricesExist_holds p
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
  exact ⟨B, hB⟩

theorem pol_subset_finiteDimensional (hp : p ≠ 2) (hAct : isJointlyContinuousAction p H0 F ρ) (V : Subgroup F) (hVn : V.Normal)
    (hVo : IsOpen (V : Set F)) (hPV : ProP p V) {H : Subgroup (padicInertiaSubgroup p)} (hHo : IsOpen (H : Set (padicInertiaSubgroup p)))
    (hHH0 : H ≤ H0) (hK : actionPreservesSubgroup p ρ H V) {R : ℕ} {b : Fin R → (⊤ : Subgroup V)} {μ : V → List (Fin R) → ℤ_[p]}
    (hb : IsFreeProPBasis p ⊤ R b) (hμ : IsMagnusSeries₂ p b μ) (T : Module.End ℂ_[p] (F → ℂ_[p])) (hT : IsSen p (ac p ρ) T)
    (j : ℕ) : (∀ f ∈ Pol p V (j + 1), f ∈ Fn p (ac p ρ) ∧ Continuous (T f) ∧ (f 1 = 0 → T f 1 = 0)) ∧
      ∃ S : Submodule ℂ_[p] (F → ℂ_[p]), FiniteDimensional ℂ_[p] S ∧ Pol p V (j + 1) ⊆ S := by
  classical
  haveI : Finite (F ⧸ V) := Subgroup.quotient_finite_of_isOpen V hVo
  haveI : Fintype (F ⧸ V) := Fintype.ofFinite _
  have hac : ∀ σ, ac p ρ σ 1 = 1 := fun σ => by unfold ac; split_ifs <;> simp
  obtain ⟨B, hDat⟩ := exists_dat_cosetMagnusCoordinate p ρ hAct V hVo hPV hHo hHH0 hK hb hμ j
  have hrep := cosetMagnusCoordinate_exp p V μ j (magnusExpansion_holds₂ p) hVo hPV hb hμ
  obtain ⟨Θ, hΘ⟩ := continuousRep_has_derivative p _ H B hp hDat.1 hDat.2.1
  refine ⟨fun f hf => ?_, LinearMap.range (coordCombinationLinearMap p (cosetMagnusCoordinate p V μ j)), inferInstance, fun f hf => ?_⟩
  · obtain ⟨d, rfl, -⟩ := hrep f hf
    have hF : co p d (cosetMagnusCoordinate p V μ j) ∈ Fn p (ac p ρ) := ⟨_, inferInstance, inferInstance, H, _, B, d, hDat, rfl⟩
    refine ⟨hF, ?_, nrm_T1 p (FiniteFunctionAlgebra.senOperatorEquivariance_holds p) (SenOperatorExistence.ext_main p) hp (ac p ρ) 1 hac T hT _ hF⟩
    rw [hT _ H _ B Θ hDat hΘ d]
    exact (cosetMagnusCoordinate_co_pol p V μ j hVo hμ _).1
  · obtain ⟨d, hd, -⟩ := hrep f hf
    exact ⟨d, hd.symm⟩

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ModuleJets
