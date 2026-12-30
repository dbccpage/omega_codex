import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.Statements.Endomorphisms

namespace AbsoluteGrothendieck.SecondMomentModules
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section Group
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]

theorem index_ne_zero_of_isOpen₂ (N : Subgroup F) (hN : IsOpen (N : Set F)) : N.index ≠ 0 := by
  haveI := Subgroup.quotient_finite_of_isOpen N hN
  exact Subgroup.index_ne_zero_of_finite

theorem coset_clopen (N : Subgroup F) (hN : IsOpen (N : Set F)) (d : F) :
    IsClopen {x : F | d⁻¹ * x ∈ N} := by
  have hc : Continuous fun x : F => d⁻¹ * x := continuous_const.mul continuous_id
  exact ⟨(Subgroup.isClosed_of_isOpen N hN).preimage hc, hN.preimage hc⟩

theorem exists_locallyConstant_isInd_coset (N : Subgroup F) (hN : IsOpen (N : Set F)) (d : F) :
    ∃ f : LocallyConstant F ℂ_[p], IsInd p f {x | d⁻¹ * x ∈ N} := by
  classical
  refine ⟨LocallyConstant.charFn ℂ_[p] (coset_clopen N hN d), fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · rw [LocallyConstant.coe_charFn]
    exact Set.indicator_of_mem hx _
  · rw [LocallyConstant.coe_charFn]
    simp only [Set.indicator, if_neg hx]

theorem normalizer_of_normal (N : Subgroup F) (hNn : N.Normal) (d : F) :
    d ∈ Subgroup.normalizer (N : Set F) := by
  refine Subgroup.mem_normalizer_iff.2 fun n => ⟨fun h => hNn.conj_mem n h d, fun h => ?_⟩
  have h' := hNn.conj_mem _ h d⁻¹
  rwa [show d⁻¹ * (d * n * d⁻¹) * d⁻¹⁻¹ = n by group] at h'

end Group

theorem ab_and_fr_of_surface_or_free (hPolynomialPresentation : PresentationImpHypotheses p) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (φ : MulAut F) (E : ℤ_[p] → ℤ_[p]) (m : ℤ_[p])
    (hV : ∀ V : Subgroup F, IsOpen (V : Set F) → SurfH2 p φ E m V ∨ IsFreeProP p V) :
    ∀ V : Subgroup F, IsOpen (V : Set F) → HasAbelianisationCoordinates p V ∧ Fr p V :=
  hPolynomialPresentation F fun V hV' => (hV V hV').imp (fun ⟨g, a, b, hs, _⟩ => ⟨g, a, b, hs⟩) id

theorem trace_eq_zero_of_coset_disjoint (hTop : SecondMomentOnCircles p) (hT1 : T1_Cut p) (hT2 : T2_Cut p) (hT3 : T3_Cut p)
    (hT4 : T4_Cut p) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (φ : MulAut F)
    (E : ℤ_[p] → ℤ_[p]) (m : ℤ_[p]) (hCore : Core p φ E)
    (hAbFr : ∀ V : Subgroup F, IsOpen (V : Set F) → HasAbelianisationCoordinates p V ∧ Fr p V)
    (hAO : ∀ Q : Dist p F, Pin p φ E m Q → ∀ V : Subgroup F, IsOpen (V : Set F) →
      HasOrderTwoGrowthOnCosets p Q V ∧ HasPrincipalUnitEigenvalues p φ V)
    (N : Subgroup F) (hNn : N.Normal) (hN : IsOpen (N : Set F)) (j : ℕ) (W : Finset ℤ_[p])
    (d : F) (hK : Kills p φ E N j W) (D c : Module.End ℚ_[p] (ContinuousPadicHoms p N))
    (hD : IsWeightEndomorphism p φ E N j D) (hc : IsConjugationEndomorphism p N d c) (hZ : ∀ n ∈ N, d * n ∉ EigenclassElements p φ) :
    LinearMap.trace ℚ_[p] (ContinuousPadicHoms p N) (D * (D - (m : ℚ_[p]) • 1) * c) = 0 := by
  have hCA : CoreAb p φ E := ⟨hCore, fun V hV => (hAbFr V hV).1⟩
  obtain ⟨Q, hRat, hPin⟩ := hT1 F φ E m hCA
  obtain ⟨f, hf⟩ := exists_locallyConstant_isInd_coset p N hN d
  have hPinf := hPin N hN d (normalizer_of_normal N hNn d) j W D c hK hD hc f hf
  have hQ0 : Q f = 0 := by
    refine hTop F φ Q hCore.1 hCore.2.1 (fun V hV => ⟨(hAbFr V hV).1, (hAbFr V hV).2,
      (hAO Q hPin V hV).1, hT2 F φ E m Q hCA hPin V hV, (hAO Q hPin V hV).2⟩) hRat
      (hT3 F φ E m Q hCA hPin) (hT4 F φ E m Q hCA hPin).1 (hT4 F φ E m Q hCA hPin).2 f ?_
    intro x hx
    refine (hf x).2 fun hxN => hZ _ hxN ?_
    simpa using hx
  rw [hQ0] at hPinf
  have h1 : LinearMap.trace ℚ_[p] (ContinuousPadicHoms p N) (D * (D - (m : ℚ_[p]) • 1) * c) /
      (N.index : ℚ_[p]) = 0 :=
    (algebraMap ℚ_[p] ℂ_[p]).injective (by rw [map_zero]; exact hPinf.symm)
  have hi : (N.index : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (index_ne_zero_of_isOpen₂ N hN)
  exact (div_eq_zero_iff.1 h1).resolve_right hi

theorem proPTraceVanishing_of_distribution_properties (hTop : SecondMomentOnCircles p) (hPolynomialPresentation : PresentationImpHypotheses p) (hHQ : PadicHomsFiniteDimensional p) (hT1 : T1_Cut p)
    (hT2 : T2_Cut p) (hT3 : T3_Cut p) (hT4 : T4_Cut p) (hO2F : FreeSubgroupKillingPolynomial p) (hO2S : SurfaceSubgroupKillingPolynomial p)
    (hAF : FreeSubgroupTraceBound p) (hAS : SurfaceSubgroupTraceBound p) : ProPTraceVanishing p := by
  intro F _ _ _ _ _ _ φ E m hCore hV N hNn hN j W d _ hK D c hD hc hZ
  have hAbFr := ab_and_fr_of_surface_or_free p hPolynomialPresentation F φ E m hV
  have hCA : CoreAb p φ E := ⟨hCore, fun V hV => (hAbFr V hV).1⟩
  refine ⟨hHQ F N hN (hAbFr N hN).1,
    trace_eq_zero_of_coset_disjoint p hTop hT1 hT2 hT3 hT4 F φ E m hCore hAbFr ?_ N hNn hN j W d hK D c hD hc hZ⟩
  intro Q hPin V hV'
  rcases hV V hV' with hS | hF
  · exact ⟨hAS F φ E m Q hCA hPin V hV' hS, hO2S F φ E m hCA V hV' hS⟩
  · exact ⟨hAF F φ E m Q hCA hPin V hV' hF, hO2F F φ E hCA V hV' hF⟩

theorem MFree_of (hTop : SecondMomentOnCircles p) (hPolynomialPresentation : PresentationImpHypotheses p) (hHQ : PadicHomsFiniteDimensional p)
    (hT1 : T1_Cut p) (hT2 : T2_Cut p) (hT3 : T3_Cut p) (hT4 : T4_Cut p) (hO2F : FreeSubgroupKillingPolynomial p)
    (hAF : FreeSubgroupTraceBound p) : FreeOpenSubgroupsTraceVanishing p := by
  intro F _ _ _ _ _ _ φ E m hCore hV N hNn hN j W d _ hK D c hD hc hZ
  have hAbFr : ∀ V : Subgroup F, IsOpen (V : Set F) → HasAbelianisationCoordinates p V ∧ Fr p V :=
    hPolynomialPresentation F fun V hV' => Or.inr (hV V hV')
  have hCA : CoreAb p φ E := ⟨hCore, fun V hV => (hAbFr V hV).1⟩
  refine ⟨hHQ F N hN (hAbFr N hN).1,
    trace_eq_zero_of_coset_disjoint p hTop hT1 hT2 hT3 hT4 F φ E m hCore hAbFr ?_ N hNn hN j W d hK D c hD hc hZ⟩
  intro Q hPin V hV'
  exact ⟨hAF F φ E m Q hCA hPin V hV' (hV V hV'), hO2F F φ E hCA V hV' (hV V hV')⟩

end
end AbsoluteGrothendieck.SecondMomentModules
