import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GoodReduction.GoodReductionCriterion
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Main

noncomputable section
namespace ProPGrothendieck.CurveFamilyReduction
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open scoped Pointwise Classical
def CurveFamilyExamples : Prop := ∀ q r : ℕ, q.Prime → q ≠ 2 → 2 ≤ r → ¬ SurfaceActionWeightCriterion.ForAllSurfaceGroupSettings fun p g _ _ _ _ j G _ o _ _ _ _ c _ => p = q → g = r → c → o → ∀ e ∈ G, ∃ u, ∀ y, e * j y * e⁻¹ = j (u * y * u⁻¹)
def TowerWithDiscTreeExamples : Prop := ∀ q r : ℕ, q.Prime → q ≠ 2 → 2 ≤ r → ¬ ForAllTowersWithDiscTree fun p _ Y k _ _ _ _ _ _ _ T O _ x 𝒯 => p = q → Y.g = r → Fr O 𝒯 x T.af → (∃ σ ν τ, IsInertiaGenerator O σ ν ∧ T.LiesOverWithActionFixing σ τ 1 ∅ ∧ HasFiniteOrbits₂ τ) →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (σ : E →* RingAut k) (τ : E →* RingAut T.KK) (κ : E → MulAut Y.Q),
    (∀ e, PreservesValuationSubring₃ (σ e) O ∧ T.LiesOverWithActionFixing (σ e) (τ e) (κ e) ∅) → (∀ z, IsOpen {e | τ e z = z}) → ¬ ∀ y ≠ (1 : Y.Q), ∀ U : OpenSubgroup E, ∃ e ∈ U, ∀ q, κ e y ∉ Cyc (q * y * q⁻¹)
theorem mg_holds₂ : CurveFamilyExamples := fun q r h1 h2 h3 H =>
  weightCriterion_mw_holds q r h1 h2 h3 fun p _ K Ω Q E _ _ _ _ _ _ F D _ _ _ _ _ _ _ _ _ _ g a b j π a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 b1 b2 _ o _ _ h =>
    H p K Ω Q E F D g a b j π a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 b1 b2 (ProPGrothendieck.SurfaceActionLimitTower.weights_fibres_criteria_and_nonInner_examples.2.2.1 p K Ω Q E F D g a b j π a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 h o) o
theorem ms_of_goodReductionCriterion (auxCountIdentity : CommutingBaseInertia) (dkx : InertiaGeneratorExists) (grc : CurveFibresOfTowerAction) : TowerWithDiscTreeExamples := fun q r h1 h2 h3 H => mg_holds₂ q r h1 h2 h3 <|
  weightCriterion_n0_holds (fun p g _ _ _ _ j G _ o _ _ _ _ c _ => p = q → g = r → c → o → ∀ e ∈ G, ∃ u, ∀ y, e * j y * e⁻¹ = j (u * y * u⁻¹)) fun p _ Y Z W K _ _ _ _ _ F D π a b c d e f g b1 b2 h ⟨V, hV, _⟩ => by
  obtain ⟨T, Φ, hT⟩ := openImage_ga_holds p Y Z W K F D π a b c d e f g h
  have ns := (weightCriterion_cw_holds p Y Z _ (weightCriterion_lo_holds p Y Z W V hV).1 (grc p Y Z W T Φ hT V hV)).2.1
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hT
  have v : IsPlaceTrivialOnConstants ℚ_[p] V := ((W.plc V).1.1 hV).1
  have rs : NodalCurveReduction.IsResidueMap₂ V (W.X.ev V) :=
    ⟨fun _ a _ b => place_ev_add v a b, fun _ a _ b => place_ev_mul v a b, fun _ a => ev_eq_zero_iff_valuation_lt_one v a, fun y => ⟨_, c_mem_valuationSubring v y, placeValue_const v y⟩⟩
  obtain ⟨x, B, x1, -, -, -, x2⟩ := weightCriterion_dg_holds W.X.Ω _ Y.g ∅ h1.1 Set.finite_empty
  have E := openImage_eo_holds p Y W.X.Ω T h1 x (insert 0 B) ⟨x1, fun P u n l z m => (x2 P u (fun i => n (Finset.mem_insert_of_mem i)) l).2.2 z m⟩
  obtain ⟨𝒯, tk⟩ := NodalCurveReduction.discTreeStatement_holds W.X.Ω (Qb p) V _ rs (insert 0 B) (Finset.insert_nonempty _ _)
  obtain ⟨e₀, ν, k0, dk⟩ := dkx p Y Z W V hV
  have fr := auxCountIdentity p Y W.X.Ω T h1 (Qb p) V _ x rs x.2 𝒯 _ tk E _ ν (Φ e₀) dk (k0 ▸ h2 e₀) (lf_of_compactSpace_of_isOpen_stabilizer Φ h4 e₀)
  refine (H p Y W.X.Ω T h1 (Qb p) V _ x rs x.2 𝒯 _ tk E b1 b2 fr ⟨_, ν, Φ e₀, dk, k0 ▸ h2 e₀, lf_of_compactSpace_of_isOpen_stabilizer Φ h4 e₀⟩ (W.De V)
    (((MulSemiringAction.toRingAut W.X.Au W.X.Ω).comp W.π).comp (W.De V).subtype) (Φ.comp (W.De V).subtype) (fun e => Z.κ e)
    (fun e => ⟨smul_valuationSubring_eq_iff₂.1 e.2, h2 e⟩) (fun z => (h4 z).preimage continuous_subtype_val) fun y y1 U => by_contra fun n => ns y y1 ?_).elim
  obtain ⟨S, s1, s2⟩ := isOpen_induced_iff.1 U.isOpen
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one s1 ((Set.ext_iff.1 s2 1).2 U.one_mem)
  refine ⟨N.toOpenSubgroup, fun e a m => by_contra fun l => n ⟨⟨e, a⟩, (Set.ext_iff.1 s2 ⟨e, a⟩).1 (hN m), fun q t => l ⟨q, t⟩⟩⟩
end ProPGrothendieck.CurveFamilyReduction
