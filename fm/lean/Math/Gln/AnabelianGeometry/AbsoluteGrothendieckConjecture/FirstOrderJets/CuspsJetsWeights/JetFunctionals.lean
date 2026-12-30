import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.DualityStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ModuleJets.GaloisStability

namespace AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.CuspsJetsWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Base Cap IsQuotientJetFunctional)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ModuleJets
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] {ρ : H0 →* MulAut F}

theorem bdeg_fst_add_snd_eq_degree {R : ℕ} {w : Fin R → ℕ} (s : Fin R →₀ ℕ) : (exponentBidegree w s).1 + (exponentBidegree w s).2 = s.degree := by
  rw [Finsupp.degree_eq_sum]
  simp only [exponentBidegree, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

theorem mem_polyDifference_iff_jet_functional (hFr : FrameExists p) (hC : Ctx p ρ) {V : Subgroup F} (hV : V.Normal) (hVo : IsOpen (V : Set F))
    (hN : (ClosedNormalSubgroupData.N : Subgroup F) ≤ V) (j : ℕ) (f : F → ℂ_[p]) : f ∈ CuspQuotientBidegreeFunctionals p ρ V (TotalDegreeBelow j) ↔ IsQuotientJetFunctional p ClosedNormalSubgroupData.N V j f := by
  obtain ⟨H, R, x, w, -, -, -, hx, ⟨hx0, hsp⟩, -, hq⟩ := hFr H0 F ρ hC V hV hVo
  obtain ⟨hP, R', b, μ, hb, hμ⟩ := hC.2.2 V hVo
  have e : ∀ h, h ∈ BidegreeSpan p ρ V (TotalDegreeBelow j) ↔ h ∈ polynomialFunctions₂ x j := fun h => by
    rw [hq]
    exact exists_congr fun Φ => and_congr_left' (forall₂_congr fun s _ => by
      rw [← bdeg_fst_add_snd_eq_degree (w := w) s]; rfl)
  have e2 : f ∈ CuspQuotientBidegreeFunctionals p ρ V (TotalDegreeBelow j) ↔ f ∈ polynomialDifferenceFunctions x j :=
    and_congr_right' (and_congr_right' (forall_congr' fun y => e _))
  rw [e2]
  exact ⟨E_jet hN (fun i => (hx i).2.1) hx0, jet_E hVo hP hb hμ hN hsp⟩

omit [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] in
theorem action_mem_cusp_subgroup (hN : ∀ σ : H0, ∀ r ∈ (ClosedNormalSubgroupData.N : Subgroup F), ρ σ r ∈ (ClosedNormalSubgroupData.N : Subgroup F)) (σ : padicInertiaSubgroup p) {r : F}
    (hr : r ∈ (ClosedNormalSubgroupData.N : Subgroup F)) : ac p ρ σ r ∈ (ClosedNormalSubgroupData.N : Subgroup F) := by
  unfold ac
  split_ifs
  exacts [hN _ r hr, hr]

omit [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] in
theorem action_map_mul (σ : padicInertiaSubgroup p) (y z : F) : ac p ρ σ (y * z) = ac p ρ σ y * ac p ρ σ z := by
  unfold ac
  split_ifs
  exacts [map_mul _ _ _, rfl]

omit [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] in
theorem kil_senOperator_apply (hp : p ≠ 2) (hN : ∀ σ : H0, ∀ r ∈ (ClosedNormalSubgroupData.N : Subgroup F), ρ σ r ∈ (ClosedNormalSubgroupData.N : Subgroup F))
    {T : Module.End ℂ_[p] (F → ℂ_[p])} (hT : IsSen p (ac p ρ) T) {f : F → ℂ_[p]} (hf : f ∈ Fn p (ac p ρ))
    (hk : FactorsThroughCuspQuotient f) : FactorsThroughCuspQuotient (T f) := by
  let a : padicInertiaSubgroup p → F × (ClosedNormalSubgroupData.N : Subgroup F) → F × (ClosedNormalSubgroupData.N : Subgroup F) :=
    fun σ z => (ac p ρ σ z.1, ⟨ac p ρ σ z.2, action_mem_cusp_subgroup hN σ z.2.2⟩)
  obtain ⟨T', hT'⟩ := SenOperatorExistence.ext_main p hp _ a
  have h1 := (FiniteFunctionAlgebra.senOperatorEquivariance_holds p hp F _ (ac p ρ) a T T' (fun z => z.1 * z.2) ⊤ isOpen_univ
    (fun σ _ z => (action_map_mul σ _ _).symm) hT hT' f hf).2
  have h2 := (FiniteFunctionAlgebra.senOperatorEquivariance_holds p hp F _ (ac p ρ) a T T' (fun z => z.1) ⊤ isOpen_univ (fun σ _ z => rfl) hT hT' f hf).2
  have e : (f ∘ fun z : F × (ClosedNormalSubgroupData.N : Subgroup F) => z.1 * z.2) = f ∘ fun z => z.1 := funext fun z => hk _ _ z.2.2
  rw [e, h2] at h1
  intro y r hr
  exact (congrFun h1 (y, ⟨r, hr⟩)).symm

theorem spd_jets_inter_of_PP_eq_zero (hF : PolyDifferenceFiniteDim p) (hG : GaloisActionStep p) (hL : DirectionalLeibnizRule p) (hQ : BidegreeSpanBasicFacts p) (hC : Ctx p ρ)
    {T : Module.End ℂ_[p] (F → ℂ_[p])} (hT : IsSen p (ac p ρ) T) {V : Subgroup F} (hV : V.Normal)
    (hVo : IsOpen (V : Set F)) (j n : ℕ) (K : Submodule ℂ_[p] (F → ℂ_[p]))
    (hKT : ∀ f ∈ K, f ∈ Fn p (ac p ρ) → T f ∈ K)
    (hKG : ∀ σ : padicInertiaSubgroup p, ∀ f ∈ K, (fun y => σ⁻¹ • f (ac p ρ σ y)) ∈ K)
    (hP : ∀ f ∈ CuspQuotientBidegreeFunctionals p ρ V (TotalDegreeBelow j), PP T n f = 0) : Spd p ρ {f | f ∈ CuspQuotientBidegreeFunctionals p ρ V (TotalDegreeBelow j) ∧ f ∈ K} := by
  obtain ⟨R, w, L, -, hLa, -, -⟩ := hL H0 F ρ hC T hT V hV hVo j
  obtain ⟨-, -, -, -, -, -, -, -, polarization_condition, hsub⟩ := hQ H0 F ρ hC V hV hVo
  obtain ⟨S, hS0⟩ := hsub (TotalDegreeBelow j)
  have hm : ∀ f, f ∈ S ⊓ K ↔ f ∈ CuspQuotientBidegreeFunctionals p ρ V (TotalDegreeBelow j) ∧ f ∈ K := fun f => by rw [← hS0]; rfl
  obtain ⟨hfn, S1, hS1, hS1e⟩ := hF H0 F ρ hC T hT V hV hVo (j + 1)
  have hP1 : ∀ f ∈ S ⊓ K, f ∈ Pol p V (j + 1) := fun f hf => polarization_condition j ((hm f).1 hf).1
  have hle : S ⊓ K ≤ S1 := fun f hf => by
    have := hP1 f hf
    rw [← hS1e] at this
    exact this
  have hfd : FiniteDimensional ℂ_[p] (S ⊓ K : Submodule ℂ_[p] (F → ℂ_[p])) := Submodule.finiteDimensional_of_le hle
  obtain ⟨H, hHo, hH0, hst⟩ := hG H0 F ρ hC V hV hVo
  obtain ⟨H', hH'o, hH', hsp⟩ := Top.eigenSpanSpannedByWeightVectors_holds p hC.1.1 F (ac p ρ) T hT (S ⊓ K) H hHo hfd
    (fun f hf => (hfn f (hP1 f hf)).1)
    (fun σ hσ f hf => (hm _).2 ⟨hst _ σ hσ f ((hm f).1 hf).1, hKG σ f hf.2⟩)
    ((Top.semisimpleFallingFactorialCriterion_holds ℂ_[p] _ T n).2 (S ⊓ K) (fun f hf => (hm _).2 ⟨(hLa _ le_rfl f ((hm f).1 hf).1).1,
      hKT f hf.2 (hfn f (hP1 f hf)).1⟩) fun f hf => hP f ((hm f).1 hf).1)
  refine ⟨H', hH'o, hH'.trans hH0, fun f hf => Submodule.span_mono ?_ (hsp f ((hm f).2 hf))⟩
  rintro f' ⟨h1, k, hk⟩
  refine ⟨(hm f').1 h1, k, fun σ hσ y => ?_⟩
  have := hk σ hσ y
  rwa [ac, dif_pos σ.2] at this

end
end AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.CuspsJetsWeights
