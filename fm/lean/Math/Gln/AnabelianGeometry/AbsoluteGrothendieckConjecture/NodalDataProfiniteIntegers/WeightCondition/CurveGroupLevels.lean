import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.WeightCondition.SubgroupLevel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.WeightCondition.VertexGroupWeights
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.SmallLevels
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.ExtensionFunctoriality

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ St inc prj HasFiniteConjClassOrbit)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll MkAll cu IsOpenNormalInExtension Quo QuotientIsMarkedExtension IsQuotE ListsCuspDoubleCosets Img Up)
open AbsoluteGrothendieck.LevelTreeComparison (cj Op HasFiniteNormaliserOrbit)
open AbsoluteGrothendieck.LevelTreeComparison.Ba AbsoluteGrothendieck.LevelTreeComparison.MaximalProPQuotient AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality AbsoluteGrothendieck.CrossedProductTowers.CP AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.SufficientConditions
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Grd)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ Γ1 : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
  [TotallyDisconnectedSpace E]
  {E2 : Type} [Group E2] [TopologicalSpace E2] [IsTopologicalGroup E2] [CompactSpace E2] [T2Space E2]
  [TotallyDisconnectedSpace E2]

theorem mem_normalizer_of_normal {π : E →* Γ} {U : Subgroup π.ker} (h : IsOpenNormalInExtension p π U) (e : E) : e ∈ ExtensionNormaliser π U :=
  (MarkedGraphOfGroups.as_NE _ _).2 fun d => ⟨h.2 e d, fun hd => by simpa using h.2 e⁻¹ _ hd⟩

def weightConditionNodesInCusps (π : E →* Γ) {n : ℕ} (x : Fin n → π.ker) : Prop := CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π ∧ ∃ x' : Fin n → π.ker,
  (∀ c : Fin n, ConjCyc (x c) (x' c)) ∧ ∀ U : Subgroup π.ker, IsOpenNormalInExtension p π U → QuotientIsMarkedExtension p π x' U

theorem weightConditionNodesInCusps_of_curve_quotient (hp : p ≠ 2) (π : E →* Γ) {g n : ℕ} (x : Fin n → π.ker) (h1 : IsOpen (Γ : Set (padicAbsGaloisGroup p)))
    (h2 : Continuous π) (h3 : Function.Surjective π) (h4 : 1 ≤ n) (h5 : 3 ≤ 2 * g + n)
    (h : IsQuotE p π.ker.subtype π x g True) : weightConditionNodesInCusps π x := by
  obtain ⟨α, β, x', a1, ⟨a2, a3, a4⟩, a5⟩ := CurveGroupType.curveGroupLocalHypotheses_holds p hp Γ E π g n x h1 h2 h3 h4 h5 h
  obtain ⟨KK, _, _, ac, hA⟩ := PuncturedLineGroup.Cv.curveQuotientField_QA_holds p Γ E π g n x' True h2 a5
  refine ⟨ProfiniteNodalTheorem.levelChainCofinal_holds₅ p Γ E π h2 fun N hN => ?_, x', a1,
    (PuncturedLineGroup.Cv.localTheoremConverse_of_prime p hp Γ E π g n α β x' KK ac h1 h2 h3 h4 h5 a2 a3 hA).1⟩
  obtain ⟨U, b1, b2, EU, Γ1, E1, _, _, _, _, _, _, π1, Q, q, -, -, -, -, b3, -, -, b4, -⟩ := a4 N hN
  exact ⟨U, b1, b2, EU, Γ1, E1, _, _, inferInstance, inferInstance, inferInstance, inferInstance, π1, Q, q, b3, b4⟩

theorem level_freeProP_and_nodes_from_cusps {π : E →* Γ} (hπ : Continuous π) {n : ℕ} {x : Fin n → π.ker} (h : weightConditionNodesInCusps π x) {U : Subgroup π.ker}
    (hU : IsOpenNormalInExtension p π U) {EU : Subgroup E} {π1 : E2 →* Γ1} {Q : EU →* E2} {q : U →* π1.ker} (hQ : Quo p π U EU π1 Q q) :
    isFreeProPExtensionWithWeights π1 ∧ ∀ c : π1.ker, MaxCyc c → HasFiniteConjClassOrbit π1 c →
      ∃ (j : Fin n) (t : π.ker) (u : U), (u : π.ker) ∈ Cyc (t * x j * t⁻¹) ∧ q u = c := by
  classical
  obtain ⟨hW, x', a1, a2⟩ := h
  obtain ⟨EU', Γ', E', _, _, _, _, _, _, π', Q', q', g1, n1, α, β, y, cb, tb, hQ', -, hI, hM, -, -, hS⟩ := a2 U hU
  have ⟨_, _, q3, q4, q5, _, _, _, _, q10⟩ := hQ
  have ⟨_, _, _, r4, _, _, _, _, _, r10⟩ := hQ'
  have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p hπ
  have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p q4
  have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p r4
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen hU.1).isCompact
  obtain ⟨φ, f1, f2, f3⟩ := exists_mulEquiv_maximalProPQuotient p hU.1 q10 r10
  have hP := ((ProfiniteSurfaceGroupLocal.largest_proL_quotient_holds p π.ker U hU.1).2 π1.ker q q10).1
  refine ⟨⟨q3, q4, q5, hP, CrossedProductExtension.InertiaSection.freeP_top_of_markSys p (markedSystem_map_symm p φ f1 f2 hM), WE_of_proP_quotient p hπ hU.1 hQ hP hW⟩, fun c hc hF => ?_⟩
  obtain ⟨T, hT⟩ := (finiteOrbit_iff_of_proP_quotient p ProfiniteSurfaceGroupLocal.largest_proL_quotient_holds hπ hU.1 (fun e _ => mem_normalizer_of_normal hU e) hQ c).2 hF
  have h1 : HasFiniteConjClassOrbit π' (φ c) := (finiteOrbit_iff_of_proP_quotient p ProfiniteSurfaceGroupLocal.largest_proL_quotient_holds hπ hU.1 (fun e _ => mem_normalizer_of_normal hU e) hQ' _).1
    ⟨T.image φ, fun e he u u' e1 e2 => by
      obtain ⟨s, s1, s2⟩ := hT e he u u' (φ.injective ((f3 u).trans e1)) e2
      exact ⟨φ s, Finset.mem_image_of_mem _ s1, f3 u' ▸ conjProcyclic_map_mulEquiv φ f1 s2⟩⟩
  obtain ⟨b, s, hs⟩ : φ c ∈ Cusp y := by_contra fun h0 => hS _ (MarkedGraphOfGroups.as_max φ f1 hc) h0 h1
  obtain ⟨s, rfl⟩ := r10.2.1 s
  rw [← hI b ⟨_, cu_mem_of_isOpen hU.1 _ _⟩ rfl, ← map_inv, ← map_mul, ← map_mul, ← procyclic_map_of_continuous q' r10.1] at hs
  obtain ⟨u, hu, e⟩ := hs
  obtain ⟨t, ht⟩ := a1 (cb b)
  refine ⟨cb b, s * tb b * t, u, ?_, φ.injective ((f3 u).trans e)⟩
  have h2 := (procyclic_map_of_continuous U.subtype continuous_subtype_val _).le ⟨_, (mem_cyc_conj_iff_conj_mem_cyc _ _ _).1 hu, rfl⟩
  have h3 := (mem_cyc_conj_iff_conj_mem_cyc _ _ _).1 ((procyclic_cuspElement_eq_inf hU.1 _ _).le h2).1
  rw [ht, mem_cyc_conj_iff_conj_mem_cyc] at h3
  rw [mem_cyc_conj_iff_conj_mem_cyc]
  simpa [mul_assoc] using h3

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
