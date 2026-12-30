import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.GraphOfGroupsStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.ProLQuotients.CompactGroupQuotient
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.MaximalProPExtension

namespace AbsoluteGrothendieck.ProfiniteNodalTheorem.EdgelessLevel
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ inc prj)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll FreeAll InAll IsCompatiblePrimitiveRootSystem₃ NuA IsGaloisTowerRamifiedAtCusps Mal IsOpenNormalInExtension Quo MkAll IsQuotE)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

theorem compactSpace_ker_of_continuous₂ [CompactSpace E] {π : E →* Γ} (h : Continuous π) : CompactSpace π.ker :=
  isCompact_iff_compactSpace.1 (IsClosed.isCompact (isClosed_singleton.preimage h))

theorem mem_extensionNormalizer_of_normalLevel {π : E →* Γ} {U : Subgroup π.ker} (hN : IsOpenNormalInExtension p π U) (e : E) : e ∈ ExtensionNormaliser π U := by
  rw [ExtensionNormaliser, Subgroup.mem_normalizer_iff]
  refine fun a => ⟨?_, ?_⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨_, hN.2 e d hd, rfl⟩
  · rintro ⟨d, hd, e1⟩
    refine ⟨_, hN.2 e⁻¹ d hd, ?_⟩
    have e2 : (d : E) = e * a * e⁻¹ := e1
    change e⁻¹ * (d : E) * e⁻¹⁻¹ = a
    rw [e2]
    group

theorem finiteOrbit_quotient_of_finiteOrbit_normalizer {π : E →* Γ} {U : Subgroup π.ker} {EU : Subgroup E} {Γ1 : Subgroup (padicAbsGaloisGroup p)} {E' : Type}
    [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] {π1 : E' →* Γ1} {Q : EU →* E'} {q : U →* π1.ker}
    (hN : IsOpenNormalInExtension p π U) (hQ : Quo p π U EU π1 Q q) {z : π1.ker} (h : LevelTreeComparison.HasFiniteNormaliserOrbit π q z) : MarkedGraphOfGroups.HasFiniteConjClassOrbit π1 z := by
  obtain ⟨-, q2, -, -, -, -, q7, -, q9, -, q11, -⟩ := hQ
  obtain ⟨S, hS⟩ := h
  refine ⟨S, fun γ c' hc => ?_⟩
  obtain ⟨e, rfl⟩ := q7 γ
  obtain ⟨u, rfl⟩ := q11 z
  obtain ⟨s, hs, hs'⟩ := hS e (mem_extensionNormalizer_of_normalLevel p hN e) u ⟨_, hN.2 e u u.2⟩ rfl rfl
  refine ⟨s, hs, ?_⟩
  have h1 := q9 u ⟨_, (q2 u).2 u.2⟩ rfl
  have h2 := q9 ⟨_, hN.2 e u u.2⟩ (e * ⟨_, (q2 u).2 u.2⟩ * e⁻¹) rfl
  rw [map_mul, map_mul, map_inv, h1, ← hc] at h2
  rw [Subtype.ext h2]
  exact hs'
end

theorem noNodeLevelHasNoEdge_of_nodeGivesBranchPoint (hW : ProfiniteSurfaceGroupLocal.WeakStatement p) (hN : MarkedGraphOfGroups.NodalStatement p) : NoNodeLevelHasNoEdge p := by
  intro hLv hp Γ E _ _ _ _ _ _ π g n α β x U hA hU hH
  have hA' := hA
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, -⟩ := hA'
  obtain ⟨EU, Γ1, E', _, _, _, _, _, _, π1, Q, q, g1, n1, α1, β1, y, cb, tb, hQ, hL, hI, hM, b1, b2, b3⟩ :=
    hW hp Γ E π g n α β x U a1 a2 a3 a4 a5 a6 a7 hU hH
  have hQ' := hQ
  obtain ⟨-, -, q3, q4, q5, -, -, -, -, q10⟩ := hQ'
  have := compactSpace_ker_of_continuous₂ p a2
  have := compactSpace_ker_of_continuous₂ p q4
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen hU.1).isCompact
  have hP : ProP p π1.ker := ProfiniteSurfaceGroupLocal.ProLQuotients.proP_of_largest_proL_quotient q q10
  obtain ⟨ε, hε⟩ := CurveSurfaceGroup.exists_compatible_primitiveRoots p (Qb p)
  obtain ⟨k, G, c1, c2, -, -, -, -, -, -, c9⟩ := hN hp Γ1 E' π1 g1 n1 α1 β1 y ε ⟨q3, q4, q5, hP, hM, b1, b2⟩ hε
  obtain rfl := c9.1 b3
  let L : LevelTreeComparison.Lv x U :=
    { F1 := π1.ker, q := q, g1 := g1, n1 := n1, α1 := α1, β1 := β1, y := y, cb := cb, tb := tb, k := 0, G := G }
  have hIs : L.IsProPLevelWithTree π := ⟨hU.1, q10, hP, hL, hI, hM, c1, c2, fun z h1 h2 =>
    ⟨fun h => (b3 z h1 h2 (finiteOrbit_quotient_of_finiteOrbit_normalizer p hU hQ h)).elim, fun ⟨e, _⟩ => Fin.elim0 e⟩⟩
  rw [← (((hLv hp Γ E π g n α β x hA U hU.1).2.2.1 L hIs).2.2.1)]
  exact Set.eq_empty_of_forall_notMem fun C ⟨e, _⟩ => Fin.elim0 e

end
end AbsoluteGrothendieck.ProfiniteNodalTheorem.EdgelessLevel
