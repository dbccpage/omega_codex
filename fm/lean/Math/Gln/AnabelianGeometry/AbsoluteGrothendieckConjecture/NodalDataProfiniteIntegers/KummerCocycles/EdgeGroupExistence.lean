import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.KummerCocycles.EdgeGroup

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (IsCompatiblePrimitiveRootSystem₃ MkAll)
open AbsoluteGrothendieck.NodalDataConverse.Lc (isClosed_valuationSubring_stabilizer lc_conj_cont)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem edge_group_of_kummerCocycle_of_cusp_groups (hχ : CyclotomicCharacterLaws p) (hK : KummerCocycleProperties p) (hCu : Cusp_Cut p) : Edge_Cut p := by
  intro hp Γ ε θ B1 _ _ _ _ _ _ J1 pr1 C1 y1 h1 g1 m1 α1 β1 ev1 c1 s1 B2 _ _ _ _ _ _ J2 pr2 C2 y2 h2 g2 m2 α2 β2
    ev2 c2 s2 hε hθ L1 L2 P1 P2
  obtain ⟨O1, κ1, K1, a1, b1, d1⟩ := exists_kummerDecompositionGroup hχ hK hCu hp c1 hε L1 P1
  obtain ⟨O2, κ2, K2, a2, b2, d2⟩ := exists_kummerDecompositionGroup hχ hK hCu hp c2 hε L2 P2
  obtain ⟨-, -, hc1, -⟩ := L1
  obtain ⟨-, -, hc2, -⟩ := L2
  have : CompactSpace pr1.ker := isCompact_iff_compactSpace.1 (isClosed_eq hc1 continuous_const).isCompact
  have : CompactSpace pr2.ker := isCompact_iff_compactSpace.1 (isClosed_eq hc2 continuous_const).isCompact
  have hcl : IsClosed (edgeGroupOfClass hχ d1 d2 hθ : Set (B1 × B2)) := by
    refine IsClosed.isClosed_eq (s := {η : B1 × B2 | (η.1 ∈ K1 ∧ η.2 ∈ K2) ∧ pr1 η.1 = pr2 η.2})
      (((d1.1.preimage continuous_fst).inter (d2.1.preimage continuous_snd)).inter
        (isClosed_eq (hc1.comp continuous_fst) (hc2.comp continuous_snd)))
      (hθ.1.comp (hc1.comp continuous_fst)).continuousOn ?_
    exact (continuousOn_const.mul (d1.2.1.comp continuousOn_fst fun η hη => hη.1.1)).add
      (continuousOn_const.mul (d2.2.1.comp continuousOn_snd fun η hη => hη.1.2))
  refine ⟨O1, O2, κ1, κ2, edgeGroupOfClass hχ d1 d2 hθ, a1, a2, b1, b2, ⟨hcl, fun η hη => hη.1.2, fun σ => ?_, fun η => ⟨?_, ?_⟩⟩,
    fun η hη => hη.2⟩
  · obtain ⟨e1, k1, r1⟩ := d1.2.2.2.1 σ
    obtain ⟨e2, k2, r2⟩ := d2.2.2.2.1 σ
    obtain ⟨w, hw⟩ := exists_profinitePow (y1 c1) (θ σ - h1 * κ1 e1 - h2 * κ2 e2)
    have kw : (w : B1) ∈ K1 := (d1.2.2.2.2.1 w).2 (profinitePow_mem_procyclic hw)
    have r : pr1 (w * e1) = σ := by rw [map_mul, MonoidHom.mem_ker.1 w.2, one_mul, r1]
    refine ⟨(w * e1, e2), ⟨⟨⟨K1.mul_mem kw k1, k2⟩, r.trans r2.symm⟩, ?_⟩, r⟩
    show θ (pr1 (w * e1)) = h1 * κ1 (w * e1) + h2 * κ2 e2
    rw [r, d1.2.2.1 _ kw _ k1, MonoidHom.mem_ker.1 w.2, OneMemClass.coe_one, hχ.2.1, mul_add,
      d1.2.2.2.2.2 _ w hw]
    ring
  · rintro ⟨⟨⟨⟨k1, k2⟩, e1⟩, e2⟩, e3⟩
    have e4 : pr2 η.2 = 1 := e1.symm.trans e3
    obtain ⟨a, ha⟩ := exists_profinitePow_of_mem_procyclic ((d1.2.2.2.2.1 ⟨η.1, e3⟩).1 k1)
    obtain ⟨b, hb⟩ := exists_profinitePow_of_mem_procyclic ((d2.2.2.2.2.1 ⟨η.2, e4⟩).1 k2)
    rw [e3, cyclotomicCocycle_apply_one hχ hθ, d1.2.2.2.2.2 a _ ha, d2.2.2.2.2.2 b _ hb] at e2
    have hb' := profinitePow_inv_base (profinitePow_neg hb)
    rw [inv_inv, show -b = a by linear_combination e2] at hb'
    obtain ⟨U, hU, hU1, hUa⟩ := profinitePow_map pr1.ker.subtype continuous_subtype_val ha
    obtain ⟨U', hU', hU1', hUa'⟩ := profinitePow_map pr2.ker.subtype continuous_subtype_val hb'
    exact profinitePow_mem_procyclic (u := a) ⟨U.prod U', hU.prodMk hU', Prod.ext hU1 hU1', Prod.ext hUa hUa'⟩
  · intro hη
    have hle : Cyc (((y1 c1 : B1), (y2 c2 : B2)⁻¹) : B1 × B2) ≤
        edgeGroupOfClass hχ d1 d2 hθ ⊓ (pr1.comp (MonoidHom.fst B1 B2)).ker := by
      refine Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, (y1 c1).2⟩)
        (hcl.inter (isClosed_eq (hc1.comp continuous_fst) continuous_const))
      · exact (d1.2.2.2.2.1 _).2 (CuspGroups₂.grp_self _)
      · exact K2.inv_mem ((d2.2.2.2.2.1 _).2 (CuspGroups₂.grp_self _))
      · exact (y1 c1).2.trans (y2 c2)⁻¹.2.symm
      · obtain ⟨w1, hw1⟩ := exists_profinitePow (y1 c1) 1
        obtain ⟨w2, hw2⟩ := exists_profinitePow (y2 c2) 1
        show θ (pr1 (y1 c1)) = h1 * κ1 (y1 c1) + h2 * κ2 ((y2 c2)⁻¹ : pr2.ker)
        rw [MonoidHom.mem_ker.1 (y1 c1).2, cyclotomicCocycle_apply_one hχ hθ, d1.2.2.2.2.2 _ _ (profinitePow_one_self_of_profinitePow hw1),
          d2.2.2.2.2.2 _ _ (profinitePow_neg (profinitePow_one_self_of_profinitePow hw2))]
        ring
    exact hle hη

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
