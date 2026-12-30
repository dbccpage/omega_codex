import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.CompleteCurves.GroupIsomorphisms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.CompleteCurves.TowerTransport
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.CompleteCurves.TowerWithSection

namespace AbsoluteGrothendieck.CurveGroupIsomorphisms.CompleteCurves
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProPCurveIsomorphisms.ProPIsomorphismAssembly
open AbsoluteGrothendieck.ClosedSurfaceTowers AbsoluteGrothendieck.ClosedSurfaceTowers.Cv
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ProPCurveIsomorphisms (IsCurveW IsOpenOuterEquivariant Semi Ind KernelFixedField₃)

noncomputable section
variable {p : ℕ} [Fact p.Prime]
attribute [-instance] CurveHodgeTateWeights.FixedFieldTower.algebraConstantsKernelFixedField CurveHodgeTateWeights.FixedFieldTower.algebraRatFuncKernelFixedField CurveHodgeTateWeights.FixedFieldTower.isScalarTowerKernelFixedField

theorem exists_section_action_data_of_completeCurve_atEveryPrime (hp : 2 ≤ p) {G1 : Subgroup (padicAbsGaloisGroup p)} {F : Type} [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {ρ1 : G1 →* MulAut F} {g : ℕ}
    {x : Fin 0 → F} {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M] {b : Fin 0 → Place (Qb p) M}
    {π : GaM M →* F} {a : G1 →* RingAut M} {ε : ℕ → Qb p}
    (hX : IsCurveW p ρ1 x g M b ∅ π a ε) (ho : IsOpen (G1 : Set (padicAbsGaloisGroup p))) (hg : 2 ≤ g) :
    ∃ (G : Subgroup (padicAbsGaloisGroup p)) (H : Subgroup (padicInertiaSubgroup p)) (s : G →* RingAut (AlgebraicClosure M))
      (ρ3 : G →* MulAut F) (ρ : H →* MulAut F) (α β : Fin g → (⊤ : Subgroup F)), G ≤ G1 ∧ SurfaceGroupGaloisHypothesesAtEveryPrime p H F ρ ∧
      SurfSys p ⊤ g α β ∧ CurveSurfaceGroup.Act p ρ3 ρ ∧ H2G p ρ3 α β ∧ OnlyWeightsZeroOne p ρ ∧ UniformWeights.HasHodgeTateMetabelianJets p ρ ∧ CurveSurfaceGroup.Sec p M s ∧
      CurveSurfaceGroup.IsConjugationAction₂ p s π ρ3 ∧ sectionLiesOverUpToInner ρ1 a ρ3 s := by
  obtain ⟨hπ, hε, -⟩ := grp_eps_cus_of_isCurveW hX
  obtain ⟨B, G2, h1, h2, h3⟩ := z0_rel hX ho
  obtain rfl := hX.1
  obtain ⟨G, s, H3, ρ3, ρ', hGle, ha', hs, hfx, hj, hM, -, -⟩ := exists_section_at_point_atEveryPrime hp π hπ (by omega) B G2 h1
  have hY := isCurve1_of_section (b := Fin.elim0) (O := Fin.elim0) (γ := Fin.elim0) hπ hε (fun c => c.elim0)
    (fun V => by simp) (fun c => c.elim0) hs (by simp) hj
  rw [Subsingleton.elim (fun c : Fin 0 => π (Fin.elim0 c)) (nil F)] at hY
  obtain ⟨k1, k2, -, -, ⟨a0, b0, k3⟩, k4⟩ := localTheoremConverse_holds₅_atEveryPrime p hp G H3 F ρ3 ρ' _ hg ha' hY
  exact ⟨G, H3, s, ρ3, ρ', a0, b0, hGle.trans h2, k1, k3, ha', k4 a0 b0 k3, k2, hM, hs, hj, h3 G s ρ3 hGle hs hfx hj⟩

theorem z0_isom_atEveryPrime (h : AbsoluteGrothendieck.ClosedSurfaceTowers.N.InAtEveryPrime p) : IsomTheoremCompleteCurvesAtEveryPrime p := by
  intro hp G1 F _ _ _ _ _ _ ρ1 g x M _ _ _ _ _ b S π a ε G1' F' _ _ _ _ _ _ ρ1' g' x' M' _ _ _ _ _ b' S' π' a' ε'
    σ φ hX hX' ho ho' h3 h3' hφ hG
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap (Qb p) M).injective
  have : CharZero M' := charZero_of_injective_algebraMap (algebraMap (Qb p) M').injective
  obtain rfl : S = ∅ := Finset.eq_empty_of_forall_notMem fun V hV => by
    obtain ⟨c, -⟩ := (hX.2.2.1 V).1 hV
    exact c.elim0
  obtain rfl : S' = ∅ := Finset.eq_empty_of_forall_notMem fun V hV => by
    obtain ⟨c, -⟩ := (hX'.2.2.1 V).1 hV
    exact c.elim0
  obtain ⟨G3, H0, s, ρ3, ρ, α, β, a1, a2, a3, a4, a5, a6, -, a11, a12, a13⟩ := exists_section_action_data_of_completeCurve_atEveryPrime hp hX ho h3
  obtain ⟨G3', H0', s', ρ3', ρ', α', β', b1, b2, b3, b4, b5, b6, b7, b11, b12, b13⟩ := exists_section_action_data_of_completeCurve_atEveryPrime hp hX' ho' h3'
  obtain ⟨a8, a9, a10⟩ := grp_eps_cus_of_isCurveW hX
  obtain ⟨b8, b9, b10⟩ := grp_eps_cus_of_isCurveW hX'
  obtain ⟨⟨ac, hac⟩, pl⟩ := ProPCurveIsomorphisms.place_stabilisers_holds p M F 0 x b ∅ π ε a8 a9 a10
  obtain ⟨⟨ac', hac'⟩, pl'⟩ := ProPCurveIsomorphisms.place_stabilisers_holds p M' F' 0 x' b' ∅ π' ε' b8 b9 b10
  obtain ⟨T, j, hE, hT, hj⟩ := z0_tow_atEveryPrime _ (CompleteCurveRecognition.as_arith_atEveryPrime a2 a3 a4 a5 a6) M π ε s a8 a9 a11 a12 ac hac hX.1
  obtain ⟨T', j', hE', hT', hj'⟩ := z0_tow_atEveryPrime _ (CompleteCurveRecognition.as_arith_atEveryPrime b2 b3 b4 b5 b6) M' π' ε' s' b8 b9 b11 b12 ac' hac' hX'.1
  have hG3 : IsOpenOuterEquivariant p σ ρ3 ρ3' φ := by
    obtain ⟨U, hU, hU2⟩ := hG
    refine ⟨U, hU, fun τ τ' k1 k2 => ?_⟩
    obtain ⟨w, hw⟩ := hU2 ⟨τ, a1 τ.2⟩ ⟨τ', b1 τ'.2⟩ k1 k2
    obtain ⟨-, u, hu⟩ := a13 τ ⟨τ, a1 τ.2⟩ rfl
    obtain ⟨-, u', hu'⟩ := b13 τ' ⟨τ', b1 τ'.2⟩ rfl
    refine ⟨φ u * w * u'⁻¹, fun v => ?_⟩
    rw [hu, hu', map_mul, map_mul, hw]
    simp [mul_assoc]
  have h82 := closedSurfaceTowers_Same_atEveryPrime p _ (CompleteCurveRecognition.as_arith_atEveryPrime b2 b3 b4 b5 b6) (towerPointsAtClasses_classPointsOfHypotheses_atEveryPrime p h.ex h.cl (N.algebraicFormsSpan_of_genusZero_atEveryPrime p h.ex)
    (fun X A T => N.hyperplanePointGivesClass_of_cocycle₂_atEveryPrime p h.pt X A (N.toFinitelyRamifiedPretowerAtEveryPrime T)) _ _ b7)
  obtain ⟨gg, ⟨g1, g2⟩, g3⟩ := @z0_N2_atEveryPrime p _ _ _ (CompleteCurveRecognition.as_arith_atEveryPrime a2 a3 a4 a5 a6) (CompleteCurveRecognition.as_arith_atEveryPrime b2 b3 b4 b5 b6)
    σ φ T T' h82 hE hT hE' hT' hφ hG3
  exact z0_fin hac hac' a8.2.1 (pl' ac' hac').1 (pl ac hac).2.2.1 (pl' ac' hac').2.2.1 T.a T'.a j j' hj hj' gg g1 g2 g3

end

end AbsoluteGrothendieck.CurveGroupIsomorphisms.CompleteCurves
