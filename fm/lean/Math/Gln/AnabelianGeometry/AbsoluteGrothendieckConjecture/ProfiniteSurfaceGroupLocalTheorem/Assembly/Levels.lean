import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroupLocalTheorem.Assembly.ChainOfTowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Curves.OpenSubgroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Curves.Quotient
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Curves.QuotientAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.LocalEquivalenceStatement

namespace AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.ChainOfTowers
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll Up QuotientKernel IsOpenNormalInExtension Quo InAll IsCompatiblePrimitiveRootSystem₃ Lin IsGaloisTowerRamifiedAtCusps IsSemilinearTowerAction₂ IsArithmeticSemilinearAction IsQuotW IsQuotE)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.TowerChain hiding TowerWithResidualKernel
open AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.Tr AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.CompleteCurveGroup AbsoluteGrothendieck.PuncturedLineGroup.Cv
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem coreStatement_of_towerChainUnion (hU : ProfiniteSurfaceGroupLocal.Up_Cut) (hSur : Sur_Cut p) (hPl : ProPCurveIsomorphisms.Plc_Cut p) (hTr : Tr_Cut p) (hC : Cmp_Cut p)
    (hS : ProfiniteSurfaceGroupLocal.Step_Cut p) (hSub : ProfiniteSurfaceGroupLocal.Sub_Cut) (hL : ProfiniteSurfaceGroupLocal.TowerChainUnion p) (hCur : ProfiniteSurfaceGroupLocal.Cur_Cut) (hF : SameGenusQuotientIsWhole p)
    (hε : ∃ ε : ℕ+ → Qb p, IsCompatiblePrimitiveRootSystem₃ ε) : CoreStatement₂ p := by
  intro hp Γ E _ _ _ _ _ _ π g α β hΓ hπ hs hg hP hH
  have := as_cpt p hπ
  obtain ⟨V, hV, hV1⟩ := exists_open_subgroup_seq_inter_trivial hP
  have key : ∀ N : Subgroup π.ker, IsOpen (N : Set π.ker) → ∃ L : TowerWithProPResidualKernel p π g, L.U ≤ N := fun N hN => by
    obtain ⟨U, u1, u2, u3⟩ := hH N hN
    obtain ⟨L, hL⟩ := exists_level_with_subgroup_eq p hU hSur hPl hTr hC hp hπ hg hP u2 u3
    exact ⟨L, hL ▸ u1⟩
  choose nx hnx using key
  obtain ⟨L, hle⟩ : ∃ L : ℕ → TowerWithProPResidualKernel p π g, ∀ i : ℕ, (L (i + 1)).U ≤ V i ⊓ (L i).U :=
    ⟨fun i => Nat.rec (nx ⊤ isOpen_univ) (fun i L => nx (V i ⊓ L.U) ((hV i).inter L.nml.1)) i, fun i => hnx _ _⟩
  let NN : ℕ → Subgroup π.ker := fun i : ℕ => QuotientKernel (L i).q
  choose j hj1 hj2 using fun i : ℕ =>
    exists_next_tower_embedding p hU hS hSur hSub hTr hp hΓ hπ hs hg hP (L i) (L (i + 1)) ((hle i).trans inf_le_right)
  obtain ⟨-, K, _, _, al, hal⟩ := hL Γ E π g 0 _ NN (fun i : ℕ => (L i).KK) (fun i => (L i).ac) j hπ
    (fun i => ⟨(L i).at_, malnormal_cusps_of_no_cusps _⟩) hj1 hj2
    (fun f hf => hV1 f fun i => by
      obtain ⟨u, -, rfl⟩ := hf (i + 1)
      exact (hle i u.2).1)
  obtain ⟨M, _, _, _, _, _, b, ρ, a, Φ, -, hq⟩ := exists_unramified_quotient_of_complete_curve p hCur hπ hs hal
  obtain ⟨ε, hε⟩ := hε
  have hq1 := hq ε hε
  obtain ⟨rfl, -, -, q4, q5, q6, -⟩ := hq ε hε
  have h := hF M π.ker ρ α β q4 q5 q6 hP
  exact ⟨M, _, _, _, _, _, b, ∅, ρ, a, ε, Φ, hq1, CurveGroupType.SurfaceGroupStructure.as_perf h, fun _ => h⟩

theorem profinite_local_theorem_of_proP (hU : ProfiniteSurfaceGroupLocal.Up_Cut) (hSur : Sur_Cut p) (hH : SecondHomologyConditionTransfer p) (hC : CoreStatement₂ p) (C : ExtensionCondition p)
    (hT : ProPLocalTheorem p C) : P2 p C := by
  intro hp Γ E _ _ _ _ _ _ π g α β hΓ hπ hs hg hP h2 hc
  have := as_cpt p hπ
  refine hC hp Γ E π g α β hΓ hπ hs hg hP fun N hN => ?_
  obtain ⟨U, u1, u2, EU, Γ1, E1, _, _, _, _, _, _, π1, Q, q, hQ, h⟩ := hc N hN
  have hQ' := hQ
  obtain ⟨-, -, q3, q4, q5, -, -, -, -, q10⟩ := hQ'
  have := as_cpt p q4
  obtain ⟨a, b, hM⟩ := hSur π.ker g α β U π1.ker q hg hP u2.1 q10
  exact ⟨U, u1, u2, EU, Γ1, E1, _, _, inferInstance, inferInstance, inferInstance, inferInstance, π1, Q, q, hQ,
    hT hp Γ1 E1 π1 _ a b q3 q4 q5 ((hU p π.ker U u2.1).2 _ q q10).1 hM
      ((hH Γ E π g α β U EU Γ1 E1 π1 Q q _ a b hπ hg hP u2.1 hQ hM).1 h2) h⟩

theorem levels_of_curveGroupExists (hU : ProfiniteSurfaceGroupLocal.Up_Cut) (hSur : Sur_Cut p) (hS : ProfiniteSurfaceGroupLocal.Step_Cut p) (hSub : ProfiniteSurfaceGroupLocal.Sub_Cut)
    (hCur : ProfiniteSurfaceGroupLocal.Cur_Cut) (hQA : PuncturedLineGroup.CurveQuotientField p) (hGE : CurveSurfaceGroup.CurveGroupExists p) (hGen : ClosedSurfaceTowers.QuotientBoundByGenus p) : Lvl_Cut p := by
  intro hp Γ E _ _ _ _ _ _ π g α β U EU hΓ hπ hs hg hP hE hN ho hm
  have := as_cpt p hπ
  obtain ⟨KK, _, _, ac, hAT⟩ := hQA Γ E π g 0 _ True hπ hE
  obtain ⟨ε, hε⟩ : ∃ ε : ℕ+ → Qb p, IsCompatiblePrimitiveRootSystem₃ ε := by
    obtain ⟨M, _, _, _, _, _, b, S, ρ, a, ε, Φ, hW, -⟩ := hE
    exact ⟨ε, hW.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  obtain ⟨⟨F1, _, _, _, _, _, _, q, hq⟩, hUp⟩ := hU p π.ker U hN.1
  obtain ⟨-, hcl, -, u4, -⟩ := hUp F1 q hq
  have hn : ∀ (e : E), ∀ f ∈ QuotientKernel q, MulAut.conjNormal e f ∈ QuotientKernel q := fun e f hf => by
    obtain ⟨κ, -, hκ⟩ := u4 (MulAut.conjNormal e) (as_cont p π _) (as_iff p hN _)
    exact (ProfiniteSurfaceGroupLocal.Malnormality.mem_quotientKernel_iff_mulAut_mem _ κ (as_iff p hN _) hκ f).1 hf
  obtain ⟨Γ1, E1, _, _, _, _, _, _, π1, Q, q1, hQ, hk⟩ := exists_quotient_extension_of_openSubgroup hΓ hπ hs hq hcl hn ho hm
  have hQ' := hQ
  obtain ⟨-, -, q3, q4, q5, -, q7, -, -, q10⟩ := hQ'
  have := as_cpt p q4
  have hker : ∀ w : U, q1 w = 1 ↔ q w = 1 := fun w => (q10.2.2 w).trans (hq.2.2 w).symm
  have hNq : QuotientKernel q1 = QuotientKernel q := congrArg (Subgroup.map U.subtype) (Subgroup.ext hker : q1.ker = q.ker)
  obtain ⟨L, _, _, al, -, hA, -⟩ := hS Γ E π g 0 _ ⊥ (QuotientKernel q) KK ac hπ hAT bot_le hcl hn
  obtain ⟨af, s1, s2⟩ := LevelActions.exists_quotient_action_galois_tower p hSub hg hN.1 q10 hNq hA.2.2
  obtain ⟨a1, hA1⟩ := exists_quotient_action_on_tower hQ hk hA s1 s2
  obtain ⟨a, b, hM⟩ := hSur π.ker g α β U π1.ker q1 hg hP hN.1 q10
  obtain ⟨M, _, _, _, _, _, b0, ρ, a0, Φ, hI, hW⟩ := exists_unramified_quotient_of_complete_curve p hCur q4 q5 hA1
  obtain ⟨w1, w2, w3, w4, w5, -, w7, w8, w9, w10, w11, w12, -⟩ := hW ε hε
  obtain ⟨⟨ε', hε'⟩, -⟩ := hGE (Qb p) M (AlgebraicClosure M) ∅
  exact ⟨Γ1, E1, _, _, inferInstance, inferInstance, inferInstance, inferInstance, π1, Q, q1, hQ, M, _, _,
    inferInstance, _, inferInstance, b0, ∅, ρ, a0, ε', Φ, w1, w2, w3, w4, w5,
    (genus_le_and_ker_iff_fixesMaxProPUnramified hp hGen (hUp _ q1 q10).1 hM w4 w5 hI).2 w1, w7, w8, w9, w10, w11, w12, hε', fun c => c.elim0⟩

end
end AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.ChainOfTowers
