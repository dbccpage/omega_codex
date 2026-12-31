import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroupLocalTheorem.Assembly.Levels
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroupLocalTheorem.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroupLocalTheorem.Transport.TowerOfCompleteCurve

namespace AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.ChainOfTowers
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll Up QuotientKernel IsOpenNormalInExtension Quo InAll IsCompatiblePrimitiveRootSystem₃ Lin IsGaloisTowerRamifiedAtCusps IsSemilinearTowerAction₂ IsArithmeticSemilinearAction IsQuotW IsQuotE)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.TowerChain hiding TowerWithResidualKernel
open AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.Tr AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.CompleteCurveGroup AbsoluteGrothendieck.PuncturedLineGroup.Cv

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem levels_of_curveGroupExists_atEveryPrime (hU : ProfiniteSurfaceGroupLocal.Up_Cut) (hSur : Sur_Cut p) (hS : ProfiniteSurfaceGroupLocal.Step_Cut p) (hSub : ProfiniteSurfaceGroupLocal.Sub_Cut)
    (hCur : ProfiniteSurfaceGroupLocal.Cur_Cut) (hQA : PuncturedLineGroup.CurveQuotientField p) (hGE : CurveSurfaceGroup.CurveGroupExists p) (hGen : ClosedSurfaceTowers.QuotientBoundByGenusAtEveryPrime p) : LevelsOfCompleteCurveGroupAtEveryPrime p := by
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
    (genus_le_and_ker_iff_fixesMaxProPUnramified_atEveryPrime hp hGen (hUp _ q1 q10).1 hM w4 w5 hI).2 w1, w7, w8, w9, w10, w11, w12, hε', fun c => c.elim0⟩

end

end AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.ChainOfTowers
