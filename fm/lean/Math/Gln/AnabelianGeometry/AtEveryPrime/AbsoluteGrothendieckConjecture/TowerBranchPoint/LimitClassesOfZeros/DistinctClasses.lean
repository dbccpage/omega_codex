import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.LimitClassesOfZeros.DistinctClasses
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.BranchResidues.TwoIndependentForms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.ClassesOfZeros.BlockLimit
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.LimitClassesOfZeros.ConjugateCocycles
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.LimitClassesOfZeros.SequencesSameLimit
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.LimitClassesOfZeros.ZerosWithEqualClass
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.ConjugateSectionClasses

namespace AbsoluteGrothendieck.W82.Ls
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY Filter Topology
set_option autoImplicit false

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.CrossedProductTowers.E3 AbsoluteGrothendieck.W82.En AbsoluteGrothendieck.TowerFormsPoints.S8
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem exists_open_le_finset_mem_curve_atEveryPrime (h : InAtEveryPrime p) (T : PreAtEveryPrime A) (hT : T.Tower) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
    (S : Finset T.KK) : ∃ W0 : Subgroup X.F, IsOpen (W0 : Set X.F) ∧ W0 ≤ V ∧ ∀ b ∈ S, b ∈ T.CoverFunctionField W0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨V, hV, le_rfl, by simp⟩
  | insert b S _ ih =>
    obtain ⟨W, hW, hWV, hS⟩ := ih
    obtain ⟨Vb, hVb, hb⟩ := hT b
    refine ⟨W ⊓ Vb, hW.inter hVb, inf_le_left.trans hWV, fun c hc => ?_⟩
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact curveFunctionField_le_of_le_atEveryPrime h.h.gal h.h.om T hVb (hW.inter hVb) inf_le_right hb
    · exact curveFunctionField_le_of_le_atEveryPrime h.h.gal h.h.om T hW (hW.inter hVb) inf_le_left (hS c hc)

theorem conjugate_zero_classes_ne_of_chain_atEveryPrime (h : InAtEveryPrime p) (hch : ChainOpenNormalCofinalAtEveryPrime p) : AuxiliaryStatementAtEveryPrime p := by
  classical
  intro X A T V O hV hT hM hO
  have H : towerEnlargementHypothesesAtEveryPrime X A := ⟨h.h.gal, h.h.om, h.h.conj, h.h.pnt, h.h.gi, h.h.cuspCondition₂⟩
  obtain ⟨B, U0, -, hB⟩ := h.gens X A T.toPre0AtEveryPrime V ∅ hV (by simp)
  obtain ⟨W0, hW0, hW0V, hBW⟩ := exists_open_le_finset_mem_curve_atEveryPrime h T hT hV B
  have hMW0 : ∀ z ∈ T.M V, z ∈ T.CoverFunctionField W0 := fun z hz =>
    (IntermediateField.adjoin_le_iff.mpr fun b hb => hBW b hb) (hB.2.2.1 z hz)
  obtain ⟨N0, hN0, hN0'⟩ := exists_eq_mul_of_preservesFormRelations_atEveryPrime H T hT hM hW0
  refine ⟨N0 ⊓ W0, hN0.inter hW0, ?_⟩
  intro M z zn e 𝒰 hc hMN hf hs T1 T2 f1 f2 φ1 φ2 g1 B1 U1 g2 B2 U2 io1 io2 x1 x2 q1 q2 hf1 hf2 hc1 hc2 hD1 hD2
    hO1 hO2 hev
  obtain ⟨hWo, -, hnorm⟩ := (hch X A V).1 M.V hV hc
  have hne : ∃ w ∈ WeightOneHomomorphismsAtEveryPrime A M.V, ∃ g, T1.IsFormOfHomomorphism M.V w g ∧ g ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hD1.2.2.1
    exact ⟨_, (h.span X A M z hD1.1).1 j, _, hD1.2.1 j, hj⟩
  have h1 : ∀ N, ∃ d : X.F, (IsZeroWithClass₂AtEveryPrime T1.toPre0AtEveryPrime (onAtEveryPrime z (zn N)) (fun j => (p : T1.KK) ^ e N j * g1 j) B1 U1 (io1 N) (x1 N) (q1 N) ∧
      IsZeroWithClass₂AtEveryPrime T2.toPre0AtEveryPrime (onAtEveryPrime z (zn N)) (fun j => (p : T2.KK) ^ e N j * g2 j) B2 U2 (io2 N) (x2 N) (q2 N) ∧
      Eqv (onAtEveryPrime z (zn N)).β (x1 N) (x2 N)) → d ∈ T.D ⊓ V ∧ ∀ a, io2 N (φ2 a) = io1 N (φ1 (T.a d a)) := fun N => by
    by_cases hN : IsZeroWithClass₂AtEveryPrime T1.toPre0AtEveryPrime (onAtEveryPrime z (zn N)) (fun j => (p : T1.KK) ^ e N j * g1 j) B1 U1 (io1 N) (x1 N) (q1 N) ∧
      IsZeroWithClass₂AtEveryPrime T2.toPre0AtEveryPrime (onAtEveryPrime z (zn N)) (fun j => (p : T2.KK) ^ e N j * g2 j) B2 U2 (io2 N) (x2 N) (q2 N) ∧
      Eqv (onAtEveryPrime z (zn N)).β (x1 N) (x2 N)
    · have hE : z.G.hy (fun δ => M.ab (q1 N δ)) = z.G.hy (fun δ => M.ab (q2 N δ)) := by
        have k := (Cm.cm_m_atEveryPrime h.h.cl (onAtEveryPrime z (zn N)) hN.2.2).2
        rw [hN.1.2.2.2.1, hN.2.1.2.2.2.1] at k
        exact (neg_inj.mp k).symm
      obtain ⟨d, hd, hd'⟩ := zeros_differ_by_action_of_class_eq_atEveryPrime h H T hT hV hW0 hW0V hMW0 hN0' M hf (fun v hv => (hMN hv).1)
        (fun v hv => (hMN hv).2) hnorm hf1 hf2 hc1 hc2 z.G (io1 N) (io2 N) (q1 N) (q2 N) hN.1.2.2.1 hN.2.1.2.2.1 hE hne
      exact ⟨d, fun _ => ⟨hd, hd'⟩⟩
    · exact ⟨1, fun h' => absurd h' hN⟩
  choose d hd using h1
  have hlim := eventually_mem_open_of_same_limit_atEveryPrime T.toPre0AtEveryPrime O hO 𝒰 (fun N => (io1 N).comp (φ1 : T.KK →+* T1.KK))
    (fun N => (io2 N).comp (φ2 : T.KK →+* T2.KK)) hO1 hO2 d
    (hev.mono fun N hN => ⟨(hd N hN).1.1, fun a => (hd N hN).2 a⟩) hWo
  obtain ⟨N, hN, hdW⟩ := (hev.and hlim).exists
  obtain ⟨⟨hdD, hdV⟩, hio⟩ := hd N hN
  set m := f2 * (d N)⁻¹ * f1⁻¹ with hmdef
  have hmV : m ∈ V := V.mul_mem (V.mul_mem hf2 (V.inv_mem hdV)) (V.inv_mem hf1)
  have hU : (onAtEveryPrime z (zn N)).Grp (U1 ⊓ U2) :=
    grp_of_le_of_isOpen_atEveryPrime _ (grp_on_atEveryPrime hs N hD1.2.2.2.2.1) (hD1.2.2.2.2.1.1.inter hD2.2.2.2.2.1.1) inf_le_left
  let S := eventualStabilizer z.G (pure N : Ultrafilter ℕ) (fun _ => io1 N) B1 ⊓ eventualStabilizer z.G (pure N : Ultrafilter ℕ) (fun _ => io2 N) B2
  have hS1 := relIndex_eventualStabilizer_ne_zero_atEveryPrime h T1 hD1 (pure N) e (fun _ => io1 N) (by
    rw [Ultrafilter.coe_pure, Filter.eventually_pure]; exact ⟨hN.1.2.2.1.1, hN.1.1⟩)
  have hS2 := relIndex_eventualStabilizer_ne_zero_atEveryPrime h T2 hD2 (pure N) e (fun _ => io2 N) (by
    rw [Ultrafilter.coe_pure, Filter.eventually_pure]; exact ⟨hN.2.1.2.2.1.1, hN.2.1.1⟩)
  have hS : S.relIndex (automorphismPairs z.G (U1 ⊓ U2)) ≠ 0 :=
    Subgroup.relIndex_inf_ne_zero (relIndex_automorphismPairs_ne_zero_of_le z.G hS1 inf_le_left) (relIndex_automorphismPairs_ne_zero_of_le z.G hS2 inf_le_right)
  have hm : m ∈ M.V := R2.r2_main_atEveryPrime h hc hf (onAtEveryPrime z (zn N)) hU S hS hmV hN.2.2 fun γ hγ hγG u hu => by
    have b1 : ∀ b ∈ B1, γ.1 (io1 N b) = io1 N b := hγ.1
    have b2 : ∀ b ∈ B2, γ.1 (io2 N b) = io2 N b := hγ.2
    obtain ⟨e1, e1V, e1g, e1a, e1x⟩ := hN.1.2.2.2.2.2 γ.1 γ.2 hγG.1.1 hγG.2 b1
    obtain ⟨e2, e2V, e2g, e2a, e2x⟩ := hN.2.1.2.2.2.2.2 γ.1 γ.2 hγG.1.2 hγG.2 b2
    have hce := eq_conj_inl_of_zeros_differ_by_action_atEveryPrime T hc1 hc2 (io1 N) (io2 N) hdD hio γ.1 e1 e2 e1a e2a
    have hl := left_conj_inl_atEveryPrime m (e1 : ArithSemidirectProduct₂AtEveryPrime A) u (e1g.trans (congrArg _ hu.symm))
    refine ⟨(e1 : ArithSemidirectProduct₂AtEveryPrime A).left, e1V, ?_, e1x, ?_⟩
    · rw [← hl, ← hce]; exact e2V
    · rw [← hl, ← hce]; exact e2x
  have : f2 * f1⁻¹ = m * (f1 * d N * f1⁻¹) := by rw [hmdef]; group
  rw [this]
  exact M.V.mul_mem hm (hnorm f1 hf1 _ hdW)

end

end AbsoluteGrothendieck.W82.Ls
