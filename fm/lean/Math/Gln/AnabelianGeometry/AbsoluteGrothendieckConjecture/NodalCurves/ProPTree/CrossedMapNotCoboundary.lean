import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.ProPTree.InvariantFunctional
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.ProPTree.SubgroupIndicator
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.ProfiniteTree.WeightedFixedPoints

namespace AbsoluteGrothendieck.MarkedGraphOfGroups.Pt
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProPTreeDecomposition AbsoluteGrothendieck.ProPTreeDecomposition.EffectiveTreeProperty MulAction Relation
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem rn_main : RN_Cut p := by
  intro F _ _ _ _ _ _ k c V _ _ _ _ _ _ o t hP hT hR v0 u hu s hm
  obtain ⟨μ, hμ⟩ := hm
  classical
  obtain ⟨⟨x, hxC, hx⟩, ⟨x', hx'C, hx'⟩⟩ := hR s
  have hCc : IsClosed (Cyc (c s) : Set F) := Subgroup.isClosed_topologicalClosure _
  obtain ⟨W1, hW1o, hCW1, hxW1⟩ := pt_sep _ hCc x hxC
  obtain ⟨W2, hW2o, hCW2, hxW2⟩ := pt_sep _ hCc x' hx'C
  have hWo : IsOpen ((W1 ⊓ W2 : Subgroup F) : Set F) := hW1o.inter hW2o
  have hxW : x ∉ W1 ⊓ W2 := fun h => hxW1 h.1
  have hx'W : x' ∉ W1 ⊓ W2 := fun h => hxW2 h.2
  obtain ⟨h0, hval, hoff⟩ := pt_h0 p c s (W1 ⊓ W2) hWo (le_inf hCW1 hCW2)
  obtain ⟨A0, hA0⟩ := hT.2.2.2.2.2.2 h0
  obtain ⟨N, hNo, hNn, hN⟩ := pt_unif (A := F) (A0 : V → ZMod p) A0.isLocallyConstant
  have := hNn
  obtain ⟨a, ha⟩ := hP N hNo hNn
  have hcard : Nat.card (F ⧸ N) = p ^ a := ha
  have : Finite (F ⧸ N) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  let _ := collapsedClassAction (o := o) (t := t) (s := s) (N := N) hT.2.2.1 hT.2.2.2.1
  have : Finite (pt_Y o t s N) := pt_Y_fin hT.2.2.1 hT.2.2.2.1 hT.2.2.2.2.1
  have : Fintype (pt_Y o t s N) := Fintype.ofFinite _
  have : CompactSpace (procyclicCosetSpace c) := pt_sig_cpt (A := F) fun i => Cyc (c i)
  let cls : V → pt_Y o t s N := Quotient.mk''
  have hsm : ∀ (g : F) v, g • cls v = cls (g • v) := fun _ _ => rfl
  have hce : ∀ z : procyclicCosetSpace c, z.1 ≠ s → cls (o z) = cls (t z) := fun z hz =>
    Quotient.sound (s := pt_S o t s N) (EqvGen.rel _ _ (Or.inl ⟨z, hz, rfl, rfl⟩))
  have hcN : ∀ n ∈ N, ∀ v, cls (n • v) = cls v := fun n hn v =>
    (Quotient.sound (s := pt_S o t s N) (EqvGen.rel _ _ (Or.inr ⟨n, hn, rfl⟩))).symm
  let ind : pt_Y o t s N → locallyConstantModP p V := fun y => ⟨fun v => if cls v = y then 1 else 0,
    pt_lc_ends o t hT.1 hT.2.1 hT.2.2.2.2.1 _
      (pt_lc_inv N hNo _ fun n hn z => by
        show (if cls (o (n • z)) = y then (1 : ZMod p) else 0) = if cls (o z) = y then 1 else 0
        simp only [hT.2.2.1, hcN n hn])
      (pt_lc_inv N hNo _ fun n hn z => by
        show (if cls (t (n • z)) = y then (1 : ZMod p) else 0) = if cls (t z) = y then 1 else 0
        simp only [hT.2.2.2.1, hcN n hn])⟩
  have hind_s : ∀ y (z : procyclicCosetSpace c), z.1 ≠ s → ind y (t z) = ind y (o z) := by
    intro y z hz
    show (if cls (t z) = y then (1 : ZMod p) else 0) = if cls (o z) = y then 1 else 0
    simp only [hce z hz]
  have hind_g : ∀ (g : F) y, ind (g • y) = LocallyConstant.comap (smulContinuousMap g⁻¹) (ind y) := by
    intro g y
    ext v
    show (if cls v = g • y then (1 : ZMod p) else 0) = if cls (g⁻¹ • v) = y then 1 else 0
    simp only [← hsm, inv_smul_eq_iff]
  let ψ : pt_Y o t s N → ZMod p := fun y => pt_lam p hT.1 hT.2.1 v0 μ (ind y)
  have hψ : ∀ (g : F) y, ψ (g • y) = ψ y := by
    intro g y
    show pt_lam p hT.1 hT.2.1 v0 μ (ind (g • y)) = _
    rw [hind_g]
    exact pt_lam_inv p hT v0 u hu s μ hμ (ind y) (hind_s y) g⁻¹
  have hsum1 : ∑ y, ind y = 1 := by
    ext v
    have := map_sum (LocallyConstant.evalₗ (ZMod p) v) ind Finset.univ
    simp only [LocallyConstant.evalₗ_apply] at this
    rw [this]
    show ∑ y, (if cls v = y then (1 : ZMod p) else 0) = 1
    rw [Finset.sum_ite_eq]
    simp
  have hsum : ∑ y, ψ y ≠ 0 := by
    show ∑ y, pt_lam p hT.1 hT.2.1 v0 μ (ind y) ≠ 0
    rw [← map_sum, hsum1, pt_lam_one]
    exact one_ne_zero
  have hG : ∀ g : F, ∃ n : ℕ, ∀ y : pt_Y o t s N, g ^ (p ^ n) • y = y := by
    intro g
    refine ⟨a, fun y => ?_⟩
    induction y using Quotient.inductionOn' with | h v => ?_
    have hg : g ^ (p ^ a) ∈ N := (QuotientGroup.eq_one_iff _).1 (by
      rw [QuotientGroup.mk_pow, ← hcard]
      exact pow_card_eq_one')
    exact hcN _ hg v
  obtain ⟨y, -, hfix⟩ := exists_fixed_ne_zero_of_sum_ne_zero p hG ψ hψ hsum
  have hinv : ∀ (g : F) v, cls v = y → cls (g • v) = y := by
    intro g v hv
    rw [← hsm, hv, hfix]
  have hA0classConst : ∀ v w, cls v = cls w → A0 v = A0 w := fun v w h =>
    pt_S_resp (o := o) (t := t) (s := s) (N := N) (A0 : V → ZMod p)
      (fun z hz => by
        have := hA0 z
        rw [hoff z hz] at this
        linear_combination -this) hN (Quotient.exact h)
  have e0 : h0 (baseEdge c s) = 1 := by
    rw [← one_smul F (baseEdge c s), hval, if_pos (one_mem _)]
  have ex' : h0 (x' • baseEdge c s) = 0 := by rw [hval, if_neg hx'W]
  have ex : h0 (x • baseEdge c s) = 0 := by rw [hval, if_neg hxW]
  have e2 := hA0 (baseEdge c s)
  rw [e0] at e2
  by_cases hOs : cls (o (baseEdge c s)) = y
  · have e1 := hA0 (x' • baseEdge c s)
    rw [hT.2.2.2.1, hT.2.2.1, hx', ex', hA0classConst (x' • o (baseEdge c s)) (o (baseEdge c s))
      (by rw [hinv x' _ hOs, hOs])] at e1
    rw [e1] at e2
    exact zero_ne_one e2
  by_cases hTs : cls (t (baseEdge c s)) = y
  · have e1 := hA0 (x • baseEdge c s)
    rw [hT.2.2.2.1, hT.2.2.1, hx, ex, hA0classConst (x • t (baseEdge c s)) (t (baseEdge c s))
      (by rw [hinv x _ hTs, hTs])] at e1
    rw [e1] at e2
    exact zero_ne_one e2
  have hδ : ∀ z, ind y (t z) = ind y (o z) := by
    intro z
    by_cases hz : z.1 = s
    · obtain ⟨i, w⟩ := z
      simp only at hz
      revert w
      rw [hz]
      intro w
      induction w using QuotientGroup.induction_on with | _ g => ?_
      have hz' : (⟨s, (g : F ⧸ Cyc (c s))⟩ : procyclicCosetSpace c) = g • baseEdge c s := by
        show _ = (⟨s, ((g * 1 : F) : F ⧸ Cyc (c s))⟩ : procyclicCosetSpace c)
        rw [mul_one]
      rw [hz', hT.2.2.2.1, hT.2.2.1]
      show (if cls (g • t (baseEdge c s)) = y then (1 : ZMod p) else 0) =
        if cls (g • o (baseEdge c s)) = y then 1 else 0
      have n1 : cls (g • t (baseEdge c s)) ≠ y := fun h => hTs (by
        have := hinv g⁻¹ _ h
        rwa [inv_smul_smul] at this)
      have n2 : cls (g • o (baseEdge c s)) ≠ y := fun h => hOs (by
        have := hinv g⁻¹ _ h
        rwa [inv_smul_smul] at this)
      simp only [n1, n2, if_false]
    · exact hind_s y z hz
  obtain ⟨s0, hs0⟩ := hT.2.2.2.2.2.1 (ind y) hδ
  obtain ⟨v1, hv1⟩ : ∃ v1, cls v1 = y := Quotient.exists_rep y
  have a1 : ind y v1 = 1 := by
    show (if cls v1 = y then (1 : ZMod p) else 0) = 1
    simp only [hv1, if_true]
  have a2 : ind y (o (baseEdge c s)) = 0 := by
    show (if cls (o (baseEdge c s)) = y then (1 : ZMod p) else 0) = 0
    simp only [hOs, if_false]
  rw [hs0] at a1 a2; rw [a1] at a2
  exact one_ne_zero a2

end
end AbsoluteGrothendieck.MarkedGraphOfGroups.Pt
