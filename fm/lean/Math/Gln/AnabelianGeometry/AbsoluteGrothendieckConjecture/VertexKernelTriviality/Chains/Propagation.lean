import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.IntermediateStatements02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.FixedLifts.GraphPropagation

namespace AbsoluteGrothendieck.LeglessGraphSystems.LeglessChains
open AbsoluteGrothendieck.VertexKernelTriviality AbsoluteGrothendieck.VertexKernelTriviality.CoprimeFixedLifts AbsoluteGrothendieck.ProcyclicUniformWeights
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)

theorem ch0_three (p : ℕ) [Fact p.Prime] : LeglessGraphSystems.VertexKernelThirdStep p := by
  intro l _ F _ _ _ _ _ _ g S N A hl hS hA hp hF hT ⟨w0, hw0⟩ w
  generalize nil F = x at hS hF
  have hov : ∀ M : OpenSubgroup F, Lam l N A M → ∀ (v : (S.X M).V) (u : (S.X A).V), S.ov M A v u → ∀ m ∈ A,
      S.ov M A ((S.X M).av m v) u := by
    intro M hM v u h m hm
    have := (hS.2.1 M A ⟨hM.2.1, hA.1.trans hM.1.2⟩).2.2.1 m ⟨hM.1.2 (hA.1 hm), hA.2 (hA.1 hm)⟩ v u h
    rwa [(S.X A).vertexAction_trivial m hm] at this
  have h0 := hT w0 hw0
  have hcon := (hS.1 A).2.2.2.2.1 w0 w
  induction hcon with
  | refl => exact h0
  | tail _ e ih =>
    obtain ⟨e, rfl, rfl, -⟩ := e
    refine hT _ fun M hM => ?_
    obtain ⟨hc, a, i, hi⟩ := coprime_relIndex_and_exists_pow_pow_mem hl hA hp hM
    obtain ⟨s, hs, hsA, hse⟩ := hF.1 e
    have hy : s ^ i ∈ (N : Subgroup F) := (N : Subgroup F).pow_mem hs i
    have hye : (S.X A).ad (s ^ i) e = e := by
      rw [← iterate_action_eq_action_pow (SubgroupNormaliser (A : Subgroup F)) (S.X A).ad s (hA.2 hs) ((S.X A).ad_N 1 (one_mem _)) (S.X A).ad_mul]
      exact Function.iterate_fixed hse i
    have hP := hS.2.1 M A ⟨hM.2.1, hA.1.trans hM.1.2⟩
    obtain ⟨v, v', hv, hv', hch⟩ := (hP.2.2.2.2.2.2.1 e).2
    obtain ⟨L1, L2⟩ := fixedLifts_of_prime p F g 0 x M A N (S.X M) (s ^ i) a (hS.1 M) hM.1 hA hM.2.1 hc hy (hi s hs hsA).2
    have h3 := hP.2.2.1 (s ^ i) ⟨hM.1.2 hy, hA.2 hy⟩ v _ hv
    rw [vertexAction_src_eq_src_dartAction (hS.1 A) (hA.2 hy), hye] at h3
    obtain ⟨u, hu, h4⟩ := hP.2.2.2.1 v _ _ hv h3
    obtain ⟨m, hm, hf⟩ := L1 v ⟨u, hu, h4.symm⟩
    obtain ⟨m', hm', hf', he⟩ := L2 _ v v' ⟨⟨hM.1.2 hy, hA.2 hy⟩, hye⟩ (Or.inl hch) m hm hf
    refine ⟨_, hov M hM v' _ hv' m' hm', s ^ i, hy, (hi s hs hsA).1, centralises_of_commutatorWithElement_eq S (fun k hk hkN => ?_) hf' he⟩
    have hkM : k ∈ (M : Subgroup F) := ih M hM _ (hov M hM v _ hv m hm) k hk hkN
    have e : k * s ^ i * k⁻¹ * (s ^ i)⁻¹ = k * (s ^ i * k⁻¹ * (s ^ i)⁻¹) := by group
    rw [e]
    exact (M : Subgroup F).mul_mem hkM
      ((Subgroup.mem_normalizer_iff.1 (hM.1.2 hy) _).1 ((M : Subgroup F).inv_mem hkM))

end AbsoluteGrothendieck.LeglessGraphSystems.LeglessChains
