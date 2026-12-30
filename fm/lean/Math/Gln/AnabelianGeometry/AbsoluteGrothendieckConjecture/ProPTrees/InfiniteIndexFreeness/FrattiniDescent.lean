import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.InfiniteIndexFreeness.FrattiniSeries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.ProPAutomorphisms.FrattiniAutomorphisms
namespace AbsoluteGrothendieck.ProPTreeDecomposition.FreeFundamentalGroup
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F]

theorem exists_hom_zmod_ne_one_of_pGroup {Q : Type} [Group Q] [Finite Q] (hQ : IsPGroup p Q) [Nontrivial Q] :
    ∃ (q : Q) (χ : Q →* Multiplicative (ZMod (p ^ 1))), χ q ≠ 1 := by
  by_contra h
  push Not at h
  have hR : ∀ x : Q, x ∈ AbsoluteGrothendieck.SenOperatorClosedSurface.FrattiniAutomorphisms.pfR p Q := fun x => (AbsoluteGrothendieck.SenOperatorClosedSurface.FrattiniAutomorphisms.mem_commonKernel_zmod_iff p).2 (fun χ => h x χ)
  have hg := AbsoluteGrothendieck.SenOperatorClosedSurface.FrattiniAutomorphisms.closure_eq_top_of_generates_mod_commonKernel p hQ (∅ : Set Q) (fun x => ⟨1, one_mem _, by simpa using hR x⟩)
  rw [Subgroup.closure_empty] at hg
  obtain ⟨x, hx⟩ := exists_ne (1 : Q)
  have : x ∈ (⊥ : Subgroup Q) := hg ▸ Subgroup.mem_top x
  exact hx (Subgroup.mem_bot.1 this)

theorem fr_step (N : Subgroup F) [hNn : N.Normal] (hNo : IsOpen (N : Set F))
    (hQ : IsPGroup p (F ⧸ N)) [Finite (F ⧸ N)] (W : Subgroup F)
    (hne : W.map (QuotientGroup.mk' N) ≠ ⊥) :
    (fr_fr p W).map (QuotientGroup.mk' N) < W.map (QuotientGroup.mk' N) := by
  classical
  set S := W.map (QuotientGroup.mk' N)
  have hle : (fr_fr p W).map (QuotientGroup.mk' N) ≤ S := Subgroup.map_mono (fr_fr_le p W)
  have : Nontrivial S := (Subgroup.nontrivial_iff_ne_bot S).2 hne
  obtain ⟨q, χ, hχ⟩ := exists_hom_zmod_ne_one_of_pGroup p (hQ.to_subgroup S)
  refine lt_of_le_of_ne hle (fun heq => hχ ?_)
  have hq : (q : F ⧸ N) ∈ (fr_fr p W).map (QuotientGroup.mk' N) := by
    rw [heq]; exact q.2
  obtain ⟨x, hx, hxq⟩ := hq
  let e := ZMod.ringEquivCongr (pow_one p)
  let φ : W →* Multiplicative (ZMod (p ^ 1)) := χ.comp ((QuotientGroup.mk' N).subgroupMap W)
  let l : F → ZMod p := fun z => if hz : z ∈ W then e (Multiplicative.toAdd (φ ⟨z, hz⟩)) else 0
  have hlc : IsLocallyConstant φ := isLocallyConstant_comp_subgroupMap N hNo W χ
  have hl : isLocallyConstantHomZMod p W l := by
    refine ⟨?_, fun a ha b hb => ?_⟩
    · have e1 : (fun z : W => l z) = (fun m => e (Multiplicative.toAdd m)) ∘ φ := by
        funext z
        simp only [l, Function.comp_apply, dif_pos z.2]
      rw [e1]
      exact hlc.comp _
    · simp only [l, dif_pos ha, dif_pos hb, dif_pos (W.mul_mem ha hb)]
      have : (⟨a * b, W.mul_mem ha hb⟩ : W) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
      rw [this, map_mul, toAdd_mul, map_add]
  have h0 := hx.2 l hl
  simp only [l, dif_pos hx.1] at h0
  have h1 : Multiplicative.toAdd (φ ⟨x, hx.1⟩) = 0 := by
    have := congrArg e.symm h0
    simpa using this
  have h2 : φ ⟨x, hx.1⟩ = 1 := h1
  have h3 : (QuotientGroup.mk' N).subgroupMap W ⟨x, hx.1⟩ = q := Subtype.ext hxq
  rw [← h3]
  exact h2

theorem fr_exit (hP : ProP p F) {x : F} (hx : x ≠ 1) :
    ∃ j, x ∉ fr_W p F j := by
  obtain ⟨N, hNo, hNn, hxN⟩ := exists_open_normal_not_mem_of_ne_one hx
  obtain ⟨hFin, hQ⟩ := finite_and_isPGroup_quotient p hP N hNo hNn
  let S : ℕ → Subgroup (F ⧸ N) := fun j => (fr_W p F j).map (QuotientGroup.mk' N)
  have hcard : ∀ {H K : Subgroup (F ⧸ N)}, H < K → Nat.card H < Nat.card K := by
    intro H K hHK
    have h1 : Nat.card H = (H : Set (F ⧸ N)).ncard := Nat.card_coe_set_eq _
    have h2 : Nat.card K = (K : Set (F ⧸ N)).ncard := Nat.card_coe_set_eq _
    rw [h1, h2]
    exact Set.ncard_lt_ncard hHK (Set.toFinite _)
  have key : ∀ j, S j = ⊥ ∨ Nat.card (S j) + j ≤ Nat.card (F ⧸ N) := by
    intro j
    induction j with
    | zero => exact Or.inr (by simpa using Subgroup.card_le_card_group (S 0))
    | succ j ih =>
      have hle : S (j + 1) ≤ S j := Subgroup.map_mono (fr_fr_le p _)
      by_cases hb : S j = ⊥
      · exact Or.inl (le_bot_iff.1 (hb ▸ hle))
      · have hlt : S (j + 1) < S j := fr_step p N hNo hQ (fr_W p F j) hb
        have := hcard hlt
        rcases ih with h | h
        · exact absurd h hb
        · exact Or.inr (by omega)
  rcases key (Nat.card (F ⧸ N)) with h | h
  · refine ⟨Nat.card (F ⧸ N), fun hxW => hxN ?_⟩
    have hm : QuotientGroup.mk' N x ∈ S (Nat.card (F ⧸ N)) := ⟨x, hxW, rfl⟩
    rw [h, Subgroup.mem_bot] at hm
    exact (QuotientGroup.eq_one_iff x).1 hm
  · exfalso
    have : 0 < Nat.card (S (Nat.card (F ⧸ N))) := Nat.card_pos
    omega
end
end
end AbsoluteGrothendieck.ProPTreeDecomposition.FreeFundamentalGroup
