import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.Preliminaries
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GrothendieckTeichmuller.Lemmas

namespace PadicSections.GrothendieckTeichmullerTheory
open ModuliFrameLemmas

theorem ForgettingKernelMonotone.comp {I J K : Type} (j : J ↪ I) (m : K ↪ J) (c : G (M I)) :
    profinitePathMap (fg (m.trans j)) c = profinitePathMap (fg m) (profinitePathMap (fg j) c) := by
  rw [← profinitePathMap_comp]
  congr 2
  ext x
  induction x using Quotient.inductionOn
  rfl

theorem ForgettingKernelMonotone.refl {I : Type} (c : G (M I)) : profinitePathMap (fg (Function.Embedding.refl I)) c = c := by
  have : fg (Function.Embedding.refl I) = ContinuousMap.id _ := by
    ext x
    induction x using Quotient.inductionOn
    rfl
  rw [this, gmap_id_apply]

theorem ForgettingKernelMonotone.mono {I K : Type} (p : I → Prop) (k : K ↪ I) (h : ∀ x, p (k x)) (c : G (M I))
    (hc : profinitePathMap (fg (Function.Embedding.subtype p)) c = 1) : profinitePathMap (fg k) c = 1 := by
  let m : K ↪ Subtype p := ⟨fun x => ⟨k x, h x⟩, fun _ _ e => k.injective (congrArg Subtype.val e)⟩
  have : k = m.trans (Function.Embedding.subtype p) := by ext; rfl
  rw [this, ForgettingKernelMonotone.comp, hc, map_one]

theorem ForgettingKernelMonotone.groupStatement_of_pureBraidPremises (H : PureBraidPremises) (hcu : CuspGroups₅) : ModuliFrameFact := by
  intro I _ a S r hr hS c hc hcs
  have key : ∀ t, profinitePathMap (fg (Function.Embedding.subtype fun i => r i ≤ t)) c = 1 := by
    intro t
    induction t with
    | zero => exact ForgettingKernelMonotone.mono (fun i => r i = 0) _ (fun x => Nat.le_zero.1 x.2) c hc.2
    | succ t ih =>
      by_cases h : ∃ u, r u = t + 1
      · obtain ⟨u, hu⟩ := h
        have h0 : 0 < r u := by omega
        rw [← hu]
        obtain ⟨p, q, hpq, hp, hq, s, hs, s', hs', m, m'⟩ := hS u h0
        have hd : profinitePathMap (fg (Function.Embedding.subtype fun i => r i ≤ r u)) c ∈
            PointPushingSubgroup (⟨u, le_rfl⟩ : {i // r i ≤ r u})
              (fg (Function.Embedding.subtype fun i => r i ≤ r u) a) := by
          refine ⟨mem_Pi.2 (P.map _ (mem_Pi.1 hc.1)), ?_⟩
          refine (ForgettingKernelMonotone.comp _ _ c).symm.trans (ForgettingKernelMonotone.mono _ _ (fun x => ?_) c ih)
          have h1 : r x.1.1 ≤ r u := x.1.2
          have h2 : r x.1.1 ≠ r u := fun e =>
            x.2 (Subtype.ext (hr (show 0 < r x.1.1 by omega) h0 e))
          change r x.1.1 ≤ t
          omega
        obtain ⟨τ, hτ, e⟩ := (hcu _ _ _ p hp).2 _ m
        obtain ⟨τ', hτ', e'⟩ := (hcu _ _ _ q hq).2 _ m'
        have hb := ((hcu _ _ _ p hp).1 τ hτ).2.2.2 q τ' hq hpq.symm hτ'
        rw [← Subgroup.mem_bot, ← hb]
        exact ⟨(e _ hd).1 ((hcs s hs).symm.map _), (e' _ hd).1 ((hcs s' hs').symm.map _)⟩
      · refine ForgettingKernelMonotone.mono _ _ (fun x => ?_) c ih
        have h1 : r x.1 ≤ t + 1 := x.2
        have h2 : r x.1 ≠ t + 1 := fun e => h ⟨_, e⟩
        change r x.1 ≤ t
        omega
  obtain ⟨t, ht⟩ := (Set.finite_range r).bddAbove
  rw [← ForgettingKernelMonotone.refl c]
  exact ForgettingKernelMonotone.mono _ _ (fun x => ht ⟨x, rfl⟩) c (key t)

end PadicSections.GrothendieckTeichmullerTheory
