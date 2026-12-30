import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.Endomorphisms.Part05
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionLemmas.Part10

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
namespace WindingNumberLoops

open Classical in
theorem c1 {I : Type} (i w : I) :
    cnt [({none, some i} : Set (Option I))] 1 none (some w) = if i = w then 1 else 0 := by
  by_cases h : i = w
  · subst h; simp [cnt]
  · have h' : ¬ w = i := fun e => h e.symm
    simp [cnt, h']
    exact h

theorem c2 {I : Type} (i k l : I) (hkl : k ≠ l) :
    cnt [({none, some i} : Set (Option I))] 1 (some k) (some l) = 0 := by
  by_cases hk : k = i
  · have hl : ¬ l = i := fun e => hkl (hk.trans e.symm)
    simp [cnt, hl]
  · simp [cnt, hk]

end WindingNumberLoops

theorem TowerInjectivity.freeGeneratorClaim_of_lemmas : ModuliFrameLemmas.All → TowerInjectivity.WindingOfPointRatio := by
  intro hA I _ _ w
  obtain ⟨k, l, hkl⟩ := exists_pair_ne I
  obtain ⟨⟨w0, hw0⟩, hrest⟩ := hA.wd.2 (Option I) none (some w) (some k) (some l)
    (by simp) (fun e => hkl (Option.some.inj e))
  have key := (hrest w0 hw0).2
  refine ⟨w0, fun a g i hT => ?_⟩
  have h := key _ a g hT
  rw [WindingNumberLoops.c1, WindingNumberLoops.c2 _ _ _ hkl] at h
  constructor
  · intro hiw
    rw [h, if_pos hiw]
    simp [zi]
  · intro hiw
    rw [h, if_neg hiw]
    simp [zi]

end PadicSections.GrothendieckTeichmullerTheory
