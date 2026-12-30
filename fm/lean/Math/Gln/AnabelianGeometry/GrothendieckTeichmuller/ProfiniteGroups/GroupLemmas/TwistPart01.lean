import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.Preliminaries
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.Part02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.TwistPart02

namespace PadicSections.GrothendieckTeichmullerTheory
open ModuliFrameLemmas

theorem MultitwistCentralizer.multitwist_mem {I : Type} {L : List (Set I)} {g : Set I → G (M I)}
    {K : Subgroup (G (M I))} (h : ∀ A ∈ L, g A ∈ K) : multiTwist L g ∈ K := by
  unfold multiTwist
  refine K.list_prod_mem ?_
  intro x hx
  obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hx
  exact h A hA

theorem MultitwistCentralizer.tw (H : PureBraidPremises) (hte : TorusEmbedsInAbelianisation) (hfxl : LastPointFixedGroup) : TwistStatement := by
  intro I _ o L a g ht
  have hPi : ∀ B, Itv o B → g B ∈ ProfiniteFundamentalGroup a := fun B hB => (((H.fr I o a).2.2 g ht.1).1 B hB).1
  have hmP : multiTwist L g ∈ ProfiniteFundamentalGroup a := MultitwistCentralizer.multitwist_mem fun A hA => hPi A (ht.2.2 A hA)
  have descentField1 : ∀ c ∈ dec L a g, Commute c (multiTwist L g) := by
    intro c hc
    unfold multiTwist
    refine Commute.list_prod_right _ _ ?_
    intro x hx
    obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hx
    have h' : g A * c = c * g A :=
      (Subgroup.mem_centralizer_iff.1 (Subgroup.mem_inf.1 hc).2) (g A) ⟨A, hA, rfl⟩
    exact (show Commute (g A) c from h').symm
  have h1 : dec L a g = cl (g '' {B | Itv o B ∧ ∀ A ∈ L, AreCompatibleSets A B}) := by
    apply le_antisymm
    · intro c hc
      exact MultitwistCentralizerBound.cen H hte hfxl ht 1 one_pos c (Subgroup.mem_inf.1 hc).1
        (by rw [pow_one]; exact descentField1 c hc)
    · intro d hd
      refine Subgroup.mem_inf.2 ⟨?_, ?_⟩
      · refine MultitwistCentralizerBound.le (K := ProfiniteFundamentalGroup a) (Subgroup.isClosed_topologicalClosure _) ?_ hd
        rintro _ ⟨B, hB, rfl⟩
        exact hPi B hB.1
      · rw [Subgroup.mem_centralizer_iff]
        rintro _ ⟨A, hA, rfl⟩
        have hA' : A ∈ L := hA
        have hc : Commute (g A) d := by
          refine (H.h1.cl (G (M I)) (G (M I))).2.2.2.2.1 _ (g A) ?_ d hd
          rintro _ ⟨B, hB, rfl⟩
          exact TwistCommutation.comm H ht.1 (ht.2.2 A hA') hB.1 (hB.2 A hA')
        exact hc
  refine ⟨h1, ?_⟩
  intro k hk c hc hct
  rw [h1]
  refine MultitwistCentralizerBound.cen H hte hfxl ht k hk c hc ?_
  have hT : multiTwist L g ∈ tor L g := MultitwistCentralizer.multitwist_mem fun A hA => MultitwistCentralizerBound.sub ⟨A, hA, rfl⟩
  have hx : c * multiTwist L g ^ k * c⁻¹ * (multiTwist L g ^ k)⁻¹ ∈ tor L g ⊓ dr (ProfiniteFundamentalGroup a) := by
    refine Subgroup.mem_inf.2 ⟨mul_mem hct (inv_mem (pow_mem hT k)), ?_⟩
    have hcm := Subgroup.commutator_mem_commutator hc (pow_mem hmP k)
    rw [commutatorElement_def] at hcm
    exact Subgroup.le_topologicalClosure _ hcm
  rw [(hte I o L a g ht).2.1, Subgroup.mem_bot, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at hx
  exact hx

end PadicSections.GrothendieckTeichmullerTheory
