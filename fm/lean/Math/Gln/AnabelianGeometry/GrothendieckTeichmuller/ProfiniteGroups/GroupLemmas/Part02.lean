import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.Preliminaries
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.Order

namespace PadicSections.GrothendieckTeichmullerTheory

theorem TwistCommutation.comm (H : PureBraidPremises) {I : Type} [Finite I] {o : I ↪ ℝ} {a : M I}
    {g : Set I → G (M I)} (hg : Frm o a g) {A B : Set I} (hA : Itv o A) (hB : Itv o B)
    (hAB : AreCompatibleSets A B) : Commute (g A) (g B) := by
  classical
  obtain ⟨e, he⟩ := FiniteOrderEnumeration.sort o
  by_cases hn : Nat.card I ≤ 2
  · have hP : ProfiniteFundamentalGroup a = ⊥ := (H.on I a a).1 hn
    have h1 : ∀ C, Itv o C → g C = 1 := by
      intro C hC
      have hm := ((H.fr I o a).2.2 g hg).1 C hC
      rw [hP] at hm
      exact (Subgroup.mem_bot.mp hm.1)
    rw [h1 A hA, h1 B hB]
  · obtain ⟨n, hn1⟩ : ∃ n, Nat.card I = n + 1 := ⟨Nat.card I - 1, by omega⟩
    have h2 : 2 ≤ n := by omega
    let e' : Fin (n + 1) ≃ I := (finCongr hn1.symm).trans e
    have hm : StrictMono (o ∘ e') := fun x y hxy => he (by simpa [e'] using hxy)
    have h := H.sb I n e' o a g h2 hm hg
    exact h.1 A B hA hB hAB

end PadicSections.GrothendieckTeichmullerTheory
