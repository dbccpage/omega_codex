import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.Preliminaries
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GrothendieckTeichmuller.Lemmas
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.Part02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.Part05

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
open ModuliFrameLemmas

theorem MultitwistCentralizerBound.sub {P : Type} [Group P] [TopologicalSpace P] [IsProfiniteGroup P] {S : Set P} {x : P}
    (h : x ∈ S) : x ∈ cl S :=
  Subgroup.le_topologicalClosure _ (Subgroup.subset_closure h)

theorem MultitwistCentralizerBound.le {P : Type} [Group P] [TopologicalSpace P] [IsProfiniteGroup P] {S : Set P} {K : Subgroup P}
    (hK : IsClosed (K : Set P)) (h : S ⊆ K) : cl S ≤ K :=
  Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 h) hK

theorem MultitwistCentralizerBound.closed {P : Type} [Group P] [TopologicalSpace P] [IsProfiniteGroup P] (S : Set P) :
    IsClosed (cl S : Set P) := Subgroup.isClosed_topologicalClosure _

theorem MultitwistCentralizerBound.aux (H : PureBraidPremises) (hfxl : LastPointFixedGroup) (k : ℕ) (hk : 0 < k) (n : ℕ) :
    ∀ (I : Type) [Finite I] (o : I ↪ ℝ) (L : List (Set I)) (a : M I) (g : Set I → G (M I)),
    Nat.card I = n → Tor o L a g → ∀ c ∈ ProfiniteFundamentalGroup a, Commute c (multiTwist L g ^ k) →
      c ∈ cl (g '' {B | Itv o B ∧ ∀ A ∈ L, AreCompatibleSets A B}) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro I _ o L a g hn ht c hc hcm
  by_cases h2 : Nat.card I ≤ 2
  · rw [(H.on I a a).1 h2, Subgroup.mem_bot] at hc
    rw [hc]; exact one_mem _
  have hne : Nonempty I := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact h2 (by simp)
  obtain ⟨u, hu⟩ := Finite.exists_max o
  let j : {i // i ≠ u} ↪ I := Function.Embedding.subtype (· ≠ u)
  obtain ⟨g', ht', hg', hm⟩ := IntervalDescent.down H j ht
  have hlt : Nat.card {i // i ≠ u} < n := by
    rw [← hn]
    exact Finite.card_subtype_lt (x := u) (by simp)
  have hd := ih _ hlt _ _ _ _ g' rfl ht' (profinitePathMap (fg j) c)
    (mem_Pi.2 (P.map _ (mem_Pi.1 hc))) (by
      rw [← hm, ← map_pow]; exact hcm.map _)
  have hd2 : profinitePathMap (fg j) c ∈
      cl (profinitePathMap (fg j) '' (g '' {B | Itv o B ∧ ∀ A ∈ L, AreCompatibleSets A B})) := by
    refine MultitwistCentralizerBound.le (MultitwistCentralizerBound.closed _) ?_ hd
    rintro _ ⟨B, ⟨hB, hB'⟩, rfl⟩
    obtain ⟨C, rfl, hC, hC'⟩ := H.li I _ j o L B ht.2.1 ht.2.2 hB
      fun A hA => hB' _ (List.mem_map.2 ⟨A, hA, rfl⟩)
    exact MultitwistCentralizerBound.sub ⟨_, ⟨C, ⟨hC, hC'⟩, rfl⟩, hg' C hC⟩
  obtain ⟨d, hdm, hde⟩ := ((H.h1.cl _ _).1 (profinitePathMap (fg j)) _).symm.subset hd2
  have hdP : d ∈ ProfiniteFundamentalGroup a := by
    refine MultitwistCentralizerBound.le (K := ProfiniteFundamentalGroup a) (Subgroup.isClosed_topologicalClosure _) ?_ hdm
    rintro _ ⟨B, hB, rfl⟩
    exact (((H.fr I o a).2.2 g ht.1).1 B hB.1).1
  have hdc : Commute (multiTwist L g ^ k) d := by
    refine (H.h1.cl (G (M I)) (G (M I))).2.2.2.2.1 _ _ ?_ d hdm
    rintro _ ⟨B, hB, rfl⟩
    refine Commute.pow_left (Commute.list_prod_left _ _ ?_) k
    intro x hx
    obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hx
    exact TwistCommutation.comm H ht.1 (ht.2.2 A hA) hB.1 (hB.2 A hA)
  have hp : c * d⁻¹ ∈ PointPushingSubgroup u a := by
    refine ⟨(ProfiniteFundamentalGroup a).mul_mem hc ((ProfiniteFundamentalGroup a).inv_mem hdP), ?_⟩
    change profinitePathMap (fg j) (c * d⁻¹) = 1
    rw [map_mul, map_inv, hde, mul_inv_cancel]
  have hq := hfxl I o L a g u k ht hu hk _ hp (hcm.symm.mul_right hdc.inv_right)
  have hq2 : c * d⁻¹ ∈ cl (g '' {B | Itv o B ∧ ∀ A ∈ L, AreCompatibleSets A B}) := by
    refine MultitwistCentralizerBound.le (MultitwistCentralizerBound.closed _) ?_ hq
    rintro _ ⟨B, -, hB, hB', rfl⟩
    refine mul_mem (MultitwistCentralizerBound.sub ⟨B, ⟨hB, fun A hA => (hB' A hA).1⟩, rfl⟩)
      (inv_mem (MultitwistCentralizerBound.sub ⟨_, ⟨?_, fun A hA => (hB' A hA).2⟩, rfl⟩))
    intro i hi l hl x hx hx'
    refine ⟨hB i hi.1 l hl.1 x hx hx', fun h => hl.2 ?_⟩
    have h' : x = u := h
    exact o.injective (le_antisymm (hu l) (h' ▸ hx'))
  have := mul_mem hq2 hdm
  rwa [inv_mul_cancel_right] at this

theorem MultitwistCentralizerBound.cen (H : PureBraidPremises) (hte : TorusEmbedsInAbelianisation) (hfxl : LastPointFixedGroup) {I : Type} [Finite I] {o : I ↪ ℝ}
    {L : List (Set I)} {a : M I} {g : Set I → G (M I)} (ht : Tor o L a g) (k : ℕ) (hk : 0 < k) :
    ∀ c ∈ ProfiniteFundamentalGroup a, Commute c (multiTwist L g ^ k) → c ∈ cl (g '' {B | Itv o B ∧ ∀ A ∈ L, AreCompatibleSets A B}) := by
  have _ := hte
  exact MultitwistCentralizerBound.aux H hfxl k hk _ I o L a g rfl ht

end PadicSections.GrothendieckTeichmullerTheory
end
