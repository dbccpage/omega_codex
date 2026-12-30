import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.SylowHomomorphism.ProfiniteIdempotent

namespace PadicSections.G.PrimaryElementsModSubgroup

open PadicSections.G

theorem memOf {G' : Type} [Group G'] (K : Subgroup G') [K.Normal] {r : ℕ} (hr : r.Prime)
    (hK : ¬ r ∣ K.index) (z : G') (j : ℕ) (hz : z ^ (r ^ j) ∈ K) : z ∈ K := by
  have hne : K.index ≠ 0 := fun h => hK (h ▸ dvd_zero r)
  haveI : K.FiniteIndex := ⟨hne⟩
  set g : G' ⧸ K := (z : G' ⧸ K) with hg
  have hord : orderOf g ∣ r ^ j := orderOf_dvd_of_pow_eq_one (by
    rw [hg, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hz)
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hr).mp hord
  have hdi : r ^ i ∣ K.index := by rw [← hi]; exact orderOf_dvd_natCard g
  rcases i with _ | i
  · rw [pow_zero, orderOf_eq_one_iff] at hi
    exact (QuotientGroup.eq_one_iff z).mp hi
  · exact absurd ((dvd_pow_self r (Nat.succ_ne_zero i)).trans hdi) hK

theorem proRMem {G' : Type} [Group G'] [TopologicalSpace G'] {r : ℕ} (hr : r.Prime)
    (K : Subgroup G') (hK : IsOpenNormalSubgroup K) (hKr : ¬ r ∣ K.index) (y : G') (hy : IsProRElement r y) : y ∈ K := by
  haveI := hK.2
  obtain ⟨j, hj⟩ := hy K hK
  exact memOf K hr hKr y j hj

theorem one_mem {G' G : Type} [Group G'] [TopologicalSpace G'] [Group G] [TopologicalSpace G]
    {D : ProfiniteCorrespondenceDatum G' G} (h01 : IsGoodCorrespondenceDatum D) : ((1 : G'), (1 : G)) ∈ D.CC := by
  obtain ⟨x, hx⟩ := h01.onto 1
  rwa [h01.one x hx] at hx

theorem inN {G' G : Type} [Group G'] [TopologicalSpace G'] [Group G] [TopologicalSpace G]
    {D : ProfiniteCorrespondenceDatum G' G} (h01 : IsGoodCorrespondenceDatum D) (N : Subgroup G) [N.Normal] (N'' : Subgroup G')
    (hC1 : ∀ g g' x x', g⁻¹ * g' ∈ N'' → (g, x) ∈ D.CC → (g', x') ∈ D.CC → SameCyclicClassMod N x x')
    (y : G') (x : G) (hy : y ∈ N'') (hyx : (y, x) ∈ D.CC) : x ∈ N := by
  obtain ⟨c, hc⟩ := hC1 1 y 1 x (by simpa using hy) (one_mem h01) hyx
  rw [QuotientGroup.mk_one, Subgroup.zpowers_one_eq_bot, Subgroup.map_bot,
    Subgroup.zpowers_eq_bot] at hc
  exact (QuotientGroup.eq_one_iff x).mp hc

theorem lift {G' G : Type} [Group G'] [TopologicalSpace G'] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G'] [CompactSpace G'] [IsTopologicalGroup G] [CompactSpace G]
    {D : ProfiniteCorrespondenceDatum G' G} (h01 : IsGoodCorrespondenceDatum D) {r : ℕ} (hr : r.Prime) (y : G') (x : G)
    (hyx : (y, x) ∈ D.CC) : ∃ (y' : G') (x' : G), (y', x') ∈ D.CC ∧
      IsProfinitePow y (ProfiniteIntIdempotent.eR hr) y' ∧ IsProfinitePow x (ProfiniteIntIdempotent.eR hr) x' := by
  obtain ⟨y', hy'⟩ := ProfiniteIntIdempotent.powEx y (ProfiniteIntIdempotent.eR hr)
  obtain ⟨x', hx'⟩ := ProfiniteIntIdempotent.powEx x (ProfiniteIntIdempotent.eR hr)
  exact ⟨y', x', h01.pow y x y' x' _ hyx hy' hx', hy', hx'⟩

end PadicSections.G.PrimaryElementsModSubgroup
