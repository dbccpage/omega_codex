import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroFiniteness.FrattiniIndexBound
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.Basic
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Separation

noncomputable section
namespace PadicSections
namespace G
namespace AbstractFrattiniSeries
open FrattiniFrame AbstractFrattiniIndex

theorem frattini_series_term_normal (P : Type) [Group P] (l : ℕ) : ∀ j, (afr P l j).Normal
  | 0 => by rw [afr]; infer_instance
  | j + 1 => by rw [afr]; infer_instance

theorem card_abstractFrattini_succ_lt (P : Type) [Group P] [Finite P] (l : ℕ) [Fact l.Prime] (j b : ℕ) (hb : 1 ≤ b)
    (hH : Nat.card (afr P l j) = l ^ b) : ∃ c, Nat.card (afr P l (j + 1)) = l ^ c ∧ c + 1 ≤ b := by
  classical
  have hl : l.Prime := Fact.out
  set H := afr P l j with hHdef
  have := frattini_series_term_normal P l j
  obtain ⟨M, hM⟩ := Sylow.exists_subgroup_card_pow_prime (G := H) l (n := b - 1)
    (by rw [hH]; exact pow_dvd_pow l (Nat.sub_le b 1))
  have hidx : M.index = l := by
    have h1 := M.card_mul_index
    rw [hM, hH] at h1
    have : l ^ b = l ^ (b - 1) * l := by rw [← pow_succ]; congr 1; omega
    rw [this] at h1
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hl.pos _) h1
  have hMn : M.Normal := by
    apply Subgroup.normal_of_index_eq_minFac_card
    rw [hidx, hH, Nat.Prime.pow_minFac hl (by omega)]
  have hq : Nat.card (H ⧸ M) = l := by rw [← Subgroup.index]; exact hidx
  have : Fact (Nat.card (H ⧸ M)).Prime := ⟨by rw [hq]; exact hl⟩
  have : IsCyclic (H ⧸ M) := isCyclic_of_prime_card rfl
  have hcomm : ∀ u v : H ⧸ M, u * v = v * u := fun u v => IsCyclic.commGroup.mul_comm u v
  set M' : Subgroup P := M.map H.subtype
  have memM' : ∀ h : H, (h : H) ∈ M → (h : P) ∈ M' := fun h hh => ⟨h, hh, rfl⟩
  have hS : ∀ x ∈ ({x | ∃ y ∈ H, x = y ^ l} ∪ {x | ∃ a ∈ H, ∃ c ∈ H, x = a * c * a⁻¹ * c⁻¹} : Set P),
      x ∈ M' := by
    rintro x (⟨y, hy, rfl⟩ | ⟨a, ha, c, hc, rfl⟩)
    · have : (⟨y, hy⟩ : H) ^ l ∈ M := by
        rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hq]
        exact pow_card_eq_one'
      simpa using memM' _ this
    · have : (⟨a, ha⟩ : H) * ⟨c, hc⟩ * (⟨a, ha⟩ : H)⁻¹ * (⟨c, hc⟩ : H)⁻¹ ∈ M := by
        rw [← QuotientGroup.eq_one_iff]
        simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
        rw [hcomm ((⟨a, ha⟩ : H) : H ⧸ M) _]
        group
      simpa using memM' _ this
  have hK : afr P l (j + 1) ≤ M' := by
    rw [afr, Subgroup.normalClosure]
    rw [Subgroup.closure_le]
    intro x hx
    rw [Group.mem_conjugatesOfSet_iff] at hx
    obtain ⟨a, ha, hax⟩ := hx
    obtain ⟨g, rfl⟩ := isConj_iff.1 hax
    apply hS
    rcases ha with ⟨y, hy, rfl⟩ | ⟨a, ha, c, hc, rfl⟩
    · exact Or.inl ⟨g * y * g⁻¹, (inferInstance : H.Normal).conj_mem y hy g, by rw [conj_pow]⟩
    · exact Or.inr ⟨g * a * g⁻¹, (inferInstance : H.Normal).conj_mem a ha g,
        g * c * g⁻¹, (inferInstance : H.Normal).conj_mem c hc g, by group⟩
  have hP : IsPGroup l (afr P l (j + 1)) := by
    have hPH : IsPGroup l H := IsPGroup.of_card hH
    have := hPH.to_subgroup ((afr P l (j + 1)).subgroupOf H)
    refine IsPGroup.of_equiv this ?_
    exact Subgroup.subgroupOfEquivOfLe (by
      rw [afr]
      exact fun x hx => by
        have := afr_succ_le_afr P l j
        exact this hx)
  obtain ⟨c, hc⟩ := (IsPGroup.iff_card).1 hP
  refine ⟨c, hc, ?_⟩
  have hcM' : Nat.card M' = l ^ (b - 1) := by
    rw [← hM]; exact Nat.card_congr (M.equivMapOfInjective H.subtype H.subtype_injective).toEquiv.symm
  have hd := Subgroup.card_dvd_of_le hK
  rw [hc, hcM'] at hd
  have := (Nat.pow_dvd_pow_iff_le_right hl.one_lt).1 hd
  omega

theorem frattiniSeries_eq_bot_of_card_eq_pow (P : Type) [Group P] [Finite P] (l : ℕ) [Fact l.Prime] (a : ℕ)
    (hP : Nat.card P = l ^ a) : afr P l a = ⊥ := by
  have key : ∀ j, afr P l j = ⊥ ∨ ∃ b, Nat.card (afr P l j) = l ^ b ∧ b + j ≤ a := by
    intro j
    induction j with
    | zero => exact Or.inr ⟨a, by rw [afr, Subgroup.card_top, hP], by omega⟩
    | succ j ih =>
      rcases ih with h | ⟨b, hb, hba⟩
      · exact Or.inl (le_bot_iff.1 (h ▸ afr_succ_le_afr P l j))
      · rcases Nat.eq_zero_or_pos b with h0 | h0
        · left
          apply le_bot_iff.1
          have : afr P l j = ⊥ := Subgroup.eq_bot_of_card_eq _ (by rw [hb, h0, pow_zero])
          exact this ▸ afr_succ_le_afr P l j
        · obtain ⟨c, hc, hcb⟩ := card_abstractFrattini_succ_lt P l j b h0 hb
          exact Or.inr ⟨c, hc, by omega⟩
  rcases key a with h | ⟨b, hb, hba⟩
  · exact h
  · exact Subgroup.eq_bot_of_card_eq _ (by rw [hb, show b = 0 by omega, pow_zero])

theorem frattini_le_comap_quotient_frattiniSeries {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (l : ℕ)
    (N : Subgroup G) [N.Normal] (hN : IsOpen (N : Set G)) :
    ∀ j, frattiniSeries₂ G l j ≤ (afr (G ⧸ N) l j).comap (QuotientGroup.mk' N)
  | 0 => by rw [frattiniSeries₂, afr, Subgroup.comap_top]
  | j + 1 => by
    have ih := frattini_le_comap_quotient_frattiniSeries l N hN j
    have hd : DiscreteTopology (G ⧸ N) := QuotientGroup.discreteTopology hN
    set C := (afr (G ⧸ N) l (j + 1)).comap (QuotientGroup.mk' N)
    have hCo : IsOpen (C : Set G) :=
      (isOpen_discrete ((afr (G ⧸ N) l (j + 1) : Subgroup (G ⧸ N)) : Set (G ⧸ N))).preimage
        continuous_quot_mk
    have hCc : IsClosed (C : Set G) := Subgroup.isClosed_of_isOpen C hCo
    have hCn : C.Normal := by
      have := frattini_series_term_normal (G ⧸ N) l (j + 1)
      exact Subgroup.Normal.comap this _
    rw [frattiniSeries₂]
    refine Subgroup.topologicalClosure_minimal _ ?_ hCc
    refine Subgroup.normalClosure_le_normal ?_
    rintro x (⟨y, hy, rfl⟩ | ⟨a, ha, c, hc, rfl⟩)
    · show QuotientGroup.mk' N (y ^ l) ∈ afr (G ⧸ N) l (j + 1)
      rw [map_pow]; exact pow_mem_afr_succ _ l j (ih hy)
    · show QuotientGroup.mk' N (a * c * a⁻¹ * c⁻¹) ∈ afr (G ⧸ N) l (j + 1)
      simp only [map_mul, map_inv]; exact commutator_mem_afr_succ _ l j (ih ha) (ih hc)

theorem iInf_frattini_series_eq_bot {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] (l : ℕ) (hl : l.Prime)
    (hP : ∀ N : Subgroup G, N.Normal → IsOpen (N : Set G) → ∃ a : ℕ, N.index = l ^ a) :
    (⨅ m, frattiniSeries₂ G l m) = ⊥ := by
  have : Fact l.Prime := ⟨hl⟩
  rw [eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_bot]
  by_contra hne
  obtain ⟨W, hW, -, hgW⟩ := cgSep_holds G g hne ⊤ isOpen_univ
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hW W.one_mem
  set N : Subgroup G := H.toSubgroup
  have hNo : IsOpen (N : Set G) := H.isOpen'
  have hNn : N.Normal := H.isNormal'
  obtain ⟨a, ha⟩ := hP N hNn hNo
  have : Finite (G ⧸ N) := Subgroup.quotient_finite_of_isOpen _ hNo
  have hcard : Nat.card (G ⧸ N) = l ^ a := by rw [← Subgroup.index]; exact ha
  have hb := frattiniSeries_eq_bot_of_card_eq_pow (G ⧸ N) l a hcard
  have h1 := frattini_le_comap_quotient_frattiniSeries l N hNo a (Subgroup.mem_iInf.1 hg a)
  rw [hb, Subgroup.mem_comap, Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h1
  exact hgW (hH h1)

end AbstractFrattiniSeries
end G
end PadicSections
