import Mathlib

namespace PadicSections.G.SylowStepOpenNormal

theorem sylowPart {G' : Type} [Group G'] (M₀ : Subgroup G') [M₀.Normal] (hfin : 0 < M₀.index)
    {r : ℕ} (hr : r.Prime) (y₀ : G') (j₀ : ℕ) (hy₀ : y₀ ^ (r ^ j₀) ∈ M₀) :
    ∃ P : Subgroup G', M₀ ≤ P ∧ y₀ ∈ P ∧ ¬ r ∣ P.index ∧ ∀ p ∈ P, ∃ j : ℕ, p ^ (r ^ j) ∈ M₀ := by
  haveI : Fact r.Prime := ⟨hr⟩
  haveI : M₀.FiniteIndex := ⟨hfin.ne'⟩
  set g : G' ⧸ M₀ := (y₀ : G' ⧸ M₀) with hg
  have hg1 : g ^ (r ^ j₀) = 1 := by
    rw [hg, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hy₀
  have hp : IsPGroup r (Subgroup.zpowers g) := by
    rintro ⟨z, hz⟩
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
    refine ⟨j₀, Subtype.ext ?_⟩
    simp only [SubmonoidClass.coe_pow, OneMemClass.coe_one]
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hg1, one_zpow]
  obtain ⟨S, hS⟩ := hp.exists_le_sylow
  refine ⟨S.toSubgroup.comap (QuotientGroup.mk' M₀), ?_, ?_, ?_, ?_⟩
  · intro m hm
    show (QuotientGroup.mk' M₀ m) ∈ S
    rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff m).mpr hm]
    exact S.one_mem
  · show (QuotientGroup.mk' M₀ y₀) ∈ S
    exact hS (Subgroup.mem_zpowers g)
  · rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective M₀)]
    exact S.not_dvd_index
  · intro p hp
    obtain ⟨j, hj⟩ := S.isPGroup' ⟨_, hp⟩
    refine ⟨j, ?_⟩
    have := congrArg Subtype.val hj
    simp only [SubmonoidClass.coe_pow, OneMemClass.coe_one, QuotientGroup.mk'_apply] at this
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at this
    exact this

theorem pQuot {G' : Type} [Group G'] (M₀ : Subgroup G') [M₀.Normal] (hfin : 0 < M₀.index)
    {r : ℕ} (hr : r.Prime) (P : Subgroup G') (hP : ∀ p ∈ P, ∃ j : ℕ, p ^ (r ^ j) ∈ M₀) :
    Finite (P ⧸ M₀.subgroupOf P) ∧ ∃ k : ℕ, Nat.card (P ⧸ M₀.subgroupOf P) = r ^ k := by
  haveI : Fact r.Prime := ⟨hr⟩
  haveI : M₀.FiniteIndex := ⟨hfin.ne'⟩
  haveI : (M₀.subgroupOf P).FiniteIndex :=
    ⟨ne_zero_of_dvd_ne_zero hfin.ne' (Subgroup.relIndex_dvd_index_of_normal M₀ P)⟩
  refine ⟨inferInstance, ?_⟩
  apply IsPGroup.iff_card.mp
  intro z
  obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective z
  obtain ⟨j, hj⟩ := hP p p.2
  refine ⟨j, ?_⟩
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  simpa using hj

end PadicSections.G.SylowStepOpenNormal
