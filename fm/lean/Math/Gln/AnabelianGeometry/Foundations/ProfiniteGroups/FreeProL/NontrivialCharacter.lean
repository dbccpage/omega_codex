import Mathlib

namespace PadicSections
namespace G

theorem cgA1ChainChar_exists (l : ℕ) (H : Type) [Group H] [Finite H] [Nontrivial H]
    (hl : l.Prime) (hH : IsPGroup l H) : ∃ f : H →* Multiplicative (ZMod l), f ≠ 1 := by
  haveI : Fact l.Prime := ⟨hl⟩
  obtain ⟨M, hM⟩ : ∃ M : Subgroup H, IsCoatom M := by
    rcases IsCoatomic.eq_top_or_exists_le_coatom (⊥ : Subgroup H) with h | ⟨M, hM, -⟩
    · exact absurd h bot_ne_top
    · exact ⟨M, hM⟩
  haveI := hH.isNilpotent
  haveI hMn : M.Normal := Subgroup.NormalizerCondition.normal_of_coatom M (Group.normalizerCondition_of_isNilpotent (G := H)) hM
  have hQ : IsPGroup l (H ⧸ M) := hH.to_quotient M
  have hne : M ≠ ⊤ := hM.1
  obtain ⟨h0, hh0⟩ : ∃ h0 : H, h0 ∉ M := by
    by_contra hc
    push Not at hc
    exact hne (eq_top_iff.mpr fun x _ => hc x)
  have hQnt : Nontrivial (H ⧸ M) :=
    ⟨⟨(h0 : H ⧸ M), 1, fun e => hh0 ((QuotientGroup.eq_one_iff h0).mp e)⟩⟩
  have hdvd : l ∣ Nat.card (H ⧸ M) := by
    rcases hQ.card_eq_or_dvd with h | h
    · exact absurd h (Finite.one_lt_card_iff_nontrivial.mpr hQnt).ne'
    · exact h
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := H ⧸ M) l hdvd
  have hg1 : g ≠ 1 := by
    intro e; rw [e, orderOf_one] at hg; exact hl.one_lt.ne' hg.symm
  have htop : Subgroup.zpowers g = ⊤ := by
    have hc : (Subgroup.zpowers g).comap (QuotientGroup.mk' M) = ⊤ := by
      apply (hM.2 _ _)
      refine lt_of_le_of_ne ?_ ?_
      · intro x hx
        simp [Subgroup.mem_comap, (QuotientGroup.eq_one_iff x).mpr hx]
      · obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective M g
        intro e
        have : y ∈ (Subgroup.zpowers (QuotientGroup.mk' M y)).comap (QuotientGroup.mk' M) :=
          Subgroup.mem_zpowers _
        rw [← e] at this
        exact hg1 ((QuotientGroup.eq_one_iff y).mpr this)
    rw [eq_top_iff]
    intro q _
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective M q
    have : y ∈ (Subgroup.zpowers g).comap (QuotientGroup.mk' M) := by rw [hc]; trivial
    exact this
  have hcard : Nat.card (H ⧸ M) = l := by
    rw [← hg, ← Nat.card_zpowers, htop, Subgroup.card_top]
  haveI : IsCyclic (H ⧸ M) := isCyclic_of_prime_card hcard
  have hcard' : Nat.card (H ⧸ M) = Nat.card (Multiplicative (ZMod l)) := by
    rw [hcard, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  let e := mulEquivOfCyclicCardEq hcard'
  refine ⟨e.toMonoidHom.comp (QuotientGroup.mk' M), fun hf => hg1 ?_⟩
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective M g
  have h1 := DFunLike.congr_fun hf y
  simp only [MonoidHom.comp_apply, MonoidHom.one_apply, MulEquiv.coe_toMonoidHom] at h1
  exact (MulEquiv.map_eq_one_iff e).mp h1

end G
end PadicSections
