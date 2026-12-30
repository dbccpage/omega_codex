import Gln.AnabelianGeometry.Foundations.FreeProPGroup.FrattiniGeneration
import Gln.ForMathlib.Compatibility.MemLp

namespace PadicSections
namespace U

open Subgroup

theorem FreeGenBurnside.finite_char (p : ℕ) [hp : Fact p.Prime] (G : Type) [Group G] [Finite G]
    (hG : IsPGroup p G) (H : Subgroup G) (hH : H ≠ ⊤) :
    ∃ χ : G →* Multiplicative (ZMod p), (∀ h ∈ H, χ h = 1) ∧ ∃ g, χ g ≠ 1 := by
  obtain ⟨M, hMc, hHM⟩ := (eq_top_or_exists_le_coatom H).resolve_left hH
  have : Group.IsNilpotent G := hG.isNilpotent
  have hMn : M.Normal :=
    ((Group.isNilpotent_of_finite_tfae (G := G)).out 1 3 rfl rfl).mp ‹_› M hMc
  have hQp : IsPGroup p (G ⧸ M) := hG.to_quotient M
  have hMtop : M ≠ ⊤ := hMc.1
  obtain ⟨g0, hg0⟩ : ∃ g, g ∉ M := by
    by_contra h
    push Not at h
    exact hMtop (eq_top_iff.mpr fun g _ => h g)
  have : Nontrivial (G ⧸ M) :=
    ⟨⟨(g0 : G ⧸ M), 1, fun h => hg0 ((QuotientGroup.eq_one_iff g0).mp h)⟩⟩
  obtain ⟨n, hn, hcard⟩ := hQp.nontrivial_iff_card.mp inferInstance
  have hdvd : p ∣ Nat.card (G ⧸ M) := by
    rw [hcard]; exact dvd_pow_self p (Nat.pos_iff_ne_zero.mp hn)
  obtain ⟨q, hq⟩ := exists_prime_orderOf_dvd_card' p hdvd
  have hZ : zpowers q = ⊤ := by
    have hq1 : q ≠ 1 := by
      intro h; rw [h, orderOf_one] at hq; exact hp.out.one_lt.ne' hq.symm
    have hle : M ≤ (zpowers q).comap (QuotientGroup.mk' M) := by
      intro m hm
      simp only [mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff m).mpr hm]
      exact one_mem _
    rcases hMc.le_iff.mp hle with h | h
    · refine eq_top_iff.mpr fun y _ => ?_
      obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective y
      have hr : r ∈ (zpowers q).comap (QuotientGroup.mk' M) := h ▸ mem_top r
      simpa using hr
    · exfalso
      obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective q
      have : r ∈ (zpowers (r : G ⧸ M)).comap (QuotientGroup.mk' M) := by
        simp [mem_zpowers]
      rw [h] at this
      exact hq1 ((QuotientGroup.eq_one_iff r).mpr this)
  have hQcard : Nat.card (G ⧸ M) = p := by
    rw [← hq, ← Nat.card_zpowers, hZ, Subgroup.card_top]
  have hZp : Nat.card (Multiplicative (ZMod p)) = p := by simp
  let e := mulEquivOfPrimeCardEq hQcard hZp
  refine ⟨e.toMonoidHom.comp (QuotientGroup.mk' M), fun h hh => ?_, g0, fun h => ?_⟩
  · simp [(QuotientGroup.eq_one_iff h).mpr (hHM hh)]
  · apply hg0
    have : (g0 : G ⧸ M) = 1 := by
      apply e.injective; simpa using h
    exact (QuotientGroup.eq_one_iff g0).mp this

end U
end PadicSections
