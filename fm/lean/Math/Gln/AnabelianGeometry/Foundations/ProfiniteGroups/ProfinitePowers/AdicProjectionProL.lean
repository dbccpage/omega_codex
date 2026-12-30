import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProfinitePowers.AdicProjection

noncomputable section

namespace PadicSections
namespace G
namespace ProjectionProL

open ProfiniteLAdicProjector

variable {G : Type} [Group G] [TopologicalSpace G]

theorem proj_fix (l : ℕ) (hl : l.Prime) (g : G)
    (hg : ∀ N : Subgroup G, IsOpenNormalSubgroup N → ∃ j : ℕ, g ^ (l ^ j) ∈ N) : IsProfinitePow g (proj l hl) g := by
  intro N hN hi
  have := hN.2
  obtain ⟨j, hj⟩ := hg N hN
  refine ⟨pN l N.index, rfl, ?_⟩
  have hn : N.index ≠ 0 := hi.ne'
  set q : G ⧸ N := QuotientGroup.mk g
  have h1 : q ^ (l ^ j) = 1 := by
    show (QuotientGroup.mk (g ^ (l ^ j)) : G ⧸ N) = 1
    exact (QuotientGroup.eq_one_iff _).mpr hj
  have h2 : q ^ N.index = 1 := by
    show (QuotientGroup.mk (g ^ N.index) : G ⧸ N) = 1
    exact (QuotientGroup.eq_one_iff _).mpr (N.pow_index_mem g)
  obtain ⟨i, -, hi'⟩ := (Nat.dvd_prime_pow hl).mp (orderOf_dvd_of_pow_eq_one h1)
  have hdn : l ^ i ∣ N.index := hi' ▸ orderOf_dvd_of_pow_eq_one h2
  have hdq : orderOf q ∣ ordProj[l] N.index := by
    rw [hi']
    apply pow_dvd_pow
    exact (hl.pow_dvd_iff_le_factorization hn).mp hdn
  have hm : pN l N.index ≡ 1 [MOD orderOf q] := (pN_modEq_one_ordProj l hl N.index hn).of_dvd hdq
  have hq : q ^ pN l N.index = q := by
    rw [← pow_mod_orderOf, hm, pow_mod_orderOf, pow_one]
  have : (QuotientGroup.mk g : G ⧸ N) = QuotientGroup.mk (g ^ pN l N.index) := by
    rw [QuotientGroup.mk_pow]; exact hq.symm
  exact QuotientGroup.eq.mp this

theorem adicProjection_isProL [IsTopologicalGroup G] [CompactSpace G] (l : ℕ) (hl : l.Prime) (x y : G)
    (h : IsProfinitePow x (proj l hl) y) :
    ∀ U : Subgroup G, IsOpen (U : Set G) → ∃ j : ℕ, y ^ (l ^ j) ∈ U := by
  intro U hU
  have : Finite (G ⧸ U) := Subgroup.quotient_finite_of_isOpen U hU
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  set N := U.normalCore
  have hNc : IsClosed (N : Set G) := U.normalCore_isClosed (Subgroup.isClosed_of_isOpen U hU)
  have hNo : IsOpen (N : Set G) := N.isOpen_of_isClosed_of_finiteIndex hNc
  have hn : N.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  obtain ⟨k, hk, hyk⟩ := h N ⟨hNo, inferInstance⟩ (Nat.pos_of_ne_zero hn)
  refine ⟨N.index.factorization l, U.normalCore_le ?_⟩
  have hk2 : (k : ZMod N.index) = ((pN l N.index : ℕ) : ZMod N.index) := hk
  have hk' : k ≡ pN l N.index [MOD N.index] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hk2
  have hc : ordCompl[l] N.index ∣ k :=
    (Nat.modEq_zero_iff_dvd.mp ((hk'.of_dvd (Nat.ordCompl_dvd N.index l)).trans
      (Nat.modEq_zero_iff_dvd.mpr (ordCompl_dvd_pN l N.index hl))))
  have hdiv : N.index ∣ k * l ^ N.index.factorization l := by
    conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self N.index l]
    rw [mul_comm]
    exact mul_dvd_mul hc dvd_rfl
  have e1 : (QuotientGroup.mk y : G ⧸ N) = QuotientGroup.mk (x ^ k) := QuotientGroup.eq.mpr hyk
  have e2 : (QuotientGroup.mk (y ^ (l ^ N.index.factorization l)) : G ⧸ N) = 1 := by
    rw [QuotientGroup.mk_pow, e1, ← QuotientGroup.mk_pow, ← pow_mul]
    obtain ⟨t, ht⟩ := hdiv
    rw [ht, pow_mul, QuotientGroup.mk_pow, (QuotientGroup.eq_one_iff _).mpr (N.pow_index_mem x),
      one_pow]
  exact (QuotientGroup.eq_one_iff _).mp e2

end ProjectionProL
end G
end PadicSections
