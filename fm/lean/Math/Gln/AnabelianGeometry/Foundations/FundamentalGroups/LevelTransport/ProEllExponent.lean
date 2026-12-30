import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelTransport.Reduction
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.CentralLifting.OpenNormalSubgroups

noncomputable section

namespace PadicSections
namespace G
namespace ProEllFixedByProfinitePower

theorem powFix {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] (l : ℕ) (hl : l.Prime) (y x : G) (a : ProfiniteInteger)
    (ha : ∀ k : ℕ, a.1 ⟨l ^ k, pow_pos hl.pos k⟩ = 1)
    (hy : ∀ N : Subgroup G, IsOpen (N : Set G) → ∃ e : ℕ, y ^ (l ^ e) ∈ N)
    (h : IsProfinitePow y a x) : x = y := by
  by_contra hne
  have hz : x⁻¹ * y ≠ 1 := by
    intro h1; apply hne; exact (inv_mul_eq_one.1 h1)
  obtain ⟨V, hVn, hVo, hzV⟩ := exists_open_normal_notMem_of_ne_one (x⁻¹ * y) hz
  have : Finite (G ⧸ V) := Subgroup.quotient_finite_of_isOpen V hVo
  have hn : 0 < V.index := Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite)
  obtain ⟨k, hk, hkV⟩ := h V ⟨hVo, hVn⟩ hn
  obtain ⟨e, he⟩ := hy V hVo
  set q : G ⧸ V := (QuotientGroup.mk y : G ⧸ V) with hq
  have h1 : orderOf q ∣ V.index := by
    rw [Subgroup.index]; exact orderOf_dvd_natCard q
  have h2 : orderOf q ∣ l ^ e := by
    apply orderOf_dvd_of_pow_eq_one
    rw [hq, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact he
  have h3 : Nat.gcd V.index (l ^ e) ∣ l ^ e := Nat.gcd_dvd_right _ _
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hl).1 h3
  have hjn : l ^ j ∣ V.index := by rw [← hj]; exact Nat.gcd_dvd_left _ _
  have hoj : orderOf q ∣ l ^ j := by rw [← hj]; exact Nat.dvd_gcd h1 h2
  have hcomp := a.2 ⟨l ^ j, pow_pos hl.pos j⟩ ⟨V.index, hn⟩ hjn
  rw [← hk, ha j] at hcomp
  have hk1 : ((k : ℕ) : ZMod (l ^ j)) = ((1 : ℕ) : ZMod (l ^ j)) := by
    have key : ∀ {n d : ℕ} (h : d ∣ n) (k : ℕ), (ZMod.castHom h (ZMod d)) (k : ZMod n) = (k : ZMod d) :=
      fun h k => map_natCast _ k
    rw [Nat.cast_one, ← key hjn k]; exact hcomp
  rw [ZMod.natCast_eq_natCast_iff] at hk1
  have hk2 : k ≡ 1 [MOD orderOf q] := Nat.ModEq.of_dvd hoj hk1
  have hqk : q ^ k = q ^ 1 := (pow_eq_pow_iff_modEq).2 hk2
  rw [pow_one, hq, ← QuotientGroup.mk_pow, QuotientGroup.eq] at hqk
  apply hzV
  have : x⁻¹ * y = (x⁻¹ * y ^ k) * ((y ^ k)⁻¹ * y) := by group
  rw [this]; exact mul_mem hkV hqk

end ProEllFixedByProfinitePower
end G
end PadicSections
