import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InducedCharacter.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.Powers
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.AutomorphismGroupCompact

noncomputable section

namespace PadicSections
namespace G

theorem isProfinitePow_ofNat₂ {X : Type} [Group X] [TopologicalSpace X] (y : X) (n : ℕ) :
    IsProfinitePow y (ProfiniteInteger.ofNat n) (y ^ n) := by
  intro N _ _
  exact ⟨n, rfl, by simp [N.one_mem]⟩

theorem mem_of_pow_prime_pow_mem_of_card_quotient_lt {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [CompactSpace X] (N : Subgroup X) [N.Normal] (hN : IsOpen (N : Set X)) {r : ℕ} (hr : r.Prime)
    (hc : Nat.card (X ⧸ N) < r) (x : X) (k : ℕ) (hk : x ^ (r ^ k) ∈ N) : x ∈ N := by
  have := Subgroup.quotient_finite_of_isOpen N hN
  have h1 : (QuotientGroup.mk x : X ⧸ N) ^ (r ^ k) = 1 := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hk
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hr).1 (orderOf_dvd_of_pow_eq_one h1)
  have hd : orderOf (QuotientGroup.mk x : X ⧸ N) ∣ Nat.card (X ⧸ N) := orderOf_dvd_natCard _
  have hpos : 0 < Nat.card (X ⧸ N) := Nat.card_pos
  have hle := Nat.le_of_dvd hpos hd
  rw [hj] at hle
  have hj0 : j = 0 := by
    by_contra h0
    have : r ≤ r ^ j := Nat.le_self_pow h0 r
    omega
  rw [hj0, pow_zero, orderOf_eq_one_iff, QuotientGroup.eq_one_iff] at hj
  exact hj

theorem partnersMemSmallIndex_of (hC1 : LevelZeroCyclicClassLocallyConstant) : PartnersMemSmallIndex := by
  intro hR1 p l _ hl hpl ka K _ _ _ _ _ hF D hD io ch hO m t ht htk e1 he1 r hr N _ hN hcard y x hy hyx
  have hc1 := hC1 hR1 p l hl hpl ka K hF D hD io ch hO m t ht htk e1 he1
  have hpow := levelZeroProfinitePowStable_holds p l hl hpl ka K hF D hD io ch hO m t ht htk e1 he1
  obtain ⟨N'', hN''o, hN''⟩ := hc1 N hN
  obtain ⟨k, hk⟩ := hy N'' hN''o
  have h11 : ((1 : (D.Km m).fixingSubgroup), (1 : HE.RatFuncZModGaloisGroup p)) ∈ levelZeroPartners D e1 t m := by
    refine hpow y x 1 1 ProfiniteInteger.zero hyx ?_ ?_ <;>
    · intro M hM hi
      refine ⟨M.index, ?_, ?_⟩
      · simp [ProfiniteInteger.zero, ProfiniteInteger.ofNat] <;> rfl
      · haveI := hM.2
        simpa using Subgroup.pow_index_mem M _
  have h2 := hpow y x _ _ (ProfiniteInteger.ofNat (r ^ k)) hyx (isProfinitePow_ofNat₂ y _) (isProfinitePow_ofNat₂ x _)
  obtain ⟨c, hc⟩ := hN'' 1 (y ^ (r ^ k)) 1 (x ^ (r ^ k)) (by simpa using hk) h11 h2
  rw [QuotientGroup.mk_one, Subgroup.zpowers_one_eq_bot, Subgroup.map_bot,
    Subgroup.zpowers_eq_bot] at hc
  have : CompactSpace (HE.RatFuncZModGaloisGroup p) := absoluteGaloisCompact_holds _
  exact mem_of_pow_prime_pow_mem_of_card_quotient_lt N hN hr hcard x k ((QuotientGroup.eq_one_iff _).mp hc)

end G
end PadicSections

end
