import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.TeichmullerRoots.DifferenceDivides

noncomputable section

namespace PadicSections
namespace G
namespace TeichmullerDistinctResidues

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel GeoOfTrD GeoOfTrT TeichmullerDifferenceDivides Classical

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]

local notation "𝕂" => PadicAlgCl p

theorem p_zero (om : TeichmullerMapData k p) (Q κ : ℕ) : ((p : ℕ) : WittLevelRing om Q κ) ^ κ = 0 := by
  have e : ((p : ℕ) : WittLevelRing om Q κ) = Ideal.Quotient.mk _ ((p : ℕ) : ConstructionWittRing om Q) := (map_natCast _ p).symm
  rw [e, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_singleton _)

theorem unit_N (om : TeichmullerMapData k p) (Q κ N : ℕ) (hN : Nat.Coprime N p) :
    IsUnit ((N : ℕ) : WittLevelRing om Q κ) := by
  have hc : Nat.Coprime N (p ^ κ) := Nat.Coprime.pow_right _ hN
  have hg := Nat.gcd_eq_gcd_ab N (p ^ κ)
  rw [hc.gcd_eq_one] at hg
  have h := congrArg (Int.cast : ℤ → WittLevelRing om Q κ) hg
  push_cast at h
  rw [p_zero, zero_mul, add_zero] at h
  exact ⟨⟨_, _, h.symm, (mul_comm _ _).trans h.symm⟩, rfl⟩

theorem isUnit_tQ (om : TeichmullerMapData k p) {Q : ℕ} (hQ : 1 < Q) {x : AlgebraicClosure k}
    (hx : x ∈ Hzk.TeichmullerPowerSums.NonzeroFrobeniusFixedRoots k Q) : IsUnit (tQ om Q x) := by
  have h1 : tQ om Q x * tQ om Q x ^ (Q - 1 - 1) = 1 := by
    apply Subtype.ext
    show ((tQ om Q x : ConstructionWittRing om Q) : 𝕂) * ((tQ om Q x : ConstructionWittRing om Q) : 𝕂) ^ (Q - 1 - 1) = 1
    rw [coe_tQ_eq_teichmullerMap om hQ hx, ← pow_succ', Nat.sub_add_cancel (by omega), ← Hzk.TeichmullerPowerSums.teichmuller_pow,
      Hzk.TeichmullerPowerSums.pow_sub_one_eq_one_of_mem_frobeniusFixedRoots hQ hx, Hzk.TeichmullerPowerSums.teichmuller_one₂]
  exact ⟨⟨_, _, h1, (mul_comm _ _).trans h1⟩, rfl⟩

theorem coprime_N {Q : ℕ} (hQ : 1 < Q) (hpQ : p ∣ Q) : Nat.Coprime (Q - 1) p := by
  apply Nat.Coprime.symm
  rw [Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)]
  intro h
  have h2 : p ∣ Q - (Q - 1) := Nat.dvd_sub hpQ h
  rw [show Q - (Q - 1) = 1 by omega] at h2
  exact (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.mp h2)

theorem unit_sub (om : TeichmullerMapData k p) [CharP k p] {Q : ℕ} (hQ : 1 < Q) (hpQ : p ∣ Q) (κ : ℕ)
    {x y : AlgebraicClosure k} (hx : x ∈ Hzk.TeichmullerPowerSums.NonzeroFrobeniusFixedRoots k Q) (hy : y ∈ Hzk.TeichmullerPowerSums.NonzeroFrobeniusFixedRoots k Q)
    (hxy : x ≠ y) :
    IsUnit ((Ideal.Quotient.mk _ (tQ om Q x) : WittLevelRing om Q κ) - Ideal.Quotient.mk _ (tQ om Q y)) := by
  obtain ⟨c, hc, he⟩ := dvd_N om hQ hpQ hx hy hxy
  have hW : (tQ om Q x - tQ om Q y) * ⟨c, hc⟩ =
      ((Q - 1 : ℕ) : ConstructionWittRing om Q) * tQ om Q x ^ (Q - 1 - 1) := by
    apply Subtype.ext
    show (((tQ om Q x : ConstructionWittRing om Q) : 𝕂) - ((tQ om Q y : ConstructionWittRing om Q) : 𝕂)) * c =
      ((Q - 1 : ℕ) : 𝕂) * ((tQ om Q x : ConstructionWittRing om Q) : 𝕂) ^ (Q - 1 - 1)
    rw [coe_tQ_eq_teichmullerMap om hQ hx, coe_tQ_eq_teichmullerMap om hQ hy]
    exact he
  have hR := congrArg (fun w => (Ideal.Quotient.mk _ w : WittLevelRing om Q κ)) hW
  simp only [map_mul, map_sub, map_pow, map_natCast] at hR
  refine isUnit_of_mul_isUnit_left (y := (Ideal.Quotient.mk _ ⟨c, hc⟩ : WittLevelRing om Q κ)) ?_
  rw [hR]
  exact (unit_N om Q κ _ (coprime_N hQ hpQ)).mul (((isUnit_tQ om hQ hx).map _).pow _)

theorem norm_p_lt : ‖((p : ℕ) : 𝕂)‖ < 1 := by
  have e : ((p : ℕ) : 𝕂) = (((p : ℕ) : ℚ_[p]) : 𝕂) := by simp
  rw [e, PadicAlgCl.norm_extends, Padic.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

theorem ne_of_ne (om : TeichmullerMapData k p) [CharP k p] {Q : ℕ} (hQ : 1 < Q) (hpQ : p ∣ Q) {κ : ℕ}
    (hκ : 1 ≤ κ) {x y : AlgebraicClosure k} (hx : x ∈ Hzk.TeichmullerPowerSums.NonzeroFrobeniusFixedRoots k Q)
    (hy : y ∈ Hzk.TeichmullerPowerSums.NonzeroFrobeniusFixedRoots k Q) (hxy : x ≠ y) :
    (Ideal.Quotient.mk _ (tQ om Q x) : WittLevelRing om Q κ) ≠ Ideal.Quotient.mk _ (tQ om Q y) := by
  intro h
  have hu := unit_sub om hQ hpQ κ hx hy hxy
  rw [h, sub_self] at hu
  obtain ⟨u, hu0⟩ := hu
  have h10 : (1 : WittLevelRing om Q κ) = 0 := by rw [← u.mul_inv, hu0, zero_mul]
  rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton'] at h10
  obtain ⟨w, hw⟩ := h10
  have hc : (w : 𝕂) * ((p : ℕ) : 𝕂) ^ κ = 1 := by
    have := congrArg Subtype.val hw
    push_cast at this
    exact this
  have hn := congrArg norm hc
  rw [norm_mul, norm_pow, norm_one] at hn
  have hw1 : ‖(w : 𝕂)‖ ≤ 1 := WittIntegralReciprocalRoots.wittVectorsIntegral_holds p k om Q _ w.2
  have hp1 : ‖((p : ℕ) : 𝕂)‖ ^ κ < 1 := pow_lt_one₀ (norm_nonneg _) norm_p_lt (by omega)
  have := mul_le_mul_of_nonneg_right hw1 (pow_nonneg (norm_nonneg ((p : ℕ) : 𝕂)) κ)
  linarith

end TeichmullerDistinctResidues
end G
end PadicSections
