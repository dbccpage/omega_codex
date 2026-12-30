import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductPlaces.Membership

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField
namespace UltraproductCommonPole

open UltraproductMembership

theorem choose_ae {U : Ultrafilter ℕ} {α : ℕ → Type} [∀ i, Nonempty (α i)] (p : ∀ i, α i → Prop)
    (h : ∀ᶠ i in (U : Filter ℕ), ∃ a, p i a) : ∃ f : ∀ i, α i, ∀ᶠ i in (U : Filter ℕ), p i (f i) := by
  classical
  refine ⟨fun i => if h : ∃ a, p i a then h.choose else Classical.arbitrary _, ?_⟩
  filter_upwards [h] with i hi
  simp only [dif_pos hi]
  exact hi.choose_spec

theorem val_inv_lt_one {K : Type} [Field K] (W : ValuationSubring K) (x : K) (hx : x ∉ W) :
    W.valuation x⁻¹ < 1 := by
  have h1 : W.valuation x⁻¹ ≤ 1 :=
    (W.valuation_le_one_iff _).2 ((W.mem_or_inv_mem x).resolve_left hx)
  refine lt_of_le_of_ne h1 fun h => hx ?_
  have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ W.zero_mem)
  rw [← W.valuation_le_one_iff]
  have : W.valuation x * W.valuation x⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
  rw [h, mul_one] at this
  exact this.le

theorem val_pow_le {K : Type} [Field K] (W : ValuationSubring K) (x : K) (hx : W.valuation x ≤ 1)
    (n : ℕ) (hn : n ≠ 0) : W.valuation x ^ n ≤ W.valuation x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [pow_succ']
  exact mul_le_of_le_one_right' (pow_le_one' hx m)

variable {U : Ultrafilter ℕ} {k L : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)] {S : IntermediateField (UP U k) (UP U L)}

def RelNoPole (k L : ℕ → Type) [∀ i, Field (k i)] [∀ i, Field (L i)] [∀ i, Algebra (k i) (L i)] :
    Prop :=
  ∀ i (a b : L i) (N : ℕ), a ≠ 0 → b ≠ 0 → functionDegree₂ (k i) (L i) a ≤ N → functionDegree₂ (k i) (L i) b ≤ N →
    (∀ Q : B.HPlace (k i) (L i), ¬(a ∉ Q.1 ∧ b ∉ Q.1)) →
    ∃ c : ℕ × ℕ → k i, c (0, 0) ≠ 0 ∧
      ∑ p ∈ Finset.range (N + 2) ×ˢ Finset.range (N + 2),
        algebraMap (k i) (L i) (c p) * a⁻¹ ^ p.1 * b⁻¹ ^ p.2 = 0

theorem common_pole (hS : (S : Set (UP U L)) = BoundedDegreeClasses (k := k) U) (h4 : RelNoPole k L)
    (W : ValuationSubring S) (hK : ∀ c : UP U k, algebraMap (UP U k) S c ∈ W)
    (t y : S) (ht : t ∉ W) (hy : y ∉ W) {ft fy : ∀ i, L i}
    (hft : mk U ft = (t : UP U L)) (hfy : mk U fy = (y : UP U L)) :
    ∀ᶠ i in (U : Filter ℕ), ∃ Q : B.HPlace (k i) (L i), ft i ∉ Q.1 ∧ fy i ∉ Q.1 := by
  by_contra hc
  have hn := U.eventually_not.2 hc
  have ht0 : mk U ft ≠ 0 := by
    rw [hft]; intro h; apply ht; rw [ZeroMemClass.coe_eq_zero.1 h]; exact W.zero_mem
  have hy0 : mk U fy ≠ 0 := by
    rw [hfy]; intro h; apply hy; rw [ZeroMemClass.coe_eq_zero.1 h]; exact W.zero_mem
  obtain ⟨Nt, hNt⟩ := rep_bdd hS t hft
  obtain ⟨Ny, hNy⟩ := rep_bdd hS y hfy
  set N := max Nt Ny
  have hex : ∀ᶠ i in (U : Filter ℕ), ∃ c : ℕ × ℕ → k i, c (0, 0) ≠ 0 ∧
      ∑ p ∈ Finset.range (N + 2) ×ˢ Finset.range (N + 2),
        algebraMap (k i) (L i) (c p) * (ft i)⁻¹ ^ p.1 * (fy i)⁻¹ ^ p.2 = 0 := by
    filter_upwards [hn, (ne_zero_iff ft).1 ht0, (ne_zero_iff fy).1 hy0, hNt, hNy]
      with i h1 h2 h3 h5 h6
    exact h4 i (ft i) (fy i) N h2 h3 (h5.trans (le_max_left _ _)) (h6.trans (le_max_right _ _))
      (fun Q hQ => h1 ⟨Q, hQ⟩)
  obtain ⟨c, hc⟩ := choose_ae _ hex
  let C : ℕ × ℕ → UP U k := fun p => mk U (fun i => c i p)
  set s := Finset.range (N + 2) ×ˢ Finset.range (N + 2)
  let term : ℕ × ℕ → S := fun p => algebraMap (UP U k) S (C p) * t⁻¹ ^ p.1 * y⁻¹ ^ p.2
  have hterm : ∀ p, ((term p : S) : UP U L) =
      mk U (fun i => algebraMap (k i) (L i) (c i p) * (ft i)⁻¹ ^ p.1 * (fy i)⁻¹ ^ p.2) := by
    intro p
    simp only [term, IntermediateField.coe_mul, IntermediateField.coe_pow,
      IntermediateField.coe_inv]
    rw [show ((algebraMap (UP U k) S (C p) : S) : UP U L) =
      mk U (fun i => algebraMap (k i) (L i) (c i p)) from coe_algebraMap_mk _]
    rw [← hft, ← hfy, ← mk_inv, ← mk_inv, ← mk_pow, ← mk_pow, ← mk_mul, ← mk_mul]
    rfl
  have hsum : ∑ p ∈ s, term p = 0 := by
    apply (IntermediateField.val S).injective
    rw [map_sum, map_zero]
    change ∑ p ∈ s, ((term p : S) : UP U L) = 0
    simp only [hterm]
    rw [← map_sum, mk_eq_zero_iff]
    filter_upwards [hc] with i hi
    rw [Finset.sum_apply]
    exact hi.2
  have h0 : ((0 : ℕ), (0 : ℕ)) ∈ s := by simp [s]
  rw [← Finset.add_sum_erase s term h0] at hsum
  have hlt : W.valuation (∑ p ∈ s.erase (0, 0), term p) < 1 := by
    apply Valuation.map_sum_lt _ one_ne_zero
    intro p hp
    have hp0 : p ≠ (0, 0) := Finset.ne_of_mem_erase hp
    have hC : W.valuation (algebraMap (UP U k) S (C p)) ≤ 1 := (W.valuation_le_one_iff _).2 (hK _)
    have hti := val_inv_lt_one W t ht
    have hyi := val_inv_lt_one W y hy
    simp only [term, map_mul, map_pow]
    by_cases ha : p.1 = 0
    · have hb : p.2 ≠ 0 := by
        intro hb; exact hp0 (Prod.ext ha hb)
      calc _ ≤ W.valuation y⁻¹ ^ p.2 := by
            apply mul_le_of_le_one_left'
            exact mul_le_one' hC (pow_le_one' hti.le _)
        _ ≤ W.valuation y⁻¹ := val_pow_le W _ hyi.le _ hb
        _ < 1 := hyi
    · calc _ ≤ W.valuation (algebraMap (UP U k) S (C p)) * W.valuation t⁻¹ ^ p.1 :=
            mul_le_of_le_one_right' (pow_le_one' hyi.le _)
        _ ≤ W.valuation t⁻¹ ^ p.1 := mul_le_of_le_one_left' hC
        _ ≤ W.valuation t⁻¹ := val_pow_le W _ hti.le _ ha
        _ < 1 := hti
  have hC0 : C (0, 0) ≠ 0 := by
    show mk U (fun i => c i (0, 0)) ≠ 0
    rw [ne_zero_iff]
    filter_upwards [hc] with i hi
    exact hi.1
  have he : term (0, 0) = -∑ p ∈ s.erase (0, 0), term p := eq_neg_of_add_eq_zero_left hsum
  have h00 : term (0, 0) = algebraMap (UP U k) S (C (0, 0)) := by simp [term]
  have hv : W.valuation (algebraMap (UP U k) S (C (0, 0))) < 1 := by
    rw [← h00, he, Valuation.map_neg]; exact hlt
  have hinv : W.valuation (algebraMap (UP U k) S (C (0, 0))⁻¹) ≤ 1 := (W.valuation_le_one_iff _).2 (hK _)
  have hne : algebraMap (UP U k) S (C (0, 0)) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (UP U k) S).injective).2 hC0
  have hprod : W.valuation (algebraMap (UP U k) S (C (0, 0))) *
      W.valuation (algebraMap (UP U k) S (C (0, 0))⁻¹) = 1 := by
    rw [← map_mul, map_inv₀, mul_inv_cancel₀ hne, map_one]
  have := lt_of_le_of_lt (mul_le_of_le_one_right' hinv) hv
  rw [hprod] at this
  exact lt_irrefl _ this

end UltraproductCommonPole
end UltralimitFunctionField
end G
end PadicSections
