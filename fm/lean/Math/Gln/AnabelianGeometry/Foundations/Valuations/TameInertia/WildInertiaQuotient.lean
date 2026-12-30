import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.WildInertiaOrder

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

variable {K : Type} [Field K]

theorem valuation_mul_lt_self (w : ValuationSubring (HE.Cl K)) {x S : HE.Cl K} (hx : x ≠ 0)
    (hS : w.valuation S < 1) : w.valuation (x * S) < w.valuation x := by
  rw [map_mul]; simpa using mul_lt_mul_of_pos_left hS ((Valuation.pos_iff _).2 hx)

theorem mem_of_valuation_eq_one₂ (w : ValuationSubring (HE.Cl K)) {a : HE.Cl K} (ha : w.valuation a = 1) :
    a ∈ w := (w.valuation_le_one_iff a).1 ha.le

theorem valuation_pow_sub_pow_lt_one₃ (w : ValuationSubring (HE.Cl K)) {a b : HE.Cl K} (ha : a ∈ w) (hb : b ∈ w)
    (h : w.valuation (a - b) < 1) (k : ℕ) : w.valuation (a ^ k - b ^ k) < 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : a ^ (k+1) - b ^ (k+1) = a * (a ^ k - b ^ k) + (a - b) * b ^ k := by ring
    rw [e]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((w.valuation_le_one_iff _).2 ha)) ih
    · rw [map_mul, mul_comm]
      exact lt_of_le_of_lt
        (mul_le_of_le_one_left' ((w.valuation_le_one_iff _).2 (pow_mem hb k))) h

theorem valuation_apply_of_inertAt (w : ValuationSubring (HE.Cl K)) {i : HE.GK K} (hi : HE.InertAt i w)
    (y : HE.Cl K) : w.valuation (i y) = w.valuation y := valuation_galois_eq_of_stabilizes w i hi.1 y

theorem valuation_inertia_div_eq_one (w : ValuationSubring (HE.Cl K)) {i : HE.GK K} (hi : HE.InertAt i w)
    {y : HE.Cl K} (hy : y ≠ 0) : w.valuation (i y / y) = 1 := by
  rw [map_div₀, valuation_apply_of_inertAt w hi, div_self ((Valuation.ne_zero_iff _).2 hy)]

theorem valuation_inertia_div_sub_lt_one (w : ValuationSubring (HE.Cl K)) {i : HE.GK K} (hi : HE.InertAt i w)
    {y y' : HE.Cl K} (hy : y ≠ 0) (hy' : y' ≠ 0) (hv : w.valuation y = w.valuation y') :
    w.valuation (i y / y - i y' / y') < 1 := by
  obtain ⟨t, ht⟩ : ∃ t, t = y / y' := ⟨_, rfl⟩
  have ht0 : t ≠ 0 := ht ▸ div_ne_zero hy hy'
  have htv : w.valuation t = 1 := by
    rw [ht, map_div₀, hv, div_self ((Valuation.ne_zero_iff _).2 hy')]
  have hyt : y = t * y' := by rw [ht, div_mul_cancel₀ _ hy']
  have e : i y / y - i y' / y' = (i y' / y') * ((i t - t) / t) := by
    rw [hyt, map_mul]; field_simp
  rw [e, map_mul, valuation_inertia_div_eq_one w hi hy', one_mul, map_div₀, htv, div_one]
  exact hi.2 t (mem_of_valuation_eq_one₂ w htv)

theorem valuation_inertia_commutator_lt (w : ValuationSubring (HE.Cl K)) {i i' : HE.GK K} (hi : HE.InertAt i w)
    (hi' : HE.InertAt i' w) {x : HE.Cl K} (hx : x ≠ 0) :
    w.valuation ((i' * i) x - (i * i') x) < w.valuation x := by
  obtain ⟨u, hu⟩ : ∃ u, u = i x / x := ⟨_, rfl⟩
  obtain ⟨u', hu'⟩ : ∃ u', u' = i' x / x := ⟨_, rfl⟩
  have hux : i x = u * x := by rw [hu, div_mul_cancel₀ _ hx]
  have hux' : i' x = u' * x := by rw [hu', div_mul_cancel₀ _ hx]
  have hv : w.valuation u = 1 := hu ▸ valuation_inertia_div_eq_one w hi hx
  have hv' : w.valuation u' = 1 := hu' ▸ valuation_inertia_div_eq_one w hi' hx
  have e : (i' * i) x - (i * i') x = x * ((i' u - u) * u' - (i u' - u') * u) := by
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hux, hux', map_mul, map_mul, hux, hux']; ring
  rw [e]
  apply valuation_mul_lt_self w hx
  refine Valuation.map_sub_lt _ ?_ ?_
  · rw [map_mul, hv', mul_one]; exact hi'.2 u (mem_of_valuation_eq_one₂ w hv)
  · rw [map_mul, hv, mul_one]; exact hi.2 u' (mem_of_valuation_eq_one₂ w hv')

theorem valuation_inertia_pow_sub_conj_lt (w : ValuationSubring (HE.Cl K)) {gg i : HE.GK K} (q : ℕ)
    (hg1 : ∀ a, gg a ∈ w ↔ a ∈ w) (hg2 : ∀ a ∈ w, w.valuation (gg a - a ^ q) < 1)
    (hi : HE.InertAt i w) {x : HE.Cl K} (hx : x ≠ 0) :
    w.valuation ((i ^ q) x - (gg * i * gg⁻¹) x) < w.valuation x := by
  obtain ⟨z, hz⟩ : ∃ z, z = gg⁻¹ x := ⟨_, rfl⟩
  have hgz : gg z = x := by rw [hz, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  have hz0 : z ≠ 0 := by rintro rfl; rw [map_zero] at hgz; exact hx hgz.symm
  have hvz : w.valuation x = w.valuation z := by rw [← hgz]; exact valuation_galois_eq_of_stabilizes w gg hg1 z
  obtain ⟨u, hu⟩ : ∃ u, u = i z / z := ⟨_, rfl⟩
  obtain ⟨ux, hux⟩ : ∃ ux, ux = i x / x := ⟨_, rfl⟩
  have hv : w.valuation u = 1 := hu ▸ valuation_inertia_div_eq_one w hi hz0
  have hvx : w.valuation ux = 1 := hux ▸ valuation_inertia_div_eq_one w hi hx
  have hix : i x = ux * x := by rw [hux, div_mul_cancel₀ _ hx]
  have hiz : i z = u * z := by rw [hu, div_mul_cancel₀ _ hz0]
  have e1 : (gg * i * gg⁻¹) x = gg u * x := by
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← hz, hiz, map_mul, hgz]
  have hiu : i ux ∈ w := mem_of_valuation_eq_one₂ w (by rw [valuation_apply_of_inertAt w hi, hvx])
  have h4 : ∀ k : ℕ, w.valuation ((i ^ k) x - ux ^ k * x) < w.valuation x := by
    intro k; induction k with
    | zero =>
      simp only [pow_zero, AlgEquiv.one_apply, one_mul, sub_self, map_zero]
      exact (Valuation.pos_iff _).2 hx
    | succ k ih =>
      have e : (i ^ (k+1)) x - ux ^ (k+1) * x =
          i ((i ^ k) x - ux ^ k * x) + x * (ux * (i ux ^ k - ux ^ k)) := by
        rw [pow_succ', AlgEquiv.mul_apply, map_sub, map_mul, map_pow, hix]; ring
      rw [e]
      refine Valuation.map_add_lt _ ?_ ?_
      · rw [valuation_apply_of_inertAt w hi]; exact ih
      · apply valuation_mul_lt_self w hx
        rw [map_mul, hvx, one_mul]
        exact valuation_pow_sub_pow_lt_one₃ w hiu (mem_of_valuation_eq_one₂ w hvx) (hi.2 ux (mem_of_valuation_eq_one₂ w hvx)) k
  have hL := valuation_inertia_div_sub_lt_one w hi hx hz0 hvz
  rw [← hux, ← hu] at hL
  have e2 : (i ^ q) x - (gg * i * gg⁻¹) x =
      ((i ^ q) x - ux ^ q * x) + x * ((ux ^ q - u ^ q) + (u ^ q - gg u)) := by
    rw [e1]; ring
  rw [e2]
  refine Valuation.map_add_lt _ (h4 q) (valuation_mul_lt_self w hx (Valuation.map_add_lt _ ?_ ?_))
  · exact valuation_pow_sub_pow_lt_one₃ w (mem_of_valuation_eq_one₂ w hvx) (mem_of_valuation_eq_one₂ w hv) hL q
  · rw [Valuation.map_sub_swap]; exact hg2 u (mem_of_valuation_eq_one₂ w hv)

theorem wild_inv_mul_of_close (w : ValuationSubring (HE.Cl K)) {X Y : HE.GK K} (hX : ∀ a, X a ∈ w ↔ a ∈ w)
    (h : ∀ x, x ≠ 0 → w.valuation (Y x - X x) < w.valuation x) :
    ∀ y, y ≠ 0 → w.valuation ((X⁻¹ * Y) y - y) < w.valuation y := by
  have hXi : ∀ a, X⁻¹ a ∈ w ↔ a ∈ w := fun a => by
    rw [← hX (X⁻¹ a), ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  intro y hy
  have e : (X⁻¹ * Y) y - y = X⁻¹ (Y y - X y) := by
    rw [map_sub, AlgEquiv.mul_apply, ← AlgEquiv.mul_apply X⁻¹ X, inv_mul_cancel, AlgEquiv.one_apply]
  rw [e, valuation_galois_eq_of_stabilizes w _ hXi]; exact h y hy

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
