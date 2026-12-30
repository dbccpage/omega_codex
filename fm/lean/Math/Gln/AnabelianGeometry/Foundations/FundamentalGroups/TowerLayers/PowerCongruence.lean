import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.KummerLayer
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerLayers.ValuationTransport

noncomputable section

namespace PadicSections
namespace G

open B

theorem valuation_le_iff_of_ringEquiv {K : Type} [Field K] (W W' : ValuationSubring K) (e : K ≃+* K)
    (he : ∀ x, x ∈ W' ↔ e x ∈ W) (a b : K) :
    W'.valuation a ≤ W'.valuation b ↔ W.valuation (e a) ≤ W.valuation (e b) := by
  rw [W'.valuation_le_iff, W.valuation_le_iff]
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨⟨e r, (he r).1 r.2⟩, by rw [← hr, map_mul]⟩
  · rintro ⟨r, hr⟩
    refine ⟨⟨e.symm r, (he _).2 (by simpa using r.2)⟩, ?_⟩
    apply e.injective
    simp [map_mul, hr]

theorem isUniformizer_map_ringEquiv {K F : Type} [Field K] [Field F] [Algebra K F] (V : HPlace K F) (e : F ≃+* F)
    (he : ∀ x, x ∈ V.1 ↔ e x ∈ V.1) (t : F) (ht : IsUnif V t) : IsUnif V (e t) := by
  refine ⟨(valuation_eq_one_lt_one_iff_of_ringEquiv V.1 V.1 e he t).2.1 ht.1, fun a ha => ?_⟩
  have h1 : V.1.valuation (e.symm a) < 1 :=
    (valuation_eq_one_lt_one_iff_of_ringEquiv V.1 V.1 e he _).2.2 (by simpa using ha)
  have := (valuation_le_iff_of_ringEquiv V.1 V.1 e he _ _).1 (ht.2 _ h1)
  simpa using this

def restrictRingEquivBase {L T : Type} [Field L] [Field T] [Algebra L T] (ph : T ≃+* T)
    (h1 : ∀ y : L, ∃ y' : L, ph (algebraMap L T y) = algebraMap L T y')
    (h2 : ∀ y : L, ∃ y' : L, ph.symm (algebraMap L T y) = algebraMap L T y') : L ≃+* L where
  toFun x := (h1 x).choose
  invFun x := (h2 x).choose
  left_inv x := by
    apply (algebraMap L T).injective
    rw [← (h2 _).choose_spec, ← (h1 x).choose_spec, RingEquiv.symm_apply_apply]
  right_inv x := by
    apply (algebraMap L T).injective
    rw [← (h1 _).choose_spec, ← (h2 x).choose_spec, RingEquiv.apply_symm_apply]
  map_mul' x y := by
    apply (algebraMap L T).injective
    rw [← (h1 _).choose_spec, map_mul, map_mul, map_mul, ← (h1 x).choose_spec, ← (h1 y).choose_spec]
  map_add' x y := by
    apply (algebraMap L T).injective
    rw [← (h1 _).choose_spec, map_add, map_add, map_add, ← (h1 x).choose_spec, ← (h1 y).choose_spec]

theorem restrictRingEquivBase_spec {L T : Type} [Field L] [Field T] [Algebra L T] (ph : T ≃+* T)
    (h1 : ∀ y : L, ∃ y' : L, ph (algebraMap L T y) = algebraMap L T y')
    (h2 : ∀ y : L, ∃ y' : L, ph.symm (algebraMap L T y) = algebraMap L T y') (x : L) :
    algebraMap L T (restrictRingEquivBase ph h1 h2 x) = ph (algebraMap L T x) :=
  ((h1 x).choose_spec).symm

theorem valuation_pow_apply_div_sub_lt_one {R K : Type} [CommRing R] [Field K] [Algebra R K] (W : ValuationSubring K)
    (σ : K ≃ₐ[R] K) (c : K) (hc0 : c ≠ 0) (hc : c ∈ W) (hci : c⁻¹ ∈ W) (m : ℤ) (P : K → Prop)
    (hP : ∀ y, P y → P (σ y)) (hP0 : ∀ y, P y → y ≠ 0)
    (h1 : ∀ y, P y → W.valuation (σ y / y - c ^ m) < 1) :
    ∀ (n : ℕ) (y : K), P y → W.valuation ((σ ^ n) y / y - (c ^ n) ^ m) < 1 := by
  have hvc : W.valuation c = 1 := (valuation_eq_one_iff_mem_inv_mem W c).2 ⟨hc0, hc, hci⟩
  intro n
  induction n with
  | zero => intro y hy; simp [div_self (hP0 y hy)]
  | succ n ih =>
    intro y hy
    have hy0 := hP0 y hy
    have hsy0 := hP0 _ (hP y hy)
    have e1 : (σ ^ (n + 1)) y / y = ((σ ^ n) (σ y) / σ y) * (σ y / y) := by
      rw [pow_succ, AlgEquiv.mul_apply]; field_simp
    have e2 : (c ^ (n + 1)) ^ m = (c ^ n) ^ m * c ^ m := by rw [pow_succ, mul_zpow]
    have hA := ih (σ y) (hP y hy)
    have hC := h1 y hy
    have hB : W.valuation ((c ^ n) ^ m) = 1 := by rw [map_zpow₀, map_pow, hvc, one_pow, one_zpow]
    have hD : W.valuation (c ^ m) = 1 := by rw [map_zpow₀, hvc, one_zpow]
    rw [e1, e2]
    have ee : (σ ^ n) (σ y) / σ y * (σ y / y) - (c ^ n) ^ m * c ^ m =
        (σ ^ n) (σ y) / σ y * (σ y / y - c ^ m) + ((σ ^ n) (σ y) / σ y - (c ^ n) ^ m) * c ^ m := by
      ring
    rw [ee]
    have hAle : W.valuation ((σ ^ n) (σ y) / σ y) ≤ 1 := by
      have : (σ ^ n) (σ y) / σ y = ((σ ^ n) (σ y) / σ y - (c ^ n) ^ m) + (c ^ n) ^ m := by ring
      rw [this]
      exact Valuation.map_add_le _ hA.le hB.le
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' hAle) hC
    · rw [map_mul, hD, mul_one]
      exact hA

end G
end PadicSections

end
