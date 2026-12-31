import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PolarDivisors.FundamentalEquality

noncomputable section

open Classical

namespace PadicSections.G.RamificationComap

open PadicSections.B PadicSections.V

theorem vle_iff {L : Type} [Field L] (V : ValuationSubring L) (x y : L) :
    V.valuation x ≤ V.valuation y ↔ (y = 0 → x = 0) ∧ (y ≠ 0 → x / y ∈ V) := by
  by_cases hy : y = 0
  · subst hy
    simp only [map_zero, le_zero_iff, Valuation.zero_iff, forall_const, ne_eq, not_true_eq_false,
      IsEmpty.forall_iff, and_true]
  · have hv : V.valuation y ≠ 0 := by rwa [Ne, Valuation.zero_iff]
    simp only [hy, IsEmpty.forall_iff, ne_eq, not_false_eq_true, forall_const, true_and]
    rw [← V.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.mpr hv)]

theorem vle_comap {L : Type} [Field L] (φ : L ≃+* L) (V : ValuationSubring L) (x y : L) :
    (V.comap φ.toRingHom).valuation x ≤ (V.comap φ.toRingHom).valuation y ↔
      V.valuation (φ x) ≤ V.valuation (φ y) := by
  rw [vle_iff, vle_iff]
  simp only [ValuationSubring.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, map_div₀,
    ne_eq, map_eq_zero_iff φ φ.injective]

theorem veq_comap {L : Type} [Field L] (φ : L ≃+* L) (V : ValuationSubring L) (x y : L) :
    (V.comap φ.toRingHom).valuation x = (V.comap φ.toRingHom).valuation y ↔
      V.valuation (φ x) = V.valuation (φ y) := by
  rw [le_antisymm_iff, le_antisymm_iff, vle_comap, vle_comap]

theorem vlt_comap {L : Type} [Field L] (φ : L ≃+* L) (V : ValuationSubring L) (x y : L) :
    (V.comap φ.toRingHom).valuation x < (V.comap φ.toRingHom).valuation y ↔
      V.valuation (φ x) < V.valuation (φ y) := by
  rw [← not_le, ← not_le, vle_comap]

variable {k F N : Type} [Field k] [Field F] [Field N] [Algebra k F] [Algebra k N] [Algebra F N]
  [IsScalarTower k F N]

def mkP (q : HPlace k F) (U : ValuationSubring N) (hU : U.comap (algebraMap F N) = q.1) :
    HPlace k N :=
  ⟨U, fun c => by
      have h := q.2.1 c
      rw [← hU, ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply] at h
      exact h,
    fun htop => q.2.2 (by
      rw [← hU, htop]; ext x; simp)⟩

theorem unif_comap (φ : N ≃+* N) (V : HPlace k N) (V' : HPlace k N)
    (hV' : V'.1 = V.1.comap φ.toRingHom) (t : N) : IsUnif V' t ↔ IsUnif V (φ t) := by
  obtain ⟨V', h1⟩ := V'
  simp only at hV'
  subst hV'
  unfold IsUnif
  simp only
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun a ha => ?_⟩
    · have := (vlt_comap φ V.1 t 1).1 (by rw [map_one]; exact h1)
      rwa [map_one, map_one] at this
    · have ha' := (vlt_comap φ V.1 (φ.symm a) 1).2
        (by rw [RingEquiv.apply_symm_apply, map_one, map_one]; exact ha)
      have := (vle_comap φ V.1 (φ.symm a) t).1 (h2 _ (by rwa [map_one] at ha'))
      rwa [RingEquiv.apply_symm_apply] at this
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun a ha => ?_⟩
    · have := (vlt_comap φ V.1 t 1).2 (by rw [map_one, map_one]; exact h1)
      rwa [map_one] at this
    · have ha' : V.1.valuation (φ a) < 1 := by
        have := (vlt_comap φ V.1 a 1).1 (by rw [map_one]; exact ha)
        rwa [map_one, map_one] at this
      exact (vle_comap φ V.1 a t).2 (h2 _ ha')

omit [IsScalarTower k F N] in
theorem ram_comap (g : N ≃ₐ[F] N) (q : HPlace k F) (V V' : HPlace k N)
    (hV' : V'.1 = V.1.comap (g : N ≃+* N).toRingHom) (e : ℕ) (h : LiesOverWithRamificationIndex V q e) :
    LiesOverWithRamificationIndex V' q e := by
  refine ⟨?_, fun t t' ht ht' => ?_⟩
  · unfold PlaceLiesOver₅
    rw [hV', ← h.1]
    ext x
    simp only [ValuationSubring.mem_comap]
    simp
  · have hu := (unif_comap (g : N ≃+* N) V V' hV' t').1 ht'
    have h2 := h.2 t _ ht hu
    rw [← map_pow] at h2 ⊢
    obtain ⟨V'', _⟩ := V'
    simp only at hV' ⊢
    subst hV'
    rw [veq_comap]
    simpa using h2

end PadicSections.G.RamificationComap
