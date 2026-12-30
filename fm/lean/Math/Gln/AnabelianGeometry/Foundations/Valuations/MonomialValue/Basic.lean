import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.Models.ValuationRings
import Gln.AnabelianGeometry.Foundations.Valuations.SupremumNorm.FiniteOverTranscendental
noncomputable section
open Classical IntermediateField Polynomial
namespace PadicSections.G.LocalCurveModels

section LuA
variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

def HasMonomialValue (Ω : Type) {F : Type} [Field Ω] [Field F] [Algebra Ω F] (V : ValuationSubring F) (u x : F) : Prop :=
  ∃ c : Ω, c ≠ 0 ∧ ∃ j : ℤ, V.valuation x = V.valuation (algebraMap Ω F c * u ^ j)

variable {V : ValuationSubring F} {u : F}

theorem hasMonomialValue_congr {x y : F} (h : V.valuation x = V.valuation y)
    (hy : HasMonomialValue Ω V u y) : HasMonomialValue Ω V u x := by
  obtain ⟨c, hc, j, hj⟩ := hy
  exact ⟨c, hc, j, h.trans hj⟩

theorem hasMonomialValue_const {c : Ω} (hc : c ≠ 0) : HasMonomialValue Ω V u (algebraMap Ω F c) :=
  ⟨c, hc, 0, by simp⟩

theorem hasMonomialValue_mul (hu : u ≠ 0) {x y : F} (hx : HasMonomialValue Ω V u x)
    (hy : HasMonomialValue Ω V u y) : HasMonomialValue Ω V u (x * y) := by
  obtain ⟨c, hc, j, hj⟩ := hx
  obtain ⟨d, hd, k, hk⟩ := hy
  refine ⟨c * d, mul_ne_zero hc hd, j + k, ?_⟩
  rw [map_mul, hj, hk, ← map_mul, map_mul (algebraMap Ω F), zpow_add₀ hu]
  congr 1
  ring

theorem hasMonomialValue_inv {x : F} (hx : HasMonomialValue Ω V u x) : HasMonomialValue Ω V u x⁻¹ := by
  obtain ⟨c, hc, j, hj⟩ := hx
  refine ⟨c⁻¹, inv_ne_zero hc, -j, ?_⟩
  rw [map_inv₀, hj, ← map_inv₀, map_inv₀ (algebraMap Ω F), zpow_neg, mul_inv]

theorem hasMonomialValue_pow (hu : u ≠ 0) {x : F} (hx : HasMonomialValue Ω V u x) (n : ℕ) :
    HasMonomialValue Ω V u (x ^ n) := by
  induction n with
  | zero => exact ⟨1, one_ne_zero, 0, by simp⟩
  | succ n ih =>
    rw [pow_succ]
    exact hasMonomialValue_mul hu ih hx

theorem sub_algebraMap_ne_zero_of_transcendental₃ {t : F} (ht : Transcendental Ω t) (a : Ω) : t - algebraMap Ω F a ≠ 0 := by
  intro h
  apply ht
  rw [sub_eq_zero.mp h]
  exact isAlgebraic_algebraMap a

theorem exists_hasMonomialValue_sub_const {t : F} (ht : Transcendental Ω t) (V : ValuationSubring F) :
    ∃ α : Ω, ∀ β : Ω, HasMonomialValue Ω V (t - algebraMap Ω F α) (t - algebraMap Ω F β) := by
  by_cases hex : ∃ α : Ω, ∀ c : Ω,
      V.valuation (t - algebraMap Ω F α) ≠ V.valuation (algebraMap Ω F c)
  · obtain ⟨α, hα⟩ := hex
    refine ⟨α, fun β => ?_⟩
    by_cases hb : β = α
    · subst hb
      exact ⟨1, one_ne_zero, 1, by simp⟩
    · have hd : α - β ≠ 0 := sub_ne_zero.mpr (Ne.symm hb)
      have he : t - algebraMap Ω F β = (t - algebraMap Ω F α) + algebraMap Ω F (α - β) := by
        rw [map_sub]; ring
      rcases lt_or_gt_of_ne (hα (α - β)) with h | h
      · refine ⟨α - β, hd, 0, ?_⟩
        rw [he, zpow_zero, mul_one, V.valuation.map_add_eq_of_lt_right h]
      · refine ⟨1, one_ne_zero, 1, ?_⟩
        rw [he, map_one, one_mul, zpow_one, V.valuation.map_add_eq_of_lt_left h]
  · push Not at hex
    refine ⟨0, fun β => ?_⟩
    obtain ⟨c, hc⟩ := hex β
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero, Valuation.map_zero, Valuation.zero_iff] at hc
      exact sub_algebraMap_ne_zero_of_transcendental₃ ht β hc
    exact ⟨c, hc0, 0, by rw [hc, zpow_zero, mul_one]⟩

theorem hasMonomialValue_aeval [IsAlgClosed Ω] {t : F} (hu : u ≠ 0)
    (hl : ∀ β : Ω, HasMonomialValue Ω V u (t - algebraMap Ω F β)) (p : Polynomial Ω) (hp : p ≠ 0) :
    HasMonomialValue Ω V u (aeval t p) := by
  have hroots := IsAlgClosed.card_roots_eq_natDegree (p := p)
  rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C hroots, map_mul, aeval_C, map_multiset_prod,
    Multiset.map_map]
  refine hasMonomialValue_mul hu (hasMonomialValue_const (leadingCoeff_ne_zero.mpr hp)) ?_
  generalize p.roots = s
  induction s using Multiset.induction_on with
  | empty => exact ⟨1, one_ne_zero, 0, by simp⟩
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    refine hasMonomialValue_mul hu ?_ ih
    simpa using hl a

theorem hasMonomialValue_of_mem_adjoin [IsAlgClosed Ω] {t : F} (hu : u ≠ 0)
    (hl : ∀ β : Ω, HasMonomialValue Ω V u (t - algebraMap Ω F β)) (x : Ω⟮t⟯) (hx : x ≠ 0) :
    HasMonomialValue Ω V u (x : F) := by
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff (F := Ω) (α := t) (x : F)).mp x.2
  have hx' : (x : F) ≠ 0 := by exact_mod_cast hx
  have hr : r ≠ 0 := by
    rintro rfl
    apply hx'
    rw [hrs]
    simp
  have hs : s ≠ 0 := by
    rintro rfl
    apply hx'
    rw [hrs]
    simp
  rw [hrs, div_eq_mul_inv]
  exact hasMonomialValue_mul hu (hasMonomialValue_aeval hu hl r hr) (hasMonomialValue_inv (hasMonomialValue_aeval hu hl s hs))

end LuA
end PadicSections.G.LocalCurveModels
