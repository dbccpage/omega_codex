import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueFieldLifts.FrobeniusFixedElements
noncomputable section
open Classical Polynomial IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

theorem mem_maximalIdeal_iff_localHom_eq_zero {A K : Type} [CommRing A] [IsLocalRing A] [Field K] (φ : A →+* K)
    [IsLocalHom φ] (x : A) : x ∈ IsLocalRing.maximalIdeal A ↔ φ x = 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro h; by_contra h'; exact h ((isUnit_map_iff φ x).1 (Ne.isUnit h'))
  · intro h hu; have := hu.map φ; rw [h] at this; exact not_isUnit_zero this

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F) (i : Fin M.n)

theorem Gs_t_V : LiesOverGaussPoint₂ b M.t (M.V i) := (M.ff.2.2.2 (M.V i)).2 ⟨i, rfl⟩

theorem reduction_eq_residueMap {a : F} (h : a ∈ M.V i) : M.red i a = M.R i ⟨a, h⟩ := by
  unfold GaussModel.red; rw [dif_pos h]

theorem residueMap_eq_zero_iff₃ (x : M.V i) : M.R i x = 0 ↔ (M.V i).valuation (x : F) < 1 := by
  have := (M.rd i).2.1
  rw [← mem_maximalIdeal_iff_localHom_eq_zero (M.R i), ValuationSubring.valuation_lt_one_iff]

theorem residueMap_ne_zero_iff₂ (x : M.V i) : M.R i x ≠ 0 ↔ (M.V i).valuation (x : F) = 1 := by
  rw [Ne, residueMap_eq_zero_iff₃]
  constructor
  · intro h; exact le_antisymm ((M.V i).valuation_le_one x) (not_lt.1 h)
  · intro h; rw [h]; exact lt_irrefl 1

theorem algebraMap_mem_valuationRing_iff {c : Ω} : algebraMap Ω F c ∈ M.V i ↔ c ∈ b.O := (Gs_t_V M i).1 c

def ConstToValuationRing : b.O →+* M.V i :=
  ((algebraMap Ω F).comp b.O.subtype).codRestrict (M.V i) (fun c => (algebraMap_mem_valuationRing_iff M i).2 c.2)

theorem constToValuationRing_coe (c : b.O) : (ConstToValuationRing M i c : F) = algebraMap Ω F c := rfl

theorem residueMap_const (c : b.O) : M.R i (ConstToValuationRing M i c) = algebraMap κ (M.Fb i) (b.r c) :=
  (M.rd i).2.2.2 c _

theorem coordinate_mem_valuationRing : M.t ∈ M.V i := by
  have := (Gs_t_V M i).2 0 b.O.zero_mem
  rw [map_zero, sub_zero] at this
  exact ((M.V i).valuation_le_one_iff _).1 this.le

def PolynomialEvalValuationRing : Polynomial b.O →+* M.V i :=
  Polynomial.eval₂RingHom (ConstToValuationRing M i) ⟨M.t, coordinate_mem_valuationRing M i⟩

theorem polynomialEvalValuationRing_coe (p : Polynomial b.O) :
    (PolynomialEvalValuationRing M i p : F) = aeval M.t (p.map b.O.subtype) := by
  unfold PolynomialEvalValuationRing
  rw [coe_eval₂RingHom, aeval_def, eval₂_map]
  have := Polynomial.hom_eval₂ p (ConstToValuationRing M i) (SubringClass.subtype (M.V i))
    ⟨M.t, coordinate_mem_valuationRing M i⟩
  exact this

theorem residueMap_polynomialEvalValuationRing (p : Polynomial b.O) :
    M.R i (PolynomialEvalValuationRing M i p) = aeval (M.red i M.t) (p.map b.r) := by
  unfold PolynomialEvalValuationRing
  rw [coe_eval₂RingHom, Polynomial.hom_eval₂, aeval_def, eval₂_map, ← reduction_eq_residueMap M i]
  congr 1
  ext c
  exact residueMap_const M i c

theorem transcendental_reduction_coordinate₂ : Transcendental κ (M.red i M.t) := by
  have hk : IsAlgClosed κ := b.ok.1.2.1
  rintro ⟨p, hp0, hp⟩
  have hs := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := p))
  rw [← hs, map_mul, aeval_C, map_multiset_prod, Multiset.map_map] at hp
  rcases mul_eq_zero.1 hp with h | h
  · exact hp0 (leadingCoeff_eq_zero.1 ((algebraMap κ _).injective (h.trans (map_zero _).symm)))
  · obtain ⟨a, -, ha⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h)
    simp only [Function.comp_apply, map_sub, aeval_X, aeval_C, sub_eq_zero] at ha
    obtain ⟨c, rfl⟩ := b.ok.2.1 a
    have h1 : M.R i (⟨M.t, coordinate_mem_valuationRing M i⟩ - ConstToValuationRing M i c) = 0 := by
      rw [map_sub, residueMap_const, ← reduction_eq_residueMap M i, ha, sub_self]
    rw [residueMap_eq_zero_iff₃] at h1
    have h2 := (Gs_t_V M i).2 c c.2
    simp only [AddSubgroupClass.coe_sub, constToValuationRing_coe] at h1
    rw [h2] at h1
    exact lt_irrefl 1 h1

theorem polynomialEvalValuationRing_unit {p : Polynomial b.O} (hp : p.map b.r ≠ 0) :
    (M.V i).valuation (PolynomialEvalValuationRing M i p : F) = 1 := by
  rw [← residueMap_ne_zero_iff₂, residueMap_polynomialEvalValuationRing]
  exact fun h => transcendental_reduction_coordinate₂ M i ⟨_, hp, h⟩

theorem polynomialEvalValuationRing_ne {p : Polynomial b.O} (hp : p.map b.r ≠ 0) : (PolynomialEvalValuationRing M i p : F) ≠ 0 := by
  intro h; have := polynomialEvalValuationRing_unit M i hp; rw [h, map_zero] at this; exact zero_ne_one this

end

theorem exists_eq_C_mul_map_reduction_ne_zero₂ {l : ℕ} [Fact l.Prime] {Ω κ : Type} [Field Ω] [Field κ] (b : ConstantFieldWithResidueMap l Ω κ)
    (p : Polynomial Ω) (hp : p ≠ 0) :
    ∃ c : Ω, c ≠ 0 ∧ ∃ p' : Polynomial b.O, p'.map b.r ≠ 0 ∧ p = C c * p'.map b.O.subtype := by
  obtain ⟨k0, hk0, hmax⟩ := p.support.exists_max_image (fun k => b.O.valuation (p.coeff k))
    (nonempty_support_iff.2 hp)
  set c := p.coeff k0 with hcdef
  have hc : c ≠ 0 := mem_support_iff.1 hk0
  have hvc : b.O.valuation c ≠ 0 := (Valuation.ne_zero_iff _).2 hc
  have hl : C c⁻¹ * p ∈ Polynomial.lifts b.O.subtype := by
    rw [lifts_iff_coeff_lifts]
    intro n
    refine ⟨⟨c⁻¹ * p.coeff n, ?_⟩, by simp⟩
    rw [← ValuationSubring.valuation_le_one_iff, map_mul, map_inv₀]
    by_cases hn : n ∈ p.support
    · rw [inv_mul_le_iff₀ (zero_lt_iff.2 hvc), mul_one]; exact hmax n hn
    · rw [notMem_support_iff.1 hn, map_zero, mul_zero]; exact zero_le'
  obtain ⟨p', hp'⟩ := (mem_lifts _).1 hl
  have h1 : p'.coeff k0 = 1 := by
    apply Subtype.ext
    have := congrArg (fun q => coeff q k0) hp'
    simp only [coeff_map, coeff_C_mul] at this
    rw [OneMemClass.coe_one]
    simpa [← hcdef, inv_mul_cancel₀ hc] using this
  refine ⟨c, hc, p', ?_, ?_⟩
  · intro h
    have := congrArg (fun q => coeff q k0) h
    simp only [coeff_map, h1, map_one, coeff_zero] at this
    exact one_ne_zero this
  · rw [hp', ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul]

end PadicSections.G.LocalCurveModels
