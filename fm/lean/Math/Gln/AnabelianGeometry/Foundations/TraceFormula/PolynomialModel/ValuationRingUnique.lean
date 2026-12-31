import Gln.AnabelianGeometry.Foundations.TraceFormula.PolynomialModel.LocalRingAtPoint

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace ValuationRingUniqueness

open Polynomial PointValuationRing

variable {k : Type} [Field k] {L : Type} [Field L]

local notation "ι" => algebraMap k[X] (RatFunc k)

theorem iota_monomial (n : ℕ) (c : k) :
    ι (monomial n c) = algebraMap k (RatFunc k) c * RatFunc.X ^ n := by
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  rfl

theorem pol_mem (v : ValuationSubring (RatFunc k)) (hk : ∀ a : k, algebraMap k (RatFunc k) a ∈ v)
    (hz : RatFunc.X ∈ v) (a : k[X]) : ι a ∈ v := by
  induction a using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add]; exact add_mem ha hb
  | monomial n c => rw [iota_monomial]; exact mul_mem (hk c) (pow_mem hz n)

theorem pol_val [Algebra k L] (v : ValuationSubring (RatFunc k)) (hk : ∀ a : k, algebraMap k (RatFunc k) a ∈ v)
    (hz : RatFunc.X ∈ v) (φ : IsLocalRing.ResidueField v →+* L)
    (hφk : ∀ a : k, φ (IsLocalRing.residue v ⟨algebraMap k (RatFunc k) a, hk a⟩) = algebraMap k L a)
    (a : k[X]) :
    φ (IsLocalRing.residue v ⟨ι a, pol_mem v hk hz a⟩) =
      aeval (φ (IsLocalRing.residue v ⟨RatFunc.X, hz⟩)) a := by
  induction a using Polynomial.induction_on' with
  | add a b ha hb =>
    have e : (⟨ι (a + b), pol_mem v hk hz (a + b)⟩ : v) =
        ⟨ι a, pol_mem v hk hz a⟩ + ⟨ι b, pol_mem v hk hz b⟩ := Subtype.ext (map_add _ _ _)
    rw [e, map_add, map_add, ha, hb, map_add]
  | monomial n c =>
    have e : (⟨ι (monomial n c), pol_mem v hk hz _⟩ : v) =
        ⟨algebraMap k (RatFunc k) c, hk c⟩ * ⟨RatFunc.X, hz⟩ ^ n := Subtype.ext (by
          rw [MulMemClass.coe_mul, SubmonoidClass.coe_pow]; exact iota_monomial n c)
    rw [e, map_mul, map_pow, map_mul, map_pow, hφk, aeval_monomial]

theorem inv_mem_of (v : ValuationSubring (RatFunc k)) (φ : IsLocalRing.ResidueField v →+* L)
    {x : RatFunc k} (hx : x ∈ v) (h : φ (IsLocalRing.residue v ⟨x, hx⟩) ≠ 0) : x⁻¹ ∈ v := by
  have hr : IsLocalRing.residue v ⟨x, hx⟩ ≠ 0 := fun h0 => h (by rw [h0, map_zero])
  have hu : IsUnit (⟨x, hx⟩ : v) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff]; exact hr
  obtain ⟨u, hu⟩ := hu
  have h1 : ((u⁻¹ : vˣ) : v) * ⟨x, hx⟩ = 1 := by rw [← hu]; exact u.inv_mul
  have h2 : ((((u⁻¹ : vˣ) : v)) : RatFunc k) * x = 1 := by
    have := congrArg Subtype.val h1
    rwa [MulMemClass.coe_mul, OneMemClass.coe_one] at this
  rw [← eq_inv_of_mul_eq_one_left h2]
  exact Subtype.property _

theorem uniq [Algebra k L] (v : ValuationSubring (RatFunc k)) (hk : ∀ a : k, algebraMap k (RatFunc k) a ∈ v)
    (hz : RatFunc.X ∈ v) (φ : IsLocalRing.ResidueField v →+* L)
    (hφk : ∀ a : k, φ (IsLocalRing.residue v ⟨algebraMap k (RatFunc k) a, hk a⟩) = algebraMap k L a)
    (y : L) (hy : φ (IsLocalRing.residue v ⟨RatFunc.X, hz⟩) = y) : v = vOf k y := by
  have hpv := pol_val v hk hz φ hφk
  rw [hy] at hpv
  ext r
  constructor
  · intro hr
    by_cases hd : aeval y r.denom = 0
    · exfalso
      have hn : aeval y r.num ≠ 0 := by
        obtain ⟨u, w, h⟩ := RatFunc.isCoprime_num_denom r
        intro hn
        have := congrArg (aeval y) h
        rw [map_add, map_mul, map_mul, hn, hd, map_one] at this
        simp at this
      have hi := inv_mem_of v φ (pol_mem v hk hz r.num) (by rw [hpv]; exact hn)
      have hs : ι r.denom * (ι r.num)⁻¹ ∈ v := mul_mem (pol_mem v hk hz _) hi
      have hna := iota_ne y hn
      have hdn : ι r.denom ≠ 0 := RatFunc.algebraMap_ne_zero r.denom_ne_zero
      have hr0 : r ≠ 0 := by
        rw [← RatFunc.num_div_denom r]; exact div_ne_zero hna hdn
      have hone : (⟨r, hr⟩ : v) * ⟨_, hs⟩ = 1 := Subtype.ext (by
        rw [MulMemClass.coe_mul, OneMemClass.coe_one]
        show r * (ι r.denom * (ι r.num)⁻¹) = 1
        rw [congrArg (· * (ι r.denom * (ι r.num)⁻¹)) (RatFunc.num_div_denom r).symm]
        field_simp)
      have hmul : (⟨_, hs⟩ : v) * ⟨ι r.num, pol_mem v hk hz _⟩ = ⟨ι r.denom, pol_mem v hk hz _⟩ :=
        Subtype.ext (by rw [MulMemClass.coe_mul]; field_simp)
      have hval : φ (IsLocalRing.residue v ⟨_, hs⟩) = 0 := by
        have := congrArg (fun t => φ (IsLocalRing.residue v t)) hmul
        simp only [map_mul] at this
        rw [hpv, hpv, hd] at this
        exact (mul_eq_zero.mp this).resolve_right hn
      have hu : IsUnit (⟨_, hs⟩ : v) := IsUnit.of_mul_eq_one_right (⟨r, hr⟩ : v) hone
      exact (hu.map (φ.comp (IsLocalRing.residue v))).ne_zero hval
    · exact ⟨r.num, r.denom, hd, (RatFunc.num_div_denom r).symm⟩
  · rintro ⟨a, b, hb, rfl⟩
    have hi := inv_mem_of v φ (pol_mem v hk hz b) (by rw [hpv]; exact hb)
    rw [div_eq_mul_inv]
    exact mul_mem (pol_mem v hk hz a) hi

end ValuationRingUniqueness
end Hzk
end G
end PadicSections
