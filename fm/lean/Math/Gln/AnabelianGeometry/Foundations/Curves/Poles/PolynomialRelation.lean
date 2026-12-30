import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Poles.PolynomialRelationStatement

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open Polynomial IntermediateField

theorem aevalAeval_eq_of_transcendental (K F : Type) [Field K] [Field F] [Algebra K F] (x y : F)
    (hx : Transcendental K x) (q : K[X][X]) :
    aevalAeval (R := K) x y q =
      aeval y ((q.map (algebraMap K[X] (RatFunc K))).map
        (RatFunc.algEquivOfTranscendental x hx).toRingHom) := by
  have key : (aevalAeval (R := K) x y).toRingHom =
      (aeval (R := K⟮x⟯) y).toRingHom.comp
        ((mapRingHom (RatFunc.algEquivOfTranscendental x hx).toRingHom).comp
          (mapRingHom (algebraMap K[X] (RatFunc K)))) := by
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · ext k
        simp only [RingHom.coe_comp, Function.comp_apply]
        simp [-RatFunc.algebraMap_C, RatFunc.algEquivOfTranscendental_algebraMap]
      · simp
    · simp
  have := congrArg (fun f => f q) key
  simpa [Polynomial.map_map] using this


theorem exists_bivariate_relation (K F : Type) [Field K] [Field F] [Algebra K F] (x y : F)
    (hx : Transcendental K x) (hfin : FiniteDimensional (IntermediateField.adjoin K {x}) F) :
    ∃ p : K[X][X], p ≠ 0 ∧ aevalAeval (R := K) x y p = 0 ∧
      p.natDegree ≤ Module.finrank (IntermediateField.adjoin K {x}) F ∧
      ∀ q : K[X][X], aevalAeval (R := K) x y q = 0 → p ∣ q := by
  classical
  set e := RatFunc.algEquivOfTranscendental x hx
  have hint : IsIntegral K⟮x⟯ y := Algebra.IsIntegral.isIntegral y
  set m := minpoly K⟮x⟯ y with hm
  have hm0 : m ≠ 0 := minpoly.ne_zero hint
  set mR : (RatFunc K)[X] := m.map e.symm.toRingHom with hmR
  have hmRe : mR.map e.toRingHom = m := by
    rw [hmR, Polynomial.map_map]
    convert Polynomial.map_id
    ext a; simp
  set p0 := IsLocalization.integerNormalization (nonZeroDivisors K[X]) mR with hp0
  have hmR0 : mR ≠ 0 := by
    intro h; apply hm0; rw [← hmRe, h, Polynomial.map_zero]
  have hp00 : p0 ≠ 0 := by
    rw [hp0, Ne, IsFractionRing.integerNormalization_eq_zero_iff]; exact hmR0
  obtain ⟨b, hbM, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors K[X]) mR
  set p := p0.primPart with hp
  have hprim : p.IsPrimitive := isPrimitive_primPart p0
  have hyp464 : p0 = C p0.content * p := eq_C_content_mul_primPart p0
  have hc0 : p0.content ≠ 0 := by
    intro h; apply hp00; rw [hyp464, h, map_zero, zero_mul]
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hbM
  set φ := algebraMap K[X] (RatFunc K) with hφ
  have hφi : Function.Injective φ := IsFractionRing.injective K[X] (RatFunc K)
  have hc : φ p0.content ≠ 0 := (map_ne_zero_iff φ hφi).2 hc0
  set u : RatFunc K := φ b / φ p0.content with hu
  have hu0 : u ≠ 0 := div_ne_zero ((map_ne_zero_iff φ hφi).2 hb0) hc
  have hpmap : p.map φ = C u * mR := by
    have h1 : p0.map φ = C (φ b) * mR := by
      rw [hb, Algebra.smul_def, Polynomial.algebraMap_apply]
    rw [hyp464, Polynomial.map_mul, Polynomial.map_C] at h1
    apply mul_left_cancel₀ (Polynomial.C_ne_zero.2 hc)
    rw [h1, ← mul_assoc, ← Polynomial.C_mul, hu, mul_div_cancel₀ _ hc]
  have hev := aevalAeval_eq_of_transcendental K F x y hx
  refine ⟨p, hprim.ne_zero, ?_, ?_, ?_⟩
  · rw [hev, hpmap, Polynomial.map_mul, Polynomial.map_C, hmRe, map_mul, minpoly.aeval, mul_zero]
  · have hdeg : p.natDegree = m.natDegree := by
      rw [← Polynomial.natDegree_map_eq_of_injective hφi p, hpmap,
        Polynomial.natDegree_C_mul hu0, hmR,
        Polynomial.natDegree_map_eq_of_injective e.symm.toRingHom.injective]
    rw [hdeg]
    exact minpoly.natDegree_le y
  · intro q hq
    apply hprim.dvd_of_fraction_map_dvd_fraction_map (K := RatFunc K)
    rw [hev] at hq
    have hd : m ∣ (q.map φ).map e.toRingHom := minpoly.dvd _ _ hq
    have hd2 : mR ∣ q.map φ := by
      have := Polynomial.map_dvd e.symm.toRingHom hd
      rwa [Polynomial.map_map, show (e.symm.toRingHom.comp e.toRingHom) = RingHom.id _ by
        ext a; simp, Polynomial.map_id] at this
    rw [hpmap]
    exact dvd_trans (by
      refine ⟨C u⁻¹ * 1, ?_⟩
      rw [mul_one, mul_comm (C u) mR, mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hu0,
        Polynomial.C_1, mul_one]) hd2

theorem plane_relation_exists : BoundedBivariateRelation :=
  fun K F _ _ _ x y hx hfin => exists_bivariate_relation K F x y hx hfin

end UltralimitFunctionField
end G
end PadicSections
