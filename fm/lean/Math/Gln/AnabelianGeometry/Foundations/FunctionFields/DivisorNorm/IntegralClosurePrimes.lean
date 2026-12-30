import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.DivisorNorm.Restriction

namespace PadicSections
namespace H

open PadicSections.B IsDedekindDomain

section

variable {K F' F : Type} [Field K] [Field F'] [Field F] [Algebra K F'] [Algebra K F]
  [Algebra F' F] [IsScalarTower K F' F] [FiniteDimensional F' F]
  (P : HPlace K F') [Algebra P.1 F] [IsScalarTower P.1 F' F]

theorem LNormD_mem_iff (Q : HPlace K F) (hQ : LNormA_res (F' := F') Q = P) (a : F') :
    a ∈ P.1 ↔ algebraMap F' F a ∈ Q.1 := by
  rw [← LNormA_mem_res Q a, hQ]

theorem LNormD_lt_iff (Q : HPlace K F) (hQ : LNormA_res (F' := F') Q = P) (a : F') :
    P.1.valuation a < 1 ↔ Q.1.valuation (algebraMap F' F a) < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff,
    ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or, ← map_inv₀,
    ← LNormD_mem_iff P Q hQ, map_eq_zero_iff _ (algebraMap F' F).injective]

theorem LNormD_le (Q : HPlace K F) (hQ : LNormA_res (F' := F') Q = P)
    (r : integralClosure P.1 F) : (r : F) ∈ Q.1 := by
  have hsub : ∀ a : P.1, algebraMap P.1 F a ∈ Q.1 := fun a => by
    rw [IsScalarTower.algebraMap_apply P.1 F' F]
    exact (LNormD_mem_iff P Q hQ _).1 a.2
  obtain ⟨p, hm, hp⟩ := r.2
  let φ : P.1 →+* Q.1 := (algebraMap P.1 F).codRestrict Q.1 hsub
  have hc : (algebraMap Q.1 F).comp φ = algebraMap P.1 F := by ext a; rfl
  have hx : IsIntegral Q.1 (r : F) := ⟨p.map φ, hm.map φ, by rw [Polynomial.eval₂_map, hc]; exact hp⟩
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hx
  rw [← hy]; exact y.2

def LNormD_m (Q : HPlace K F) (hQ : LNormA_res (F' := F') Q = P) : Ideal (integralClosure P.1 F) :=
  (IsLocalRing.maximalIdeal Q.1).comap
    (((integralClosure P.1 F).val : integralClosure P.1 F →+* F).codRestrict Q.1 (LNormD_le P Q hQ))

theorem LNormD_mem_m (Q : HPlace K F) (hQ : LNormA_res (F' := F') Q = P)
    (r : integralClosure P.1 F) : r ∈ LNormD_m P Q hQ ↔ Q.1.valuation (r : F) < 1 := by
  rw [LNormD_m, Ideal.mem_comap, ValuationSubring.valuation_lt_one_iff]
  rfl

instance LNormD_prime (Q : HPlace K F) (hQ : LNormA_res (F' := F') Q = P) :
    (LNormD_m P Q hQ).IsPrime := Ideal.comap_isPrime _ _

theorem LNormD_ne_bot (Q : HPlace K F) (hQ : LNormA_res (F' := F') Q = P) : LNormD_m P Q hQ ≠ ⊥ := by
  obtain ⟨a, ha⟩ : ∃ a : F', a ∉ P.1 := by
    by_contra h
    push Not at h
    exact P.2.2 (eq_top_iff.2 fun y _ => h y)
  have ha0 : a ≠ 0 := fun h => ha (h ▸ P.1.zero_mem)
  have hi : a⁻¹ ∈ P.1 := (P.1.mem_or_inv_mem a).resolve_left ha
  have hlt : P.1.valuation a⁻¹ < 1 := by
    rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, inv_inv]
    exact Or.inr ha
  intro h
  have hr : algebraMap P.1 (integralClosure P.1 F) ⟨a⁻¹, hi⟩ ∈ LNormD_m P Q hQ := by
    rw [LNormD_mem_m]
    change Q.1.valuation (algebraMap P.1 F ⟨a⁻¹, hi⟩) < 1
    rw [IsScalarTower.algebraMap_apply P.1 F' F]
    exact (LNormD_lt_iff P Q hQ _).1 hlt
  rw [h, Ideal.mem_bot] at hr
  have h2 := congrArg (fun z : integralClosure P.1 F => (z : F)) hr
  change algebraMap P.1 F ⟨a⁻¹, hi⟩ = 0 at h2
  rw [IsScalarTower.algebraMap_apply P.1 F' F, map_eq_zero_iff _ (algebraMap F' F).injective] at h2
  exact inv_ne_zero ha0 h2

end

end H
end PadicSections
