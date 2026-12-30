import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.RestrictionToInertia.FiniteLevelConjugation
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.RestrictionToInertia.FixedAdjoin
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerTheory.PicardTorsionComparison
import Gln.AnabelianGeometry.Foundations.Curves.NetOfFunctions.Part05

noncomputable section

namespace PadicSections
namespace G
namespace LFunctionModPrime

open Polynomial KummerReductionSourceData HE KummerConstantField

section OrbA

variable {K : Type} [Field K]

theorem closureConstantField_coe_mem_kO (p : ℕ) [Fact p.Prime] [CharP (Cl K) p] (y : Cl K) (c : ClosureConstantField (K := K) p) :
    ((algebraMap (ClosureConstantField (K := K) p) (ConstantsAndKummerRootField p y) c : ConstantsAndKummerRootField p y) : Cl K) ∈ kO (Cl K) p := by
  obtain ⟨n, hn, h⟩ := (mem_closureConstantField_iff (Fact.out : p.Prime) _).1 c.2
  have hc : c ^ (p ^ n) = c := Subtype.ext (by rw [SubmonoidClass.coe_pow]; exact h)
  refine ⟨n, hn, ?_⟩
  rw [← SubmonoidClass.coe_pow, ← map_pow, hc]

theorem resOrbA_comap_mem (p : ℕ) [Fact p.Prime] [CharP (Cl K) p] (y : Cl K) (w : ValuationSubring (Cl K))
    (c : ClosureConstantField (K := K) p) :
    algebraMap (ClosureConstantField (K := K) p) (ConstantsAndKummerRootField p y) c ∈ w.comap (ConstantsAndKummerRootField p y).subtype := by
  rw [ValuationSubring.mem_comap, Subfield.subtype_apply]
  have hc := closureConstantField_coe_mem_kO p y c
  by_cases h0 : ((algebraMap (ClosureConstantField (K := K) p) (ConstantsAndKummerRootField p y) c : ConstantsAndKummerRootField p y) : Cl K) = 0
  · rw [h0]; exact w.zero_mem
  · exact (w.valuation_le_one_iff _).1 (le_of_eq (valuation_eq_one_of_mem_kO w hc h0))

def resOrbA_res (p : ℕ) [Fact p.Prime] [CharP (Cl K) p] (y : Cl K) (w : ValuationSubring (Cl K))
    (t : K) (ht : (algebraMap K (Cl K) t)⁻¹ ∉ w) : B.HPlace (ClosureConstantField (K := K) p) (ConstantsAndKummerRootField p y) :=
  ⟨w.comap (ConstantsAndKummerRootField p y).subtype, resOrbA_comap_mem p y w, fun h => ht (by
      have : (⟨algebraMap K (Cl K) t, K_mem p y t⟩ : ConstantsAndKummerRootField p y)⁻¹ ∈ w.comap (ConstantsAndKummerRootField p y).subtype := by
        rw [h]; exact ValuationSubring.mem_top _
      rw [ValuationSubring.mem_comap, Subfield.subtype_apply, Subfield.coe_inv] at this
      exact this)⟩

theorem resOrbA_res_mem (p : ℕ) [Fact p.Prime] [CharP (Cl K) p] (y : Cl K) (w : ValuationSubring (Cl K))
    (t : K) (ht : (algebraMap K (Cl K) t)⁻¹ ∉ w) (x : ConstantsAndKummerRootField p y) :
    x ∈ (resOrbA_res p y w t ht).1 ↔ (x : Cl K) ∈ w := by
  show x ∈ w.comap (ConstantsAndKummerRootField p y).subtype ↔ _
  rw [ValuationSubring.mem_comap, Subfield.subtype_apply]

theorem resOrbA_res_val (p : ℕ) [Fact p.Prime] [CharP (Cl K) p] (y : Cl K) (w : ValuationSubring (Cl K))
    (t : K) (ht : (algebraMap K (Cl K) t)⁻¹ ∉ w) :
    (resOrbA_res p y w t ht).1.valuation (⟨algebraMap K (Cl K) t, K_mem p y t⟩ : ConstantsAndKummerRootField p y) ≠ 1 := by
  apply ne_of_lt
  rw [ResidueValueFrobenius.valuation_lt_one_iff_eq_zero_or_inv_notMem₂₆]
  right
  rw [resOrbA_res_mem, Subfield.coe_inv]
  exact ht

theorem resOrbA_period {L : Set (Cl K)} (hL : ∀ g : GK K, ∀ x, g x ∈ L ↔ x ∈ L) (ga : GK K)
    (w : ValuationSubring (Cl K)) {i j : ℕ} (hij : i < j)
    (h : ∀ c ∈ L, (ga ^ i)⁻¹ c ∈ w ↔ (ga ^ j)⁻¹ c ∈ w) :
    ∀ c ∈ L, (ga ^ (j - i))⁻¹ c ∈ w ↔ c ∈ w := by
  intro c hc
  have h1 := h ((ga ^ i) c) ((hL _ c).2 hc)
  have e : ga ^ j = ga ^ i * ga ^ (j - i) := by rw [← pow_add]; congr 1; omega
  rw [resBas_inv_mul, e, mul_inv_rev, AlgEquiv.mul_apply, resBas_inv_mul] at h1
  exact h1.symm

theorem resOrbA_mult {L : Set (Cl K)} (hL : ∀ g : GK K, ∀ x, g x ∈ L ↔ x ∈ L) (ga : GK K)
    (w : ValuationSubring (Cl K)) {d : ℕ} (h : ∀ c ∈ L, (ga ^ d)⁻¹ c ∈ w ↔ c ∈ w) :
    ∀ k : ℕ, ∀ c ∈ L, (ga ^ (d * k))⁻¹ c ∈ w ↔ c ∈ w := by
  intro k
  induction k with
  | zero => intro c _; simp
  | succ k ih =>
    intro c hc
    rw [mul_add, mul_one, pow_add, mul_inv_rev, AlgEquiv.mul_apply]
    rw [h _ ((hL _ c).2 hc), ih c hc]

end OrbA

end LFunctionModPrime
end G
end PadicSections
