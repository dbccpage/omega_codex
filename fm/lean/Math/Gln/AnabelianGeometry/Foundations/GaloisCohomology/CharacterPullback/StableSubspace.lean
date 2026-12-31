import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.CharacterPullback.CharacterCompatibility

noncomputable section

namespace PadicSections
namespace G
namespace LFunctionModPrime

open HE KummerReductionSourceData Polynomial

theorem map_aeval_apply_and_aeval_mem {R V V' : Type} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup V'] [Module R V'] (P : Module.End R V) (P' : Module.End R V') (Φ : V →ₗ[R] V')
    (W : Submodule R V) (hW : ∀ v ∈ W, P v ∈ W) (hc : ∀ v ∈ W, Φ (P v) = P' (Φ v)) (B : R[X])
    (v : V) (hv : v ∈ W) : Φ (aeval P B v) = aeval P' B (Φ v) ∧ aeval P B v ∈ W := by
  have hk : ∀ k : ℕ, (P ^ k) v ∈ W ∧ Φ ((P ^ k) v) = (P' ^ k) (Φ v) := by
    intro k
    induction k with
    | zero => simp [hv]
    | succ k ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, hc _ ih.1, ih.2]
      exact ⟨hW _ ih.1, rfl⟩
  rw [aeval_eq_sum_range, aeval_eq_sum_range]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  exact ⟨Finset.sum_congr rfl fun i _ => by rw [(hk i).2],
    W.sum_mem fun i _ => W.smul_mem _ (hk i).1⟩

section

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] {c : F} {l : ℕ}

def AdditiveFunctionsSubmodule (p : ℕ) (c : F) (l : ℕ) (y : Cl (RatFunc F)) :
    Submodule (ZMod l) (GK (RatFunc F) → ZMod l) where
  carrier := {f | (∀ g, ¬ FixesGeneratorAndConstants p y g → f g = 0) ∧
    (∀ g h, FixesGeneratorAndConstants p y g → FixesGeneratorAndConstants p y h → f (g * h) = f g + f h) ∧
    (∀ g1 g2 : GK (RatFunc F), (∀ x ∈ MaximalSolvablePrimeToPExtension₂ p c, g1 x = g2 x) → f g1 = f g2)}
  add_mem' := fun {a b} ha hb => ⟨fun g hg => by simp [ha.1 g hg, hb.1 g hg],
    fun g h hg hh => by simp only [Pi.add_apply]; rw [ha.2.1 g h hg hh, hb.2.1 g h hg hh]; ring,
    fun g1 g2 h12 => by simp only [Pi.add_apply]; rw [ha.2.2 g1 g2 h12, hb.2.2 g1 g2 h12]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ _ => by simp, fun _ _ _ => rfl⟩
  smul_mem' := fun r f hf => ⟨fun g hg => by simp [hf.1 g hg],
    fun g h hg hh => by simp only [Pi.smul_apply, smul_eq_mul]; rw [hf.2.1 g h hg hh]; ring,
    fun g1 g2 h12 => by simp only [Pi.smul_apply]; rw [hf.2.2 g1 g2 h12]⟩

theorem fixesGeneratorAndConstants_conj {N : ℕ} (hNp : ¬ p ∣ N) {y : Cl (RatFunc F)} (hy0 : y ≠ 0)
    {b : RatFunc F} (hy : y ^ N = algebraMap (RatFunc F) (Cl (RatFunc F)) b)
    (σ g : GK (RatFunc F)) (hg : FixesGeneratorAndConstants p y g) : FixesGeneratorAndConstants p y (σ * g * σ⁻¹) := by
  have hp : p.Prime := Fact.out
  obtain ⟨h1, h2⟩ := apply_div_root_mem_kSet hp hNp hy0 hy σ⁻¹
  refine ⟨?_, fun z hz => ?_⟩
  · simp only [AlgEquiv.mul_apply]
    rw [h2, map_mul, hg.2 _ h1, hg.1, ← h2]
    exact σ.apply_symm_apply y
  · simp only [AlgEquiv.mul_apply]
    rw [hg.2 _ (galois_apply_mem_kSet σ⁻¹ hz)]
    exact σ.apply_symm_apply z

theorem Ph_apply_eq_chi_mul_conj {kk : Type} [Field kk] (om : TeichmullerMapData kk p) {Q : ℕ}
    (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l) (ep : Cl (RatFunc F) → AlgebraicClosure kk)
    (y : Cl (RatFunc F)) (ga : GK (RatFunc F)) (f : GK (RatFunc F) → ZMod l) (h : GK (RatFunc F)) :
    TwistedConjugationOperator om io ep y ga f h = chi om io ep y ga * f (ga * h * ga⁻¹) := rfl

theorem Ph_mem_additiveFunctionsSubmodule {kk : Type} [Field kk] (om : TeichmullerMapData kk p) {Q : ℕ}
    (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l) (ep : Cl (RatFunc F) → AlgebraicClosure kk)
    {N : ℕ} (hNp : ¬ p ∣ N) {y : Cl (RatFunc F)} (hy0 : y ≠ 0)
    {b : RatFunc F} (hy : y ^ N = algebraMap (RatFunc F) (Cl (RatFunc F)) b) (ga : GK (RatFunc F))
    (hga : ∀ x ∈ MaximalSolvablePrimeToPExtension₂ p c, ga⁻¹ x ∈ MaximalSolvablePrimeToPExtension₂ p c) (f : GK (RatFunc F) → ZMod l)
    (hf : f ∈ AdditiveFunctionsSubmodule p c l y) : TwistedConjugationOperator om io ep y ga f ∈ AdditiveFunctionsSubmodule p c l y := by
  obtain ⟨h1, h2, h3⟩ := hf
  refine ⟨fun g hg => ?_, fun g h hg hh => ?_, fun g1 g2 h12 => ?_⟩
  · rw [Ph_apply_eq_chi_mul_conj, h1 _ fun hc => hg ?_, mul_zero]
    have := fixesGeneratorAndConstants_conj hNp hy0 hy ga⁻¹ _ hc
    rwa [show ga⁻¹ * (ga * g * ga⁻¹) * ga⁻¹⁻¹ = g by group] at this
  · rw [Ph_apply_eq_chi_mul_conj, Ph_apply_eq_chi_mul_conj, Ph_apply_eq_chi_mul_conj,
      show ga * (g * h) * ga⁻¹ = (ga * g * ga⁻¹) * (ga * h * ga⁻¹) by group,
      h2 _ _ (fixesGeneratorAndConstants_conj hNp hy0 hy ga g hg) (fixesGeneratorAndConstants_conj hNp hy0 hy ga h hh)]
    ring
  · rw [Ph_apply_eq_chi_mul_conj, Ph_apply_eq_chi_mul_conj, h3 (ga * g1 * ga⁻¹) (ga * g2 * ga⁻¹)]
    intro x hx
    simp only [AlgEquiv.mul_apply]
    rw [h12 _ (hga x hx)]

end

end LFunctionModPrime
end G
end PadicSections
