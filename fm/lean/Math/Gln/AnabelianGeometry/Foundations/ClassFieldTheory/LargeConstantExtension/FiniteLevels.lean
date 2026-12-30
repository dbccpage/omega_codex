import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TameDescent.Statements
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerTower.FixedFields
import Gln.AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.AdjoinedConstantsRing

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open Polynomial

theorem isSeparable_of_pow_card_pow_eq_self (p : ℕ) (hp : p.Prime) (ka K : Type) [Field ka] [Finite ka] [CharP ka p]
    [Field K] [Algebra ka K] (f : ℕ) (hf : 0 < f) (c : HE.Cl K)
    (hc : c ^ (Nat.card ka ^ f) = c) : IsSeparable K c := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have hroot : aeval c (X ^ (Nat.card ka ^ f) - X : K[X]) = 0 := by
    rw [map_sub, map_pow, aeval_X, hc, sub_self]
  let _ : Fintype ka := Fintype.ofFinite ka
  obtain ⟨k, -, hk⟩ := FiniteField.card ka p
  have hQ : Nat.card ka ^ f = p ^ ((k : ℕ) * f) := by
    rw [Nat.card_eq_fintype_card, hk, ← pow_mul]
  have hdvd : p ∣ Nat.card ka ^ f := by
    rw [hQ]; exact dvd_pow_self p (Nat.mul_ne_zero k.ne_zero hf.ne')
  have hsep := galois_poly_separable p (Nat.card ka ^ f) hdvd (K := K)
  have hint : IsIntegral K c := Algebra.IsIntegral.isIntegral c
  exact hsep.of_dvd (minpoly.dvd K c hroot)

theorem mem_constantExtension_of_pow_card_pow_eq_self (p : ℕ) (hp : p.Prime) (ka K : Type) [Field ka] [Finite ka] [CharP ka p]
    [Field K] [Algebra ka K] (f : ℕ) (hf : 0 < f) (K1 : IntermediateField K (HE.Cl K))
    (hCE : IsConstantExtensionOfDegree ka K1 f) (c : HE.Cl K) (hc : c ^ (Nat.card ka ^ f) = c) : c ∈ K1 :=
  mem_of_isSeparable_of_fixed_by_fixingSubgroup K1 (isSeparable_of_pow_card_pow_eq_self p hp ka K f hf c hc)
    (fun g hg => (hCE.2 g).1 hg c hc)

theorem constantExtension_le_constantFieldCompositum (p : ℕ) (hp : p.Prime) (ka K : Type) [Field ka] [Finite ka] [CharP ka p]
    [Field K] [Algebra ka K] (f : ℕ) (hf : 0 < f) (K1 : IntermediateField K (HE.Cl K))
    (hCE : IsConstantExtensionOfDegree ka K1 f) (hsep : Algebra.IsSeparable K K1) : K1 ≤ ConstantFieldCompositum₃ ka K := by
  intro x hx
  have hs : IsSeparable K x := by
    have h1 : IsSeparable K (⟨x, hx⟩ : K1) := Algebra.IsSeparable.isSeparable K _
    rw [IsSeparable, IntermediateField.minpoly_eq] at h1
    exact h1
  refine mem_of_isSeparable_of_fixed_by_fixingSubgroup (ConstantFieldCompositum₃ ka K) hs (fun g hg => ?_)
  have hgK1 : g ∈ K1.fixingSubgroup := by
    rw [hCE.2 g]
    intro c hc
    rw [IntermediateField.mem_fixingSubgroup_iff] at hg
    exact hg c (IntermediateField.subset_adjoin K _ ⟨f, hf, hc⟩)
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hgK1 x hx

theorem exists_forall_mem_constantExtension_of_dvd (p : ℕ) (hp : p.Prime) (ka K : Type) [Field ka] [Finite ka] [CharP ka p]
    [Field K] [Algebra ka K] (b : HE.Cl K) (hb : b ∈ ConstantFieldCompositum₃ ka K) :
    ∃ m : ℕ, 0 < m ∧ ∀ f : ℕ, 0 < f → m ∣ f → ∀ K1 : IntermediateField K (HE.Cl K),
      IsConstantExtensionOfDegree ka K1 f → b ∈ K1 := by
  obtain ⟨T, hT, hbT⟩ := IntermediateField.exists_finset_of_mem_adjoin hb
  have hc : ∀ c ∈ T, ∃ n : ℕ, 1 ≤ n ∧ c ^ (Nat.card ka ^ n) = c := fun c hcT => hT hcT
  choose! N hN1 hN using hc
  refine ⟨∏ c ∈ T, N c, Finset.prod_pos (fun c hcT => hN1 c hcT), ?_⟩
  intro f hf hdvd K1 hCE
  have hle : IntermediateField.adjoin K (T : Set (HE.Cl K)) ≤ K1 := by
    rw [IntermediateField.adjoin_le_iff]
    intro c hcT
    obtain ⟨j, hj⟩ := (Finset.dvd_prod_of_mem N hcT).trans hdvd
    apply mem_constantExtension_of_pow_card_pow_eq_self p hp ka K f hf K1 hCE
    rw [hj]
    exact pow_pow_mul_eq_self_of_pow_pow_eq₂ c _ _ (hN c hcT) j
  exact hle hbT

end FunctionFieldLFunctionRoots
end G
end PadicSections
