import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.CharacterPullback.KernelSubgroup
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.CharacterPullback.InertiaFixesRoot

noncomputable section

namespace PadicSections
namespace G
namespace LFunctionModPrime

open HE KummerReductionSourceData IntermediateField
open scoped Pointwise

theorem ne_zero_of_pow_eq_algebraMap_fz {F : Type} [Field F] {c : F} {y : Cl (RatFunc F)} {N : ℕ} (hN : 1 ≤ N)
    (e : Fin 3 → ℕ) (hy : y ^ N = algebraMap (RatFunc F) (Cl (RatFunc F)) (fz F c e)) : y ≠ 0 := by
  intro h0
  have : algebraMap (RatFunc F) (Cl (RatFunc F)) (fz F c e) = 0 := by
    rw [← hy, h0, zero_pow (by omega)]
  rw [algebraMap_fz_eq_prod_fF_pow, Finset.prod_eq_zero_iff] at this
  obtain ⟨w, -, hw⟩ := this
  exact fF_ne_zero c w (pow_eq_zero_iff'.1 hw).1

theorem mem_kz_galois_criterion {F : Type} [Field F] {p : ℕ} (g : GK (RatFunc F)) :
    g ∈ (kz (F := F) p).fixingSubgroup ↔ ∀ x ∈ kSet (K := RatFunc F) p, g x = x := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  exact ⟨fun h x hx => h x (IntermediateField.subset_adjoin _ _ hx), fun h => fixes_kz_of_fixes_constants g h⟩

theorem isClosed_setOf_algEquiv_apply_eq_self {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    (x : L) : IsClosed {g : L ≃ₐ[K] L | g x = x} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro g hg
  haveI : FiniteDimensional K K⟮x⟯ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  refine ⟨g • ((K⟮x⟯.fixingSubgroup : Set (L ≃ₐ[K] L))), ?_,
    (K⟮x⟯.fixingSubgroup_isOpen).smul g, ⟨1, K⟮x⟯.fixingSubgroup.one_mem, mul_one g⟩⟩
  rintro _ ⟨h, hh, rfl⟩
  simp only [Set.mem_compl_iff, Set.mem_setOf_eq, smul_eq_mul, AlgEquiv.mul_apply] at hg ⊢
  rwa [(IntermediateField.mem_fixingSubgroup_iff _ _).1 hh x (IntermediateField.mem_adjoin_simple_self K x)]

theorem pow_fixes_constants {K : Type} [Field K] {p : ℕ} (a : GK K) (ha : ∀ z ∈ kSet (K := K) p, a z = z)
    (k : ℕ) : ∀ z ∈ kSet (K := K) p, (a ^ k) z = z := by
  induction k with
  | zero => intro z _; rfl
  | succ k ih => intro z hz; rw [pow_succ, AlgEquiv.mul_apply, ha z hz, ih z hz]

section

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] {kk : Type} [Field kk] (om : TeichmullerMapData kk p)
  {Q l : ℕ} (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l)
  (ep : Cl (RatFunc F) → AlgebraicClosure kk) (y : Cl (RatFunc F))

theorem kummerCharacterKernel_conj {N : ℕ} (hNp : ¬ p ∣ N) (hy0 : y ≠ 0) {b : RatFunc F}
    (hy : y ^ N = algebraMap (RatFunc F) (Cl (RatFunc F)) b)
    {ka : GK (RatFunc F) → ZMod l} (hka : ka ∈ ContinuousModLCharacterSet om io ep y ∅) (x n : GK (RatFunc F))
    (hx : ∀ z ∈ kSet (K := RatFunc F) p, x z = z) (hn : n ∈ KummerCharacterKernel om io ep y ∅ hka) :
    x * n * x⁻¹ ∈ KummerCharacterKernel om io ep y ∅ hka := by
  have hp : p.Prime := Fact.out
  obtain ⟨⟨hn1, hn2⟩, hn3⟩ := hn
  have hxi : ∀ z ∈ kSet (K := RatFunc F) p, x⁻¹ z = z := by
    intro z hz
    conv_lhs => rw [← hx z hz]
    exact x.symm_apply_apply z
  obtain ⟨h1, h2⟩ := apply_div_root_mem_kSet hp hNp hy0 hy x⁻¹
  have hH : FixesGeneratorAndConstants p y (x * n * x⁻¹) := by
    refine ⟨?_, fun z hz => ?_⟩
    · simp only [AlgEquiv.mul_apply]
      rw [h2, map_mul, hn2 _ h1, hn1, ← h2]
      exact x.apply_symm_apply y
    · simp only [AlgEquiv.mul_apply]
      rw [hxi z hz, hn2 z hz, hx z hz]
  refine ⟨hH, ?_⟩
  have := hka.2.2.2.2 x⁻¹ (x * n * x⁻¹) hxi hH
  rw [show x⁻¹ * (x * n * x⁻¹) * x⁻¹⁻¹ = n by group, hn3, zero_mul] at this
  exact this.symm

theorem pow_mem_kummerCharacter_kernel {N : ℕ} (hNp : ¬ p ∣ N) (hy0 : y ≠ 0) {b : RatFunc F}
    (hy : y ^ N = algebraMap (RatFunc F) (Cl (RatFunc F)) b)
    {ka : GK (RatFunc F) → ZMod l} (hka : ka ∈ ContinuousModLCharacterSet om io ep y ∅) (a : GK (RatFunc F))
    (ha : ∀ z ∈ kSet (K := RatFunc F) p, a z = z) :
    a ^ (N * l) ∈ KummerCharacterKernel om io ep y ∅ hka := by
  have hp : p.Prime := Fact.out
  obtain ⟨h1, -⟩ := apply_div_root_mem_kSet hp hNp hy0 hy a
  have hH : FixesGeneratorAndConstants p y (a ^ N) := by
    refine ⟨?_, fun z hz => ?_⟩
    · rw [kummerCharacterInertia_pow hp hNp hy0 hy a ha N]
      have : (a y / y) ^ N = 1 := by
        obtain ⟨-, h2⟩ := apply_div_root_mem_kSet hp hNp hy0 hy a
        rw [div_pow, ← map_pow, hy, AlgEquiv.commutes, div_self]
        rw [← hy]; exact pow_ne_zero _ hy0
      rw [this, one_mul]
    · exact pow_fixes_constants a ha N z hz
  rw [pow_mul]
  refine ⟨fixesGeneratorAndConstants_pow hH l, ?_⟩
  rw [character_pow_of_fixesGeneratorAndConstants om io ep y ∅ hka hH l]
  simp

end

end LFunctionModPrime
end G
end PadicSections
