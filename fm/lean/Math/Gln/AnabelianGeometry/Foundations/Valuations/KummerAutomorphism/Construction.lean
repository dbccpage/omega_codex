import Gln.AnabelianGeometry.Foundations.Valuations.KummerAutomorphism.MinimalPolynomial
import Gln.AnabelianGeometry.Foundations.Valuations.KummerAutomorphism.CompatibleRoots

namespace PadicSections
namespace G

open Polynomial IntermediateField

variable {F A : Type} [Field F] [Field A] [Algebra F A] [IsAlgClosed A]

theorem exists_algHom_apply_eq_root_of_unity_mul [Algebra.IsAlgebraic F A] (W : ValuationSubring A) {t : F} (ht0 : t ≠ 0)
    (hvt : W.valuation (algebraMap F A t) < 1)
    (hpar : ∀ x : F, x ≠ 0 → ∃ n : ℤ,
      W.valuation (algebraMap F A x) = W.valuation (algebraMap F A t) ^ n)
    (p : ℕ) (y ζ : ℕ → A) (h0 : y 0 = algebraMap F A t)
    (hS : ∀ k, y (k + 1) ^ PrimeToStepFactor p k = y k) (hζ : ∀ k, ζ k ^ PrimeToCofinalChain p k = 1)
    (hζS : ∀ k, ζ (k + 1) ^ PrimeToStepFactor p k = ζ k) :
    ∃ Φ : A →ₐ[F] A, ∀ k, Φ (y k) = ζ k * y k := by
  have hyN := pow_primeToCofinalChain_eq_of_compatible h0 hS
  have hK : ∀ s : A, IsIntegral F s ∧ ((minpoly F s).map (algebraMap F A)).Splits :=
    fun s => ⟨Algebra.IsIntegral.isIntegral s, IsAlgClosed.splits _⟩
  have hφ : ∀ k, ∃ φ : adjoin F {y k} →ₐ[F] A,
      φ ⟨y k, subset_adjoin F _ rfl⟩ = ζ k * y k := by
    intro k
    have hmin := minpoly_eq_X_pow_sub_C_of_parameter W ht0 hvt hpar (primeToCofinalChain_pos p k) (hyN k)
    refine exists_algHom_adjoin_of_splits_of_aeval (fun s _ => hK s) _ ?_
    rw [hmin]; simp [mul_pow, hζ k, hyN k]
  choose φ hφ using hφ
  let L : ℕ → Lifts F A A := fun k => ⟨adjoin F {y k}, φ k⟩
  have hstep : ∀ k, L k ≤ L (k + 1) := by
    intro k
    have hle : adjoin F {y k} ≤ adjoin F {y (k + 1)} :=
      adjoin_simple_le_iff.mpr (by rw [← hS k]; exact pow_mem (mem_adjoin_simple_self F _) _)
    refine ⟨hle, ?_⟩
    have : (φ (k + 1)).comp (inclusion hle) = φ k := by
      refine adjoin_algHom_ext F fun x hx => ?_
      rw [Set.mem_singleton_iff] at hx
      subst hx
      have e : (inclusion hle ⟨y k, subset_adjoin F _ rfl⟩ : adjoin F {y (k + 1)}) =
          ⟨y (k + 1), subset_adjoin F _ rfl⟩ ^ PrimeToStepFactor p k := Subtype.ext (by simp [hS k])
      rw [AlgHom.comp_apply, e, map_pow, hφ, hφ, mul_pow, hζS, hS]
    intro x
    exact DFunLike.congr_fun this x
  have hmono : Monotone L := monotone_nat_of_le_succ hstep
  have hc : IsChain (· ≤ ·) (Set.range L) := hmono.isChain_range
  obtain ⟨Φ, hΦ⟩ := exists_algHom_of_splits hK (Lifts.union _ hc).emb
  refine ⟨Φ, fun k => ?_⟩
  have hle := Lifts.le_union _ hc (Set.mem_range_self k)
  have hmem : y k ∈ (Lifts.union _ hc).carrier := hle.1 (subset_adjoin F _ rfl)
  have e1 : Φ (y k) = (Lifts.union _ hc).emb ⟨y k, hmem⟩ := DFunLike.congr_fun hΦ ⟨y k, hmem⟩
  rw [e1, ← hφ k]
  exact hle.2 ⟨y k, subset_adjoin F _ rfl⟩

end G
end PadicSections
