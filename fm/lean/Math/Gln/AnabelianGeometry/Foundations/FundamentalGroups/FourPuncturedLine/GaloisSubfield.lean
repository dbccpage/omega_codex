import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FourPuncturedLine.SeparableFixedElement

noncomputable section

namespace PadicSections
namespace G
namespace SeparablePowerGalois

open IntermediateField Polynomial

set_option linter.unusedSectionVars false

variable {k L : Type} [Field k] [Field L] [Algebra k L] [IsAlgClosed L] [Algebra.IsAlgebraic k L]

theorem powFix (p : ℕ) [ExpChar L p] (σ : L ≃ₐ[k] L) (x : L) (n : ℕ)
    (h : σ (x ^ p ^ n) = x ^ p ^ n) : σ x = x := by
  apply (iterateFrobenius L p n).injective
  simp only [iterateFrobenius_def]
  rw [← map_pow, h]

theorem sepPow (p : ℕ) [ExpChar k p] (x : L) : ∃ n : ℕ, IsSeparable k (x ^ p ^ n) := by
  have : ExpChar (separableClosure k L) p :=
    expChar_of_injective_algebraMap (algebraMap k (separableClosure k L)).injective p
  obtain ⟨n, y, hy⟩ :=
    (isPurelyInseparable_iff_pow_mem (separableClosure k L) p).mp inferInstance x
  refine ⟨n, ?_⟩
  rw [← hy]
  exact mem_separableClosure_iff.mp y.2

def E1 (S : Set L) : IntermediateField k L :=
  separableClosure k L ⊓ normalClosure k (adjoin k S) L

theorem E1_fd (S : Set L) (hS : S.Finite) : FiniteDimensional k (E1 (k := k) S) := by
  have : IsAlgClosure k L := ⟨inferInstance, inferInstance⟩
  have : Finite S := hS.to_subtype
  have : FiniteDimensional k (adjoin k S) :=
    finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z
  have : FiniteDimensional k (normalClosure k (adjoin k S) L) :=
    normalClosure.is_finiteDimensional k (adjoin k S) L
  exact FiniteDimensional.of_injective (IntermediateField.inclusion
    (inf_le_right : E1 (k := k) S ≤ _)).toLinearMap
    (fun a b h => Subtype.ext (congrArg Subtype.val h :))

theorem E1_galois (S : Set L) : IsGalois k (E1 (k := k) S) := by
  have : IsAlgClosure k L := ⟨inferInstance, inferInstance⟩
  have hsep : Algebra.IsSeparable k (E1 (k := k) S) :=
    (le_separableClosure_iff k L _).mp inf_le_left
  have hn : Normal k (E1 (k := k) S) := by
    rw [normal_iff_forall_map_le']
    rintro σ _ ⟨x, hx, rfl⟩
    refine ⟨?_, ?_⟩
    · have h1 : IsSeparable k x := mem_separableClosure_iff.mp hx.1
      show (σ : L →ₐ[k] L) x ∈ separableClosure k L
      rw [mem_separableClosure_iff]
      simpa [IsSeparable, minpoly.algEquiv_eq] using h1
    · exact (normal_iff_forall_map_le'.mp (normalClosure.normal k (adjoin k S) L) σ) ⟨x, hx.2, rfl⟩
  exact isGalois_iff.mpr ⟨hsep, hn⟩

theorem E1_fix (p : ℕ) [ExpChar k p] [ExpChar L p] (S : Set L) (σ : L ≃ₐ[k] L)
    (h : ∀ e ∈ E1 (k := k) S, σ e = e) : ∀ s ∈ S, σ s = s := by
  intro s hs
  obtain ⟨n, hn⟩ := sepPow (k := k) p s
  apply powFix p σ s n
  apply h
  refine ⟨mem_separableClosure_iff.mpr hn, ?_⟩
  exact pow_mem (le_normalClosure _ (subset_adjoin k S hs)) _

end SeparablePowerGalois
end G
end PadicSections
