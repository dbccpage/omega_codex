import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantBaseChange.RootApproximation

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE Polynomial

section K3

variable {K' : Type} [Field K'] (K2 : IntermediateField K' (Cl K')) (k : Type) [Field k]
  [Algebra k K2] (p n : ℕ)

theorem eval_constantsEmbedding_eq_zero_iff_isRoot (Q : k[X]) (b : constantExtensionInClosure K2 p n) :
    Q.eval₂ (constantsEmbedding₂ K2 k) (b : Cl K') = 0 ↔ (Q.map (constantsToConstantExtension K2 k p n)).IsRoot b := by
  rw [IsRoot]
  constructor
  · intro h
    apply ((constantExtensionInClosure K2 p n).val : constantExtensionInClosure K2 p n →ₐ[K'] Cl K').toRingHom.injective
    rw [map_zero, ← Polynomial.eval_map_apply, Polynomial.map_map, constantsToConstantExtension_comp, eval_map]
    exact h
  · intro h
    have := congrArg ((constantExtensionInClosure K2 p n).val : constantExtensionInClosure K2 p n →ₐ[K'] Cl K').toRingHom h
    rw [map_zero, ← Polynomial.eval_map_apply, Polynomial.map_map, constantsToConstantExtension_comp,
      eval_map] at this
    exact this

def nonzeroRootsInExtension (Q : k[X]) : Set (constantExtensionInClosure K2 p n) :=
  {a | a ≠ 0 ∧ Q.eval₂ (constantsEmbedding₂ K2 k) (a : Cl K') = 0}

theorem nonzeroRootsInExtension_finite (Q : k[X]) (hQ : Q ≠ 0) : (nonzeroRootsInExtension K2 k p n Q).Finite := by
  classical
  refine ((Q.map (constantsToConstantExtension K2 k p n)).roots.toFinset.finite_toSet).subset ?_
  intro a ha
  simp only [Finset.mem_coe, Multiset.mem_toFinset]
  rw [mem_roots (Polynomial.map_ne_zero hQ)]
  exact (eval_constantsEmbedding_eq_zero_iff_isRoot K2 k p n Q a).1 ha.2

theorem mem_range_algebraMap_of_pow_eq_self (hp : p.Prime) (hn : 1 ≤ n) (k3 : Type) [Field k3]
    [Algebra k3 (constantExtensionInClosure K2 p n)] (hF : B.IsFunField k3 (constantExtensionInClosure K2 p n))
    (a : constantExtensionInClosure K2 p n) (ha : (a : Cl K') ^ (p ^ n) = a) :
    a ∈ Set.range (algebraMap k3 (constantExtensionInClosure K2 p n)) := by
  apply hF.2.2 a
  refine ⟨X ^ (p ^ n) - X, FiniteField.X_pow_card_sub_X_ne_zero k3 (by
    have := two_le_prime_pow₂ hp hn; omega), ?_⟩
  simp only [map_sub, map_pow, aeval_X]
  rw [sub_eq_zero]
  apply Subtype.val_injective
  simpa using ha

def constantsPreimage (k3 : Type) [Field k3] [Algebra k3 (constantExtensionInClosure K2 p n)]
    (A : Set (constantExtensionInClosure K2 p n)) (hA : A.Finite) : Finset k3 :=
  hA.toFinset.preimage (algebraMap k3 (constantExtensionInClosure K2 p n))
    (algebraMap k3 (constantExtensionInClosure K2 p n)).injective.injOn

theorem mem_constantsPreimage_iff (k3 : Type) [Field k3] [Algebra k3 (constantExtensionInClosure K2 p n)]
    (A : Set (constantExtensionInClosure K2 p n)) (hA : A.Finite) (b : k3) :
    b ∈ constantsPreimage K2 p n k3 A hA ↔ algebraMap k3 (constantExtensionInClosure K2 p n) b ∈ A := by
  simp [constantsPreimage]

theorem zero_notMem_constantsPreimage (k3 : Type) [Field k3] [Algebra k3 (constantExtensionInClosure K2 p n)]
    (A : Set (constantExtensionInClosure K2 p n)) (hA : A.Finite) (h0 : (0 : constantExtensionInClosure K2 p n) ∉ A) :
    (0 : k3) ∉ constantsPreimage K2 p n k3 A hA := by
  rw [mem_constantsPreimage_iff, map_zero]
  exact h0

theorem SS_constantsPreimage_eq (k3 : Type) [Field k3] [Algebra k3 (constantExtensionInClosure K2 p n)] [Finite k3]
    (y : constantExtensionInClosure K2 p n) (A : Set (constantExtensionInClosure K2 p n)) (hA : A.Finite)
    (hAr : A ⊆ Set.range (algebraMap k3 (constantExtensionInClosure K2 p n))) :
    NonUnitPlacesOfTranslates k3 y (constantsPreimage K2 p n k3 A hA) =
      {w | w ≠ ⊤ ∧ (w.valuation y ≠ 1 ∨ ∃ a ∈ A, w.valuation (y - a) ≠ 1)} := by
  ext w
  simp only [NonUnitPlacesOfTranslates, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hw, h⟩
    refine ⟨hw.1, h.imp id ?_⟩
    rintro ⟨b, hb, hv⟩
    exact ⟨_, (mem_constantsPreimage_iff K2 p n k3 A hA b).1 hb, hv⟩
  · rintro ⟨hw, h⟩
    refine ⟨mem_Pl_of_ne_top w hw, h.imp id ?_⟩
    rintro ⟨a, ha, hv⟩
    obtain ⟨b, rfl⟩ := hAr ha
    exact ⟨b, (mem_constantsPreimage_iff K2 p n k3 A hA b).2 ha, hv⟩

end K3

end KummerReductionSourceData
end G
end PadicSections
