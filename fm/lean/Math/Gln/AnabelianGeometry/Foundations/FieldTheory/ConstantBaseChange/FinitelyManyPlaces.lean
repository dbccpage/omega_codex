import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantBaseChange.Part02

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE Polynomial

section K3

variable {K' : Type} [Field K'] (K2 : IntermediateField K' (Cl K')) (k : Type) [Field k]
  [Algebra k K2] (p n : ℕ)

theorem exists_constant_coe_eq_nonzero_root (hp : p.Prime) (hn : 1 ≤ n) (Q N : k[X]) (hNQ : N ∣ Q) (hQ : Q ≠ 0)
    (hpow : ∀ a : Cl K', Q.eval₂ (constantsEmbedding₂ K2 k) a = 0 → a ^ (p ^ n) = a)
    (k3 : Type) [Field k3] [Algebra k3 (constantExtensionInClosure K2 p n)]
    (hF : B.IsFunField k3 (constantExtensionInClosure K2 p n)) :
    ∀ a : Cl K', a ≠ 0 → N.eval₂ (constantsEmbedding₂ K2 k) a = 0 →
      ∃ b ∈ constantsPreimage K2 p n k3 (nonzeroRootsInExtension K2 k p n Q) (nonzeroRootsInExtension_finite K2 k p n Q hQ),
        ((algebraMap k3 (constantExtensionInClosure K2 p n) b : constantExtensionInClosure K2 p n) : Cl K') = a := by
  intro a ha0 ha
  obtain ⟨c, rfl⟩ := hNQ
  have hQa : (N * c).eval₂ (constantsEmbedding₂ K2 k) a = 0 := by
    rw [eval₂_mul, ha, zero_mul]
  have hap := hpow a hQa
  set a' : constantExtensionInClosure K2 p n := ⟨a, mem_constantExtension_of_pow_eq_self K2 p n a hap⟩
  have ha'R : a' ∈ nonzeroRootsInExtension K2 k p n (N * c) :=
    ⟨fun h => ha0 (congrArg Subtype.val h), hQa⟩
  obtain ⟨b, hb⟩ := mem_range_algebraMap_of_pow_eq_self K2 p n hp hn k3 hF a' hap
  refine ⟨b, ?_, by rw [hb]⟩
  rw [mem_constantsPreimage_iff, hb]
  exact ha'R

theorem nonzeroRootsInExtension_subset_range (hp : p.Prime) (hn : 1 ≤ n) (Q : k[X])
    (hpow : ∀ a : Cl K', Q.eval₂ (constantsEmbedding₂ K2 k) a = 0 → a ^ (p ^ n) = a)
    (k3 : Type) [Field k3] [Algebra k3 (constantExtensionInClosure K2 p n)]
    (hF : B.IsFunField k3 (constantExtensionInClosure K2 p n)) :
    nonzeroRootsInExtension K2 k p n Q ⊆ Set.range (algebraMap k3 (constantExtensionInClosure K2 p n)) :=
  fun a ha => mem_range_algebraMap_of_pow_eq_self K2 p n hp hn k3 hF a (hpow _ ha.2)

theorem extraPlacesOfRoots_finite (hAb : FiniteValuationsAbove) [Finite k] (hp : p.Prime) (hn : 1 ≤ n)
    [FiniteDimensional K' K2] (y : K2) (hy : y ≠ 0) (Q : k[X]) (hQy : aeval y Q ≠ 0)
    (hpow : ∀ a : Cl K', Q.eval₂ (constantsEmbedding₂ K2 k) a = 0 → a ^ (p ^ n) = a)
    (U : Set (ValuationSubring K2)) (hU : U.Finite)
    (hUdef : ∀ u : ValuationSubring K2, u ≠ ⊤ → (u.valuation y ≠ 1 ∨ u.valuation (aeval y Q) ≠ 1) →
      u ∈ U) : (extraPlacesOfRoots K2 k p n y Q).Finite := by
  letI : Algebra K2 (constantExtensionInClosure K2 p n) := (constantExtensionInclusion₂ K2 p n).toAlgebra
  have : FiniteDimensional K' (constantExtensionInClosure K2 p n) := finiteDimensional_constantExtension K2 p n hp hn
  have : IsScalarTower K' K2 (constantExtensionInClosure K2 p n) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hfd : FiniteDimensional K2 (constantExtensionInClosure K2 p n) :=
    Module.Finite.of_restrictScalars_finite K' K2 (constantExtensionInClosure K2 p n)
  refine (hU.biUnion (fun u _ => hAb K2 (constantExtensionInClosure K2 p n) hfd u)).subset ?_
  intro w hw
  obtain ⟨h1, h2⟩ := comap_ne_top_and_valuation_ne_one K2 k p n hp hn Q hpow y hy hQy w hw
  exact Set.mem_biUnion (hUdef _ h1 h2) rfl

end K3

end KummerReductionSourceData
end G
end PadicSections
