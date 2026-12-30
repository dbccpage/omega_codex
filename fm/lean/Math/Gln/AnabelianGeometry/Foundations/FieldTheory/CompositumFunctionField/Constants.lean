import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisClosureCompositum.DegreeZero
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantExtension.Constants
import Gln.AnabelianGeometry.Foundations.FieldTheory.CompositumFunctionField.ClosureConstants
import Gln.AnabelianGeometry.Foundations.FieldTheory.CompositumFunctionField.CompositumFinite

noncomputable section

namespace PadicSections
namespace G
namespace CompositumConstantField

open HE KummerReductionSourceData Polynomial FrobeniusFixedAlgebraic GaloisClosureFinite FiniteGenerationAscent

theorem compositumConstantField_K3c (p n : ℕ) [Fact p.Prime] {K' : Type} [Field K']
    (K2 : IntermediateField K' (Cl K')) (k : Type) [Field k] [Algebra k K2] (y : K2)
    (k3 : Type) [Field k3] [Algebra k3 (constantExtensionInClosure K2 p n)]
    (hF3 : B.IsFunField k3 (constantExtensionInClosure K2 p n)) :
    letI := closureAlgebra (constantExtensionInClosure K2 p n) k3
    haveI := isScalarTower_closureAlgebra (constantExtensionInClosure K2 p n) k3
    ∀ b : constantExtensionInClosure K2 p n, ∀ e : ℕ, 1 ≤ e → b ^ (p ^ e) = b →
      ∃ s : k3, algebraMap k3 (galoisConstantCompositum K2 k y p n) s =
        algebraMap (constantExtensionInClosure K2 p n) (galoisConstantCompositum K2 k y p n) b := by
  letI := closureAlgebra (constantExtensionInClosure K2 p n) k3
  haveI := isScalarTower_closureAlgebra (constantExtensionInClosure K2 p n) k3
  intro b e he hbe
  obtain ⟨s, hs⟩ := hF3.2.2 b (isAlgebraic_of_frobenius_pow_fixed k3 p he hbe)
  refine ⟨s, ?_⟩
  rw [IsScalarTower.algebraMap_apply k3 (constantExtensionInClosure K2 p n) (galoisConstantCompositum K2 k y p n), hs]

theorem compositumConstantField_alg (p n : ℕ) [Fact p.Prime] {K' : Type} [Field K']
    (K2 : IntermediateField K' (Cl K')) (k : Type) [Field k] [Algebra k K2] (y : K2)
    [Finite k] (hch : CharP k p)
    (hsep : Algebra.IsSeparable (IntermediateField.adjoin k {y}) K2)
    (k3 : Type) [Field k3] [Algebra k3 (constantExtensionInClosure K2 p n)]
    (hF3 : B.IsFunField k3 (constantExtensionInClosure K2 p n)) :
    letI := closureAlgebra (constantExtensionInClosure K2 p n) k3
    haveI := isScalarTower_closureAlgebra (constantExtensionInClosure K2 p n) k3
    Algebra.IsAlgebraic (IntermediateField.adjoin k3
      {(algebraMap (constantExtensionInClosure K2 p n) (galoisConstantCompositum K2 k y p n)
        (IntermediateField.inclusion (le_constantExtension K2 p n) y))}) (galoisConstantCompositum K2 k y p n) := by
  letI := closureAlgebra (constantExtensionInClosure K2 p n) k3
  haveI := isScalarTower_closureAlgebra (constantExtensionInClosure K2 p n) k3
  haveI := hsep
  letI : Algebra K2 (galoisConstantCompositum K2 k y p n) :=
    ((algebraMap (constantExtensionInClosure K2 p n) (galoisConstantCompositum K2 k y p n)).comp
      (IntermediateField.inclusion (le_constantExtension K2 p n)).toRingHom).toAlgebra
  let φ : (galoisConstantCompositum K2 k y p n) →ₐ[K2] Cl K' :=
    { toRingHom := (galoisConstantCompositum K2 k y p n).val.toRingHom, commutes' := fun _ => rfl }
  haveI : Algebra.IsAlgebraic K2 (galoisConstantCompositum K2 k y p n) := ⟨fun z =>
    ((isIntegral_algHom_iff φ (galoisConstantCompositum K2 k y p n).val.injective).mp
      (Algebra.IsIntegral.isIntegral (R := K') (z : Cl K')).tower_top).isAlgebraic⟩
  refine isAlgebraic_adjoin_algebraMap_simple (F := IntermediateField.adjoin k {y}) (M := K2) y
    (fun c => c.2) (fun t => ?_)
  haveI : Fintype k := Fintype.ofFinite k
  obtain ⟨m, -, hm⟩ := FiniteField.card k p
  obtain ⟨s, hs⟩ := compositumConstantField_K3c p n K2 k y k3 hF3
    (IntermediateField.inclusion (le_constantExtension K2 p n) (algebraMap k K2 t))
    m m.2 (by rw [← map_pow, ← map_pow, ← hm, FiniteField.pow_card])
  exact ⟨s, hs⟩

theorem compositumConstantField_const (p n : ℕ) [Fact p.Prime] {K' : Type} [Field K']
    (K2 : IntermediateField K' (Cl K')) (k : Type) [Field k] [Algebra k K2] (y : K2)
    (hn1 : 1 ≤ n) (hCl : CharP (Cl K') p)
    (hcons : ∀ x : Cl K', x ∈ constantExtensionInClosure (galoisClosureOverAdjoin K2 k y) p n →
      (∃ m : ℕ, 1 ≤ m ∧ x ^ (p ^ m) = x) → x ^ (p ^ n) = x)
    (k3 : Type) [Field k3] [Algebra k3 (constantExtensionInClosure K2 p n)] [Finite k3]
    (hF3 : B.IsFunField k3 (constantExtensionInClosure K2 p n)) :
    letI := closureAlgebra (constantExtensionInClosure K2 p n) k3
    haveI := isScalarTower_closureAlgebra (constantExtensionInClosure K2 p n) k3
    ∀ a : galoisConstantCompositum K2 k y p n, IsAlgebraic k3 a →
      a ∈ Set.range (algebraMap k3 (galoisConstantCompositum K2 k y p n)) := by
  letI := closureAlgebra (constantExtensionInClosure K2 p n) k3
  haveI := isScalarTower_closureAlgebra (constantExtensionInClosure K2 p n) k3
  intro a ha
  haveI : CharP (galoisConstantCompositum K2 k y p n) p :=
    (RingHom.charP_iff_charP (algebraMap (galoisConstantCompositum K2 k y p n) (Cl K')) p).mpr hCl
  obtain ⟨m, hm, ham⟩ := exists_frobenius_pow_fixed_of_isAlgebraic (k := k3) p ha
  have haCl : (a : Cl K') ^ (p ^ m) = a := congrArg Subtype.val ham
  have hmem : (a : Cl K') ∈ constantExtensionInClosure (galoisClosureOverAdjoin K2 k y) p n := by
    have h1 : (a : Cl K') ∈ constantExtensionInClosure K2 p n ⊔ galoisClosureOverAdjoin K2 k y := a.2
    have h2 : constantExtensionInClosure K2 p n ⊔ galoisClosureOverAdjoin K2 k y ≤
        constantExtensionInClosure (galoisClosureOverAdjoin K2 k y) p n :=
      sup_le (sup_le ((le_galoisClosureOverAdjoin K2 k y).trans le_sup_left) le_sup_right)
        le_sup_left
    exact h2 h1
  have hn' : (a : Cl K') ^ (p ^ n) = a := hcons a hmem ⟨m, hm, haCl⟩
  have haK3 : (a : Cl K') ∈ constantExtensionInClosure K2 p n :=
    (le_sup_right : _ ≤ constantExtensionInClosure K2 p n) (IntermediateField.subset_adjoin K' _ hn')
  have hb : (⟨a, haK3⟩ : constantExtensionInClosure K2 p n) ^ (p ^ n) = ⟨a, haK3⟩ :=
    Subtype.ext (by rw [IntermediateField.coe_pow]; exact hn')
  obtain ⟨s, hs⟩ := compositumConstantField_K3c p n K2 k y k3 hF3 ⟨a, haK3⟩ n hn1 hb
  exact ⟨s, hs.trans (Subtype.ext rfl)⟩

end CompositumConstantField
end G
end PadicSections
