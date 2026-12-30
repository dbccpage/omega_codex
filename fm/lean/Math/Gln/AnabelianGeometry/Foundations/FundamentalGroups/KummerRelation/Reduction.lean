import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeometricReconstruction.Reduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeometricTower.KummerRelation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeometricTower.KummerRelationMultiplicative
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeometricTower.KummerRelationPowers

noncomputable section

namespace PadicSections
namespace G

def CompatibleRootsOfUnity : Prop :=
  ∀ (l : ℕ) (k : Type) [Field k], IsAlgClosed k → l.Prime → (l : k) ≠ 0 →
    ∃ z : ℕ → k, isCompatiblePrimitiveRoots l z

def TowerIntegral : Prop :=
  ∀ (l : ℕ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A],
    Algebra.IsAlgebraic L A → Algebra.IsIntegral L (maximalProLExtension k L A l)

def TowerPrimeDivisible : Prop :=
  ∀ (l : ℕ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A],
    IsAlgClosed k → IsAlgClosed A → Algebra.IsAlgebraic L A → l.Prime → (l : k) ≠ 0 →
    ∀ (f : maximalProLExtension k L A l) (a : ℕ), ∃ y : maximalProLExtension k L A l, y ^ (l ^ a) = f

def GaloisFixesRootsOfUnity : Prop :=
  ∀ (l : ℕ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A],
    IsAlgClosed k → l.Prime → (l : k) ≠ 0 →
    ∀ (g : fullTowerGaloisGroup k L A l) (a : ℕ) (ζ : maximalProLExtension k L A l), ζ ^ (l ^ a) = 1 → g ζ = ζ

theorem natCast_prime_ne_zero_of_ne_char₂ {k : Type} [Field k] {p l : ℕ} [CharP k p] (hp : p.Prime)
    (hl : l.Prime) (hlp : l ≠ p) : (l : k) ≠ 0 := by
  intro h
  rw [CharP.cast_eq_zero_iff k p] at h
  exact hlp ((Nat.prime_dvd_prime_iff_eq hp hl).1 h).symm

theorem proLTowerConstant_compatible_primitiveRoots {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    {l : ℕ} {z : ℕ → k} (hz : isCompatiblePrimitiveRoots l z) :
    ∀ a, IsPrimitiveRoot (proLTowerConstant k L A l (z a)) (l ^ a) ∧
      proLTowerConstant k L A l (z (a + 1)) ^ l = proLTowerConstant k L A l (z a) := by
  intro a
  let f : k →+* maximalProLExtension k L A l := (algebraMap L (maximalProLExtension k L A l)).comp (algebraMap k L)
  refine ⟨(hz a).1.map_of_injective (f := f) f.injective, ?_⟩
  show f (z (a + 1)) ^ l = f (z a)
  rw [← map_pow, (hz a).2]

theorem towerKummerRelationExists_of (hR : CompatibleRootsOfUnity) (hI : TowerIntegral) (hD : TowerPrimeDivisible) (hF : GaloisFixesRootsOfUnity) :
    TowerKummerRelationExists := by
  intro p l k L A k' L' A' _ _ _ _ _ _ _ _ _ _ al h
  obtain ⟨hp, hl, hlp, ⟨hk, hc, -, hA, hAl, -⟩, ⟨hk', hc', -, hA', hAl', -⟩, -, -⟩ := h
  have h10 : (l : k) ≠ 0 := natCast_prime_ne_zero_of_ne_char₂ hp hl hlp
  have h20 : (l : k') ≠ 0 := natCast_prime_ne_zero_of_ne_char₂ hp hl hlp
  have := hI l k L A hAl
  have := hI l k' L' A' hAl'
  obtain ⟨z, hz⟩ := hR l k hk hl h10
  obtain ⟨z', hz'⟩ := hR l k' hk' hl h20
  have hZ := proLTowerConstant_compatible_primitiveRoots (L := L) (A := A) hz
  have hZ' := proLTowerConstant_compatible_primitiveRoots (L := L') (A := A') hz'
  have hF₂ := hF l k L A hk hl h10
  have hF₁ := hF l k' L' A' hk' hl h20
  have hD₂ := hD l k L A hk hA hAl hl h10
  have hD₁ := hD l k' L' A' hk' hA' hAl' hl h20
  refine ⟨z, z', hz, hz', fun S _ a => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact fun f hf hf0 => exists_abstractKummerRelation_right al hl _ _ (fun a => (hZ a).1) (fun a => (hZ' a).1)
      hF₂ hF₁ hD₂ S a f hf hf0
  · exact fun f' hf' hf0 => exists_abstractKummerRelation_left al hl _ _ (fun a => (hZ a).1) (fun a => (hZ' a).1)
      hF₂ hF₁ hD₁ S a f' hf' hf0
  · exact fun f₁ hf₁ f₂ _ f₁' _ f₂' _ h1 h2 => abstractKummerRelation_mul al hl _ _ (fun a => (hZ a).1)
      (fun a => (hZ' a).1) hD₂ hD₁ S a f₁ hf₁ f₂ f₁' f₂' h1 h2
  · exact fun f hf f' hf' h => abstractKummerRelation_pow al hl _ _ (fun a => (hZ a).1) (fun a => (hZ' a).1)
      hD₂ hD₁ S a f hf f' hf' h
  · exact fun f f' h => abstractKummerRelation_of_succ al hl _ _ hZ hZ' hD₂ hD₁ S a f f' h
  · exact fun ga f _ f' h => abstractKummerRelation_conj al _ _ hF₂ hF₁ (fun a => (hZ a).1.pow_eq_one)
      (fun a => (hZ' a).1.pow_eq_one) S a ga f f' h

end G
end PadicSections

end
