import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.PicardTorsion.KummerPairingStatements

noncomputable section

namespace PadicSections
namespace G
namespace KummerSubcoverDuality

open B V K UnramifiedGaloisCover FrobeniusTraceConstantExtension

def RootExistence : Prop :=
  ∀ (k K F' : Type) [Field k] [IsAlgClosed k] [Field K] [Field F'] [Algebra k K] [Algebra k F']
    [Algebra K F'] [IsScalarTower k K F'], IsAlgebraicOverFiniteField k → IsFunField k K → UnramifiedGaloisCover₂ k K F' →
    ∀ l c : ℕ, l.Prime → 1 ≤ c → (l : k) ≠ 0 →
    ∀ (Om : Type) [Field Om] [Algebra K Om] [IsAlgClosure K Om] (ζ : k)
      (kp : (Om ≃ₐ[K] Om) → (Pic0Tors k K (l ^ c) →+ ZMod (l ^ c))) (j : F' →ₐ[K] Om)
      (rs : (Om ≃ₐ[K] Om) → (F' ≃ₐ[K] F')), KummerPairingData (l ^ c) Om ζ kp F' j rs →
    ∀ (x : Pic0Tors k K (l ^ c)) (D : DegreeZeroDivisors k K) (f : K), DegreeZeroClass D = (x : PicardZero k K) → f ≠ 0 →
      IsDivOf k K f ((l ^ c) • (D : HDiv k K)) →
      ∃ y : F', y ^ (l ^ c) = algebraMap K F' f ∧
        ∀ σ, rs σ y = algebraMap k F' ζ ^ (kp σ x).val * y

def KummerSubcoverUnramified : Prop :=
  ∀ (k K F' : Type) [Field k] [IsAlgClosed k] [Field K] [Field F'] [Algebra k K] [Algebra k F']
    [Algebra K F'] [IsScalarTower k K F'], IsAlgebraicOverFiniteField k → IsFunField k K →
    ∀ c : UnramifiedGaloisCover₂ k K F', ∀ l cc : ℕ, l.Prime → 1 ≤ cc → (l : k) ≠ 0 →
    ∀ (Om : Type) [Field Om] [Algebra K Om] [IsAlgClosure K Om] (ζ : k)
      (kp : (Om ≃ₐ[K] Om) → (Pic0Tors k K (l ^ cc) →+ ZMod (l ^ cc))) (j : F' →ₐ[K] Om)
      (rs : (Om ≃ₐ[K] Om) → (F' ≃ₐ[K] F')), KummerPairingData (l ^ cc) Om ζ kp F' j rs →
    ∀ (x : Pic0Tors k K (l ^ cc)) (σ₁ : Om ≃ₐ[K] Om), kp σ₁ x = 1 →
    ∀ (f : K) (y : F'), f ≠ 0 → y ^ (l ^ cc) = algebraMap K F' f →
      (∀ σ, rs σ y = algebraMap k F' ζ ^ (kp σ x).val * y) →
      IsFunField k (IntermediateField.adjoin K ({y} : Set F')) ∧
      Module.finrank K (IntermediateField.adjoin K ({y} : Set F')) = l ^ cc ∧
      ∃ (c1 : UnramifiedGaloisCover₂ k K (IntermediateField.adjoin K ({y} : Set F')))
        (c' : UnramifiedGaloisCover₂ k (IntermediateField.adjoin K ({y} : Set F')) F')
        (τ : IntermediateField.adjoin K ({y} : Set F') ≃ₐ[K]
          IntermediateField.adjoin K ({y} : Set F')),
        (∀ σ, σ ∈ Subgroup.zpowers τ) ∧
        τ (IntermediateField.AdjoinSimple.gen K y) =
          algebraMap k _ ζ * IntermediateField.AdjoinSimple.gen K y ∧
        (∀ P : HPlace k F', c.res P = c1.res (c'.res P)) ∧
        ∀ σ (w : IntermediateField.adjoin K ({y} : Set F')),
          rs σ (w : F') = ((τ ^ (kp σ x).val) w : F')

def CyclicCoverEvaluation : Prop :=
  ∀ (k K K₁ : Type) [Field k] [IsAlgClosed k] [Field K] [Field K₁] [Algebra k K] [Algebra k K₁]
    [Algebra K K₁] [IsScalarTower k K K₁], IsFunField k K → IsFunField k K₁ →
    ∀ (c1 : UnramifiedGaloisCover₂ k K K₁) (n : ℕ) (ζ : k), 1 ≤ n → (n : k) ≠ 0 → IsPrimitiveRoot ζ n →
    ∀ τ : K₁ ≃ₐ[K] K₁, (∀ σ, σ ∈ Subgroup.zpowers τ) → Module.finrank K K₁ = n →
    ∀ (D D' : DegreeZeroDivisors k K) (f f' : K) (y : K₁), f ≠ 0 → f' ≠ 0 →
      IsDivOf k K f (n • (D : HDiv k K)) → IsDivOf k K f' (n • (D' : HDiv k K)) →
      y ^ n = algebraMap K K₁ f → τ y = algebraMap k K₁ ζ * y →
    ∀ (M : HDiv k K₁) (h : K₁) (a : k), h ≠ 0 → a ≠ 0 →
      IsDivOf k K₁ h (HDiv.push (ConstantPreservingAut₄ τ) M - M - c1.pull (D' : HDiv k K)) →
      algebraMap K K₁ f' * ConjugateProduct K h = algebraMap k K₁ a →
    ∀ e : PicardZero k K → PicardZero k K → k, IsWeilPairingOfLevel n e →
      e (DegreeZeroClass D) (DegreeZeroClass D') = ζ ^ (-HDiv.deg M)

def PullbackFamilyCommutatorFormula : Prop :=
  ∀ (k K K₁ F' : Type) [Field k] [IsAlgClosed k] [Field K] [Field K₁] [Field F'] [Algebra k K]
    [Algebra k K₁] [Algebra k F'] [Algebra K K₁] [Algebra K F'] [Algebra K₁ F']
    [IsScalarTower k K K₁] [IsScalarTower k K F'] [IsScalarTower k K₁ F'] [IsScalarTower K K₁ F'],
    IsFunField k K → IsFunField k K₁ → IsFunField k F' →
    ∀ (c1 : UnramifiedGaloisCover₂ k K K₁) (c' : UnramifiedGaloisCover₂ k K₁ F') (c : UnramifiedGaloisCover₂ k K F'),
      (∀ P : HPlace k F', c.res P = c1.res (c'.res P)) →
    ∀ (n : ℕ) (ζ : k), 1 ≤ n → (n : k) ≠ 0 → IsPrimitiveRoot ζ n →
    ∀ τ : K₁ ≃ₐ[K] K₁, (∀ σ, σ ∈ Subgroup.zpowers τ) → Module.finrank K K₁ = n →
    ∀ i : (F' ≃ₐ[K] F') → ZMod n,
      (∀ ρ (w : K₁), ρ (algebraMap K₁ F' w) = algebraMap K₁ F' ((τ ^ (i ρ).val) w)) →
    ∀ (D' : HDiv k K) (f' : K) (z : F') (i' : (F' ≃ₐ[K] F') → ZMod n), f' ≠ 0 →
      IsDivOf k K f' (n • D') → z ^ n = algebraMap K F' f' →
      (∀ ρ, ρ z = algebraMap k F' ζ ^ (i' ρ).val * z) →
    ∀ (M : HDiv k K₁) (h : K₁), h ≠ 0 →
      IsDivOf k K₁ h (HDiv.push (ConstantPreservingAut₄ τ) M - M - c1.pull D') →
    ∃ H : (F' ≃ₐ[K] F') → F', IsFam (c'.pull M) H ∧
      ∀ ρ ρ', omega H ρ ρ' = algebraMap k F' (ζ ^ (i' ρ * i ρ' - i' ρ' * i ρ).val)

def PicTorsionDualBasis : Prop :=
  ∀ (k K F' : Type) [Field k] [IsAlgClosed k] [Field K] [Field F'] [Algebra k K] [Algebra k F']
    [Algebra K F'] [IsScalarTower k K F'], IsAlgebraicOverFiniteField k → IsFunField k K → UnramifiedGaloisCover₂ k K F' →
    ∀ l c : ℕ, l.Prime → 1 ≤ c → (l : k) ≠ 0 →
    ∀ (Om : Type) [Field Om] [Algebra K Om] [IsAlgClosure K Om] (ζ : k)
      (kp : (Om ≃ₐ[K] Om) → (Pic0Tors k K (l ^ c) →+ ZMod (l ^ c))) (j : F' →ₐ[K] Om)
      (rs : (Om ≃ₐ[K] Om) → (F' ≃ₐ[K] F')), KummerPairingData (l ^ c) Om ζ kp F' j rs →
    ∃ (b : ℕ) (D : Fin b → Pic0Tors k K (l ^ c)) (σ : Fin b → (Om ≃ₐ[K] Om)),
      (∀ i i', kp (σ i) (D i') = if i = i' then 1 else 0) ∧
      (∀ x : Pic0Tors k K (l ^ c), x = ∑ i, (kp (σ i) x).val • D i) ∧
      (∀ ρ ρ', rs (ρ * ρ') = rs ρ * rs ρ') ∧
      ∀ (G : Type) [AddCommGroup G] (T : (F' ≃ₐ[K] F') → G), (∀ σ τ, T (σ * τ) = T σ + T τ) →
        ∀ ρ, T (rs ρ) = ∑ i, (kp ρ (D i)).val • T (rs (σ i))

def TraceInDualBases : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (J : Type) [AddCommGroup J] (b : ℕ) (D : Fin b → J)
    (κ : Fin b → (J →+ ZMod n)), (∀ i i', κ i (D i') = if i = i' then 1 else 0) →
    (∀ x : J, x = ∑ i, (κ i x).val • D i) →
    ∀ (M : Type) [AddCommGroup M] [Module (ZMod n) M] (eM : M ≃+ J) (φ : M →ₗ[ZMod n] M),
      LinearMap.trace (ZMod n) M φ = ∑ i, κ i (eM (φ (eM.symm (D i))))

end KummerSubcoverDuality
end G
end PadicSections
