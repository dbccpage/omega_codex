import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairingPerfect.Defs

noncomputable section

namespace PadicSections
namespace G
namespace UnramifiedGaloisCover

open B V K

structure UnramifiedGaloisCover₂ (k F F' : Type) [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
    [Algebra F F'] [IsScalarTower k F F'] where
  hfin : FiniteDimensional F F'
  hgal : IsGalois F F'
  res : HPlace k F' → HPlace k F
  hres : ∀ P' : HPlace k F', LiesOverWithRamificationIndex P' (res P') 1
  exists_place_above₆ : ∀ P : HPlace k F, ∃ W : HPlace k F', res W = P ∧
    ∀ P' : HPlace k F', res P' = P ↔ ∃ τ : F' ≃ₐ[F] F', P' = HPlace.push (ConstantPreservingAut₄ τ) W
  hfree : ∀ (W : HPlace k F') (τ τ' : F' ≃ₐ[F] F'),
    HPlace.push (ConstantPreservingAut₄ τ) W = HPlace.push (ConstantPreservingAut₄ τ') W → τ = τ'

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
  [Algebra F F'] [IsScalarTower k F F']

theorem UnramifiedGaloisCover₂.fib_finite (c : UnramifiedGaloisCover₂ k F F') (P : HPlace k F) : {P' | c.res P' = P}.Finite := by
  have := c.hfin
  obtain ⟨W, -, hW⟩ := c.exists_place_above₆ P
  refine (Set.finite_range fun τ : F' ≃ₐ[F] F' => HPlace.push (ConstantPreservingAut₄ τ) W).subset ?_
  intro P' hP'
  obtain ⟨τ, rfl⟩ := (hW P').1 hP'
  exact ⟨τ, rfl⟩

def UnramifiedGaloisCover₂.push (c : UnramifiedGaloisCover₂ k F F') : HDiv k F' →+ HDiv k F :=
  Finsupp.mapDomain.addMonoidHom c.res

def UnramifiedGaloisCover₂.pull (c : UnramifiedGaloisCover₂ k F F') (D : HDiv k F) : HDiv k F' :=
  Finsupp.ofSupportFinite (fun P' => D (c.res P')) (by
    refine ((D.support.finite_toSet.biUnion fun P _ => c.fib_finite P)).subset ?_
    intro P' hP'
    simp only [Function.mem_support] at hP'
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_coe, Finsupp.mem_support_iff]
    exact ⟨_, hP', rfl⟩)

theorem UnramifiedGaloisCover₂.pull_apply (c : UnramifiedGaloisCover₂ k F F') (D : HDiv k F) (P' : HPlace k F') :
    c.pull D P' = D (c.res P') := rfl

def UnramifiedGaloisCover₂.pullHom (c : UnramifiedGaloisCover₂ k F F') : HDiv k F →+ HDiv k F' where
  toFun := c.pull
  map_zero' := by ext P'; simp [UnramifiedGaloisCover₂.pull_apply]
  map_add' D E := by ext P'; simp [UnramifiedGaloisCover₂.pull_apply]

def DegreePullback : Prop :=
  ∀ (k F F' : Type) [Field k] [IsAlgClosed k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
    [Algebra F F'] [IsScalarTower k F F'], IsFunField k F → IsFunField k F' →
    ∀ (c : UnramifiedGaloisCover₂ k F F') (D : HDiv k F),
      HDiv.deg (c.pull D) = (Module.finrank F F' : ℤ) * HDiv.deg D

def PushPullbackDivisor : Prop :=
  ∀ (k F F' : Type) [Field k] [IsAlgClosed k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
    [Algebra F F'] [IsScalarTower k F F'], IsFunField k F → IsFunField k F' →
    ∀ (c : UnramifiedGaloisCover₂ k F F') (D : HDiv k F), c.push (c.pull D) = Module.finrank F F' • D

def InvariantDivisorIsPullback : Prop :=
  ∀ (k F F' : Type) [Field k] [IsAlgClosed k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
    [Algebra F F'] [IsScalarTower k F F'], IsFunField k F → IsFunField k F' →
    ∀ (c : UnramifiedGaloisCover₂ k F F') (E : HDiv k F'), (∀ τ : F' ≃ₐ[F] F', HDiv.push (ConstantPreservingAut₄ τ) E = E) →
      ∃ D : HDiv k F, E = c.pull D


def IsKummerValue (n : ℕ) (ζ : k) {Om : Type} [Field Om] [Algebra F Om] (σ : Om ≃ₐ[F] Om)
    (x : PicardZero k F) (a : ZMod n) : Prop :=
  ∀ D : DegreeZeroDivisors k F, (QuotientAddGroup.mk D : PicardZero k F) = x → ∀ f : F, f ≠ 0 →
    IsDivOf k F f (n • (D : HDiv k F)) → ∀ r : Om, r ^ n = algebraMap F Om f →
      σ r = algebraMap F Om (algebraMap k F ζ) ^ a.val * r

def KummerPairing : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F], IsFunField k F →
    ∀ (Om : Type) [Field Om] [Algebra F Om] [IsAlgClosure F Om] (l c : ℕ), l.Prime → 1 ≤ c →
      (l : k) ≠ 0 → ∀ ζ : k, IsPrimitiveRoot ζ (l ^ c) →
      ∃ kp : (Om ≃ₐ[F] Om) → (Pic0Tors k F (l ^ c) →+ ZMod (l ^ c)),
        (∀ σ (x : Pic0Tors k F (l ^ c)), IsKummerValue (l ^ c) ζ σ (x : PicardZero k F) (kp σ x)) ∧
        (∀ σ τ, kp (σ * τ) = kp σ + kp τ) ∧ Function.Surjective kp ∧
        ∃ (F' : Type) (_ : Field F') (_ : Algebra k F') (_ : Algebra F F')
          (_ : IsScalarTower k F F') (j : F' →ₐ[F] Om),
          IsFunField k F' ∧ Nonempty (UnramifiedGaloisCover₂ k F F') ∧
          Module.finrank F F' = Nat.card (Pic0Tors k F (l ^ c)) ∧
          ∀ σ, kp σ = 0 ↔ ∀ x : F', σ (j x) = j x

def IsFam (M : HDiv k F') (h : (F' ≃ₐ[F] F') → F') : Prop :=
  ∀ σ, h σ ≠ 0 ∧ IsDivOf k F' (h σ) (HDiv.push (ConstantPreservingAut₄ σ) M - M)

def omega (h : (F' ≃ₐ[F] F') → F') (σ τ : F' ≃ₐ[F] F') : F' :=
  h σ * σ (h τ) / (h τ * τ (h σ))

def CommutatorIsConstant : Prop :=
  ∀ (k F F' : Type) [Field k] [IsAlgClosed k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
    [Algebra F F'] [IsScalarTower k F F'], IsFunField k F → IsFunField k F' → UnramifiedGaloisCover₂ k F F' →
    (∀ σ τ : F' ≃ₐ[F] F', σ * τ = τ * σ) →
    ∀ (M : HDiv k F') (h : (F' ≃ₐ[F] F') → F'), IsFam M h →
      ∀ σ τ, ∃ a : k, omega h σ τ = algebraMap k F' a

def CommutatorDependsOnClass : Prop :=
  ∀ (k F F' : Type) [Field k] [IsAlgClosed k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
    [Algebra F F'] [IsScalarTower k F F'], IsFunField k F → IsFunField k F' → UnramifiedGaloisCover₂ k F F' →
    (∀ σ τ : F' ≃ₐ[F] F', σ * τ = τ * σ) →
    ∀ (M M' : HDiv k F') (h h' : (F' ≃ₐ[F] F') → F'), IsFam M h → IsFam M' h' →
      M' - M ∈ Prin k F' → omega h = omega h'

def CommutatorMultiplicative : Prop :=
  ∀ (k F F' : Type) [Field k] [IsAlgClosed k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
    [Algebra F F'] [IsScalarTower k F F'], IsFunField k F → IsFunField k F' → UnramifiedGaloisCover₂ k F F' →
    (∀ σ τ : F' ≃ₐ[F] F', σ * τ = τ * σ) →
    ∀ (M M' : HDiv k F') (h h' : (F' ≃ₐ[F] F') → F'), IsFam M h → IsFam M' h' →
      IsFam (M + M') (h * h') ∧ ∀ σ τ, omega (h * h') σ τ = omega h σ τ * omega h' σ τ

def FirstAuxiliaryTheorem : Prop :=
  ∀ (k F F' : Type) [Field k] [IsAlgClosed k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
    [Algebra F F'] [IsScalarTower k F F'], IsFunField k F → IsFunField k F' →
    ∀ c : UnramifiedGaloisCover₂ k F F', (∀ σ τ : F' ≃ₐ[F] F', σ * τ = τ * σ) →
    ∀ (M : HDiv k F') (h : (F' ≃ₐ[F] F') → F'), IsFam M h →
      ((∀ σ τ, omega h σ τ = 1) ∨ ∃ τ₀ : F' ≃ₐ[F] F', ∀ σ, σ ∈ Subgroup.zpowers τ₀) →
      (∃ Z : HDiv k F, M - c.pull Z ∈ Prin k F') ∧
        (Module.finrank F F' : ℤ) ∣ HDiv.deg M

def NormOrNormalizerStatement : Prop :=
  ∀ (k F F' : Type) [Field k] [IsAlgClosed k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
    [Algebra F F'] [IsScalarTower k F F'], IsFunField k F → IsFunField k F' → UnramifiedGaloisCover₂ k F F' →
    ∀ l e : ℕ, l.Prime → (l : k) ≠ 0 → Module.finrank F F' = l ^ e →
    (∃ τ₀ : F' ≃ₐ[F] F', ∀ σ, σ ∈ Subgroup.zpowers τ₀) →
    ∀ f : F, f ≠ 0 → ∃ (a : k) (h : F'), a ≠ 0 ∧ h ≠ 0 ∧
      algebraMap F F' f = algebraMap k F' a * ConjugateProduct F h

def DivisorOfNorm : Prop :=
  ∀ (k F F' : Type) [Field k] [IsAlgClosed k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
    [Algebra F F'] [IsScalarTower k F F'], IsFunField k F → IsFunField k F' →
    ∀ (c : UnramifiedGaloisCover₂ k F F') (h : F') (E : HDiv k F') (n : F), h ≠ 0 → IsDivOf k F' h E →
      algebraMap F F' n = ConjugateProduct F h → IsDivOf k F n (c.push E)

def DivisorHilbert90 : Prop :=
  ∀ (k F F' : Type) [Field k] [IsAlgClosed k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
    [Algebra F F'] [IsScalarTower k F F'], IsFunField k F → IsFunField k F' →
    ∀ (c : UnramifiedGaloisCover₂ k F F') (τ : F' ≃ₐ[F] F'), (∀ σ, σ ∈ Subgroup.zpowers τ) →
    ∀ E : HDiv k F', c.push E = 0 → ∃ M : HDiv k F', HDiv.push (ConstantPreservingAut₄ τ) M - M = E

def CyclicCoverNormDivisor : Prop :=
  ∀ (k F F' : Type) [Field k] [IsAlgClosed k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
    [Algebra F F'] [IsScalarTower k F F'], IsFunField k F → IsFunField k F' →
    ∀ (c : UnramifiedGaloisCover₂ k F F') (l e : ℕ), l.Prime → (l : k) ≠ 0 → Module.finrank F F' = l ^ e →
    ∀ τ : F' ≃ₐ[F] F', (∀ σ, σ ∈ Subgroup.zpowers τ) →
    ∀ (D' : HDiv k F) (f' : F), f' ≠ 0 → IsDivOf k F f' ((l ^ e) • D') →
      ∃ (M : HDiv k F') (h : F') (a : k), h ≠ 0 ∧ a ≠ 0 ∧
        IsDivOf k F' h (HDiv.push (ConstantPreservingAut₄ τ) M - M - c.pull D') ∧
        algebraMap F F' f' * ConjugateProduct F h = algebraMap k F' a

end UnramifiedGaloisCover
end G
end PadicSections
