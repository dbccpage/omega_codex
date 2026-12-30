import Gln.AnabelianGeometry.ReciprocityLaw.IntermediateStatements
import Gln.AnabelianGeometry.ReciprocityLaw.GoodReduction.ClassGroup

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Reduction
open NumberField Filter Matrix Polynomial

section curves
variable {k : Type} [Field k] (C : FieldCurve k) (ℓ : ℕ) [Fact ℓ.Prime]

def cohomology : Submodule ℚ_[ℓ] (C.geometric → ℚ_[ℓ]) where
  carrier := {f | Continuous f ∧ (∀ x y, f (x * y) = f x + f y) ∧
    ∀ V ∈ C.places, ∀ x : C.geometric, x.1 ∈ C.inertia V → f x = 0}
  zero_mem' := ⟨continuous_const, by simp, by simp⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, fun x y => by simp [hf.2.1, hg.2.1, add_add_add_comm],
    fun V hV x h => by simp [hf.2.2 V hV x h, hg.2.2 V hV x h]⟩
  smul_mem' c _ hf := ⟨hf.1.const_smul c, fun x y => by simp [hf.2.1, mul_add],
    fun V hV x h => by simp [hf.2.2 V hV x h]⟩

variable {C ℓ} {N : ℕ}

def ActsBy (b : Module.Basis (Fin N) ℚ_[ℓ] (cohomology C ℓ)) (s : C.Ω ≃ₐ[C.F] C.Ω)
    (M : Matrix (Fin N) (Fin N) ℚ_[ℓ]) : Prop :=
  ∀ x y : C.geometric, y.1 = s * x.1 * s⁻¹ → (fun i => (b i).1 y) = M *ᵥ fun i => (b i).1 x

variable (C)

def IsHomology {L : Type} [Field L] (θ : AlgebraicClosure L →+* C.Ω)
    (ρ : GaloisGroup L →ₜ* GL (Fin N) ℚ_[ℓ]) : Prop :=
  ∃ b : Module.Basis (Fin N) ℚ_[ℓ] (cohomology C ℓ), ∀ (s : C.Ω ≃ₐ[C.F] C.Ω) (σ : GaloisGroup L),
    (∀ y, θ (σ y) = s (θ y)) → ActsBy b s (ρ σ).val

structure IsGeometricField (κ : Type) {F : Type} [Field κ] [Field F] [Algebra κ F]
    (i : F →+* C.Ω) : Prop where
  constants : Set.range (i.comp (algebraMap κ F)) = {x | IsAlgebraic k x}
  range : i.fieldRange = Subfield.closure ((C.F : Set C.Ω) ∪ {x | IsAlgebraic k x})

end curves

def CompletionResidue : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : Place L),
    IsDiscreteValuationRing (w.adicCompletionIntegers L) ∧
    HenselianLocalRing (w.adicCompletionIntegers L) ∧
    Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers L)) = w.asIdeal.absNorm ∧
    ∀ n : ℕ, (n : 𝓞 L) ∉ w.asIdeal → IsUnit (n : w.adicCompletionIntegers L)

def DecompositionGroup : Prop :=
  ∀ (L κ : Type) [Field L] [NumberField L] (w : Place L) [Field κ] [Algebra (w.adicCompletion L) κ]
    [IsAlgClosure (w.adicCompletion L) κ] (θ : AlgebraicClosure L →+* κ),
    (∀ x : L, θ (algebraMap L _ x) = algebraMap (w.adicCompletion L) κ (algebraMap L _ x)) →
    ∃ (O : ValuationSubring κ) (res : (κ ≃ₐ[w.adicCompletion L] κ) → GaloisGroup L),
      O.comap (algebraMap _ κ) = w.adicCompletionIntegers L ∧ (∀ g y, θ (res g y) = g (θ y)) ∧
      (∀ g : κ ≃ₐ[w.adicCompletion L] κ, ActsAsPower O 1 g → IsInertia w (res g)) ∧
      (∀ σ, IsInertia w σ → ∃ g, IsConj (res g) σ ∧ ActsAsPower O 1 g) ∧
      ∀ σ, IsFrobenius w σ → ∃ g, IsConj (res g) σ ∧ ActsAsPower O w.asIdeal.absNorm g

def Kummer : Prop :=
  ∀ (k κ F : Type) [Field k] [CharZero k] [Field κ] [Field F] [Algebra κ F] (C : FieldCurve k)
    (i : F →+* C.Ω) (ℓ N : ℕ) [Fact ℓ.Prime] (b : (Fin N → ℚ_[ℓ]) →+ ProPGrothendieck.FW.To κ F),
    IsGeometricField C κ i → (∀ v, b v = 0 ↔ ∀ j, ‖v j‖ ≤ 1) →
    (∀ x (n : ℕ), ℓ ^ n • x = 0 → x ∈ b.range) →
    ∃ e : (Fin N → ℚ_[ℓ]) ≃ₗ[ℚ_[ℓ]] cohomology C ℓ,
      ∀ (s : C.Ω ≃ₐ[C.F] C.Ω) (t : RingAut F) (M : Matrix (Fin N) (Fin N) ℚ_[ℓ]),
        (∀ z, i (t z) = s (i z)) → (∀ v, ProPGrothendieck.FW.Ph t.symm.toRingHom (b v) (b (M *ᵥ v))) →
        ∀ v (x y : C.geometric), y.1 = s * x.1 * s⁻¹ → (e (M *ᵥ v)).1 y =
          ((cyclotomicCharacter C.Ω ℓ s.toRingEquiv : ℤ_[ℓ]) : ℚ_[ℓ]) * (e v).1 x

def WeilReciprocal : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (N q : ℕ) (P : ℤ[X]) (M M' : Matrix (Fin N) (Fin N) k), q ≠ 0 →
    IsWeilPolynomial q P → M.charpoly = P.map (Int.castRingHom k) → M * M' = (q : k) • 1 →
    M'.charpoly = P.map (Int.castRingHom k)

def LocalGoodReduction : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : Place L) (C : FieldCurve (w.adicCompletion L))
    (θ : AlgebraicClosure L →+* C.Ω) (p M : ℕ) [Fact p.Prime] (ρ : GaloisGroup L →ₜ* GL (Fin M) ℚ_[p]),
    (∀ x : L, θ (algebraMap L _ x) = algebraMap (w.adicCompletion L) _ (algebraMap L _ x)) →
    (p : 𝓞 L) ∉ w.asIdeal → IsHomology C θ ρ → UnramifiedAt ρ w →
    ∃ P, IsWeilPolynomial w.asIdeal.absNorm P ∧
      ∀ (ℓ N : ℕ) [Fact ℓ.Prime] (ρ' : GaloisGroup L →ₜ* GL (Fin N) ℚ_[ℓ]), (ℓ : 𝓞 L) ∉ w.asIdeal →
        IsHomology C θ ρ' → UnramifiedAt ρ' w ∧ FrobeniusPolynomial ρ' w P

def HomologyFinitelyRamified : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (C : FieldCurve L) (θ : AlgebraicClosure L →+* C.Ω)
    (ℓ N : ℕ) [Fact ℓ.Prime] (ρ : GaloisGroup L →ₜ* GL (Fin N) ℚ_[ℓ]),
    (∀ x : L, θ (algebraMap L _ x) = algebraMap L _ x) → IsHomology C θ ρ →
    ∀ᶠ w in cofinite, UnramifiedAt ρ w

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Reduction
