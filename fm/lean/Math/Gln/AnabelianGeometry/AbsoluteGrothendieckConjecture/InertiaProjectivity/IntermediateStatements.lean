import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.Statement
namespace AbsoluteGrothendieck.InertiaProjectiveLifting
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]
abbrev PadicAlgebraicClosure := PadicAlgCl p
def InertiaFixedElements₂ (H : Subgroup (padicInertiaSubgroup p)) : Set (PadicAlgebraicClosure p) := {x | ∀ σ ∈ H, (σ : padicAbsGaloisGroup p) x = x}
def Unif (H : Subgroup (padicInertiaSubgroup p)) (π : PadicAlgebraicClosure p) : Prop :=
  π ∈ InertiaFixedElements₂ p H ∧ 0 < ‖π‖ ∧ ‖π‖ < 1 ∧ ∀ x ∈ InertiaFixedElements₂ p H, x ≠ 0 → ∃ n : ℤ, ‖x‖ = ‖π‖ ^ n
def Nrm (H : Subgroup (padicInertiaSubgroup p)) (ζ α b : PadicAlgebraicClosure p) : Prop :=
  ∃ g : (PadicAlgebraicClosure p)[X], (∀ i, g.coeff i ∈ InertiaFixedElements₂ p H) ∧ ∏ j ∈ Finset.range p, g.eval (ζ ^ j * α) = b
def ExistsUniformizerFixedField : Prop := ∀ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) → ∃ π, Unif p H π
def ResidueRepresentativesPDivisible : Prop := (∀ x : PadicAlgebraicClosure p, ‖x‖ = 1 → ∃ z ∈ padicPrimeToPRootsOfUnity p, ‖x - z‖ < 1) ∧
  ∀ z ∈ padicPrimeToPRootsOfUnity p, ∃ w ∈ padicPrimeToPRootsOfUnity p, w ^ p = z
def RootStatement₂ : Prop := ResidueRepresentativesPDivisible p → ∀ (H : Subgroup (padicInertiaSubgroup p)) (ζ x : PadicAlgebraicClosure p), IsPrimitiveRoot ζ p →
  ζ ∈ InertiaFixedElements₂ p H → x ∈ InertiaFixedElements₂ p H → ‖x‖ ≤ ‖ζ - 1‖ ^ p → ∃ β ∈ InertiaFixedElements₂ p H, β ^ p = 1 + x
def UnitsAreNorms : Prop := ResidueRepresentativesPDivisible p → RootStatement₂ p → ∀ (H : Subgroup (padicInertiaSubgroup p)) (ζ π α b : PadicAlgebraicClosure p),
  IsPrimitiveRoot ζ p → ζ ∈ InertiaFixedElements₂ p H → Unif p H π → α ^ p = π → b ∈ InertiaFixedElements₂ p H → b ≠ 0 → Nrm p H ζ α b
def InertiaSubgroupProperty : Prop := ∀ (H : Subgroup (padicInertiaSubgroup p)) (ζ α β : PadicAlgebraicClosure p), IsPrimitiveRoot ζ p → ζ ∈ InertiaFixedElements₂ p H →
  α ^ p ∈ InertiaFixedElements₂ p H → β ^ p ∈ InertiaFixedElements₂ p H → α ∉ InertiaFixedElements₂ p H → β ∉ InertiaFixedElements₂ p H → Nrm p H ζ α (β ^ p) → Nrm p H ζ β (α ^ p)
def InertiaHilbert90 : Prop := ∀ H' H'' : Subgroup (padicInertiaSubgroup p), IsOpen (H'' : Set (padicInertiaSubgroup p)) → H'' ≤ H' →
  (∀ g ∈ H', ∀ h ∈ H'', g * h * g⁻¹ ∈ H'') → ∀ f : padicInertiaSubgroup p → PadicAlgebraicClosure p,
  (∀ g ∈ H', f g ∈ InertiaFixedElements₂ p H'' ∧ f g ≠ 0) → (∀ h ∈ H'', f h = 1) →
  (∀ g ∈ H', ∀ h ∈ H', f (g * h) = f g * (g : padicAbsGaloisGroup p) (f h)) →
  ∃ γ ∈ InertiaFixedElements₂ p H'', γ ≠ 0 ∧ ∀ g ∈ H', f g * γ = (g : padicAbsGaloisGroup p) γ
def NormOrNormalizerProperty : Prop := ExistsUniformizerFixedField p → UnitsAreNorms p → InertiaSubgroupProperty p → InertiaHilbert90 p →
  ∀ (H' H'' : Subgroup (padicInertiaSubgroup p)) (ζ : PadicAlgebraicClosure p) (σ : padicInertiaSubgroup p), IsOpen (H'' : Set (padicInertiaSubgroup p)) → H'' ≤ H' →
  (∀ g ∈ H', ∀ h ∈ H'', g * h * g⁻¹ ∈ H'') → H''.relIndex H' = p → IsPrimitiveRoot ζ p → ζ ∈ InertiaFixedElements₂ p H' →
  σ ∈ H' → σ ∉ H'' → ∀ b ∈ InertiaFixedElements₂ p H', b ≠ 0 →
  ∃ y ∈ InertiaFixedElements₂ p H'', ∏ j ∈ Finset.range p, ((σ ^ j : padicInertiaSubgroup p) : padicAbsGaloisGroup p) y = b
def H2VanishingOfH1AndNorms : Prop := ∀ (Γ A : Type) [Group Γ] [Finite Γ] [CommGroup A] [MulDistribMulAction Γ A],
  IsPGroup p Γ →
  (∀ (Q : Subgroup Γ) (f : Γ → A), (∀ g ∈ Q, ∀ h ∈ Q, f (g * h) = f g * g • f h) →
    ∃ γ : A, ∀ g ∈ Q, f g * γ = g • γ) →
  (∀ (Q Q' : Subgroup Γ) (σ : Γ), Q' ≤ Q → (∀ g ∈ Q, ∀ h ∈ Q', g * h * g⁻¹ ∈ Q') → Q'.relIndex Q = p →
    σ ∈ Q → σ ∉ Q' → ∀ b : A, (∀ g ∈ Q, g • b = b) →
    ∃ y : A, (∀ h ∈ Q', h • y = y) ∧ ∏ j ∈ Finset.range p, σ ^ j • y = b) →
  ∀ c : Γ → Γ → A, (∀ g h k, c g h * c (g * h) k = g • c h k * c g (h * k)) →
    ∃ f : Γ → A, ∀ g h, c g h * f (g * h) = f g * g • f h
def Lifts (H : Subgroup (padicInertiaSubgroup p)) {P' P : Type} [Group P'] [Group P] (q : P' →* P) : Prop :=
  ∀ φ : H →* P, IsLocallyConstant φ → ∃ φ' : H →* P', IsLocallyConstant φ' ∧ ∀ h, q (φ' h) = φ h
def CentralityStatement : Prop := H2VanishingOfH1AndNorms p → InertiaHilbert90 p → ∀ hN : (∀ (H' H'' : Subgroup (padicInertiaSubgroup p)) (ζ : PadicAlgebraicClosure p) (σ : padicInertiaSubgroup p),
    IsOpen (H'' : Set (padicInertiaSubgroup p)) → H'' ≤ H' → (∀ g ∈ H', ∀ h ∈ H'', g * h * g⁻¹ ∈ H'') →
    H''.relIndex H' = p → IsPrimitiveRoot ζ p → ζ ∈ InertiaFixedElements₂ p H' → σ ∈ H' → σ ∉ H'' → ∀ b ∈ InertiaFixedElements₂ p H', b ≠ 0 →
    ∃ y ∈ InertiaFixedElements₂ p H'', ∏ j ∈ Finset.range p, ((σ ^ j : padicInertiaSubgroup p) : padicAbsGaloisGroup p) y = b),
  ∀ (H : Subgroup (padicInertiaSubgroup p)) (ζ : PadicAlgebraicClosure p) (P' P : Type) [Group P'] [Group P] [Finite P'] (q : P' →* P),
  IsOpen (H : Set (padicInertiaSubgroup p)) → IsPrimitiveRoot ζ p → ζ ∈ InertiaFixedElements₂ p H → IsPGroup p P' →
  Function.Surjective q → Nat.card q.ker = p → Lifts p H q
def PGroupKernelLifting : Prop :=
  (∀ (H : Subgroup (padicInertiaSubgroup p)) (ζ : PadicAlgebraicClosure p) (P' P : Type) [Group P'] [Group P] [Finite P'] (q : P' →* P),
    IsOpen (H : Set (padicInertiaSubgroup p)) → IsPrimitiveRoot ζ p → ζ ∈ InertiaFixedElements₂ p H → IsPGroup p P' →
    Function.Surjective q → Nat.card q.ker = p → Lifts p H q) →
  ∀ (H : Subgroup (padicInertiaSubgroup p)) (P' P : Type) [Group P'] [Group P] [Finite P'] (q : P' →* P),
    IsOpen (H : Set (padicInertiaSubgroup p)) → Function.Surjective q → IsPGroup p q.ker → Lifts p H q
def MinimalOrMinorStatement : Prop :=
  (∀ (H : Subgroup (padicInertiaSubgroup p)) (P' P : Type) [Group P'] [Group P] [Finite P'] (q : P' →* P),
    IsOpen (H : Set (padicInertiaSubgroup p)) → Function.Surjective q → IsPGroup p q.ker → Lifts p H q) → InertiaProjectiveProP p
def LiftChangeFillsCommutator : Prop := ∀ (Ph : Type) [Group Ph] [TopologicalSpace Ph] [IsTopologicalGroup Ph]
    [CompactSpace Ph] [T2Space Ph] [TotallyDisconnectedSpace Ph] (g : ℕ) (v : Fin g × Fin 2 → Ph)
    (R : Subgroup Ph), ProP p Ph → R.Normal → IsClosed (R : Set Ph) →
    (∀ t : Ph →* Multiplicative (ZMod p), IsLocallyConstant t → (∀ i, t (v i) = 1) → t = 1) →
    ∀ w ∈ (⁅R, (⊤ : Subgroup Ph)⁆ : Subgroup Ph).topologicalClosure, ∃ r : Fin g × Fin 2 → Ph,
      (∀ i, r i ∈ R) ∧ AbsoluteGrothendieck.SenOperatorDepthTwo.w21_x (fun i => r i * v i) * (w * AbsoluteGrothendieck.SenOperatorDepthTwo.w21_x v)⁻¹ ∈
        (⁅R, R⁆ : Subgroup Ph).topologicalClosure
end
end AbsoluteGrothendieck.InertiaProjectiveLifting
