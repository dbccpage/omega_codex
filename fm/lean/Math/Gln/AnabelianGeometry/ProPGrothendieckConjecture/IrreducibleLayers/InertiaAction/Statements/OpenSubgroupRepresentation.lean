import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.ClopenClassStatements

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology Matrix Multiplicative AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.MarkedExtensions₂ (HyperbolicMarkedExtension Up)
open ProPGrothendieck.CuspidalExtension (KernelConj)
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
section
variable (p : ℕ) [Fact p.Prime] {Γ n : Type} [Group Γ] [TopologicalSpace Γ] [Fintype n] [DecidableEq n]
def IsOpenSubgroupRepresentation {R : Type} [Monoid R] [TopologicalSpace R] (ρ : Γ → R) : Prop := ∃ U : OpenSubgroup Γ, ContinuousOn ρ U ∧ ρ 1 = 1 ∧ ∀ a ∈ U, ∀ b ∈ U, ρ (a * b) = ρ a * ρ b
variable (Γ) in
def MatrixCoefficientGerms : Submodule ℂ_[p] (Γ → ℂ_[p]) := .span _ {f | ∃ (m : ℕ) (ρ : Γ → Matrix (Fin m) (Fin m) ℚ_[p]) (i k : _), IsOpenSubgroupRepresentation ρ ∧ f =ᶠ[𝓝 1] fun e => algebraMap _ _ (ρ e i k)}
variable {p} (ζ : (Γ → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p])
def mz (ρ : Γ → Matrix n n ℚ_[p]) : Matrix n n ℂ_[p] := of fun i k => ζ fun e => algebraMap _ _ (ρ e i k)
def IsSemisimplePoint : Prop := ζ 1 = 1 ∧ (∀ f, f =ᶠ[𝓝 1] 0 → ζ f = 0) ∧ (∀ f ∈ MatrixCoefficientGerms p Γ, ∀ h ∈ MatrixCoefficientGerms p Γ, ζ (f * h) = ζ f * ζ h) ∧
  ∀ (m : ℕ) (ρ : Γ → Matrix (Fin m) (Fin m) ℚ_[p]), IsOpenSubgroupRepresentation ρ → Module.End.IsSemisimple (toLin' (mz ζ ρ))
def IsLocallyInvariantUnder (J : Subgroup Γ) (f : Γ → ℂ_[p]) : Prop := ∀ᶠ z : Γ × Γ in 𝓝 1, z.2 ∈ J → f (z.1 * z.2) = f z.1
def CommutesModuloSubgroup (G J : Subgroup Γ) : Prop := ∀ f ∈ MatrixCoefficientGerms p Γ, IsLocallyInvariantUnder J f → ∀ e ∈ G, (ζ fun x => f (e * x * e⁻¹)) = ζ f
end
section
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} (X : HyperbolicMarkedExtension p g n) (D : Subgroup X.E)
def IsOpenStableSubgroup (O : Subgroup X.F) : Prop := IsOpen (O : Set X.F) ∧ ∀ e, ∀ y ∈ O, KernelConj X.M e y ∈ O
def CommutatorCharactersIndependent (O : Subgroup X.F) : Prop := ∀ (m : ℕ) (U : OpenSubgroup X.E) (τ : U →* Matrix (Fin m) (Fin m) ℚ_[p]) (I : Type) [Fintype I] (ψ : I → O →* ℂ_[p]) (c : I → ℂ_[p]) (k : ℕ) (M : Subgroup X.E), Continuous τ →
  M = D ⊓ τ.ker.map U.toSubgroup.subtype → ψ.Injective → (∀ i, Continuous (ψ i) ∧ ψ i ^ p ^ k = 1) → c ≠ 0 → ∃ u ∈ ⁅M, M⁆, ∃ (v : O → O) (χ : O →* ℂ_[p]) (l : ℕ) (A : ∀ i, Module.End ℂ_[p] (TwistedFirstCohomology (χ * ψ i))),
    (∀ y, (v y : X.F) = KernelConj X.M u y ∧ ∀ φ : O →* ℂ_[p], Continuous φ → φ (v y) = φ y) ∧ Continuous χ ∧ χ ^ p ^ l = 1 ∧ (∀ i, χ * ψ i ≠ 1 ∧ IsActionOnCohomology (χ * ψ i) v (A i)) ∧ ∑ i, c i * LinearMap.trace _ _ (A i) ≠ 0
def CofinalCommutatorIndependence : Prop := ∀ V : OpenSubgroup X.F, ∃ O ≤ V.toSubgroup, IsOpenStableSubgroup X O ∧ CommutatorCharactersIndependent X D O
abbrev kernelConjSet : Set (X.F → X.F) := (KernelConj X.M ·) '' (D : Set X.E)
variable {X} (U : Up X) (V : Up U.fo)
abbrev up : Subgroup U.E := D.comap U.A.N.π.toMonoidHom
abbrev MovingCuspNormalizer : Subgroup U.E := Subgroup.normalizer (Set.range fun s => U.A.N.j (U.A.N.S.c (Fin.last n) s))
abbrev nb : MovingCuspNormalizer U →* X.B := (X.M.π.comp U.A.N.π).toMonoidHom.comp (MovingCuspNormalizer U).subtype
structure Tq where
  T : Type
  [t1 : Group T] [t2 : TopologicalSpace T] [t3 : Pf T]
  S : CuspidalExtension.ProPSurfaceGroup p 0 3 T
  t : T →ₜ* V.P
  l : MovingCuspNormalizer U →ₜ* V.E
  τ : MovingCuspNormalizer U →* MulAut T
  inj : Function.Injective t
  sec : ∀ x, V.A.N.π (l x) = x
  act : ∀ x y, t (τ x y) = KernelConj V.A.N (l x) (t y)
  ex : ∀ x i, IsConj (S.c i (ofAdd (X.χ (nb U x) : ℤ_[p]))) (τ x (S.c i (ofAdd 1)))
  one : (nb U).ker ≤ τ.ker
attribute [instance] Tq.t1 Tq.t2 Tq.t3
end
section
variable {p : ℕ} [Fact p.Prime] {Γ T : Type} [Group Γ] [TopologicalSpace Γ] [Group T] [TopologicalSpace T] (τ : Γ →* MulAut T)
def IsIdentityOnLayerHomology (ζ : (Γ → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) : Prop := ∀ (O : Subgroup T) (l : T → ℂ_[p]), IsOpen (O : Set T) → IsZeroExtendedHom O l → ∀ y, (ζ fun e => l (τ e y)) = l y
def IsSenSemisimplePartFunctional {H : Subgroup (padicInertiaSubgroup p)} (h : ℂ_[p] → ℂ_[p]) (ζ : (H → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) : Prop := IsSemisimplePoint ζ ∧ ∀ (m : ℕ) (ρ : H →* Matrix (Fin m) (Fin m) ℚ_[p]) Θ (z : ℂ_[p]) v, Continuous ρ → SurfaceGroupOuterActions.IsSenOperator ρ Θ →
  (Θ - z • 1) ^ m *ᵥ v = 0 → mz ζ ρ *ᵥ v = h z • v
def IsCharacterModIntegers (h : ℂ_[p] → ℂ_[p]) : Prop := h 0 = 1 ∧ h 1 = 1 ∧ ∀ a b, h (a + b) = h a * h b
end
def A0 (T : ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (X : HyperbolicMarkedExtension p g 0), Subgroup X.E → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] g X D, p ≠ 2 → X.Fr D → T p g X D
def TwoStepPuncturingDataExists : Prop := A0 fun _ _ _ X _ => ∀ (U : Up X) (V : Up U.fo), Nonempty (Tq U V)
def G0 : Prop := A0 fun p _ _ X D => IrreducibleOnCofinalLayers p (kernelConjSet X D) → CofinalCommutatorIndependence X D
def LayersLiftToTwoPuncturings : Prop := A0 fun p _ g X D => 3 ≤ g → IrreducibleOnCofinalLayers p (kernelConjSet X D) → ∀ (U : Up X) (V : Up U.fo), CofinalCommutatorIndependence U.fo (up D U) ∧ CofinalCommutatorIndependence V.fo (up (up D U) V)
def CuspTowerSemisimplePointStatement : Prop := A0 fun p _ _ X D => ∀ (U : Up X) (V : Up U.fo) (Y : Tq U V) ζ, CofinalCommutatorIndependence X D → CofinalCommutatorIndependence U.fo (up D U) → CofinalCommutatorIndependence V.fo (up (up D U) V) → IsSemisimplePoint (p := p) ζ → CommutesModuloSubgroup ζ ((up D U).subgroupOf (MovingCuspNormalizer U)) (nb U).ker → IsIdentityOnLayerHomology Y.τ ζ
def TripodInertiaStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (H : Subgroup (padicInertiaSubgroup p)) (T : Type) [Group T] [TopologicalSpace T] [Pf T] (S : CuspidalExtension.ProPSurfaceGroup p 0 3 T) (τ : H →* MulAut T) (η : H →* ℤ_[p]ˣ), p ≠ 2 → IsOpen (H : Set (padicInertiaSubgroup p)) →
  (Continuous fun z : H × T => τ z.1 z.2) → Continuous η → (∀ x i, IsConj (S.c i (ofAdd (η x : ℤ_[p]))) (τ x (S.c i (ofAdd 1)))) → (∃ x, ¬ IsOfFinOrder (η x)) → (∀ h, IsCharacterModIntegers h → ∃ ζ, IsSenSemisimplePartFunctional h ζ ∧ IsIdentityOnLayerHomology τ ζ) → ∀ᶠ x in 𝓝 1, η x = SurfaceGroupOuterActions.cH x
def CharacterPointExists : Prop := ∀ (p : ℕ) [Fact p.Prime] (H : Subgroup (padicInertiaSubgroup p)) h, p ≠ 2 → IsOpen (H : Set (padicInertiaSubgroup p)) → IsCharacterModIntegers h → ∃ ζ, IsSenSemisimplePartFunctional (H := H) h ζ
def InertiaActionGroupTheorem (r : ℕ) : Prop := A0 fun p _ g X D => r ≤ g → ∀ (H : Subgroup (padicInertiaSubgroup p)) (s : H →* X.B), IsOpen (H : Set (padicInertiaSubgroup p)) → Continuous s → IrreducibleOnCofinalLayers p (kernelConjSet X D) → (∃ x, ¬ IsOfFinOrder (X.χ (s x))) →
  (∀ h ζ, IsCharacterModIntegers h → IsSenSemisimplePartFunctional h ζ → CommutesModuloSubgroup (ζ ∘ₗ LinearMap.funLeft _ _ s) (D.map X.M.π.toMonoidHom) ⊥) → ∀ᶠ x in 𝓝 1, X.χ (s x) = SurfaceGroupOuterActions.cH x
def OfS : Prop := (MarkedExtensions₂.FrameExtendsToAllLevels → TwoStepPuncturingDataExists → G0 → LayersLiftToTwoPuncturings → CuspTowerSemisimplePointStatement → TripodInertiaStatement → CharacterPointExists → InertiaActionGroupTheorem 3) ∧ (InertiaActionGroupTheorem 3 → InertiaActionGroupTheorem 0) ∧ (InertiaActionGroupTheorem 0 → InfiniteInertiaCriterion)
end ProPGrothendieck.IR.J2
