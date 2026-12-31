import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.NodalDataFieldStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.ExtensionStatements

namespace AbsoluteGrothendieck.CurveGroupIsomorphisms
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ProPCurveIsomorphisms (IsCurveW PreservesCuspClasses IsOuterEquivariant IsOpenOuterEquivariant Semi IsPointedCurveIso Ind KernelFixedField₃)
open AbsoluteGrothendieck.MarkedGraphOfGroups (Cv CvH IsPadicPower₄ chG)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (InAll Perf Up IsQuotW)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def IsoPreservesCuspClasses : Prop := p ≠ 2 → ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F]
    (ρ1 : G1 →* MulAut F) (g n : ℕ) (x : Fin n → F)
    (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M] (b : Fin n → Place (Qb p) M)
    (S : Finset (Place (Qb p) M)) (π : GaM M →* F) (a : G1 →* RingAut M) (ε : ℕ → Qb p)
    (G1' : Subgroup (padicAbsGaloisGroup p)) (F' : Type) [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [CompactSpace F'] [T2Space F']
    [TotallyDisconnectedSpace F']
    (ρ1' : G1' →* MulAut F') (g' n' : ℕ) (x' : Fin n' → F')
    (M' : Type) [Field M'] [Algebra (RatFunc (Qb p)) M'] [FiniteDimensional (RatFunc (Qb p)) M']
    [Algebra (Qb p) M'] [IsScalarTower (Qb p) (RatFunc (Qb p)) M'] (b' : Fin n' → Place (Qb p) M')
    (S' : Finset (Place (Qb p) M')) (π' : GaM M' →* F') (a' : G1' →* RingAut M') (ε' : ℕ → Qb p)
    (σ : padicAbsGaloisGroup p) (φ : F ≃* F'), IsCurveW p ρ1 x g M b S π a ε → IsCurveW p ρ1' x' g' M' b' S' π' a' ε' →
    IsOpen (G1 : Set (padicAbsGaloisGroup p)) → IsOpen (G1' : Set (padicAbsGaloisGroup p)) → 3 ≤ 2 * g + n → 3 ≤ 2 * g' + n' →
    Continuous φ → IsOpenOuterEquivariant p σ ρ1 ρ1' φ → PreservesCuspClasses x x' φ ∧ n = n' ∧ g = g'
def IsomOverOpenSubgroupFromFields (c : Prop) : Prop := p ≠ 2 → ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F]
    (ρ1 : G1 →* MulAut F) (g n : ℕ) (x : Fin n → F)
    (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M] (b : Fin n → Place (Qb p) M)
    (S : Finset (Place (Qb p) M)) (π : GaM M →* F) (a : G1 →* RingAut M) (ε : ℕ → Qb p)
    (G1' : Subgroup (padicAbsGaloisGroup p)) (F' : Type) [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [CompactSpace F'] [T2Space F']
    [TotallyDisconnectedSpace F']
    (ρ1' : G1' →* MulAut F') (g' n' : ℕ) (x' : Fin n' → F')
    (M' : Type) [Field M'] [Algebra (RatFunc (Qb p)) M'] [FiniteDimensional (RatFunc (Qb p)) M']
    [Algebra (Qb p) M'] [IsScalarTower (Qb p) (RatFunc (Qb p)) M'] (b' : Fin n' → Place (Qb p) M')
    (S' : Finset (Place (Qb p) M')) (π' : GaM M' →* F') (a' : G1' →* RingAut M') (ε' : ℕ → Qb p)
    (σ : padicAbsGaloisGroup p) (φ : F ≃* F'), IsCurveW p ρ1 x g M b S π a ε → IsCurveW p ρ1' x' g' M' b' S' π' a' ε' →
    IsOpen (G1 : Set (padicAbsGaloisGroup p)) → IsOpen (G1' : Set (padicAbsGaloisGroup p)) → (c ∨ 1 ≤ n') → 3 ≤ 2 * g + n → 3 ≤ 2 * g' + n' →
    Continuous φ → IsOpenOuterEquivariant p σ ρ1 ρ1' φ →
    (∃ (ψ : M ≃+* M') (Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M'), Semi p σ ψ ∧ Ind π π' ψ Ψ φ) ∧
    ∀ (ψ ψ1 : M ≃+* M') (Ψ Ψ1 : AlgebraicClosure M ≃+* AlgebraicClosure M'), Semi p σ ψ → Ind π π' ψ Ψ φ →
      Semi p σ ψ1 → Ind π π' ψ1 Ψ1 φ → ∀ z : KernelFixedField₃ π, Ψ z = Ψ1 z
def Isom (c : Prop) : Prop := p ≠ 2 → ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F]
    (ρ1 : G1 →* MulAut F) (g n : ℕ) (x : Fin n → F)
    (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M] (b : Fin n → Place (Qb p) M)
    (S : Finset (Place (Qb p) M)) (π : GaM M →* F) (a : G1 →* RingAut M) (ε : ℕ → Qb p)
    (G1' : Subgroup (padicAbsGaloisGroup p)) (F' : Type) [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [CompactSpace F'] [T2Space F']
    [TotallyDisconnectedSpace F']
    (ρ1' : G1' →* MulAut F') (g' n' : ℕ) (x' : Fin n' → F')
    (M' : Type) [Field M'] [Algebra (RatFunc (Qb p)) M'] [FiniteDimensional (RatFunc (Qb p)) M']
    [Algebra (Qb p) M'] [IsScalarTower (Qb p) (RatFunc (Qb p)) M'] (b' : Fin n' → Place (Qb p) M')
    (S' : Finset (Place (Qb p) M')) (π' : GaM M' →* F') (a' : G1' →* RingAut M') (ε' : ℕ → Qb p)
    (σ : padicAbsGaloisGroup p), IsCurveW p ρ1 x g M b S π a ε → IsCurveW p ρ1' x' g' M' b' S' π' a' ε' →
    IsOpen (G1 : Set (padicAbsGaloisGroup p)) → (∀ τ : padicAbsGaloisGroup p, τ ∈ G1 ↔ σ * τ * σ⁻¹ ∈ G1') → (c ∨ 1 ≤ n') → 3 ≤ 2 * g + n →
    3 ≤ 2 * g' + n' →
    (∀ φ : F ≃* F', Continuous φ → IsOuterEquivariant p σ ρ1 ρ1' φ →
      ∃! ψ : M ≃+* M', IsPointedCurveIso p σ a a' b b' ψ ∧
        ∃ Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M', Ind π π' ψ Ψ φ) ∧
    ∀ ψ : M ≃+* M', IsPointedCurveIso p σ a a' b b' ψ → ∃ φ : F ≃* F', Continuous φ ∧ IsOuterEquivariant p σ ρ1 ρ1' φ ∧
      ∀ φ1 : F ≃* F', (∃ Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M', Ind π π' ψ Ψ φ1) ↔
        ∃ t : F', ∀ y : F, φ1 y = t * φ y * t⁻¹
def Desc (c : Prop) : Prop := p ≠ 2 → ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F]
    (ρ1 : G1 →* MulAut F) (g n : ℕ) (x : Fin n → F)
    (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M] (b : Fin n → Place (Qb p) M)
    (S : Finset (Place (Qb p) M)) (π : GaM M →* F) (a : G1 →* RingAut M) (ε : ℕ → Qb p)
    (Γ : Type) [Group Γ] (pr : Γ →* padicAbsGaloisGroup p) (κ : Γ →* MulAut F), IsCurveW p ρ1 x g M b S π a ε →
    IsOpen (G1 : Set (padicAbsGaloisGroup p)) → (c ∨ 1 ≤ n) → 3 ≤ 2 * g + n →
    (∀ e : Γ, Continuous (κ e) ∧ IsOpenOuterEquivariant p (pr e) ρ1 ρ1 (κ e)) →
    ∃ ac : Γ →* RingAut (KernelFixedField₃ π),
      (∀ e : Γ, ∃ (ψ : M ≃+* M) (Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M), Semi p (pr e) ψ ∧ Ind π π ψ Ψ (κ e)) ∧
      (∀ (e : Γ) (ψ : M ≃+* M) (Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M), Semi p (pr e) ψ → Ind π π ψ Ψ (κ e) →
        ∀ z : KernelFixedField₃ π, ((ac e z : KernelFixedField₃ π) : AlgebraicClosure M) = Ψ z) ∧
      (Continuous (fun q : G1 × F => ρ1 q.1 q.2) → ∀ z : KernelFixedField₃ π, ∃ (N : Subgroup F) (U : Subgroup (padicAbsGaloisGroup p)),
        IsOpen (N : Set F) ∧ IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ (e : Γ) (τ : G1) (u : F), u ∈ N → pr e ∈ U →
          pr e = τ → (∀ y : F, κ e y = u * ρ1 τ y * u⁻¹) → ac e z = z)
def IsomTheoremCompleteCurves : Prop := p ≠ 2 → ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F]
    (ρ1 : G1 →* MulAut F) (g : ℕ) (x : Fin 0 → F)
    (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M] (b : Fin 0 → Place (Qb p) M)
    (S : Finset (Place (Qb p) M)) (π : GaM M →* F) (a : G1 →* RingAut M) (ε : ℕ → Qb p)
    (G1' : Subgroup (padicAbsGaloisGroup p)) (F' : Type) [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [CompactSpace F'] [T2Space F']
    [TotallyDisconnectedSpace F']
    (ρ1' : G1' →* MulAut F') (g' : ℕ) (x' : Fin 0 → F')
    (M' : Type) [Field M'] [Algebra (RatFunc (Qb p)) M'] [FiniteDimensional (RatFunc (Qb p)) M']
    [Algebra (Qb p) M'] [IsScalarTower (Qb p) (RatFunc (Qb p)) M'] (b' : Fin 0 → Place (Qb p) M')
    (S' : Finset (Place (Qb p) M')) (π' : GaM M' →* F') (a' : G1' →* RingAut M') (ε' : ℕ → Qb p)
    (σ : padicAbsGaloisGroup p) (φ : F ≃* F'), IsCurveW p ρ1 x g M b S π a ε → IsCurveW p ρ1' x' g' M' b' S' π' a' ε' →
    IsOpen (G1 : Set (padicAbsGaloisGroup p)) → IsOpen (G1' : Set (padicAbsGaloisGroup p)) → 2 ≤ g → 2 ≤ g' →
    Continuous φ → IsOpenOuterEquivariant p σ ρ1 ρ1' φ →
    (∃ (ψ : M ≃+* M') (Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M'), Semi p σ ψ ∧ Ind π π' ψ Ψ φ) ∧
    ∀ (ψ ψ1 : M ≃+* M') (Ψ Ψ1 : AlgebraicClosure M ≃+* AlgebraicClosure M'), Semi p σ ψ → Ind π π' ψ Ψ φ →
      Semi p σ ψ1 → Ind π π' ψ1 Ψ1 φ → ∀ z : KernelFixedField₃ π, Ψ z = Ψ1 z
def MarkingProperty : Prop := p ≠ 2 → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E]
    (J : Type) (C : Cv p F E J) (ι : F →* E) (pr : E →* padicAbsGaloisGroup p) (g : ℕ) (y : J → F) (h : ℤ_[p]ˣ)
    (F' : Type) [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [CompactSpace F'] [T2Space F']
    [TotallyDisconnectedSpace F'] (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E']
    (J' : Type) (C' : Cv p F' E' J') (ι' : F' →* E') (pr' : E' →* padicAbsGaloisGroup p) (g' : ℕ) (y' : J' → F') (h' : ℤ_[p]ˣ) (ε : ℕ → Qb p)
    (σ : padicAbsGaloisGroup p) (Θ : E ≃* E') (φ : F ≃* F'), CurveSurfaceGroup.Eps p ε →
    C.IsCurveGaloisGroup ε ι pr y h g → CvH p ι pr y g → C'.IsCurveGaloisGroup ε ι' pr' y' h' g' → CvH p ι' pr' y' g' → Continuous Θ →
    (∀ d : F, Θ (ι d) = ι' (φ d)) → (∀ e : E, pr' (Θ e) = σ * pr e * σ⁻¹) →
    ∃ (τ : J ≃ J') (u : ℤ_[p]), (∀ c : J, ∃ f : F', IsPadicPower₄ p (y' (τ c)) u (f⁻¹ * φ (y c) * f)) ∧
      (h : ℤ_[p]) * u = h' * chG p σ ∧ ∃ (ψ : C.M ≃+* C'.M) (T : Fx C.π ≃+* Fx C'.π), Semi p σ ψ ∧
      C.OverT C' ψ T ∧ (∀ e : E, C.ConjugatesAction C' T e (Θ e)) ∧
      (∀ (c : J) (z : C.M), z ∈ (C.b c).1 ↔ ψ z ∈ (C'.b (τ c)).1) ∧
      ∀ T1 : Fx C.π ≃+* Fx C'.π, C.SemiT C' σ T1 → (∀ d : F, C.ConjugatesAction C' T1 (ι d) (ι' (φ d))) → T1 = T

section Fl
variable {M : Type} [Field M] [Algebra (Qb p) M]
def KernelHasNoUnramifiedPQuotient (S : Finset (Place (Qb p) M)) {F : Type} [Group F] (ρ : GaM M →* F) : Prop :=
  ∀ (P : Type) [Group P] [Finite P] (t : ρ.ker →* P), IsPGroup p P → IsLocallyConstant t →
    (∀ γ : ρ.ker, InAll S (γ : GaM M) → t γ = 1) → ∀ γ : ρ.ker, t γ = 1
end Fl

section Ex
variable {p} {F E J F' E' J' : Type} [Group F] [TopologicalSpace F] [Group E] [TopologicalSpace E]
  [Group F'] [Group E'] (C : Cv p F E J) (C' : Cv p F' E' J')
def Gal (ι : F →* E) (pr : E →* padicAbsGaloisGroup p) (g : ℕ) : Prop :=
  FunctionFieldAdelesRiemannRoch.gen (Qb p) C.M = g ∧ Function.Injective C.b ∧ (∀ V : Place (Qb p) C.M, V ∈ C.S ↔ ∃ c : J, C.b c = V) ∧
  3 ≤ 2 * g + C.S.card ∧
  (Continuous ι ∧ Function.Injective ι ∧ Continuous pr ∧ IsOpen (pr.range : Set (padicAbsGaloisGroup p)) ∧ ι.range = pr.ker) ∧
  (Continuous C.π ∧ Function.Surjective C.π ∧ ∀ γ : GaM C.M, InAll C.S γ → C.π γ = 1) ∧
  (∀ e : E, Semi p (pr e) (C.a e : C.M ≃+* C.M)) ∧
  Function.Injective C.Φ ∧ (∀ z : Fx C.π, IsOpen {e : E | C.Φ e z = z}) ∧
  (∀ (γ : GaM C.M) (z : Fx C.π), ((C.Φ (ι (C.π γ)) z : Fx C.π) : AlgebraicClosure C.M) = γ z) ∧
  ∀ (e : E) (z : C.M), C.Φ e (algebraMap C.M (Fx C.π) z) = algebraMap C.M (Fx C.π) (C.a e z)
def IsPointedCurveIso₂ (pr : E →* padicAbsGaloisGroup p) (pr' : E' →* padicAbsGaloisGroup p) (σ : padicAbsGaloisGroup p) (ψ : C.M ≃+* C'.M) : Prop :=
  Semi p σ ψ ∧ (∀ (e : E) (e' : E'), pr' e' = σ * pr e * σ⁻¹ → ∀ z : C.M, ψ (C.a e z) = C'.a e' (ψ z)) ∧
  (∀ c : J, ∃ c' : J', ∀ z : C.M, z ∈ (C.b c).1 ↔ ψ z ∈ (C'.b c').1) ∧
  ∀ c' : J', ∃ c : J, ∀ z : C.M, z ∈ (C.b c).1 ↔ ψ z ∈ (C'.b c').1
def InducesExtensionIso (ψ : C.M ≃+* C'.M) (Θ : E ≃* E') : Prop :=
  ∃ T : Fx C.π ≃+* Fx C'.π, C.OverT C' ψ T ∧ ∀ e : E, C.ConjugatesAction C' T e (Θ e)
end Ex

def IsomOfNoFurtherPExtension (c : Prop) : Prop := p ≠ 2 → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E]
    (J : Type) (C : Cv p F E J) (ι : F →* E) (pr : E →* padicAbsGaloisGroup p) (g : ℕ)
    (F' : Type) [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [CompactSpace F'] [T2Space F']
    [TotallyDisconnectedSpace F'] (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E']
    (J' : Type) (C' : Cv p F' E' J') (ι' : F' →* E') (pr' : E' →* padicAbsGaloisGroup p) (g' : ℕ)
    (σ : padicAbsGaloisGroup p) (Θ : E ≃* E'), Gal C ι pr g → KernelHasNoUnramifiedPQuotient p C.S C.π → Gal C' ι' pr' g' → KernelHasNoUnramifiedPQuotient p C'.S C'.π →
    (c ∨ C'.S.Nonempty) → Continuous Θ → (∀ e : E, pr' (Θ e) = σ * pr e * σ⁻¹) →
    g = g' ∧ C.S.card = C'.S.card ∧ ∃ (ψ : C.M ≃+* C'.M) (T : Fx C.π ≃+* Fx C'.π), IsPointedCurveIso₂ C C' pr pr' σ ψ ∧
      C.OverT C' ψ T ∧ (∀ e : E, C.ConjugatesAction C' T e (Θ e)) ∧
      ∀ T1 : Fx C.π ≃+* Fx C'.π, C.SemiT C' σ T1 → (∀ d : F, C.ConjugatesAction C' T1 (ι d) (Θ (ι d))) → T1 = T
abbrev Ker : Type 1 := ∀ (M : Type) [Field M] [Algebra (Qb p) M], Finset (Place (Qb p) M) → GaM M → Prop
abbrev kA : Ker p := fun _ _ _ S γ => InAll S γ
abbrev maxProPUnramifiedOutsideKernel : Ker p := fun _ _ _ S γ => FixesMaxProPUnramifiedOutside p S γ
def CurveIsomEquivExtensionIsom (K : Ker p) (c : Prop) : Prop := p ≠ 2 → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E]
    (J : Type) (C : Cv p F E J) (ι : F →* E) (pr : E →* padicAbsGaloisGroup p) (g : ℕ)
    (F' : Type) [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [CompactSpace F'] [T2Space F']
    [TotallyDisconnectedSpace F'] (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E']
    (J' : Type) (C' : Cv p F' E' J') (ι' : F' →* E') (pr' : E' →* padicAbsGaloisGroup p) (g' : ℕ)
    (σ : padicAbsGaloisGroup p), Gal C ι pr g → (∀ γ : GaM C.M, C.π γ = 1 ↔ K C.M C.S γ) → Gal C' ι' pr' g' →
    (∀ γ : GaM C'.M, C'.π γ = 1 ↔ K C'.M C'.S γ) → (c ∨ C'.S.Nonempty) →
    (∀ τ : padicAbsGaloisGroup p, τ ∈ pr.range ↔ σ * τ * σ⁻¹ ∈ pr'.range) →
    (∀ Θ : E ≃* E', Continuous Θ → (∀ e : E, pr' (Θ e) = σ * pr e * σ⁻¹) →
      ∃! ψ : C.M ≃+* C'.M, IsPointedCurveIso₂ C C' pr pr' σ ψ ∧ InducesExtensionIso C C' ψ Θ) ∧
    ∀ ψ : C.M ≃+* C'.M, IsPointedCurveIso₂ C C' pr pr' σ ψ → ∃ Θ : E ≃* E', Continuous Θ ∧ (∀ e : E, pr' (Θ e) = σ * pr e * σ⁻¹) ∧
      ∀ Θ1 : E ≃* E', InducesExtensionIso C C' ψ Θ1 ↔ ∃ t : F', ∀ e : E, Θ1 e = ι' t * Θ e * (ι' t)⁻¹
def Uniq (c : Prop) : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (x : Fin n → π.ker) (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M] (b : Fin n → Place (Qb p) M)
    (S : Finset (Place (Qb p) M)) (ρ : GaM M →* π.ker) (a : Γ →* RingAut M) (ε : ℕ+ → Qb p)
    (Φ : E →* RingAut (Fx ρ))
    (Γ' : Subgroup (padicAbsGaloisGroup p)) (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E'] (π' : E' →* Γ') (g' n' : ℕ)
    (x' : Fin n' → π'.ker) (M' : Type) [Field M'] [Algebra (RatFunc (Qb p)) M'] [FiniteDimensional (RatFunc (Qb p)) M']
    [Algebra (Qb p) M'] [IsScalarTower (Qb p) (RatFunc (Qb p)) M'] (b' : Fin n' → Place (Qb p) M')
    (S' : Finset (Place (Qb p) M')) (ρ' : GaM M' →* π'.ker) (a' : Γ' →* RingAut M') (ε' : ℕ+ → Qb p)
    (Φ' : E' →* RingAut (Fx ρ'))
    (σ : padicAbsGaloisGroup p) (Θ : E ≃* E'), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π →
    IsOpen (Γ' : Set (padicAbsGaloisGroup p)) → Continuous π' → Function.Surjective π' → (c ∨ 1 ≤ n') → 3 ≤ 2 * g + n →
    3 ≤ 2 * g' + n' → IsQuotW p π.ker.subtype π x g M b S ρ a ε Φ → Perf S ρ →
    IsQuotW p π'.ker.subtype π' x' g' M' b' S' ρ' a' ε' Φ' → Perf S' ρ' → Continuous Θ →
    (∀ e : E, ((π' (Θ e) : Γ') : padicAbsGaloisGroup p) = σ * π e * σ⁻¹) →
    g = g' ∧ n = n' ∧ ∃! ψ : M ≃+* M', IsPointedCurveIso p σ a a' b b' ψ ∧ ∃ T : Fx ρ ≃+* Fx ρ',
      (∀ z : M, T (algebraMap M (Fx ρ) z) = algebraMap M' (Fx ρ') (ψ z)) ∧
      ∀ (e : E) (z : Fx ρ), T (Φ e z) = Φ' (Θ e) (T z)
def ExK (K : Ker p) : Prop := ∀ (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M] (S : Finset (Place (Qb p) M)),
    3 ≤ 2 * FunctionFieldAdelesRiemannRoch.gen (Qb p) M + S.card →
    ∃ (F : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : IsTopologicalGroup F) (_ : CompactSpace F)
    (_ : T2Space F) (_ : TotallyDisconnectedSpace F) (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
    (_ : T2Space E) (_ : TotallyDisconnectedSpace E)
    (C : Cv p F E S) (ι : F →* E) (pr : E →* padicAbsGaloisGroup p) (j : C.M ≃ₐ[Qb p] M), Gal C ι pr (FunctionFieldAdelesRiemannRoch.gen (Qb p) M) ∧
      (∀ γ : GaM C.M, C.π γ = 1 ↔ K C.M C.S γ) ∧ ∀ (c : S) (z : C.M), z ∈ (C.b c).1 ↔ j z ∈ (c : Place (Qb p) M).1

def InO {F : Type} [Group F] [TopologicalSpace F] (U : Subgroup F) (u : F) : Prop := ∃ h : u ∈ U,
  ∀ V : Subgroup U, V.Normal → IsOpen (V : Set U) → (∃ a : ℕ, V.index = p ^ a) → (⟨u, h⟩ : U) ∈ V
def Lev_Cut : Prop := ∀ (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F]
    (S : Finset (Place (Qb p) M)) (π : GaM M →* F) (U : Subgroup F) (F1 : Type) [Group F1] [TopologicalSpace F1] [IsTopologicalGroup F1] [CompactSpace F1] [T2Space F1]
    [TotallyDisconnectedSpace F1]
    (q : U →* F1), Continuous π → Function.Surjective π → (∀ γ : GaM M, InAll S γ → π γ = 1) → KernelHasNoUnramifiedPQuotient p S π →
    IsOpen (U : Set F) → Up p U q →
    ∃ (M1 : Type) (_ : Field M1) (_ : Algebra (RatFunc (Qb p)) M1) (_ : FiniteDimensional (RatFunc (Qb p)) M1)
    (_ : Algebra (Qb p) M1) (_ : IsScalarTower (Qb p) (RatFunc (Qb p)) M1) (S1 : Finset (Place (Qb p) M1)) (π1 : GaM M1 →* F1) (i0 : M →ₐ[Qb p] M1)
      (i : AlgebraicClosure M1 ≃+* AlgebraicClosure M), CurveSurfaceGroup.Grp p S1 π1 ∧
      (∀ z : M, i (algebraMap M1 (AlgebraicClosure M1) (i0 z)) = algebraMap M (AlgebraicClosure M) z) ∧
      (∀ z : AlgebraicClosure M, (∃ m : M1, i (algebraMap M1 (AlgebraicClosure M1) m) = z) ↔
        ∀ γ : GaM M, π γ ∈ U → γ z = z) ∧
      (∀ γ1 : GaM M1, ∃ γ : GaM M, π γ ∈ U ∧ ∀ z : AlgebraicClosure M1, γ (i z) = i (γ1 z)) ∧
      (∀ (γ1 : GaM M1) (γ : GaM M) (u : U), (∀ z : AlgebraicClosure M1, γ (i z) = i (γ1 z)) → π γ = u →
        π1 γ1 = q u) ∧
      (∀ V1 : Place (Qb p) M1, V1 ∈ S1 ↔ ∃ V ∈ S, V1.1.comap (i0 : M →+* M1) = V.1) ∧
      (S.Nonempty → S1.Nonempty) ∧
      (3 ≤ 2 * FunctionFieldAdelesRiemannRoch.gen (Qb p) M + S.card → 3 ≤ 2 * FunctionFieldAdelesRiemannRoch.gen (Qb p) M1 + S1.card)
section Lv
variable {F F' M M' : Type} [Group F] [Group F'] [TopologicalSpace F'] [Field M] [Algebra (Qb p) M] [Field M']
  [Algebra (Qb p) M']
def LvI (π : GaM M →* F) (π' : GaM M' →* F') (σ : padicAbsGaloisGroup p) (φ : F ≃* F') (U' : Subgroup F')
    (Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M') : Prop :=
  (∀ s : Qb p, Ψ (algebraMap M (AlgebraicClosure M) (algebraMap (Qb p) M s)) =
    algebraMap M' (AlgebraicClosure M') (algebraMap (Qb p) M' (σ s))) ∧
  (∀ γ : GaM M, φ (π γ) ∈ U' → ∃ γ' : GaM M', (∀ z : AlgebraicClosure M, γ' (Ψ z) = Ψ (γ z)) ∧
    InO p U' ((π' γ')⁻¹ * φ (π γ))) ∧
  ∀ γ' : GaM M', π' γ' ∈ U' → ∃ γ : GaM M, φ (π γ) ∈ U' ∧ ∀ z : AlgebraicClosure M, γ' (Ψ z) = Ψ (γ z)
end Lv
def IsomTheoremAtOneLevel (c : Prop) : Prop := p ≠ 2 → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E]
    (J : Type) (C : Cv p F E J) (ι : F →* E) (pr : E →* padicAbsGaloisGroup p) (g : ℕ)
    (F' : Type) [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [CompactSpace F'] [T2Space F']
    [TotallyDisconnectedSpace F'] (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E']
    (J' : Type) (C' : Cv p F' E' J') (ι' : F' →* E') (pr' : E' →* padicAbsGaloisGroup p) (g' : ℕ)
    (σ : padicAbsGaloisGroup p) (Θ : E ≃* E') (φ : F ≃* F') (N' : Subgroup E'), Gal C ι pr g → KernelHasNoUnramifiedPQuotient p C.S C.π →
    Gal C' ι' pr' g' → KernelHasNoUnramifiedPQuotient p C'.S C'.π → (c ∨ C'.S.Nonempty) → Continuous Θ →
    (∀ e : E, pr' (Θ e) = σ * pr e * σ⁻¹) → (∀ d : F, Θ (ι d) = ι' (φ d)) → IsOpen (N' : Set E') →
    (∃ Ψ : AlgebraicClosure C.M ≃+* AlgebraicClosure C'.M, LvI p C.π C'.π σ φ (N'.comap ι') Ψ) ∧
    ∀ Ψ Ψ1 : AlgebraicClosure C.M ≃+* AlgebraicClosure C'.M, LvI p C.π C'.π σ φ (N'.comap ι') Ψ →
      LvI p C.π C'.π σ φ (N'.comap ι') Ψ1 → ∀ z : AlgebraicClosure C.M,
      (∀ γ : GaM C.M, InO p (N'.comap ι') (φ (C.π γ)) → γ z = z) → Ψ z = Ψ1 z
def Ram_Cut : Prop := p ≠ 2 → ∀ (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F]
    (S : Finset (Place (Qb p) M)) (π : GaM M →* F), KernelHasNoUnramifiedPQuotient p S π → 3 ≤ 2 * FunctionFieldAdelesRiemannRoch.gen (Qb p) M + S.card →
    ∀ V ∈ S, ∀ O : ValuationSubring (AlgebraicClosure M), O.comap (algebraMap M (AlgebraicClosure M)) = V.1 →
      ∃ γ : GaM M, CurveSurfaceGroup.Ine V O γ ∧ π γ ≠ 1
def NoFurtherPExtension : Prop := ∀ (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M] (F : Type) [Group F]
    (S : Finset (Place (Qb p) M)) (π : GaM M →* F), (∀ γ : GaM M, π γ = 1 ↔ FixesMaxProPUnramifiedOutside p S γ) → KernelHasNoUnramifiedPQuotient p S π
def Lift (K : Ker p) : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E]
    (J : Type) (C : Cv p F E J) (ι : F →* E) (pr : E →* padicAbsGaloisGroup p) (g : ℕ)
    (F' : Type) [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [CompactSpace F'] [T2Space F']
    [TotallyDisconnectedSpace F'] (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E']
    (J' : Type) (C' : Cv p F' E' J') (ι' : F' →* E') (pr' : E' →* padicAbsGaloisGroup p) (g' : ℕ)
    (σ : padicAbsGaloisGroup p) (ψ : C.M ≃+* C'.M), Gal C ι pr g → (∀ γ : GaM C.M, C.π γ = 1 ↔ K C.M C.S γ) →
    Gal C' ι' pr' g' → (∀ γ : GaM C'.M, C'.π γ = 1 ↔ K C'.M C'.S γ) →
    (∀ τ : padicAbsGaloisGroup p, τ ∈ pr.range ↔ σ * τ * σ⁻¹ ∈ pr'.range) → IsPointedCurveIso₂ C C' pr pr' σ ψ →
    ∃ Θ : E ≃* E', Continuous Θ ∧ (∀ e : E, pr' (Θ e) = σ * pr e * σ⁻¹) ∧
      ∀ Θ1 : E ≃* E', InducesExtensionIso C C' ψ Θ1 ↔ ∃ t : F', ∀ e : E, Θ1 e = ι' t * Θ e * (ι' t)⁻¹

end
end AbsoluteGrothendieck.CurveGroupIsomorphisms
