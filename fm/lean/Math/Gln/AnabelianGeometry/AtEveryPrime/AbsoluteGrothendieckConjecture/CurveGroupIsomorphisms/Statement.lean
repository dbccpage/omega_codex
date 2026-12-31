import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.Statement

namespace AbsoluteGrothendieck.CurveGroupIsomorphisms
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ProPCurveIsomorphisms (IsCurveW PreservesCuspClasses IsOuterEquivariant IsOpenOuterEquivariant Semi IsPointedCurveIso Ind KernelFixedField₃)
open AbsoluteGrothendieck.MarkedGraphOfGroups (Cv CvH IsPadicPower₄ chG)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (InAll Perf Up IsQuotW)

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def IsoPreservesCuspClassesAtEveryPrime : Prop := 2 ≤ p → ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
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

def IsomOverOpenSubgroupFromFieldsAtEveryPrime (c : Prop) : Prop := 2 ≤ p → ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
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

def GroupActionDescentToFieldAtEveryPrime (c : Prop) : Prop := 2 ≤ p → ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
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

def IsomTheoremCompleteCurvesAtEveryPrime : Prop := 2 ≤ p → ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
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

end

end AbsoluteGrothendieck.CurveGroupIsomorphisms
