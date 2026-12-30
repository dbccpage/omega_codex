import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.Statements.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.Statements.Endomorphisms

namespace AbsoluteGrothendieck.SecondMomentModules.Mod
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

abbrev levelQuotientGroup₂ (h n : ℕ) : Type := Fin h → ZMod (p ^ n)

abbrev levelGroupRing (h n : ℕ) : Type := AddMonoidAlgebra ℤ_[p] (levelQuotientGroup₂ p h n)

def groupRingOf {h n : ℕ} (q : levelQuotientGroup₂ p h n) : levelGroupRing p h n := AddMonoidAlgebra.single q 1

section Group
variable {F : Type} [Group F] [TopologicalSpace F]

def isAbelianizationCoords (V : Subgroup F) (h : ℕ) (π : Fin h → F → ℤ_[p]) : Prop :=
  (∀ i, IsHom p V (π i)) ∧ (∀ a : Fin h → ℤ_[p], ∃ x ∈ V, ∀ i, π i x = a i) ∧
    ∀ lam, IsHom p V lam → ∃ c : Fin h → ℤ_[p], ∀ x ∈ V, lam x = ∑ i, c i * π i x

def levelClass₂ {h : ℕ} (π : Fin h → F → ℤ_[p]) (n : ℕ) (x : F) : levelQuotientGroup₂ p h n :=
  fun i => PadicInt.toZModPow n (π i x)

def isContinuousCrossedHom (V : Subgroup F) {h : ℕ} (π : Fin h → F → ℤ_[p]) (n : ℕ) (c : F → levelGroupRing p h n) :
    Prop :=
  (∀ q, ContinuousOn (fun x => (c x).coeff q) (V : Set F)) ∧
    ∀ x ∈ V, ∀ y ∈ V, c (x * y) = c x + groupRingOf p (levelClass₂ p π n x) * c y

def crossedHomCoords {h n r : ℕ} (x : Fin r → F) (c : F → levelGroupRing p h n) : Fin r → levelGroupRing p h n :=
  fun i => c (x i)

def crossedHomZeroCoeff {h n : ℕ} (c : F → levelGroupRing p h n) : F → ℤ_[p] := fun x => (c x).coeff 0

def surfaceGenerators {V : Subgroup F} {g : ℕ} (a b : Fin g → V) : Fin (g + g) → F :=
  Fin.append (fun i => (a i : F)) (fun i => (b i : F))

def surfaceRelatorRow {V : Subgroup F} {h g : ℕ} (π : Fin h → F → ℤ_[p]) (n : ℕ) (a b : Fin g → V) :
    Fin (g + g) → levelGroupRing p h n :=
  Fin.append (fun i => 1 - groupRingOf p (levelClass₂ p π n (b i : F)))
    (fun i => groupRingOf p (levelClass₂ p π n (a i : F)) - 1)

def groupRingDot₂ {h n r : ℕ} (ρ v : Fin r → levelGroupRing p h n) : levelGroupRing p h n := ∑ i, ρ i * v i

end Group

def groupRingAug {h n : ℕ} (r : levelGroupRing p h n) : ℤ_[p] := r.coeff.sum fun _ a => a

def groupRingTwist₂ {h n : ℕ} (A : levelQuotientGroup₂ p h n ≃+ levelQuotientGroup₂ p h n) (r : levelGroupRing p h n) : levelGroupRing p h n :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapDomain A r.coeff)

def semilinearLift {h n r : ℕ} (A : levelQuotientGroup₂ p h n ≃+ levelQuotientGroup₂ p h n) (U : Fin r → Fin r → levelGroupRing p h n)
    (v : Fin r → levelGroupRing p h n) : Fin r → levelGroupRing p h n :=
  fun i => groupRingTwist₂ p A.symm (∑ j, U i j * v j)

section Group
variable {F : Type} [Group F] [TopologicalSpace F]

def hasModulePresentation (φ : MulAut F) (E : ℤ_[p] → ℤ_[p]) (m : ℤ_[p]) (V : Subgroup F) : Prop :=
  ∃ (h : ℕ) (π : Fin h → F → ℤ_[p]) (r : ℕ) (x : Fin r → F), isAbelianizationCoords p V h π ∧
    (∀ i, x i ∈ V) ∧ ∃ k : ℕ, ∀ n : ℕ,
      Keeps (φ ^ p ^ (n + k) : MulAut F) V ∧
      (∀ y ∈ V, y⁻¹ * (φ ^ p ^ (n + k) : MulAut F) y ∈ NN p n V) ∧
      ∃ (Z : Submodule (levelGroupRing p h n) (Fin r → levelGroupRing p h n))
        (Ψ : (Fin r → levelGroupRing p h n) →ₗ[levelGroupRing p h n] (Fin r → levelGroupRing p h n)),
        (∀ c, isContinuousCrossedHom p V π n c → crossedHomCoords p x c ∈ Z) ∧
        (∀ z ∈ Z, ∃ c, isContinuousCrossedHom p V π n c ∧ crossedHomCoords p x c = z) ∧
        (∀ c c', isContinuousCrossedHom p V π n c → isContinuousCrossedHom p V π n c' → crossedHomCoords p x c = crossedHomCoords p x c' →
          ∀ y ∈ V, c y = c' y) ∧
        (∀ v, (p : ℤ_[p]) • v ∈ Z → v ∈ Z) ∧
        (∀ c, isContinuousCrossedHom p V π n c → isContinuousCrossedHom p V π n (fun y => c ((φ ^ p ^ (n + k) : MulAut F) y))) ∧
        (∀ c, isContinuousCrossedHom p V π n c →
          Ψ (crossedHomCoords p x c) = crossedHomCoords p x (fun y => c ((φ ^ p ^ (n + k) : MulAut F) y))) ∧
        (∀ v, Ψ v - E ((p : ℤ_[p]) ^ (n + k) * m) • v ∈ Z) ∧
        ∀ (i : ℕ) (v : Fin r → levelGroupRing p h n), ∃ w, (Ψ ^ p ^ i) v - v = ((p : ℤ_[p]) ^ (i + 2)) • w

end Group

def levelSubgroupIsKernel : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (V : Subgroup F) (h : ℕ) (π : Fin h → F → ℤ_[p]),
    IsOpen (V : Set F) → isAbelianizationCoords p V h π → ∀ n : ℕ,
      (∀ x, x ∈ NN p n V ↔ x ∈ V ∧ levelClass₂ p π n x = 0) ∧
      (∀ x, x ∈ LevelKernelClosure p n V ↔ x ∈ NN p n V) ∧ IsOpen (NN p n V) ∧
      (LevelKernelClosure p n V).index = V.index * p ^ (n * h)

def crossedHomsLevelHomsCorrespondence : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (V : Subgroup F) (h : ℕ) (π : Fin h → F → ℤ_[p]),
    IsOpen (V : Set F) → isAbelianizationCoords p V h π → ∀ n : ℕ,
      (∀ c, isContinuousCrossedHom p V π n c → IsHom p (LevelKernelClosure p n V) (crossedHomZeroCoeff p c)) ∧
      (∀ lam, IsHom p (LevelKernelClosure p n V) lam →
        ∃ c, isContinuousCrossedHom p V π n c ∧ ∀ y ∈ NN p n V, crossedHomZeroCoeff p c y = lam y) ∧
      (∀ c, isContinuousCrossedHom p V π n c → (∀ y ∈ NN p n V, crossedHomZeroCoeff p c y = 0) → ∀ y ∈ NN p n V, c y = 0) ∧
      ∀ c, isContinuousCrossedHom p V π n c → ∀ g ∈ V, ∀ y ∈ NN p n V,
        crossedHomZeroCoeff p (fun z => groupRingOf p (levelClass₂ p π n g) * c z) y = crossedHomZeroCoeff p c (g * y * g⁻¹)

def freeCoordsBijective : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (V : Subgroup F) (h : ℕ) (π : Fin h → F → ℤ_[p]) (r : ℕ)
    (a : Fin r → V), IsOpen (V : Set F) → isAbelianizationCoords p V h π → FreeSys p V r a → ∀ n : ℕ,
      (∀ z : Fin r → levelGroupRing p h n, ∃ c, isContinuousCrossedHom p V π n c ∧ crossedHomCoords p (fun i => (a i : F)) c = z) ∧
      ∀ c c', isContinuousCrossedHom p V π n c → isContinuousCrossedHom p V π n c' →
        crossedHomCoords p (fun i => (a i : F)) c = crossedHomCoords p (fun i => (a i : F)) c' → ∀ y ∈ V, c y = c' y

def surfaceCoordsBijOnKer : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (V : Subgroup F) (h : ℕ) (π : Fin h → F → ℤ_[p]) (g : ℕ)
    (a b : Fin g → V), IsOpen (V : Set F) → isAbelianizationCoords p V h π → SurfSys p V g a b → ∀ n : ℕ,
      (∀ z : Fin (g + g) → levelGroupRing p h n, groupRingDot₂ p (surfaceRelatorRow p π n a b) z = 0 ↔
        ∃ c, isContinuousCrossedHom p V π n c ∧ crossedHomCoords p (surfaceGenerators a b) c = z) ∧
      ∀ c c', isContinuousCrossedHom p V π n c → isContinuousCrossedHom p V π n c' →
        crossedHomCoords p (surfaceGenerators a b) c = crossedHomCoords p (surfaceGenerators a b) c' → ∀ y ∈ V, c y = c' y

def modulePresentationFreeCase : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (φ : MulAut F) (E : ℤ_[p] → ℤ_[p]) (m : ℤ_[p]),
    CoreAb p φ E → ∀ V : Subgroup F, IsOpen (V : Set F) → IsFreeProP p V → hasModulePresentation p φ E m V

def modulePresentationSurfaceCase : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (φ : MulAut F) (E : ℤ_[p] → ℤ_[p]) (m : ℤ_[p]),
    CoreAb p φ E → ∀ V : Subgroup F, IsOpen (V : Set F) → SurfH2 p φ E m V → hasModulePresentation p φ E m V

def killingPolynomialOfPresentation : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (φ : MulAut F) (E : ℤ_[p] → ℤ_[p]) (m : ℤ_[p]),
    CoreAb p φ E → ∀ V : Subgroup F, IsOpen (V : Set F) → hasModulePresentation p φ E m V → HasPrincipalUnitEigenvalues p φ V

def liftPrimePowLinearCongrOne : Prop :=
  ∀ h r : ℕ, ∃ c' : ℕ, ∀ (n : ℕ) (A : levelQuotientGroup₂ p h n ≃+ levelQuotientGroup₂ p h n) (U : Fin r → Fin r → levelGroupRing p h n),
    (∀ q, ∃ q', A q - q = p • q') →
    (∀ i j, ∃ s t : levelGroupRing p h n, U i j - (if i = j then 1 else 0) = (p : ℤ_[p]) • s + t ∧
      groupRingAug p t = 0) →
    (∀ (a : levelGroupRing p h n) (v : Fin r → levelGroupRing p h n),
      (semilinearLift p A U)^[p ^ (n + c')] (a • v) = a • (semilinearLift p A U)^[p ^ (n + c')] v) ∧
    (∀ v w : Fin r → levelGroupRing p h n,
      (semilinearLift p A U)^[p ^ (n + c')] (v + w) =
        (semilinearLift p A U)^[p ^ (n + c')] v + (semilinearLift p A U)^[p ^ (n + c')] w) ∧
    ∀ (i : ℕ) (v : Fin r → levelGroupRing p h n), ∃ w,
      (semilinearLift p A U)^[p ^ (n + c' + i)] v - v = ((p : ℤ_[p]) ^ (i + 2)) • w

def traceBoundOfPresentation : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (φ : MulAut F) (E : ℤ_[p] → ℤ_[p]) (m : ℤ_[p]) (Q : Dist p F),
    CoreAb p φ E → Pin p φ E m Q → ∀ V : Subgroup F, IsOpen (V : Set F) → hasModulePresentation p φ E m V →
      HasOrderTwoGrowthOnCosets p Q V

end
end AbsoluteGrothendieck.SecondMomentModules.Mod
