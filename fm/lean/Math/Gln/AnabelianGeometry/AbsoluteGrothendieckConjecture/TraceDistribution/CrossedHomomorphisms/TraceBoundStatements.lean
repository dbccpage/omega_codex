import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.CrossedHomomorphisms.Defs

namespace AbsoluteGrothendieck.SecondMomentModules.Mod
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def groupRingLinearTraceBound : Prop :=
  ∀ (h n r e : ℕ) (ψ : (Fin r → levelGroupRing p h n) →ₗ[levelGroupRing p h n] (Fin r → levelGroupRing p h n)),
    (∀ i, ∃ w, ψ (Pi.single i 1) = ((p : ℤ_[p]) ^ e) • w) →
    ‖LinearMap.trace ℤ_[p] (Fin r → levelGroupRing p h n) (ψ.restrictScalars ℤ_[p])‖ ≤
      (p : ℝ) ^ (-((n * h + e : ℕ) : ℤ))

def traceThroughLattice : Prop :=
  ∀ (P M : Type) [AddCommGroup P] [Module ℤ_[p] P] [Module.Free ℤ_[p] P] [Module.Finite ℤ_[p] P]
    [AddCommGroup M] [Module ℚ_[p] M] (Z : Submodule ℤ_[p] P) (S : Z →+ M)
    (G : P →ₗ[ℤ_[p]] P) (G' : Module.End ℚ_[p] M),
    (∀ (a : ℤ_[p]) (z : Z), S (a • z) = (a : ℚ_[p]) • S z) → ∀ hG : ∀ v, G v ∈ Z,
    (∀ z : Z, S ⟨G z, hG z⟩ = G' (S z)) → (∀ z : Z, S z = 0 → G z = 0) →
    (∀ μ : M, ∃ (k : ℕ) (z : Z), (p : ℚ_[p]) ^ k • μ = S z) →
    FiniteDimensional ℚ_[p] M ∧
      ((LinearMap.trace ℤ_[p] P G : ℤ_[p]) : ℚ_[p]) = LinearMap.trace ℚ_[p] M G'

def expSecondOrderEstimate₂ : Prop :=
  ∀ E : ℤ_[p] → ℤ_[p], IsExp p E → ∀ s w m : ℤ_[p],
    ‖(E (s * w) - 1) * (E (s * w) - E (s * m)) - (E s - 1) ^ 2 * (w * (w - m))‖ ≤ ‖E s - 1‖ ^ 3

def tracesAgainstPullback : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] (φ : MulAut F) (E : ℤ_[p] → ℤ_[p]) (m : ℤ_[p])
    (N : Subgroup F) (j : ℕ) (D : Module.End ℚ_[p] (ContinuousPadicHoms p N)) (d : F)
    (c : Module.End ℚ_[p] (ContinuousPadicHoms p N)),
    FiniteDimensional ℚ_[p] (ContinuousPadicHoms p N) → IsExp p E → Triv (φ ^ p ^ j : MulAut F) N →
    IsWeightEndomorphism p φ E N j D → (∀ D', IsWeightEndomorphism p φ E N j D' → D' = D) →
    d ∈ Subgroup.normalizer (N : Set F) → IsConjugationEndomorphism p N d c →
    ∃ B : ℝ, ∀ t : ℕ, j ≤ t → ∀ Φ : Module.End ℚ_[p] (ContinuousPadicHoms p N),
      (∀ (lam : ContinuousPadicHoms p N) (x y : N), (y : F) = (φ ^ p ^ t : MulAut F) (x : F) →
        (Φ lam : N → ℚ_[p]) x = (lam : N → ℚ_[p]) y) →
      ‖LinearMap.trace ℚ_[p] (ContinuousPadicHoms p N)
            (c * ((Φ - 1) * (Φ - ((E ((p : ℤ_[p]) ^ t * m) : ℤ_[p]) : ℚ_[p]) • 1))) -
          ((E ((p : ℤ_[p]) ^ t) - 1 : ℤ_[p]) : ℚ_[p]) ^ 2 *
            LinearMap.trace ℚ_[p] (ContinuousPadicHoms p N) (D * (D - (m : ℚ_[p]) • 1) * c)‖ ≤
        ‖E ((p : ℤ_[p]) ^ t) - 1‖ ^ 3 * B

section Group
variable {F : Type} [Group F] [TopologicalSpace F]

def hasModulePresentationAtLevel (φ : MulAut F) (E : ℤ_[p] → ℤ_[p]) (m : ℤ_[p]) (V : Subgroup F) (h : ℕ)
    (π : Fin h → F → ℤ_[p]) (r : ℕ) (x : Fin r → F) (k n : ℕ)
    (Z : Submodule (levelGroupRing p h n) (Fin r → levelGroupRing p h n))
    (Ψ : (Fin r → levelGroupRing p h n) →ₗ[levelGroupRing p h n] (Fin r → levelGroupRing p h n)) : Prop :=
  Keeps (φ ^ p ^ (n + k) : MulAut F) V ∧
    (∀ y ∈ V, y⁻¹ * (φ ^ p ^ (n + k) : MulAut F) y ∈ NN p n V) ∧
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

def traceBoundAtLevel : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (φ : MulAut F) (E : ℤ_[p] → ℤ_[p]) (m : ℤ_[p])
    (V : Subgroup F) (h : ℕ) (π : Fin h → F → ℤ_[p]) (r : ℕ) (x : Fin r → F) (k n : ℕ)
    (Z : Submodule (levelGroupRing p h n) (Fin r → levelGroupRing p h n))
    (Ψ : (Fin r → levelGroupRing p h n) →ₗ[levelGroupRing p h n] (Fin r → levelGroupRing p h n)),
    Continuous φ → IsExp p E → IsOpen (V : Set F) → isAbelianizationCoords p V h π → (∀ i, x i ∈ V) →
    hasModulePresentationAtLevel p φ E m V h π r x k n Z Ψ →
    ∀ d ∈ V, ∀ c : Module.End ℚ_[p] (ContinuousPadicHoms p (LevelKernelClosure p n V)), IsConjugationEndomorphism p (LevelKernelClosure p n V) d c →
    ∀ (i : ℕ) (Φ : Module.End ℚ_[p] (ContinuousPadicHoms p (LevelKernelClosure p n V))),
      (∀ (lam : ContinuousPadicHoms p (LevelKernelClosure p n V)) (x y : LevelKernelClosure p n V),
        (y : F) = (φ ^ p ^ (n + k + i) : MulAut F) (x : F) →
        (Φ lam : LevelKernelClosure p n V → ℚ_[p]) x = (lam : LevelKernelClosure p n V → ℚ_[p]) y) →
      FiniteDimensional ℚ_[p] (ContinuousPadicHoms p (LevelKernelClosure p n V)) ∧
        ‖LinearMap.trace ℚ_[p] (ContinuousPadicHoms p (LevelKernelClosure p n V))
            (c * ((Φ - 1) * (Φ - ((E ((p : ℤ_[p]) ^ (n + k + i) * m) : ℤ_[p]) : ℚ_[p]) • 1)))‖ ≤
          (p : ℝ) ^ (-((n * h + (2 * i + 4) : ℕ) : ℤ))

end
end AbsoluteGrothendieck.SecondMomentModules.Mod
