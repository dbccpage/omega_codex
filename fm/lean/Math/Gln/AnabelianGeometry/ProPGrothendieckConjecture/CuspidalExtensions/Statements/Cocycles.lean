import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.ProPGroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.DenseGenerators

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles
section
variable {Q R : Type} [Group Q] [TopologicalSpace Q] [AddCommGroup R] {g : ℕ}
def IsCosetFunctionCocycle (q : Q) (z : Q → Q → R) : Prop := IsLocallyConstant (fun y : Q × Q => z y.1 y.2) ∧ (∀ x t, z x (t * q) = z x t) ∧
  ∀ x y t, z (x * y) t = z x t + z y (x⁻¹ * t)
def IsDualChain₂ (a b : Fin g → Q) (z : Q → Q → R) (ψ ω : Fin g → LocallyConstant Q R) : Prop :=
  ∀ i t, z (dA a b i) t = - ψ i ((wa a b i)⁻¹ * t) ∧ z (dB a b i) t = ω i (b i * (wa a b i)⁻¹ * dA a b i * t)
end
def FunctionalsExtendToMeasures : Prop := ∀ (p : ℕ) [Fact p.Prime] (X I : Type) [TopologicalSpace X] [CompactSpace X] [Fintype I]
  (Z : ∀ k, (I → LocallyConstant X (ZMod (p ^ k))) → ZMod (p ^ k) → Prop),
  (∀ k r, Z k 0 r → r = 0) → (∀ k ψ ψ' r r', Z k ψ r → Z k ψ' r' → Z k (ψ + ψ') (r + r')) →
  (∀ k k' (θ : ZMod (p ^ k) →+ ZMod (p ^ k')) ψ ψ' r, Z k ψ r → (∀ i t, ψ' i t = θ (ψ i t)) → Z k' ψ' (θ r)) →
  ∃ m : I → TestFunctionFunctional p X, (∀ i, IsPadicMeasure₂ (m i)) ∧ ∀ k ψ r, Z k ψ r → ∑ i, m i k (ψ i) = r
def CyclesFromUniqueCocycles : Prop := ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (Q : Type) [Group Q] [TopologicalSpace Q] [Pf Q] (S : ProPSurfaceGroup p g 0 Q) (q : Q) (k : ℕ) (ψ ω : Fin g → LocallyConstant Q (ZMod (p ^ k))),
  (∀ i t, ψ i (t * q) = ψ i t) → (∀ i t, ω i (t * q) = ω i t) → (∀ t, ∑ i, (ψ i (S.a i * t) - ψ i t + (ω i (S.b i * t) - ω i t)) = 0) →
  ∃! z, IsCosetFunctionCocycle q z ∧ IsDualChain₂ S.a S.b z ψ ω
def BoundaryPairsWithRelation : Prop := ∀ (g : ℕ) (Q : Type) [Group Q] [TopologicalSpace Q] [Pf Q] (R D : Type) [AddCommGroup R] [Group D] (π : D →* Q) (V : AddSubgroup (LocallyConstant Q R)) (o : D → LocallyConstant Q R → R)
  (a b : Fin g → D) (c : Fin 0 → D) (ξ : LocallyConstant Q R) (ψ ω : Fin g → LocallyConstant Q R),
  (∀ x, ∀ φ ∈ V, ∀ φ' : LocallyConstant Q R, (∀ t, φ' t = φ (x * t)) → φ' ∈ V) → (∀ x, ∀ φ ∈ V, ∀ φ' ∈ V, o x (φ + φ') = o x φ + o x φ') →
  (∀ x y, ∀ φ ∈ V, ∀ φ' : LocallyConstant Q R, (∀ t, φ' t = φ (π x * t)) → o (x * y) φ = o x φ + o y φ') → ξ ∈ V →
  IsDualChain₂ (fun i => π (a i)) (fun i => π (b i)) (fun x t => ξ t - ξ (x⁻¹ * t)) ψ ω → ∑ i, (o (a i) (ψ i) + o (b i) (ω i)) = - o (rel a b c) ξ
def SurfaceDualityFormula : Prop := ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (Q : Type) [Group Q] [TopologicalSpace Q] [Pf Q] (S : ProPSurfaceGroup p (g + 2) 0 Q) (q : Q) (c : Q → TestFunctionFunctional p Q) (k : ℕ) (z : Q → Q → ZMod (p ^ k)) (ψ ω : Fin (g + 2) → LocallyConstant Q (ZMod (p ^ k))),
  SameAbelianizationClass p q (S.a 0) → IsCosetMeasureCocycle q c → IsCosetFunctionCocycle q z → IsDualChain₂ S.a S.b z ψ ω →
  ∑ i, (c (S.a i) k (ψ i) + c (S.b i) k (ω i)) = - c (S.b 0) k (LocallyConstant.const _ (z q 1))
def E2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (Q : Type) [Group Q] [TopologicalSpace Q] [Pf Q] (S : ProPSurfaceGroup p (g + 2) 0 Q) (q : Q) (e : Q →ₜ* Multiplicative ℤ_[p]), SameAbelianizationClass p q (S.a 0) → (∀ i, e (S.a i) = 1) → (∀ i ≠ 0, e (S.b i) = 1) → e (S.b 0) = ofAdd 1 →
  ∃ c : Q → TestFunctionFunctional p Q, IsCosetMeasureCocycle q c ∧ ∀ x k r, c x k (LocallyConstant.const _ r) = PadicInt.toZModPow k (toAdd (e x)) * r
def PowerSeriesCocycleLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (Q : Type) [Group Q] [TopologicalSpace Q] [Pf Q] (S : ProPSurfaceGroup p (g + 2) 0 Q) (e : Q →ₜ* Multiplicative ℤ_[p]) (u v : Fin (g + 2) → PowerSeries ℤ_[p]),
  (∀ i, e (S.a i) = 1) → (∀ i ≠ 0, e (S.b i) = 1) → u 0 = 0 →
  ∃ κ : Q → PowerSeries ℤ_[p], (∀ j, Continuous fun x => PowerSeries.coeff j (κ x)) ∧
    (∀ x y, κ (x * y) = κ x + PowerSeries.binomialSeries ℤ_[p] (toAdd (e x)) * κ y) ∧ (∀ i, κ (S.a i) = u i) ∧ ∀ i, κ (S.b i) = v i
def L2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (Q : Type) [Group Q] [TopologicalSpace Q] [Pf Q] (S : ProPSurfaceGroup p (g + 2) 0 Q) (q : Q) (e : Q →ₜ* Multiplicative ℤ_[p]), SameAbelianizationClass p q (S.a 0) → (∀ i, e (S.a i) = 1) → (∀ i ≠ 0, e (S.b i) = 1) → e (S.b 0) = ofAdd 1 →
  ∀ c : Q → TestFunctionFunctional p Q, IsCosetMeasureCocycle q c → (∀ x k r, c x k (LocallyConstant.const _ r) = PadicInt.toZModPow k (toAdd (e x)) * r) →
    (∀ k (φ : LocallyConstant Q (ZMod (p ^ k))), (∀ t, φ (t * q) = φ t) → (∀ t, φ (q * t) = φ t) → c q k φ = 0) →
    ∀ κ : Q → PowerSeries ℤ_[p], (∀ j, Continuous fun x => PowerSeries.coeff j (κ x)) →
      (∀ x y, κ (x * y) = κ x + PowerSeries.binomialSeries ℤ_[p] (toAdd (e x)) * κ y) → κ (S.a 0) = 0 → κ q = 0
end ProPGrothendieck.CuspidalExtension
