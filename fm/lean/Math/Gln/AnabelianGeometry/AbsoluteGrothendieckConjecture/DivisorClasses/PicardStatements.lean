import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DivisorClasses.Defs

namespace AbsoluteGrothendieck.CurvePicardCorrespondences
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv IsRiemannGenus)
open AbsoluteGrothendieck.ClassGroupPTorsion (Fb)
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

def Fal : Prop := ∀ (k : Type) [Field k] [NumberField k] (l : ℕ) [Fact l.Prime] (Γ : Subgroup (AbsGaloisGroup₂ k))
    (X Y : Cv (Kb k)) (ρ : Γ →* RingAut X.F) (ρ' : Γ →* RingAut Y.F), Model k Γ X ρ → Model k Γ Y ρ' →
  (∀ U : Submodule ℚ_[l] (RationalTateModule l (J X)), (∀ γ : Γ, ∀ u ∈ U, RationalTateModuleMap l (aJ (ρ γ)) u ∈ U) →
    ∃ U' : Submodule ℚ_[l] (RationalTateModule l (J X)), (∀ γ : Γ, ∀ u ∈ U', RationalTateModuleMap l (aJ (ρ γ)) u ∈ U') ∧ IsCompl U U') ∧
  ∀ f : RationalTateModule l (J X) →ₗ[ℚ_[l]] RationalTateModule l (J Y),
    (∀ (γ : Γ) (u : RationalTateModule l (J X)), f (RationalTateModuleMap l (aJ (ρ γ)) u) = RationalTateModuleMap l (aJ (ρ' γ)) (f u)) →
    f ∈ Submodule.span ℚ_[l] {h : RationalTateModule l (J X) →ₗ[ℚ_[l]] RationalTateModule l (J Y) |
      ∃ (φ : J X →+ J Y) (ψ : J Y →+ J X), Cor X Y φ ψ ∧ h = RationalTateModuleMap l φ}
def Pos : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (X Y : Cv k),
  (∀ φ ψ : J X →+ J X, Cor X X φ ψ → ∃ n : ℤ, ∀ (l : ℕ) [Fact l.Prime], (l : k) ≠ 0 →
    LinearMap.trace ℚ_[l] (RationalTateModule l (J X)) (RationalTateModuleMap l φ) = n) ∧
  ∀ (φ : J X →+ J Y) (ψ : J Y →+ J X), Cor X Y φ ψ → φ ≠ 0 → ∃ n : ℤ, 0 < n ∧ ∀ (l : ℕ) [Fact l.Prime],
    (l : k) ≠ 0 → LinearMap.trace ℚ_[l] (RationalTateModule l (J X)) (RationalTateModuleMap l (ψ.comp φ)) = n
def Adj : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (l : ℕ) [Fact l.Prime], (l : k) ≠ 0 →
  ∃ B : ∀ X : Cv k, RationalTateModule l (J X) →ₗ[ℚ_[l]] RationalTateModule l (J X) →ₗ[ℚ_[l]] ℚ_[l],
    (∀ (X : Cv k) (u : RationalTateModule l (J X)), B X u u = 0 ∧
      (u ∈ IntegralTateLattice l (J X) ↔ ∀ w ∈ IntegralTateLattice l (J X), ‖B X u w‖ ≤ 1)) ∧
    (∀ (X Y : Cv k) (φ : J X →+ J Y) (ψ : J Y →+ J X), Cor X Y φ ψ →
      ∀ (u : RationalTateModule l (J X)) (w : RationalTateModule l (J Y)), B Y (RationalTateModuleMap l φ u) w = B X u (RationalTateModuleMap l ψ w)) ∧
    ∀ (X : Cv k) (τ : k ≃+* k) (σ : RingAut X.F), Semi (X := X) (Y := X) τ σ → ∀ u w : RationalTateModule l (J X),
      B X (RationalTateModuleMap l (aJ σ) u) (RationalTateModuleMap l (aJ σ) w) = (((cyclotomicCharacter k l τ : ℤ_[l]ˣ) : ℤ_[l]) : ℚ_[l]) * B X u w
def Weil : Prop := ∀ (p : ℕ) [Fact p.Prime] (X : Cv (Fb p)) (n : ℕ) (σ : RingAut X.F), 1 ≤ n →
  Semi (X := X) (Y := X) (fun c : Fb p => c ^ p ^ n) σ → (∀ y : X.F, ∃ m : ℕ, 1 ≤ m ∧ (σ ^ m) y = y) →
  ∃ f : ℤ[X], f.Monic ∧ (f.map (Int.castRingHom ℚ)).Separable ∧
    aeval (show AddMonoid.End (J X) from aJ σ) f = 0 ∧ ∀ z : ℂ, aeval z f = 0 → ‖z‖ ^ 2 = (p : ℝ) ^ n
def Ray : Prop := ∀ (p : ℕ) [Fact p.Prime] (X : Cv (Fb p)) (g : ℕ), IsRiemannGenus (Fb p) X.F g → 2 ≤ g → ∃ x : J X, ¬ DivisorClassCondition p X x
def Cnt : Prop := ∀ (p : ℕ) [Fact p.Prime] (X : Cv (Fb p)) (g : ℕ) (x₀ : J X) (φ ψ : J X →+ J X),
  IsRiemannGenus (Fb p) X.F g → Cor X X φ ψ → (∃ x : J X, ¬ DivisorClassCondition p X (x₀ + φ x)) → ∃ c : ℕ, ∀ n : ℕ, ¬ p ∣ n →
    {x : J X | x ∈ Tor X n ∧ DivisorClassCondition p X (x₀ + φ x)}.ncard ≤ c * n ^ (2 * g - 2)
def Mat : Prop := ∀ (k : Type) [Field k] [NumberField k] (q : ℕ) [Fact q.Prime] (j : Kb k →+* Qb q) (l : ℕ),
    l.Prime → l ≠ q → ∀ (Γ : Subgroup (AbsGaloisGroup₂ k)) (X : Cv (Kb k)) (ρ : Γ →* RingAut X.F), Model k Γ X ρ →
  ∃ U : AddSubgroup (J X), (∀ x ∈ U, ∀ γ : Γ, Dec j (γ : AbsGaloisGroup₂ k) → aJ (ρ γ) x = x) ∧ (∀ x ∈ U, ∃ y ∈ U, l • y = x) ∧
    ∃ S : Finset (J X), ∀ x : J X, (∀ γ : Γ, Dec j (γ : AbsGaloisGroup₂ k) → aJ (ρ γ) x = x) → ∃ s ∈ S, x - s ∈ U
def TorsionReductionOfDivisorClasses : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (p : ℕ) [Fact p.Prime] (X : Cv k)
    (Y : Cv (Fb p)) (R : RankOneReductionValuation X Y), R.Good → ∃ (red : Place k X.F → Place (Fb p) Y.F) (ρ : J X →+ J Y),
  R.Red red ∧ IsReductionOfDivisorClasses red ρ ∧ ∀ n : ℕ, 1 ≤ n → ∀ y ∈ Tor Y n, ∃ x ∈ Tor X n, ρ x = y
def DeuringGoodReduction : Prop := ∀ (k : Type) [Field k] [NumberField k] (X : Cv (Kb k)), ∃ S : Finset ℕ,
  ∀ (p : ℕ) [Fact p.Prime], p ∉ S → ∀ j : Kb k →+* Qb p, ∃ (Y : Cv (Fb p)) (R : RankOneReductionValuation X Y), R.Good ∧ R.Reg ∧ R.Nrm j
def Dvs : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (X : Cv k) (n : ℕ), 1 ≤ n → ∀ x : J X, ∃ y : J X, n • y = x
def Dim : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (X : Cv k) (g n : ℕ), IsRiemannGenus k X.F g → (n : k) ≠ 0 →
  (Tor X n).ncard = n ^ (2 * g)

structure Inputs : Prop where
  fal : Fal
  pos : Pos
  adj : Adj
  weil : Weil
  ray : Ray
  cnt : Cnt
  mat : Mat
  tor : TorsionReductionOfDivisorClasses
  deuring₃ : DeuringGoodReduction
  divisorInput : Dvs
  dim : Dim

end
end AbsoluteGrothendieck.CurvePicardCorrespondences
