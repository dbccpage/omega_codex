import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DivisorClasses.PicardStatements

namespace AbsoluteGrothendieck.PicZeroTheorems
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (IsRiemannGenus)
open AbsoluteGrothendieck.ClassGroupPTorsion (Fb)
noncomputable section

def WeilPairingCharZero : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (l : ℕ) [Fact l.Prime] (X : Cv k),
  ∃ B : RationalTateModule l (J X) →ₗ[ℚ_[l]] RationalTateModule l (J X) →ₗ[ℚ_[l]] ℚ_[l],
    (∀ u : RationalTateModule l (J X), B u u = 0 ∧ (u ∈ IntegralTateLattice l (J X) ↔ ∀ w ∈ IntegralTateLattice l (J X), ‖B u w‖ ≤ 1)) ∧
    ∀ (τ : k ≃+* k) (σ : RingAut X.F), Semi (X := X) (Y := X) τ σ → ∀ u w : RationalTateModule l (J X),
      B (RationalTateModuleMap l (aJ σ) u) (RationalTateModuleMap l (aJ σ) w) = (((cyclotomicCharacter k l τ : ℤ_[l]ˣ) : ℤ_[l]) : ℚ_[l]) * B u w
def PicZeroDivisibleCharZero : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (X : Cv k) (n : ℕ), 1 ≤ n →
  ∀ x : J X, ∃ y : J X, n • y = x
def PicZeroTorsionCountCharZero₂ : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (X : Cv k) (g n : ℕ), IsRiemannGenus k X.F g →
  (n : k) ≠ 0 → (Tor X n).ncard = n ^ (2 * g)
def PicZeroTorsionCountCharP : Prop := ∀ (p : ℕ) [Fact p.Prime] (X : Cv (Fb p)) (g n : ℕ), IsRiemannGenus (Fb p) X.F g →
  (n : Fb p) ≠ 0 → (Tor X n).ncard = n ^ (2 * g)
def TorsionGoodReductionOfPlacesAndClasses : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (p : ℕ) [Fact p.Prime] (X : Cv k)
    (Y : Cv (Fb p)) (R : RankOneReductionValuation X Y), R.Good → R.Reg → ∃ (red : Place k X.F → Place (Fb p) Y.F) (ρ : J X →+ J Y),
  R.Red red ∧ IsReductionOfDivisorClasses red ρ ∧ ∀ n : ℕ, 1 ≤ n → ∀ y ∈ Tor Y n, ∃ x ∈ Tor X n, ρ x = y
def MattuckTheoremHenselisation : Prop := ∀ (k : Type) [Field k] [NumberField k] (q : ℕ) [Fact q.Prime] (j : Kb k →+* Qb q) (l : ℕ),
    l.Prime → l ≠ q → ∀ (Γ : Subgroup (AbsGaloisGroup₂ k)) (X : Cv (Kb k)) (ρ : Γ →* RingAut X.F), Model k Γ X ρ →
  ∃ (Γ' : Subgroup Γ) (U : AddSubgroup (J X)), IsOpen (Γ' : Set Γ) ∧
    (∀ x ∈ U, ∀ γ ∈ Γ', Dec j (γ : AbsGaloisGroup₂ k) → aJ (ρ γ) x = x) ∧ (∀ x ∈ U, ∃ y ∈ U, l • y = x) ∧
    ∃ S : Finset (J X), ∀ x : J X, (∀ γ ∈ Γ', Dec j (γ : AbsGaloisGroup₂ k) → aJ (ρ γ) x = x) → ∃ s ∈ S, x - s ∈ U

structure PicZeroTheorems₂ : Prop where
  adj : WeilPairingCharZero
  weil : Weil
  ray : Ray
  cnt : Cnt
  mat : MattuckTheoremHenselisation
  tor : TorsionGoodReductionOfPlacesAndClasses
  deuring₃ : DeuringGoodReduction
  picZeroDivisible₂ : PicZeroDivisibleCharZero
  dim : PicZeroTorsionCountCharZero₂
  dimP : PicZeroTorsionCountCharP

theorem PicZeroTheorems₂.of (h : Inputs) : PicZeroTheorems₂ where
  adj := fun k _ _ _ l _ X => by
    obtain ⟨B, b1, -, b3⟩ := h.adj k l (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
    exact ⟨B X, b1 X, b3 X⟩
  weil := h.weil
  ray := h.ray
  cnt := h.cnt
  mat := fun k _ _ q _ j l h1 h2 Γ X ρ hM => by
    obtain ⟨U, u1, u2, S, u3⟩ := h.mat k q j l h1 h2 Γ X ρ hM
    exact ⟨⊤, U, isOpen_univ, fun x hx γ _ => u1 x hx γ, u2, S, fun x hx => u3 x fun γ => hx γ trivial⟩
  tor := fun k _ _ _ p _ X Y R h1 _ => h.tor k p X Y R h1
  deuring₃ := h.deuring₃
  picZeroDivisible₂ := fun k _ _ _ => h.divisorInput k
  dim := fun k _ _ _ => h.dim k
  dimP := fun p _ => h.dim (Fb p)

end
end AbsoluteGrothendieck.PicZeroTheorems
