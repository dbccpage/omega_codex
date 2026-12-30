import Mathlib

set_option autoImplicit false

open scoped MatrixGroups ModularForm Manifold Topology
open UpperHalfPlane hiding I
open ModularForm (E₄ E₆ discriminant)
open EisensteinSeries (E2)
open Derivative (normalizedDerivOfComplex)

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Seeds

def HasFourierSeriesOver (R : Subring ℂ) (f : ℍ → ℂ) : Prop :=
  ∃ (M : ℕ) (a : ℕ → ℂ), M ≠ 0 ∧ (M : ℂ)⁻¹ ∈ R ∧ (∀ n, a n ∈ R) ∧
    ∀ τ : ℍ, HasSum (fun n => a n * Function.Periodic.qParam M τ ^ n) (f τ)

structure IsFormOver (R : Subring ℂ) (k : ℤ) (f : ℍ → ℂ) : Prop where
  finite : (Set.range fun γ : SL(2, ℤ) => f ∣[k] γ).Finite
  fourier : ∀ γ : SL(2, ℤ), HasFourierSeriesOver R (f ∣[k] γ)

structure IsCoefficientRing (R : Subring ℂ) : Prop where
  closed : ∀ x : ℂ, IsIntegral R x → x ∈ R
  six : (6 : ℂ)⁻¹ ∈ R

def IsIntegralAway (l : ℕ) (χ : SL(2, ℚ)) : Prop :=
  ∀ a b, ∃ (n : ℕ) (m : ℤ), (l : ℚ) ^ n * χ a b = m

abbrev toReal : SL(2, ℚ) →* GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ

abbrev toPadic (l : ℕ) [Fact l.Prime] : SL(2, ℚ) →* SL(2, ℚ_[l]) :=
  Matrix.SpecialLinearGroup.map (Rat.castHom ℚ_[l])

structure FormFacts (R : Subring ℂ) : Prop where
  holomorphic : ∀ k f, IsFormOver R k f → MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f
  zero : ∀ k, IsFormOver R k 0
  const : ∀ c ∈ R, IsFormOver R 0 fun _ => c
  add : ∀ k f h, IsFormOver R k f → IsFormOver R k h → IsFormOver R k (f + h)
  mul : ∀ k k' f h, IsFormOver R k f → IsFormOver R k' h → IsFormOver R (k + k') (f * h)
  four : IsFormOver R 4 E₄
  six : IsFormOver R 6 E₆
  hecke : ∀ (l : ℕ) χ k f, l ≠ 0 → (l : ℂ)⁻¹ ∈ R → IsIntegralAway l χ → IsFormOver R k f →
    IsFormOver R k (f ∣[k] toReal χ)
  levelOne : ∀ k f, IsFormOver R k f → (∀ γ : SL(2, ℤ), f ∣[k] γ = f) →
    f ∈ Submodule.span R {h : ℍ → ℂ | ∃ a b : ℕ, 4 * (a : ℤ) + 6 * b = k ∧ h = ⇑E₄ ^ a * ⇑E₆ ^ b}
  value : ∀ k f (τ : ℍ) (c : ℂ), IsFormOver R k f → c ≠ 0 → c ^ 4 * E₄ τ ∈ R → c ^ 6 * E₆ τ ∈ R →
    c ^ k * f τ ∈ R
  derivative : ∀ k f (τ : ℍ), IsFormOver R k f → E2 τ ∈ R → E₄ τ ∈ R → E₆ τ ∈ R →
    ∀ n, normalizedDerivOfComplex^[n] f τ ∈ R
  discriminant_dvd : ∀ (l : ℕ) χ, l ≠ 0 → (l : ℂ)⁻¹ ∈ R → IsIntegralAway l χ →
    ∃ (n : ℕ) (h : ℍ → ℂ), IsFormOver R (12 * n) h ∧
      (discriminant ∣[(12 : ℤ)] toReal χ) * h = discriminant ^ (n + 1)

def FormsStep : Prop := ∀ R, IsCoefficientRing R → FormFacts R

def StabilizerStep : Prop := ∀ χ : SL(2, ℚ), discriminant ∣[(12 : ℤ)] toReal χ = discriminant →
  ∀ a b, ∃ m : ℤ, χ a b = m

section Disc

variable {q : ℕ} [Fact q.Prime] (j : ℂ →+* ℂ_[q])

def integersAt : Subring ℂ where
  carrier := {x | ‖j x‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' := by simp
  add_mem' {x y} hx hy := by
    simpa using (IsUltrametricDist.norm_add_le_max (j x) (j y)).trans (max_le hx hy)
  mul_mem' {x y} hx hy := by simpa using mul_le_one₀ hx (norm_nonneg _) hy

structure IsSupersingularPlace : Prop where
  mod_four : q % 4 = 3
  seven_le : 7 ≤ q
  two : ‖j (E2 UpperHalfPlane.I)‖ ≤ 1
  four : ‖j (E₄ UpperHalfPlane.I)‖ = 1

def taylorSum (f : ℍ → ℂ) (w : ℂ_[q]) : ℂ_[q] :=
  ∑' n : ℕ, j (normalizedDerivOfComplex^[n] f UpperHalfPlane.I) * w ^ n / n.factorial

def IsIwahori (M : SL(2, ℂ_[q])) : Prop := (∀ a b, ‖M a b‖ ≤ 1) ∧ ‖M 0 1‖ ≤ (q : ℝ)⁻¹

def ActsAs (χ : SL(2, ℚ)) (M : SL(2, ℂ_[q])) (k : ℤ) (f : ℍ → ℂ) : Prop :=
  ∀ w : ℂ_[q], ‖w‖ ≤ (q : ℝ)⁻¹ → taylorSum j (f ∣[k] toReal χ) w =
    (M 1 0 * w + M 1 1) ^ (-k) * taylorSum j f ((M 0 0 * w + M 0 1) / (M 1 0 * w + M 1 1))

def IsSymmetry {l : ℕ} [Fact l.Prime] (u : SL(2, ℚ_[l])) (M : SL(2, ℂ_[q])) : Prop :=
  IsIwahori M ∧ ∀ s : Set (ℤ × (ℍ → ℂ)), s.Finite → (∀ f ∈ s, IsFormOver (integersAt j) f.1 f.2) →
    ∀ U ∈ 𝓝 u, ∃ χ, IsIntegralAway l χ ∧ toPadic l χ ∈ U ∧ ∀ f ∈ s, ActsAs j χ M f.1 f.2

end Disc

def PlaceStep : Prop := ∀ C : ℕ, ∃ (q : ℕ) (_ : Fact q.Prime) (j : ℂ ≃+* ℂ_[q]),
  C ≤ q ∧ IsSupersingularPlace j.toRingHom

def HasseStep : Prop := ∀ (q : ℕ) [Fact q.Prime] (j : ℂ →+* ℂ_[q]), IsSupersingularPlace j →
  ∃ (k : ℤ) (A : ℍ → ℂ), IsFormOver (integersAt j) k A ∧ (∀ γ : SL(2, ℤ), A ∣[k] γ = A) ∧
    A UpperHalfPlane.I = 0 ∧ ‖j (normalizedDerivOfComplex A UpperHalfPlane.I)‖ = 1 ∧
    ∀ (l : ℕ) χ, ¬q ∣ l → IsIntegralAway l χ →
      IsFormOver (integersAt j) k ((q : ℂ)⁻¹ • (A ∣[k] toReal χ - A))

structure IsIharaLattice {l q : ℕ} [Fact l.Prime] [Fact q.Prime]
    (G : Subgroup (SL(2, ℚ_[l]) × SL(2, ℂ_[q]))) : Prop where
  iwahori : ∀ x ∈ G, IsIwahori x.2
  faithful : ∀ x ∈ G, x.2 = 1 → x.1 = 1 ∨ x.1 = -1
  discrete : {x ∈ G | ∀ a b, ‖x.1 a b‖ ≤ 1}.Finite
  cocompact : ∃ C : ℝ, ∀ χ, IsIntegralAway l χ → ∃ x ∈ G, ∀ a b, ‖(toPadic l χ * x.1) a b‖ ≤ C

def SymmetryStep : Prop := ∀ (l q : ℕ) [Fact l.Prime] [Fact q.Prime] (j : ℂ →+* ℂ_[q]), l ≠ q →
  IsSupersingularPlace j → ∃ G : Subgroup (SL(2, ℚ_[l]) × SL(2, ℂ_[q])),
    IsIharaLattice G ∧ ∀ x ∈ G, IsSymmetry j x.1 x.2

def NotVirtuallySolvable (G : Type) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FiniteIndex → ¬IsSolvable H

def DensityStep : Prop := ∀ (l q : ℕ) [Fact l.Prime] [Fact q.Prime]
  (G : Subgroup (SL(2, ℚ_[l]) × SL(2, ℂ_[q]))), IsIharaLattice G → ∀ V ∈ 𝓝 (1 : SL(2, ℂ_[q])),
    ∃ H ≤ G, (∀ x ∈ H, x.2 ∈ V) ∧ NotVirtuallySolvable (H.map (MonoidHom.fst _ _)) ∧
      NotVirtuallySolvable (H.map (MonoidHom.snd _ _))

end MainClauses.AnabelianReciprocity.ProP.Seeds
