import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ThetaFormalGroup.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Model
open Matrix MvPowerSeries ProP.Family
open ProP.Count (Mat IsLocal IsInertial)
open ProP.Comparison (BoundedBy IsBounded HasCoeffsIn integers evalAt)
open Reduction.Fock (toReal)

variable (ι : ℂ ≃+* ℂ_[2])

def ModelsExist : Prop :=
  ∀ (g : ℕ) (Ω : Mat g ℂ), IsPeriodMatrix Ω → GoodReduction (ι : ℂ →+* ℂ_[2]) Ω → ∃ M : Model ι Ω,
    (∀ β β', IsAlgebraic ℚ_[2] (ι (null Ω β / null Ω β'))) →
      ∃ K : IntermediateField ℚ_[2] ℂ_[2], FiniteDimensional ℚ_[2] K ∧ M.IsOver K

def LawIsIntegral : Prop :=
  ∀ (g : ℕ) (Ω : Mat g ℂ) (M : Model ι Ω) K, M.IsOver K → M.law.IsOver (integers K)

def IntegralsAreCritical : Prop :=
  ∀ (g : ℕ) (Ω : Mat g ℂ) (M : Model ι Ω),
    letI T f := map (ι : ℂ →+* ℂ_[2]) (MumfordTateTateForms.tc (σ := Fin (g + g)) f)
    (∀ a, M.quotient (M.form (some a)) (M.form none) = X a) ∧
    (∀ B, ∀ f ∈ thetaFunctions Ω B, ∀ u ∈ thetaFunctions Ω B, u 0 ≠ 0 →
      subst M.integrals (T f) = M.quotient f u * subst M.integrals (T u)) ∧
    ∀ j, subst M.integrals (pderiv j (T (M.form none))) =
      (∑ i, ι (Real.pi * Complex.I * riemannForm ℂ g j i) • M.integrals i) *
        subst M.integrals (T (M.form none))

def CoordinatesAreBounded : Prop :=
  ∀ (g : ℕ) (Ω : Mat g ℂ) (M : Model ι Ω) s, IsBounded (M.quotient (thetaForm Ω s) (M.form none))

structure HasPoints {ι} {g : ℕ} {Ω : Mat g ℂ} (M : Model ι Ω) : Prop where
  zero : ReducesToZero ι Ω 0 ∧ M.point 0 = 0
  periodic : ∀ x (n : Fin (g + g) → ℤ), letI y : Fin (g + g) → ℚ := fun i => x i + 4 * n i
    (ReducesToZero ι Ω y ↔ ReducesToZero ι Ω x) ∧ M.point y = M.point x
  norm : ∀ x, ReducesToZero ι Ω x → ‖M.point x‖ < 1 ∧ ‖ι (M.form none (toComplex x))‖ = 1
  add : ∀ x y, ReducesToZero ι Ω x → ReducesToZero ι Ω y →
    letI z := Sum.elim (M.point x) (M.point y)
    letI ϑ v := ι (M.form none (toComplex v))
    ReducesToZero ι Ω (x + y) ∧ ReducesToZero ι Ω (x - y) ∧
      (∀ a, M.point (x + y) a = evalAt z (M.law.add a)) ∧
      ϑ (x + y) * ϑ (x - y) = ϑ x ^ 2 * ϑ y ^ 2 * evalAt z M.law.parallelogram

def ModelsHavePoints : Prop := ∀ (g : ℕ) (Ω : Mat g ℂ) (M : Model ι Ω), HasPoints M

structure IsIntegralMap {ι} {g g' : ℕ} {Ω : Mat g ℂ} {Ω' : Mat g' ℂ} (M : Model ι Ω) (M' : Model ι Ω')
    (φ : Matrix (Fin (g' + g')) (Fin (g + g)) ℤ) : Prop where
  constantCoeff_eq : ∀ a, constantCoeff (M.mapSeries M' φ a) = 0
  integral : ∀ a, BoundedBy 1 (M.mapSeries M' φ a)
  integrals : ∀ i, IsBounded (subst (M.mapSeries M' φ) (M'.integrals i) -
    ∑ j, (φ i j : ℂ_[2]) • M.integrals j)
  quotient : ∀ B, ∀ f ∈ thetaFunctions Ω' B, ∀ u ∈ thetaFunctions Ω' B, u 0 ≠ 0 →
    subst (M.mapSeries M' φ) (M'.quotient f u) =
      M.quotient (fun x => f (φ.map Int.cast *ᵥ x)) fun x => u (φ.map Int.cast *ᵥ x)
  point : ∀ x, ReducesToZero ι Ω x → ReducesToZero ι Ω' (φ.map Int.cast *ᵥ x) ∧
    ∀ a, M'.point (φ.map Int.cast *ᵥ x) a = evalAt (M.point x) (M.mapSeries M' φ a)
  finite : ∀ K : IntermediateField ℚ_[2] ℂ_[2], FiniteDimensional ℚ_[2] K → M.IsOver K →
    ∃ L : IntermediateField ℚ_[2] ℂ_[2], FiniteDimensional ℚ_[2] L ∧ ∀ a, ∃ h, constantCoeff h = 0 ∧
      HasCoeffsIn (integers L) h ∧ BoundedBy 2⁻¹ (M.mapSeries M' φ a - h)
  represents : ∀ (l : ℕ) [Fact l.Prime],
    M.Represents M' (φ.map (Int.cast : ℤ → ℤ_[l])) (M.mapSeries M' φ)

def HomsAreIntegral : Prop :=
  ∀ (g g' : ℕ) (Ω : Mat g ℂ) (Ω' : Mat g' ℂ) (M : Model ι Ω) (M' : Model ι Ω') φ, IsHom Ω Ω' φ →
    IsIntegralMap M M' φ

variable {ι} in
theorem Represents.comp {g g' g'' l : ℕ} [Fact l.Prime] {Ω : Mat g ℂ} {Ω' : Mat g' ℂ} {Ω'' : Mat g'' ℂ}
    {M : Model ι Ω} {M' : Model ι Ω'} {M'' : Model ι Ω''} {γ : Matrix (Fin (g' + g')) (Fin (g + g)) ℤ_[l]}
    {γ' : Matrix (Fin (g'' + g'')) (Fin (g' + g')) ℤ_[l]} {ψ ψ'}
    (h' : M'.Represents M'' γ' ψ') (h : M.Represents M' γ ψ) :
    M.Represents M'' (γ' * γ) fun a => subst ψ (ψ' a) where
  constantCoeff_eq a :=
    (ProP.Comparison.Model.constantCoeff_subst_of_zero h.constantCoeff_eq _).trans (h'.constantCoeff_eq a)
  integral a := (h'.integral a).subst h.constantCoeff_eq h.integral
  pullback f k H := by
    have K := h.pullback _ _ (h'.pullback f k H)
    rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero h'.constantCoeff_eq)
      (hasSubst_of_constantCoeff_zero h.constantCoeff_eq)] at K
    simpa only [mulVec_mulVec] using K

def SeriesAreCongruent : Prop :=
  ∀ (g g' l : ℕ) [Fact l.Prime] (Ω : Mat g ℂ) (Ω' : Mat g' ℂ) (M : Model ι Ω) (M' : Model ι Ω') γ ψ ψ',
    l ≠ 2 → M.Represents (l := l) M' γ ψ → M.Represents M' γ ψ' → ∃ ρ < 1, ∀ a, BoundedBy ρ (ψ a - ψ' a)

def ConjugatesExist : Prop :=
  ∀ (g : ℕ) (Ω Ω' : Mat g ℂ) (M : Model ι Ω) σ, IsPeriodMatrix Ω' → IsLocal ι σ → IsConjugate σ Ω Ω' →
    ∃ M' : Model ι Ω', M.Conjugates σ M'

def LawsAreConjugate : Prop :=
  ∀ (g : ℕ) (Ω Ω' : Mat g ℂ) (M : Model ι Ω) (M' : Model ι Ω') σ, IsLocal ι σ → M.Conjugates σ M' →
    letI s : ℂ_[2] →+* ℂ_[2] := ι.symm.trans (σ.trans ι)
    (∀ i, map s (M.law.quasiLog i) = M'.law.quasiLog i) ∧ (∀ a, map s (M.law.add a) = M'.law.add a) ∧
    ∀ x x' (c : ℂ), σ ∘ coord Ω (toReal x) = c • coord Ω' (toReal x') →
      (ReducesToZero ι Ω x → ReducesToZero ι Ω' x') ∧ s ∘ M.point x = M'.point x'

def InertiaRepresents : Prop :=
  ∀ (g l : ℕ) [Fact l.Prime] (Ω Ω' : Mat g ℂ) (M : Model ι Ω) (M' : Model ι Ω') σ γ, l ≠ 2 →
    IsInertial ι σ → M.Conjugates σ M' → IsTateMatrix (l := l) σ Ω Ω' γ → M.Represents M' γ X

def GoodReductionIsOpenAtTwo : Prop :=
  ∀ (g : ℕ) (Ω : Mat g ℂ), 0 < g → IsPeriodMatrix Ω → GoodReduction (ι : ℂ →+* ℂ_[2]) Ω →
    ∃ ε > (0 : ℝ), ∀ Ω', Transport ι ε Ω Ω' → GoodReduction (ι : ℂ →+* ℂ_[2]) Ω'

def NearbyModelsExist : Prop :=
  ∀ (g : ℕ) (Ω : Mat g ℂ) (M : Model ι Ω), 0 < g → ∃ ε₀ > (0 : ℝ), ∀ ε ≤ ε₀,
    ∀ Ω' (t : Transport ι ε Ω Ω'), ∃ M' : Model ι Ω', M'.r = recentre Ω' M.r ∧
      ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → M.Represents M' (t.tate l) X ∧ M'.Represents M (t.tate l)⁻¹ X

def OddPointsAreApart : Prop :=
  ∀ (g : ℕ) (Ω : Mat g ℂ), IsPeriodMatrix Ω → GoodReduction (ι : ℂ →+* ℂ_[2]) Ω → ∃ δ > (0 : ℝ),
    ∀ N m m' (c : ℂ), Odd N → (∀ β, ‖ι (torsionPoint Ω N m β - c * torsionPoint Ω N m' β)‖ ≤ δ) →
      ∀ i, (m i : ZMod N) = m' i

def InertiaActsTrivially : Prop :=
  ∀ (g : ℕ) (Ω : Mat g ℂ), IsPeriodMatrix Ω → GoodReduction (ι : ℂ →+* ℂ_[2]) Ω →
    ∃ S : Finset ℂ, (∀ c ∈ S, IsAlgebraic ℚ c) ∧ ∀ σ : ℂ ≃+* ℂ, (∀ c ∈ S, σ c = c) → IsConjugate σ Ω Ω →
      (∀ c, IsAlgebraic (moduliField Ω) c → ‖ι c‖ ≤ 1 → ‖ι (σ c - c)‖ < 1) →
      (∀ x x' (c : ℂ), σ ∘ coord Ω (toReal x) = c • coord Ω (toReal x') → ReducesToZero ι Ω (x' - x)) ∧
      ∃ c : ℂ, ∀ N m, Odd N → σ ∘ torsionPoint Ω N m = c • torsionPoint Ω N m

end MainClauses.AnabelianReciprocity.ProP.Two.Model
