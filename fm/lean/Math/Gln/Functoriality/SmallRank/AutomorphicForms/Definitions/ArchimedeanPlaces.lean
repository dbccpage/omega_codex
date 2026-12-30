import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.CuspidalRepresentations
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL
open AdelicSymplecticBasics (Pl Fv toV)
section gk
variable {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] [DecidableEq ι]
def matrixExpGL (X : Matrix ι ι 𝕜) (t : ℝ) : GL ι 𝕜 := (Matrix.isUnit_exp ((t : 𝕜) • X)).unit
def UnitaryMaximalCompact (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] [DecidableEq ι] : Subgroup (GL ι 𝕜) :=
  Subgroup.closure {k | k.valᴴ * k.val = 1}
def lieDerivativeAlong {H : Type} [Group H] (j : GL ι 𝕜 →* H) (X : Matrix ι ι 𝕜) (f : H → ℂ) (g : H) : ℂ :=
  deriv (fun t : ℝ => f (g * j (matrixExpGL X t))) 0
def SmoothG (f : GL ι 𝕜 → ℂ) : Prop := ∃ F : (ι → ι → 𝕜) → ℂ,
  ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F {x | (Matrix.of x).det ≠ 0} ∧ ∀ g, f g = F fun a b => g.val a b
def IsRightTranslationFinite {H : Type} [Group H] (S : Set H) (f : H → ℂ) : Prop :=
  FiniteDimensional ℂ (Submodule.span ℂ ((fun k => SymplecticTransfer.rt k f) '' S))
def IsGK (P : Submodule ℂ (GL ι 𝕜 → ℂ)) : Prop := ∀ f ∈ P, SmoothG f ∧ IsRightTranslationFinite (UnitaryMaximalCompact 𝕜 ι) f ∧
  (∀ k ∈ UnitaryMaximalCompact 𝕜 ι, SymplecticTransfer.rt k f ∈ P) ∧ ∀ X, lieDerivativeAlong (MonoidHom.id _) X f ∈ P
def IsIrreducibleAdmissibleLieKModule (P : Submodule ℂ (GL ι 𝕜 → ℂ)) : Prop := IsGK P ∧ P ≠ ⊥ ∧
  (∀ Q ≤ P, IsGK Q → Q = ⊥ ∨ Q = P) ∧ ∀ W ≤ P, FiniteDimensional ℂ W →
    (∀ k ∈ UnitaryMaximalCompact 𝕜 ι, ∀ f ∈ W, SymplecticTransfer.rt k f ∈ W) → ∃ W' : Submodule ℂ (GL ι 𝕜 → ℂ), FiniteDimensional ℂ W' ∧
      ∀ T : (GL ι 𝕜 → ℂ) →ₗ[ℂ] (GL ι 𝕜 → ℂ), (∀ f ∈ W, T f ∈ P) →
        (∀ k ∈ UnitaryMaximalCompact 𝕜 ι, ∀ f ∈ W, T (SymplecticTransfer.rt k f) = SymplecticTransfer.rt k (T f)) → ∀ f ∈ W, T f ∈ W'
def IsGKModuleMap {H : Type} [Group H] (j : GL ι 𝕜 →* H) (P : Submodule ℂ (GL ι 𝕜 → ℂ))
    (V : Submodule ℂ (H → ℂ)) (T : (GL ι 𝕜 → ℂ) →ₗ[ℂ] (H → ℂ)) : Prop := ∀ f ∈ P, T f ∈ V ∧
  (∀ k ∈ UnitaryMaximalCompact 𝕜 ι, T (SymplecticTransfer.rt k f) = SymplecticTransfer.rt (j k) (T f)) ∧ ∀ X g,
    HasDerivAt (fun t : ℝ => T f (g * j (matrixExpGL X t))) (T (lieDerivativeAlong (MonoidHom.id _) X f) g) 0
def Maps {H : Type} [Group H] (j : GL ι 𝕜 →* H) (P : Submodule ℂ (GL ι 𝕜 → ℂ))
    (V : Submodule ℂ (H → ℂ)) : Prop := ∃ T, IsGKModuleMap j P V T ∧ ∃ f ∈ P, T f ≠ 0
variable {n : ℕ}
def rhoB (n : ℕ) (a : Fin n) : ℂ := ((n : ℂ) - 1) / 2 - a
def principalSeriesKFinite (χ : Fin n → 𝕜 → ℂ) : Set (GL (Fin n) 𝕜 → ℂ) := {f | SmoothG f ∧ IsRightTranslationFinite (UnitaryMaximalCompact 𝕜 (Fin n)) f ∧
  ∀ b g : GL (Fin n) 𝕜, b.val.BlockTriangular id → f (b * g) =
    (∏ a, χ a (b.val a a) * (‖b.val a a‖ : ℂ) ^ ((Module.finrank ℝ 𝕜 : ℂ) * rhoB n a)) * f g}
end gk
section std
variable {n : ℕ}
def chR (e : ℕ) (u : ℂ) (x : ℝ) : ℂ := ((SignType.sign x : ℝ) : ℂ) ^ e * (|x| : ℝ) ^ u
def chC (k : ℤ) (u : ℂ) (z : ℂ) : ℂ := (z / ‖z‖) ^ k * (‖z‖ : ℂ) ^ (2 * u)
def IsRot (a b : Fin n) (θ : ℝ) (r : GL (Fin n) ℝ) : Prop := ∀ i j, r.val i j =
  if i = a ∧ j = b then Real.sin θ else if i = b ∧ j = a then -Real.sin θ else
  if i = j then (if i = a ∨ i = b then Real.cos θ else 1) else 0
open Classical in
def realInducingCharacter (β : SymplecticTransfer.Blocks n) (φ : Fin β.r → SymmetricPowerDeduction.RI × ℝ) (ε : Fin β.r → ℕ) (a : Fin n) : ℝ → ℂ :=
  match φ (β.blk a) with
  | (.inl c, x) => chR c.1.toNat (x + c.2 * Complex.I)
  | (.inr c, x) => if ∃ b, a < b ∧ β.blk b = β.blk a then
      chR ((c.1 : ℕ) + 1 + ε (β.blk a)) (x + c.2 * Complex.I + ((c.1 : ℕ) : ℂ) / 2)
    else chR (ε (β.blk a)) (x + c.2 * Complex.I - ((c.1 : ℕ) : ℂ) / 2)
def realStandardModule (β : SymplecticTransfer.Blocks n) (φ : Fin β.r → SymmetricPowerDeduction.RI × ℝ) (ε : Fin β.r → ℕ) : Submodule ℂ (GL (Fin n) ℝ → ℂ) :=
  Submodule.span ℂ {f | f ∈ principalSeriesKFinite (realInducingCharacter β φ ε) ∧ ∀ a b c x, a < b → β.blk a = β.blk b →
    φ (β.blk a) = (.inr c, x) → ∀ r : ℝ → GL (Fin n) ℝ, (∀ θ, IsRot a b θ (r θ)) →
    ∀ (m : ℤ) g, |m| ≤ (c.1 : ℕ) →
      ∫ θ in (0 : ℝ)..2 * Real.pi, f (r θ * g) * Complex.exp (-(m * θ * Complex.I)) = 0}
def HasRealParameter {H : Type} [Group H] (j : GL (Fin n) ℝ →* H) (V : Submodule ℂ (H → ℂ))
    (φ : Multiset (SymmetricPowerDeduction.RI × ℝ)) : Prop := ∃ (β : SymplecticTransfer.Blocks n) (a : Fin β.r → SymmetricPowerDeduction.RI × ℝ) (ε : Fin β.r → ℕ),
  (∀ i, Fintype.card (β.B i) = (a i).1.dim) ∧ (Antitone fun i => (a i).2) ∧
  φ = Finset.univ.val.map a ∧ Maps j (realStandardModule β a ε) V
def HasComplexParameter {H : Type} [Group H] (j : GL (Fin n) ℂ →* H) (V : Submodule ℂ (H → ℂ))
    (φ : Multiset (ℤ × ℂ)) : Prop := ∃ a : Fin n → ℤ × ℂ, (Antitone fun i => (a i).2.re) ∧
  φ = Finset.univ.val.map a ∧ Maps j (Submodule.span ℂ (principalSeriesKFinite fun i => chC (a i).1 (a i).2)) V
def restrictRealParameterToComplex (φ : Multiset (SymmetricPowerDeduction.RI × ℝ)) : Multiset (ℤ × ℂ) := φ.bind fun a =>
  match a.1 with
  | .inl c => {(0, a.2 + c.2 * Complex.I)}
  | .inr c => {(((c.1 : ℕ) : ℤ), a.2 + c.2 * Complex.I), (-((c.1 : ℕ) : ℤ), a.2 + c.2 * Complex.I)}
def pz (φ : Multiset (ℤ × ℂ)) : Multiset ℂ := φ.map fun a => a.2 + (a.1 : ℂ) / 2
def antiholomorphicExponents (φ : Multiset (ℤ × ℂ)) : Multiset ℂ := φ.map fun a => a.2 - (a.1 : ℂ) / 2
end std
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def Cusp.parR (π : Cusp K (Fin n)) (w : RP K) : Multiset (SymmetricPowerDeduction.RI × ℝ) :=
  Classical.epsilon (HasRealParameter (jR w) π.1)
def Cusp.parC (π : Cusp K (Fin n)) (w : CP K) : Multiset (ℤ × ℂ) := Classical.epsilon (HasComplexParameter (jC w) π.1)
open Classical in
def Cusp.inf (π : Cusp K (Fin n)) (τ : K →+* ℂ) : Multiset ℂ :=
  if h : (InfinitePlace.mk τ).IsReal then pz (restrictRealParameterToComplex (π.parR ⟨_, h⟩)) else
  if τ = (InfinitePlace.mk τ).embedding then
    pz (π.parC ⟨_, InfinitePlace.not_isReal_iff_isComplex.1 h⟩)
  else antiholomorphicExponents (π.parC ⟨_, InfinitePlace.not_isReal_iff_isComplex.1 h⟩)
def Cusp.Wt (π : Cusp K (Fin n)) (a : (K →+* ℂ) → Fin n → ℤ) : Prop := ∀ τ, Antitone (a τ) ∧
  π.inf τ = Finset.univ.val.map fun i => -((a τ i : ℂ) + rhoB n i)
def Cusp.IsRegularAlgebraic (π : Cusp K (Fin n)) : Prop := ∃ a, π.Wt a
def Cusp.IsRegularAlgebraicConjSelfDual [IsCMField K] (π : Cusp K (Fin n)) : Prop :=
  π.IsRegularAlgebraic ∧ π.cj (IsCMField.complexConj K).toRingEquiv = π.dual
def StandardMaximalCompactAdelic (K : Type) [Field K] [NumberField K] (n : ℕ) : Subgroup (GA K (Fin n)) := Subgroup.closure
  {g | (∀ w, g.1.1 w ∈ UnitaryMaximalCompact ℝ _) ∧ (∀ w, g.1.2 w ∈ UnitaryMaximalCompact ℂ _) ∧
    ∀ v, GeneralLinearGroup.map (ev v) g.2 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n)}
def Cusp.fin (π : Cusp K (Fin n)) : Set (GA K (Fin n) → ℂ) := {φ | φ ∈ π.1 ∧ IsRightTranslationFinite (StandardMaximalCompactAdelic K n) φ}
end AutomorphicRepresentationsGL
