import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.AscentDescent
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Defs
set_option autoImplicit false
set_option linter.unusedVariables false
open scoped Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange
open DefiniteUnitaryGroup (FiniteAdelicUnitaryGroup₄ LocalUnitarySubgroup₂ prG Datum Frame Hyp Comp HasNonzeroFixedVector act IsUnramifiedTwist splitPlaceProjection)
open AutomorphicRepresentationsGL (Cusp)
open UnitaryTraceFormula (PrincipalCongruenceSubgroup₆)
open AutomorphyLiftingStatement (Ql conjPlace)
open LocalLiftingRing (Cf OE)
noncomputable section
namespace ArtinGalois.UnitaryFormCount
def WeylLat : Prop := ∀ (p n d : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (a : Fin n → ℤ) (ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ),
  DefiniteUnitaryGroup.IsHighestWeightRep a ξ → ∃ X : GL (Fin d) ℂ, ∀ (g : GL (Fin n) (Ql p)) i j,
    let m : Ql p := ι.symm ((X.val * ξ (Matrix.GeneralLinearGroup.map ι.toRingHom g) * X⁻¹.val) i j)
    (∀ E : Cf p, (∀ r s, g.val r s ∈ E) → m ∈ E) ∧
    ((∀ r s, ‖g.val r s‖ ≤ 1 ∧ ‖g⁻¹.val r s‖ ≤ 1) → ‖m‖ ≤ 1) ∧
    ∀ t : Fin n → Ql p, g.val = Matrix.diagonal t → (Antitone fun r => ‖t r‖) → ‖m‖ ≤ ∏ r, ‖t r‖ ^ a r

section abs
variable {p : ℕ} [Fact p.Prime] {E : Cf p} {Γ₁ Γ' κ : Type} [Group Γ₁] [Group Γ'] [Fintype κ]
def up (A : Matrix κ κ (OE E)) : Matrix κ κ (Ql p) := A.map fun o => (o : Ql p)
def IsIntegralForm₂ (Δ : Subgroup (Γ₁ × Γ')) (V : Subgroup Γ₁) (U' : Subgroup Γ') (τ₁ : Γ₁ → Matrix κ κ (OE E))
    (τ' : Γ' → Matrix κ κ (OE E)) (χ : Γ₁ → OE E) (f : Γ₁ × Γ' → κ → Ql p) : Prop :=
  (∀ δ ∈ Δ, ∀ x, f (δ * x) = f x) ∧ ∀ u ∈ V, ∀ u' ∈ U', ∀ x, up (τ₁ u * τ' u') *ᵥ f (x * (u, u')) = (χ u : Ql p) • f x
def IntegralOperator (J : Finset Γ') (cf : Γ' → Matrix κ κ (OE E)) (f : Γ₁ × Γ' → κ → Ql p) (x : Γ₁ × Γ') : κ → Ql p :=
  ∑ j ∈ J, up (cf j) *ᵥ f (x * (1, j))
end abs
def AbsCount : Prop := ∀ (p : ℕ) [Fact p.Prime] (E : Cf p) (Γ₁ Γ' κ I : Type) [Group Γ₁] [Group Γ'] [Fintype κ] [DecidableEq κ]
  (Δ : Subgroup (Γ₁ × Γ')) (K H K₁ : Subgroup Γ₁) (U' : Subgroup Γ') (τ₁ : Γ₁ → Matrix κ κ (OE E)) (τ' : Γ' → Matrix κ κ (OE E))
  (θ : Γ₁ → OE E) (J : I → Finset Γ') (cf : I → Γ' → Matrix κ κ (OE E)) (f₀ : Γ₁ × Γ' → κ → Ql p) (c₀ : I → OE E),
  FiniteDimensional ℚ_[p] E → K ≤ H → H ≤ K₁ → (∀ g ∈ K₁, ∀ k ∈ K, g * k * g⁻¹ ∈ K) → (∃ a, K.relIndex K₁ = p ^ a) →
  τ₁ 1 = 1 → (∀ a ∈ K₁, ∀ b ∈ K₁, τ₁ (a * b) = τ₁ a * τ₁ b) → τ' 1 = 1 → (∀ a ∈ U', ∀ b ∈ U', τ' (a * b) = τ' a * τ' b) →
  (∀ a ∈ K₁, (∀ b ∈ U', Commute (τ₁ a) (τ' b)) ∧ ∀ b j, Commute (τ₁ a) (cf b j)) →
  (∀ a ∈ H, ∀ b ∈ H, θ (a * b) = θ a * θ b) → (∀ a ∈ K, θ a = 1) →
  (∃ R : Finset (Γ₁ × Γ'), ∀ x, ∃ δ ∈ Δ, ∃ r ∈ R, ∃ u ∈ K₁.prod U', x = δ * r * u) →
  (∀ x, ∀ δ ∈ Δ, x⁻¹ * δ * x ∈ K₁.prod U' → δ = 1) →
  (∀ f, IsIntegralForm₂ Δ K U' τ₁ τ' 1 f → (∀ b, IsIntegralForm₂ Δ K U' τ₁ τ' 1 (IntegralOperator (J b) (cf b) f)) ∧
    (∀ b b', IntegralOperator (J b) (cf b) (IntegralOperator (J b') (cf b') f) = IntegralOperator (J b') (cf b') (IntegralOperator (J b) (cf b) f)) ∧
    f ∈ Submodule.span (Ql p) {f' | IsIntegralForm₂ Δ K U' τ₁ τ' 1 f' ∧ ∀ b, ∃ c : Ql p, IntegralOperator (J b) (cf b) f' = c • f'}) →
  IsIntegralForm₂ Δ K₁ U' τ₁ τ' 1 f₀ → f₀ ≠ 0 → (∀ b, IntegralOperator (J b) (cf b) f₀ = (c₀ b : Ql p) • f₀) →
  H.relIndex K₁ ≤ Module.finrank (Ql p) (Submodule.span (Ql p)
    {f | IsIntegralForm₂ Δ H U' τ₁ τ' θ f ∧ ∀ b, ∃ c : Ql p, ‖c - c₀ b‖ < 1 ∧ IntegralOperator (J b) (cf b) f = c • f})

section glob
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B] [StarModule k B]
  [FiniteDimensional k B] {N : ℕ} {C : AutomorphyLiftingStatement.AdConj k} {S : Finset (Pl k)} {A : UnitaryTraceComparison.Arch N (E := k) B}
def mlt {w : Pl k} (m : ℕ) (θ : GLv (Fin N) w → ℂ) (ρ : Rp (GLv (Fin N) w)) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ {y | ∀ g ∈ PrincipalCongruenceSubgroup₆ w N m, ρ.π g y = θ g • y})
def Cst (F : Frame N B C S) (l : HighestWeightDatum A) (π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)) (σ : ∀ w : Pl k, Rp (GLv (Fin N) w)) : Prop :=
  ConstA l π ∧ (∀ w, conjPlace k w = w → HasNonzeroFixedVector t1 π (F.K ⊓ LocalUnitarySubgroup₂ B C w : Subgroup _)) ∧
    (∀ w hw, conjPlace k w ≠ w → Comp t1 π (F.ψ w hw) (σ w)) ∧ ∀ w ∈ S, LocalJacquetLanglandsComponent π w (σ w)
def LevelEquivariantHom (F : Frame N B C S) (l : HighestWeightDatum A) {d : ℕ} (Λ : FiniteAdelicUnitaryGroup₄ B C →* WeilDeligneTheory.Mat d ℂ) {w₁ : Pl k} (h₁ : w₁ ∉ S) (m : ℕ)
    (θ : GLv (Fin N) w₁ → ℂ) (π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)) : Set ((Fin d → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)) :=
  {φ | (∀ v, φ v ∈ π) ∧ ∀ u ∈ F.K, splitPlaceProjection C (F.ψ w₁ h₁) u ∈ PrincipalCongruenceSubgroup₆ w₁ N m → ∀ v,
    act t1 u (φ v) = θ (splitPlaceProjection C (F.ψ w₁ h₁) u) • φ (Λ u *ᵥ v)}
end glob
def ForallHyperspecialFrames (P : ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B] [StarRing B]
    [StarModule k B] [FiniteDimensional k B] (N : ℕ) (C : AutomorphyLiftingStatement.AdConj k) (S : Finset (Pl k)) (A : UnitaryTraceComparison.Arch N (E := k) B),
    Frame N B C S → HighestWeightDatum A → Prop) : Prop :=
  ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B] [StarRing B] [StarModule k B]
    [FiniteDimensional k B] (N : ℕ) (C : AutomorphyLiftingStatement.AdConj k) (S : Finset (Pl k)) (A : UnitaryTraceComparison.Arch N (E := k) B) (F : Frame N B C S)
    (l : HighestWeightDatum A), UnitaryLift.Unr k → Odd N → 1 < N → Datum B N C S →
    (∀ w, conjPlace k w = w → Hyp B N C w (F.K ⊓ LocalUnitarySubgroup₂ B C w)) → P k B N C S A F l
def ConstituentContribution : Prop := ForallHyperspecialFrames fun k _ _ B _ _ _ _ _ N C S _ F l => ∀ (d : ℕ) (Λ : FiniteAdelicUnitaryGroup₄ B C →* WeilDeligneTheory.Mat d ℂ)
  (σ₀ : ∀ w : Pl k, Rp (GLv (Fin N) w)), (∀ g, (∀ w ∈ S, prG C w g = 1) → Λ g = 1) → ∃ c : ℕ, ∀ (w₁ : Pl k) (h₁ : w₁ ∉ S) m θ π σ,
  conjPlace k w₁ ≠ w₁ → Cst F l π σ → (∀ w ∈ S, IsUnramifiedTwist (σ w) (σ₀ w)) →
  FiniteDimensional ℂ (Submodule.span ℂ (LevelEquivariantHom F l Λ h₁ m θ π)) ∧
    Module.finrank ℂ (Submodule.span ℂ (LevelEquivariantHom F l Λ h₁ m θ π)) ≤ c * mlt m θ (σ w₁)
def BoundedBaseChangeMultiplicity : Prop := ForallHyperspecialFrames fun _ _ _ B _ _ _ _ _ N C S _ F l => ∃ c : ℕ, ∀ (Pi : Cusp _ (Fin N)) (r : ℕ)
  (π : Fin r → Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)), iSupIndep π → (∀ i, (∃ σ, Cst F l (π i) σ) ∧ IsUnitaryBaseChangeOf S l.a (π i) Pi) → r ≤ c
def DCount : Prop := ForallHyperspecialFrames fun k _ _ B _ _ _ _ _ N C S _ F l => ∀ (p b κ f : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (w₀ w₁ : Pl k) π₀ σ₀,
  N = 2 * b + 1 → 0 < κ → (∀ τ j, l.a τ j = ((κ : ℤ) - 1) * ((b : ℤ) - j.val)) →
  (∀ w : Pl k, (p : RingOfIntegers k) ∈ w.asIdeal → conjPlace k w ≠ w ∧ w ∉ S) →
  (p : RingOfIntegers k) ∈ w₀.asIdeal → (p : RingOfIntegers k) ∉ w₀.asIdeal ^ 2 → (SymplecticTransfer.qv w₀ : ℝ) = p ^ f →
  (p : RingOfIntegers k) ∈ w₁.asIdeal → w₀ ≠ w₁ → w₀ ≠ conjPlace k w₁ → (∀ g ∈ PrincipalCongruenceSubgroup₆ w₁ N 1, IsOfFinOrder g → g = 1) →
  Cst F l π₀ σ₀ → (∀ w ∉ S, conjPlace k w ≠ w → (σ₀ w).Sph) →
  ∃ c : ℕ, ∀ (m m' : ℕ) (θ : GLv (Fin N) w₁ → ℂ), 1 ≤ m → m ≤ m' →
  (∀ g ∈ PrincipalCongruenceSubgroup₆ w₁ N m, ∀ h ∈ PrincipalCongruenceSubgroup₆ w₁ N m, θ (g * h) = θ g * θ h) → (∀ g ∈ PrincipalCongruenceSubgroup₆ w₁ N m', θ g = 1) →
  ∃ (r : ℕ) (π : Fin r → Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)) (σ : Fin r → ∀ w : Pl k, Rp (GLv (Fin N) w)), iSupIndep π ∧
    (∀ y, Cst F l (π y) (σ y) ∧ mlt m θ (σ y w₁) ≠ 0 ∧ (∀ w ∈ S, IsUnramifiedTwist (σ y w) (σ₀ w)) ∧
      (∀ w ∉ S, conjPlace k w ≠ w → w ≠ w₁ → w ≠ conjPlace k w₁ → (σ y w).Sph ∧ ((p : RingOfIntegers k) ∉ w.asIdeal →
        ∀ i, ‖ι.symm ((AutomorphicTensorProduct.sat (σ y w)).esymm i - (AutomorphicTensorProduct.sat (σ₀ w)).esymm i)‖ < 1)) ∧
      ∀ i ≤ N, ‖(p : Ql p) ^ (f * (κ * i * (N - i) / 2)) *
        ι.symm (((AutomorphicTensorProduct.sat (σ y w₀)).map (·⁻¹)).esymm i - ((AutomorphicTensorProduct.sat (σ₀ w₀)).map (·⁻¹)).esymm i)‖ < 1) ∧
    (PrincipalCongruenceSubgroup₆ w₁ N m).relIndex (PrincipalCongruenceSubgroup₆ w₁ N 1) ≤ c * ∑ y, mlt m θ (σ y w₁)
def DimensionCountOfWeylLattice : Prop := UnitaryBasicFacts → WeylLat → AbsCount → ConstituentContribution → DCount
end ArtinGalois.UnitaryFormCount
