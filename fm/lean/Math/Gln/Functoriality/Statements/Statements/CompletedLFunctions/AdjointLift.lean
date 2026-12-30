import Gln.Functoriality.Statements.Statements.CompletedLFunctions.Statement
import Gln.Functoriality.SmallRank.Statements.Ramanujan.SatoTate
open NumberField IsDedekindDomain Complex Filter Matrix
open scoped Classical
noncomputable section
namespace CompletedLFunctionResults
open RamanujanSelberg hiding HasInfinitesimalCharacter
open AutomorphicRepresentation
open TransferCuspidality (two ad IsDihedral₂ IsTetrahedral IsOctahedral IsQuasiIcosahedral)
section relations
variable {x : LocalCorrespondence.LF} {n l : ℕ}
def IsAdjointWeilDeligne (V : LocalCorrespondence.WD x n) (U : LocalCorrespondence.WD x l) : Prop := ∃ j : (Fin l → ℂ) →ₗ[ℂ] LocalCorrespondence.Mat n, Function.Injective j ∧
  (∀ X, X ∈ LinearMap.range j ↔ X.trace = 0) ∧
  ∀ a, j (U.N *ᵥ a) = V.N * j a - j a * V.N ∧ ∀ w, j (U.ρ w *ᵥ a) * V.ρ w = V.ρ w * j a
def IsAdjointRepresentation {Γ : Type} [Group Γ] (ρ : Representation ℂ Γ (Fin n → ℂ)) (R : Representation ℂ Γ (Fin l → ℂ)) : Prop :=
  ∃ j : (Fin l → ℂ) →ₗ[ℂ] Module.End ℂ (Fin n → ℂ), Function.Injective j ∧
    (∀ X, X ∈ LinearMap.range j ↔ LinearMap.trace ℂ _ X = 0) ∧ ∀ g a, j (R g a) * ρ g = ρ g * j a
def IsSymSquareWeilDeligne (V : LocalCorrespondence.WD x n) (U : LocalCorrespondence.WD x l) : Prop := l = (n + 1).choose 2 ∧
  ∃ t : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) →ₗ[ℂ] Fin l → ℂ, Submodule.span ℂ {c | ∃ a b, c = t a b} = ⊤ ∧ ∀ a b, t a b = t b a ∧
    U.N *ᵥ t a b = t (V.N *ᵥ a) b + t a (V.N *ᵥ b) ∧ ∀ w, U.ρ w *ᵥ t a b = t (V.ρ w *ᵥ a) (V.ρ w *ᵥ b)
variable {F : Type} [Field F] [NumberField F]
def IsAdjointFamily (φ : Fam F n) (ψ : Fam F l) : Prop := (∀ v, IsAdjointWeilDeligne (φ.fin v) (ψ.fin v)) ∧ ∀ τ, IsAdjointRepresentation (φ.inf τ) (ψ.inf τ)
def IsSymmetricSquare (φ : Fam F n) (ψ : Fam F l) : Prop := (∀ v, IsSymSquareWeilDeligne (φ.fin v) (ψ.fin v)) ∧ ∀ τ, ArchimedeanLanglandsParameter.IsSym 2 (φ.inf τ) (ψ.inf τ)
end relations
section clauses
variable (F : Type) [Field F] [NumberField F] (ε : LocalCorrespondence.EpsilonFactorFunction) (rec : LocalCorrespondence.Rec) (A : Notion)
def Adjoint : Prop := ∀ n (π : Rep F n) a φ, π.IsUnitaryCuspidalWithSatake a → SmallRankOrTempered π → π.Rec rec φ → (∃ ψ : Fam F (n * n - 1), IsAdjointFamily φ ψ) ∧
  ∀ ψ : Fam F (n * n - 1), IsAdjointFamily φ ψ → A ψ {0} ∧ (2 ≤ n → Nice ε ψ 0 ∧ Twists ε rec ψ (ad a) True)
def AdFactor : Prop := ∀ n (π : Rep F n) φ φ' χ (ψ : Fam F (n * n - 1)) (B : Aux F) s, π.Cuspidal → π.Rec rec φ → IsDualParameterFamily φ φ' →
  φ.IsTensorFamily φ' χ → IsAdjointFamily φ ψ → (∀ v, InverseLocalLFactor₂ B χ (.inl v) s = InverseLocalLFactor₂ B ψ (.inl v) s * (1 - (q v : ℂ) ^ (-s))) ∧
    ∀ w, InverseLocalLFactor₂ B χ (.inr w) s = InverseLocalLFactor₂ B ψ (.inr w) s * if w.IsReal then (Gammaℝ s)⁻¹ else (Gammaℂ s)⁻¹
def SymSquare : Prop := ∀ (π : Rep F 3) a φ, π.IsUnitaryCuspidalWithSatake a → π.Rec rec φ → (∃ ψ : Fam F 6, IsSymmetricSquare φ ψ) ∧
  ∀ ψ : Fam F 6, IsSymmetricSquare φ ψ → A ψ {0} ∧ Twists ε rec ψ (fun v => CyclicBaseChange.sym2 (a v)) True
def SatoTate : Prop := ∀ (π : Rep F 2) α β, π.IsUnitaryCuspidalWithSatake (two α β) → ¬ IsDihedral₂ α β → ¬ IsTetrahedral α β → ¬ IsOctahedral α β → ¬ IsQuasiIcosahedral α β →
  (∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 2 →
    CyclicBaseChange.HasNaturalDensityOfPlaces (fun v => ‖α v + β v‖ ∈ Set.Icc x y) (∫ t in x..y, 1 / Real.pi * √(4 - t ^ 2))) ∧
  ∀ r : ℕ, 0 < r → (∀ j : ℕ, (∀ᶠ v in cofinite, (α v * β v) ^ j = 1) ↔ r ∣ j) → ∀ e : ℂ, (e ^ 2) ^ r = 1 →
    ∀ x y : ℝ, -2 ≤ x → x ≤ y → y ≤ 2 → CyclicBaseChange.HasNaturalDensityOfPlaces (fun v => α v * β v = e ^ 2 ∧ ∃ t ∈ Set.Icc x y, α v + β v = e * (t : ℝ))
      ((r : ℝ)⁻¹ * ∫ t in x..y, 1 / (2 * Real.pi) * √(4 - t ^ 2))
open CyclicBaseChange in
def TrichotomySatoTateRankTwo : Prop := ∀ f : Form F, f.n = 2 → Unr f →
  (Dihedral f ∨ (Bounded f ∧ ∀ τ s t, RamanujanSelberg.HasInfinitesimalCharacter τ f.φ {s, t} → s = t) ∨ (CyclicBaseChange.SymCusp f ∧ SatoTateAbsoluteTraceLaw f ∧ SatoTateAllComponents f)) ∧
  (¬ Dihedral f → (∃ τ s t, RamanujanSelberg.HasInfinitesimalCharacter τ f.φ {s, t} ∧ s ≠ t) → CyclicBaseChange.SymCusp f ∧ SatoTateAbsoluteTraceLaw f ∧ SatoTateAllComponents f)
open CyclicBaseChange in
def DichotomySatoTateRankThree : Prop := ∀ f : Form F, f.n = 3 → Unr f →
  (Level f 1 ∧ ∀ l, 1 ≤ l → Level f l → ∀ a b, a + b ≤ l + 1 → Lift f a b) ∧
  (CuspLift f 1 1 → ∀ a b, a + b ≤ 3 → Lift f a b) ∧
  (((∀ l, Level f l) ∧ SatoTateGL3 f) ∨ ∃ l, 2 ≤ l ∧ ¬ Level f l ∧ Level f (l - 1) ∧ ∀ a b, a + b ≤ l → Lift f a b)
end clauses
def Lifts (ε : LocalCorrespondence.EpsilonFactorFunction) (rec : LocalCorrespondence.Rec) (A : Notion) : Prop := ∀ (F : Type) [Field F] [NumberField F], SolubleTowers.Admissible F →
  Adjoint F ε rec A ∧ SymSquare F ε rec A
def AdjointSymSquareIsobaricLifts : Prop := (∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → Lifts ε rec (Formal rec) ∧ ∀ M, Isobaric rec M → Lifts ε rec (Automorphic rec M)) ∧
  ∀ (F : Type) [Field F] [NumberField F], SolubleTowers.Admissible F → SatoTate F ∧ TrichotomySatoTateRankTwo F ∧ DichotomySatoTateRankThree F
def AdjointSymSquareAutomorphicLifts : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → Lifts ε rec (Automorphic rec fun rec _ _ _ _ => Rep.Rec rec) ∧
  ∀ (F : Type) [Field F] [NumberField F], AdFactor F rec
def AdjointSymSquareLifts : Prop := AdjointSymSquareIsobaricLifts ∧ AdjointSymSquareAutomorphicLifts
end CompletedLFunctionResults
