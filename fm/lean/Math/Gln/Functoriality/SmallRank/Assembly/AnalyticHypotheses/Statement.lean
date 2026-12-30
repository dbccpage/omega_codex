import Gln.Functoriality.SmallRank.Statements.TensorProductLifting.Main
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis
open SymplecticTransfer AdelicSymplecticBasics
section abs
variable {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H]
def Smoother (Γ : Subgroup H) (𝒩 : Set (Subgroup H)) (μ : Measure H) (D : Set H) : Prop :=
  ∀ U ∈ nhds (1 : H), ∃ α : H → ℝ, Continuous α ∧ HasCompactSupport α ∧ Function.support α ⊆ U ∧
    (∀ x, 0 ≤ α x) ∧ ∫ x, α x ∂μ = 1 ∧
    ∀ φ ∈ C2 Γ 𝒩 μ D, ∃ C, ∀ g, ‖∫ x, (α x : ℂ) * φ (g * x) ∂μ‖ ≤ C
def SpecAbs (Γ : Subgroup H) (𝒩 : Set (Subgroup H)) (μ : Measure H) (D : Set H) : Prop :=
  ∀ A ∈ C2 Γ 𝒩 μ D, (∀ σ, CuspRep Γ 𝒩 μ D σ → ∀ φ ∈ σ, ∫ g in D, A g * starRingEnd ℂ (φ g) ∂μ = 0) → A = 0
end abs
def IsUnitarizableSmooth {H V : Type} [Group H] [AddCommGroup V] [Module ℂ V] (π : Representation ℂ H V) : Prop :=
  ∃ ip : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ, (∀ x, x ≠ 0 → 0 < (ip x x).re) ∧ (∀ x y, ip y x = starRingEnd ℂ (ip x y)) ∧
    ∀ g x y, ip (π g x) (π g y) = ip x y
section loc
variable {F : Type} [Field F] [NumberField F] (v : Pl F)
def WhittakerUniqueGL : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [LinearOrder ι] (χ : AddChar (Fv F v) Circle),
  Continuous χ → χ ≠ 1 → ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL ι (Fv F v)) V),
  Admis π → Irred π → IsUnitarizableSmooth π → ∀ lam lam' : V →ₗ[ℂ] ℂ,
  (∀ u : GL ι (Fv F v), (∀ a b, b ≤ a → u.val a b = (1 : Matrix ι ι _) a b) → ∀ x, lam (π u x) = (χ (supA u.val) : ℂ) * lam x) →
  (∀ u : GL ι (Fv F v), (∀ a b, b ≤ a → u.val a b = (1 : Matrix ι ι _) a b) → ∀ x, lam' (π u x) = (χ (supA u.val) : ℂ) * lam' x) →
  lam ≠ 0 → ∃ c : ℂ, lam' = c • lam
def WhittakerUniqueSp (n : ℕ) : Prop := ∀ (χ : AddChar (Fv F v) Circle),
  Continuous χ → χ ≠ 1 → ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (Sp n (Fv F v)) V),
  Admis π → Irred π → IsUnitarizableSmooth π → ∀ lam lam' : V →ₗ[ℂ] ℂ,
  (∀ u ∈ unipotentRadicalSp (wtB n) (Fv F v), ∀ x, lam (π u x) = (χ (genericCharacterArg 2⁻¹ u) : ℂ)⁻¹ * lam x) →
  (∀ u ∈ unipotentRadicalSp (wtB n) (Fv F v), ∀ x, lam' (π u x) = (χ (genericCharacterArg 2⁻¹ u) : ℂ)⁻¹ * lam' x) →
  lam ≠ 0 → ∃ c : ℂ, lam' = c • lam
def SphOneGL (n : ℕ) : Prop := ∀ (χ : AddChar (Fv F v) Circle), Unram v χ →
  ∀ 𝒲 : Submodule ℂ (GL (Fin n) (Fv F v) → ℂ), IrrAdmFn 𝒲 → IsWhittakerSpace χ 𝒲 →
  ∀ W ∈ 𝒲, W ≠ 0 → (∀ k ∈ IntegralGLSubgroup v (Fin n), rt k W = W) → W 1 ≠ 0
def SphericalWhittakerOneSp (n : ℕ) : Prop := ∀ (χ : AddChar (Fv F v) Circle), OddUnram v χ →
  ∀ 𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ), IsWhittakerModel₂ χ 𝒲 →
  ∀ W ∈ 𝒲, W ≠ 0 → (∀ k ∈ Kv n v, rt k W = W) → W 1 ≠ 0
end loc
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
def IsJointlySmoothTestFunction (α : GA F S0 n → ℂ) : Prop := HasCompactSupport α ∧
  ∃ (a : (InfinitePlace F → Fin n ⊕ Fin n → Fin n ⊕ Fin n → ℝ) → ℂ) (J : Subgroup (GS F S0 n × FiniteAdelicSymplecticGroup F S0 n)),
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a ∧ IsOpen (J : Set (GS F S0 n × FiniteAdelicSymplecticGroup F S0 n)) ∧
  IsCompact (J : Set (GS F S0 n × FiniteAdelicSymplecticGroup F S0 n)) ∧
  ∀ g, α g = a (fun w i j => (g.1.1 w).val i j) * (J : Set (GS F S0 n × FiniteAdelicSymplecticGroup F S0 n)).indicator 1 (g.1.2, g.2)
def LocMod (m : SymplecticMeasureData F S0 n) (φ : GA F S0 n → ℂ) : Prop := ∀ Ω, IsCompact Ω → ∃ C r : ℝ, ∀ g,
  ∫⁻ x in Ω, ‖φ (g * x)‖ₑ ∂m.μ ≤ ENNReal.ofReal (C * (1 + htA g) ^ r)
def SymplecticCuspidalDecay (m : SymplecticMeasureData F S0 n) : Prop := ∀ φ α : GA F S0 n → ℂ, Continuous φ →
  (∀ γ ∈ ΓG S0 n, ∀ g, φ (γ * g) = φ g) → Cuspidal (ΓG S0 n) (𝒩G S0 n) φ → LocMod m φ → IsJointlySmoothTestFunction α →
  ∀ N : ℕ, ∃ B, ∀ g, ∃ γ, ‖∫ x, α x * φ (g * x) ∂m.μ‖ * (1 + htA (ιG S0 γ * g)) ^ N ≤ B
def CuspidalL2LocallyModerate (m : SymplecticMeasureData F S0 n) : Prop := ∀ φ ∈ C2 (ΓG S0 n) (𝒩G S0 n) m.μ m.D, LocMod m φ
def SmG (m : SymplecticMeasureData F S0 n) : Prop := Smoother (ΓG S0 n) (𝒩G S0 n) m.μ m.D
variable (F S0)
def GeneralLinearFiniteVolume : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [LinearOrder ι] (m : GeneralLinearMeasureData F S0 ι), m.μ m.D < ⊤
def LeviSmoothingStatement : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] (m : GeneralLinearMeasureData F S0 ι),
  Smoother ((ΓL F S0 ι).subgroupOf (G1 F S0 ι)) (𝒩L F S0 ι) m.μ m.D
variable {F S0}
def SquareIntegrableCuspFormBound (l : LeviMeasureData F S0 n) : Prop := ∀ μ : Measure (GL (Fin n) (RR F S0)), μ.IsHaarMeasure →
  ∀ φ ∈ C2 ((ΓL F S0 _).subgroupOf (G1 F S0 _)) (𝒩L F S0 _) l.m.μ l.m.D,
  FinSmooth (ex φ) → ∀ η, Test η → ∃ B, ∀ a, ‖conv μ (ex φ) η a‖ ≤ B
end LocalHarmonicAnalysis
