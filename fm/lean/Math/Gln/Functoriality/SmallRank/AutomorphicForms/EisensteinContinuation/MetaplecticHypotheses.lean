import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.MetaplecticDefs
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EisensteinContinuation.C
open SymplecticTransfer AdelicSymplecticBasics AdelicThetaCover
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {M : Mps ψ n} {C : SemilocalMetaplecticCovers ψ n}
def SiegelSetExists (S0 : Finset (Pl F)) (n : ℕ) : Prop := ∀ hn : 1 ≤ n, ∃ (Ω : Set (GA F S0 n)) (t : ℝ), IsΩ Ω ∧ 0 < t ∧
  (∀ g, ∃ γ j a, InSiegelSetWithMaxRoot Ω t (ιG S0 γ * g) j a) ∧
  (∃ c, ∀ g j a, InSiegelSetWithMaxRoot Ω t g j a → -c ≤ Real.log (AdelicIwasawaHeight g)) ∧
  (∃ B c : ℝ, 0 < c ∧ ∀ g j a, InSiegelSetWithMaxRoot Ω t g j a → 1 + htA g ≤ B * a ^ c) ∧
  ∀ T, ∃ a₀, ∀ g a, InSiegelSetWithMaxRoot Ω t g ⟨n, hn, le_rfl⟩ a → a₀ < a → T < Real.log (AdelicIwasawaHeight g)
def UnipotentQuotientCompact (S0 : Finset (Pl F)) (n : ℕ) : Prop :=
  ∀ j : MaximalParabolicIndex n, ∃ ν E, IsQ (ΓG (F := F) S0 n) (adelicUnipotentRadicalSp S0 (maximalParabolicWeight n j.1)) ν E
def WeylHeightInequality (S0 : Finset (Pl F)) (n : ℕ) : Prop := ∀ u ∈ adelicUnipotentRadicalSp (F := F) S0 (maximalParabolicWeight n n), ∀ g,
  AdelicIwasawaHeight ((ιG S0 (mS (Jn n F) * wSp n F))⁻¹ * u * g) * AdelicIwasawaHeight g ≤ 1
def CuspFormsRapidDecay (l : LeviMeasureData F S0 n) : Prop := ∀ ρ, l.Cusp ρ → ∀ φ ∈ ρ, IsSmoothKFiniteGL (ex φ) → ∀ a, Rapid (rt a φ)
def InSect (C : SemilocalMetaplecticCovers ψ n) (M : Mps ψ n) : Prop := ∃ σ : GA F S0 n → AdelicMetaplecticGroup C M, IsSect σ
variable (m : SymplecticMeasureData F S0 n) (l : LeviMeasureData F S0 n) (ε : AdelicMetaplecticGroup C M → ℂ)
def All (P : Data (AdelicMetaplecticGroup C M) → Prop) : Prop := ∀ ρ, l.Cusp ρ → ∀ du f, Sec C M ρ du f → ∀ S : Setup C M,
  P (dataOf m l ε ρ f S)
def AutomorphicSpaceFiniteDimensional : Prop := All m l ε fun d => FiniteDimensional ℂ d.𝒲
def InRoutine : Prop := All m l ε fun d =>
  (∀ φ r, (∀ δ > (0 : ℝ), ∃ φ' ∈ d.𝒞, d.Bd r δ (φ - φ')) → φ ∈ d.𝒞) ∧
  (∀ j, ∀ φ ∈ d.𝒞, ∀ x, Integrable (fun u => d.cf j u * φ (d.nn j u x)) (d.ν j)) ∧
  (∀ j, ∀ φ ∈ d.𝒞, d.constantTerm₂ j φ ∈ d.𝒢) ∧
  (∀ φ ∈ d.𝒞, ∀ x, AEStronglyMeasurable (d.res (d.constantTerm₂ d.p φ) x) d.μL) ∧
  ∀ r x, ∃ C r', ∀ φ ∈ d.𝒞, ∀ B, d.Bd r B φ → ∀ a, ‖d.res (d.constantTerm₂ d.p φ) x a‖ ≤ C * B * d.nL a ^ (r' : ℝ)
def InConv : Prop := All m l ε fun d => (∀ h, ∀ φ ∈ d.𝒢, d.R h φ ∈ d.𝒢) ∧
  (∀ h j, ∀ φ ∈ d.𝒞, d.constantTerm₂ j (d.R h φ) = d.R h (d.constantTerm₂ j φ)) ∧
  (∀ h s, ∀ w ∈ d.𝒲, d.flatSection (-s) (d.R h (d.flatSection s w)) ∈ d.𝒲) ∧
  (∀ h, ∀ w ∈ d.𝒲, ∀ x, Differentiable ℂ fun s => d.R h (d.flatSection s w) x) ∧
  ∀ h (s : ℂ), d.ρ < s.re → ∀ w ∈ d.𝒲, d.R h (d.EisensteinSum (d.flatSection s w)) = d.EisensteinSum (d.R h (d.flatSection s w))
def InApprox : Prop := All m l ε fun d =>
  ∀ s₀ : ℂ, ∃ h, ∀ w ∈ d.𝒲, (d.R h (d.flatSection s₀ w) = 0 ∨ d.R h (d.flatSection (-s₀) w) = 0) → w = 0
def InBound : Prop := All m l ε fun d =>
  (∀ h r, ∃ C r', ∀ φ, d.InWeightedL2 r φ → d.Bd r' (C * d.weightedL2Norm r φ) (d.R h φ)) ∧
  (∀ h r, ∃ C, ∀ φ, d.InWeightedL2 r φ → d.InWeightedL2 r (d.R h φ) ∧ d.weightedL2Norm r (d.R h φ) ≤ C * d.weightedL2Norm r φ) ∧
  ∀ h r Rad, ∀ δ > (0 : ℝ), ∃ xs : Finset (AdelicMetaplecticGroup C M), ∀ x, d.nrm x ≤ Rad → ∃ x' ∈ xs, ∃ c : ℂ,
    ∀ φ, d.InWeightedL2 r φ → ‖d.R h φ x - c * d.R h φ x'‖ ≤ δ * d.weightedL2Norm r φ
def SmoothedFormDecay : Prop := All m l ε Data.Decay
def BruhatConstantTerms : Prop := All m l ε Data.Bruhat
def InLevi : Prop := All m l ε fun d =>
  (∀ h r φ, d.InWeightedL2 r φ → (∀ j ≠ d.p, d.constantTerm₂ j (d.R h φ) = 0) → d.constantTerm₂ d.p (d.R h φ) ∈ d.𝒟) ∧
  ∀ Φ ∈ d.𝒟, (∀ t x, Φ (d.z t x) = Real.exp (d.ρ * t) * Φ x) → ∃ w ∈ d.𝒲, ∀ x, d.res (Φ - w) x ∈ d.𝒵
structure MetaplecticHypotheses : Prop where
  meas : InMeas m
  spec : InSpecL l
  bdd : InBddL l
  S : SiegelSetExists S0 n
  Q : UnipotentQuotientCompact S0 n
  I : WeylHeightInequality S0 n
  rapidDecay₂ : CuspFormsRapidDecay l
  sect : InSect C M
  fd : AutomorphicSpaceFiniteDimensional m l ε
  routine : InRoutine m l ε
  conv : InConv m l ε
  approx : InApprox m l ε
  bound : InBound m l ε
  D : SmoothedFormDecay m l ε
  bruhatConstantTerms₂ : BruhatConstantTerms m l ε
  levi : InLevi m l ε
def StInEis : Prop := ∀ {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {M : Mps ψ n} {C : SemilocalMetaplecticCovers ψ n} (m : SymplecticMeasureData F S0 n) (l : LeviMeasureData F S0 n) (ε : AdelicMetaplecticGroup C M → ℂ),
  1 ≤ n → IsEps C M ε → MetaplecticHypotheses m l ε → InEis ψ M C l ε
end EisensteinContinuation.C
