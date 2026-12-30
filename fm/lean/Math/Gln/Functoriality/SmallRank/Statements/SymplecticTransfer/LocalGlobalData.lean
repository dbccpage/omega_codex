import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.GlobalDefs
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {b0 κ : ℝ}
abbrev Mps (ψ : GlobalAddCharacter F S0) (n : ℕ) := (v : Pf F S0) → Mp n v.1 (ψ.loc v)
def δnh (v : Pl F) (μ : Fin n → ℤ) : ℝ := ∏ i : Fin n, qv v ^ (-(((n : ℝ) - 1) / 2 - i) * μ i)
def WhittakerSupportBound₂ (v : Pl F) (b0 C : ℝ) (c : ℤ) (D : ℕ) (W : GL (Fin n) (Fv F v) → ℂ) : Prop :=
  ∀ (μ : Fin n → ℤ), ∀ k ∈ IntegralGLSubgroup v (Fin n),
    (W (tμ n v μ * k) ≠ 0 → ∀ i j : Fin n, (j : ℕ) = i + 1 → μ j - c ≤ μ i) ∧
    ‖W (tμ n v μ * k)‖ ≤ C * δnh v μ * qv v ^ (b0 * ∑ i, |(μ i : ℝ)|) * (1 + ∑ i, |(μ i : ℝ)|) ^ D
def HolSec {v : Pl F} {ψ : AddChar (Fv F v) Circle} (M : Mp n v ψ)
    (P : Submodule ℂ (GL (Fin n) (Fv F v) → ℂ)) (b0 : ℝ) (sg : ℤ)
    (f : ℂ → M.G → GL (Fin n) (Fv F v) → ℂ) : Prop :=
  (∀ s : ℂ, b0 + 1 < sg * s.re → IsSec M P (sg * s) (f s)) ∧
  (∀ x a, DifferentiableOn ℂ (fun s => f s x a) {s | b0 + 1 < sg * s.re}) ∧
  IsOpen {k : M.K' | ∀ s : ℂ, b0 + 1 < sg * s.re → ∀ x, f s (x * M.s k) = f s x} ∧
  ∀ ς, b0 + 1 < ς → ∃ C c D, ∀ s : ℂ, sg * s.re = ς → ∀ x, M.pr x ∈ Kv n v → WhittakerSupportBound₂ v b0 C c D (f s x)
def SphSec {v : Pl F} {ψ : AddChar (Fv F v) Circle} (M : Mp n v ψ) (b0 : ℝ) (sg : ℤ)
    (f : ℂ → M.G → GL (Fin n) (Fv F v) → ℂ) : Prop := ∃ W, IsNormalizedSphericalGL W ∧
  WhittakerSupportBound₂ v b0 1 0 (n * (n - 1) / 2) W ∧ ∀ s : ℂ, b0 + 1 < sg * s.re → ∀ k, f s (M.s k) = W
def SymFac (T : Finset (Pf F S0)) (b0 : ℝ) (sg : ℤ) (ℓ : Pf F S0 → ℂ → ℂ) : Prop :=
  (∀ v ∈ T, ℓ v = 1) ∧ (∀ v, DifferentiableOn ℂ (ℓ v) {s | b0 + 1 < sg * s.re}) ∧
  ∃ C, ∀ v (s : ℂ), b0 + 1 < sg * s.re → ℓ v s ≠ 0 ∧ ‖ℓ v s - 1‖ ≤ C * qv v.1 ^ (-2 : ℝ)
structure LocalPack (ψ : GlobalAddCharacter F S0) (m : SymplecticMeasureData F S0 n) (σ0 : Sigma0 F S0 n κ) (ℒ : LT S0 n)
    (φ : Datum F S0 n b0) (M : Mps ψ n) where
  T : Finset (Pf F S0)
  v2 : Pf F S0
  ℓA : Pf F S0 → ℂ → ℂ
  ℓB : Pf F S0 → ℂ → ℂ
  hA : SymFac T b0 1 ℓA
  hB : SymFac T b0 (-1) ℓB
  p : Pf F S0 → ℂ → ℂ
  hp : ∀ v, LocalFactorsTheory.IsLaurentPolynomialInPower (qv v.1) (p v) ∧ p v ≠ 0 ∧ (v ∉ T → p v = 1)
  c : WMs S0 n → Pf F S0 → ℂ
  hc : ∀ σ 𝒲, InT ψ m σ0 σ → IsComp ψ m σ 𝒲 → (∀ᶠ v in cofinite, c 𝒲 v = 1) ∧ ∏ᶠ v, c 𝒲 v = 1
  𝔛 : Set ((v : Pf F S0) → GL (Fin n) (Fv F v.1) → ℂ)
  span : Submodule.span ℂ (whittakerEulerProduct '' 𝔛) = φ.Pif ψ
  sec : ∀ ξ ∈ 𝔛, ∃ (fA fB : ∀ v, ℂ → (M v).G → GL (Fin n) (Fv F v.1) → ℂ) (T' : Finset (Pf F S0))
    (A : Pf F S0 → ℝ), T ⊆ T' ∧ (∀ v, 0 < A v) ∧
    (∀ v, HolSec (M v) (φ.P ψ v) b0 1 (fA v) ∧ HolSec (M v) (dualP (φ.P ψ v)) b0 (-1) (fB v)) ∧
    (∀ v ∉ T', A v = 1 ∧ OddUnram v.1 (ψ.loc v) ∧ SphSec (M v) b0 1 (fA v) ∧ SphSec (M v) b0 (-1) (fB v)) ∧
    (∀ v (s : ℂ), b0 + 1 < s.re → fA v s 1 = (p v s * (A v : ℂ) ^ s) • ξ v) ∧
    (∀ (s : ℂ) x, b0 + 1 < -s.re → fB v2 s x ≠ 0 →
      ∃ a b β, (M v2).pr x = mS a * nS b * wSp n _ * nS β) ∧
    ∀ σ 𝒲, InT ψ m σ0 σ → IsComp ψ m σ 𝒲 → ∀ v, ∀ W ∈ 𝒲 v, ∀ Φ : SchwartzBruhatSpace n v.1,
      ∃ R : ℂ → ℂ, LocalFactorsTheory.IsLaurentPolynomialInPower (qv v.1) R ∧
        (v ∉ T' → IsNormalizedSphericalSp W → Φ.1 = integralVectorIndicator n v.1 → R = 1) ∧
        (∀ s : ℂ, b0 + 1 < s.re → ℓA v s * Zeta (M v) W Φ (fA v s) *
          iL ℒ (𝒲 v) (φ.fam v) (fun i => s + 1 / 2 + φ.z v i) = R s) ∧
        ∀ s : ℂ, b0 + 1 < -s.re → ℓB v s * Zeta (M v) W Φ (fB v s) *
          iLd ℒ (𝒲 v) (φ.fam v) (fun i => 1 / 2 - s - φ.z v i) =
          c 𝒲 v * eps ℒ (𝒲 v) (φ.fam v) (fun i => s + 1 / 2 + φ.z v i) * R s
def LocalPack.k {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n} {σ0 : Sigma0 F S0 n κ} {ℒ : LT S0 n}
    {φ : Datum F S0 n b0} {M : Mps ψ n} (pk : LocalPack ψ m σ0 ℒ φ M) (ς : ℝ) (x : ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * ∫ τ : ℝ, Complex.exp ((ς + τ * Complex.I) ^ 2) *
    (∏ v ∈ pk.T, pk.p v (ς + τ * Complex.I)) * (∏' v, pk.ℓA v (ς + τ * Complex.I)) *
    (x : ℂ) ^ (ς + τ * Complex.I : ℂ)
def LBasic (ψ : GlobalAddCharacter F S0) (m : SymplecticMeasureData F S0 n) (σ0 : Sigma0 F S0 n κ) (ℒ : LT S0 n) : Prop :=
  ∀ σ 𝒲, InT ψ m σ0 σ → IsComp ψ m σ 𝒲 → ∀ v, ∃ θ : ℝ, θ < 1 / 2 ∧ ∀ β i δ,
    (ℒ v (𝒲 v) β i δ).c ≠ 0 ∧
    (∀ Q ∈ ({(ℒ v (𝒲 v) β i δ).P, (ℒ v (𝒲 v) β i δ).Pd} : Set _), Q.eval 0 = 1 ∧
      Q.natDegree ≤ (2 * n + 1) * Fintype.card (β.B i) ∧ ∀ x, Q.eval x = 0 → qv v.1 ^ (-θ) ≤ ‖x‖) ∧
    (Unram v.1 (ψ.loc v) → ‖(2 : Fv F v.1)‖ = 1 → (∃ W ∈ 𝒲 v, IsNormalizedSphericalSp W) → Fintype.card (β.B i) = 1 →
      (∀ k ∈ IntegralGLSubgroup v.1 (β.B i), δ.π k = 1) → (ℒ v (𝒲 v) β i δ).c = 1 ∧ (ℒ v (𝒲 v) β i δ).k = 0)
def semilocalProductFunction (wre : InfinitePlace F → Mat n ℝ → ℂ) (wS : (v : S0) → Mat n (Fv F v.1) → ℂ)
    (g : SAdicSymplecticGroup F S0 n) : ℂ := (∏ w, wre w (g.1 w).val) * ∏ v, wS v (g.2 v).val
open Classical in
def cr (Rep : (Fin n → F) → Set (GL (Fin n) F)) (wre : InfinitePlace F → Mat n ℝ → ℂ)
    (wS : (v : S0) → Mat n (Fv F v.1) → ℂ) (k : ℝ → ℂ) (ξ : FiniteAdelicGL₅ F S0 n → ℂ) (r : Fin n → F)
    (g : SAdicSymplecticGroup F S0 n) (u : ℝ) : ℂ := if r = 0 then 0 else
  leviWhittakerSum Rep wre wS k (fun a => ξ (GeneralLinearGroup.map (toFiniteAdelesAway F S0) a)) r 1 g u
structure BasicIdentityHypotheses (ψ : GlobalAddCharacter F S0) (φ : Datum F S0 n b0) where
  Rep : (Fin n → F) → Set (GL (Fin n) F)
  hRep : IsReps Rep
  wre : InfinitePlace F → Mat n ℝ → ℂ
  wS : (v : S0) → Mat n (Fv F v.1) → ℂ
  w_cont : Continuous (semilocalProductFunction wre wS)
  w_N : ∀ x ∈ adelicUnipotentRadicalSp S0 (wtB n), ∀ g, semilocalProductFunction wre wS (x.1 * g) = ψ.N (x.1, 1) * semilocalProductFunction wre wS g
  w_ne : semilocalProductFunction wre wS ≠ 0
  k : ℝ → ℂ
  k_ne : ∃ u, 0 < u ∧ k u ≠ 0
  conv : ∀ ξ ∈ φ.Pif ψ, ∀ u > 0, ∃ S : SAdicSymplecticGroup F S0 n → ℝ, TendstoLocallyUniformly
    (fun (s : Finset (Rep (lastBasisVector n F))) g => ∑ a ∈ s, ‖wR wre wS (siegelLeviBlockMatrix a.1) g *
      (finiteAbsAway S0 a.1.val.det ^ (1 + n / 2 : ℝ) : ℝ) * k (u * finiteAbsAway S0 a.1.val.det) *
      ξ (GeneralLinearGroup.map (toFiniteAdelesAway F S0) a.1)‖) S atTop
  dense : DenseRange (emb S0 : (Fin n → F) → Rn F S0 n)
  ext : ∀ ξ ∈ φ.Pif ψ, ∃ M, PoincareCoefficientExtension (cr Rep wre wS k ξ) M
end SymplecticTransfer
