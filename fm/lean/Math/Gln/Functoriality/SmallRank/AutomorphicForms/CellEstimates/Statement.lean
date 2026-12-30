import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.Defs
open NumberField IsDedekindDomain Matrix MeasureTheory
noncomputable section
namespace CellEstimates
variable {F : Type} [Field F] [NumberField F]

structure Frames (S : Finset (FinitePrime F)) (n : ℕ) (𝓛 : Type) where
  c : 𝓛 → Matrix (Fin n) (Fin n) F
  c' : 𝓛 → Matrix (Fin n) (Fin n) F
  X : 𝓛
  e₁ : 𝓞 F
  Cfr : ℝ
  inj : Function.Injective fun L => (c L, c' L)
  symm : ∀ L, (c L * (c' L)ᵀ).IsSymm
  rank : ∀ L, ∃ s, minor (c L) (c' L) s ≠ 0
  cX : c X = 0
  c'X : c' X = 1
  ne_X : ∀ L, L ≠ X → c L ≠ 0
  e₁_prime : PrimeTo S e₁
  int : ∀ L i j, (∃ a : 𝓞 F, (a : F) = e₁ * c L i j) ∧ ∃ a : 𝓞 F, (a : F) = e₁ * c' L i j
  red₁ : ∀ L (σ : RPl F) i j, |σ (c L i j)| ≤ Cfr * htH (c L) (c' L) ∧
    |σ (c' L i j)| ≤ Cfr * htH (c L) (c' L)
  red₂ : ∀ L (σ : RPl F), entrySupNorm (gram (c L) (c' L) 1 (fun _ => 1) σ)⁻¹ ≤ (Cfr * htH (c L) (c' L)) ^ 2

structure Params (F : Type) [Field F] [NumberField F] (n : ℕ) (P : Type) [TopologicalSpace P] where
  g : P → ArchimedeanComponent₃ F n
  u : P → ℝ
  g_cont : Continuous g
  g_unit : ∀ p σ, (g p σ).det ≠ 0
  u_cont : Continuous u
  u_pos : ∀ p, 0 < u p
def Params.parameterSizeBound {n : ℕ} {P : Type} [TopologicalSpace P] (pa : Params F n P) (p : P) : ℝ :=
  gnorm (pa.g p) + pa.u p + (pa.u p)⁻¹

structure Psi (S : Finset (FinitePrime F)) where
  α : RPl F → ℝ
  ψS : AddChar ((v : S) → v.1.adicCompletion F) Circle
  η : ℝ
  η_pos : 0 < η
  triv : ∀ x, (∀ v, ‖x v‖ ≤ η) → ψS x = 1
def Psi.R {S : Finset (FinitePrime F)} (ψ : Psi S) (x₁ : RPl F → ℝ)
    (x₂ : (v : S) → v.1.adicCompletion F) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (∑ σ, ψ.α σ * x₁ σ : ℝ)) * (ψ.ψS x₂ : ℂ)
def Psi.f {S : Finset (FinitePrime F)} (ψ : Psi S) (q : F) : ℂ :=
  (ψ.R (fun σ => σ q) fun v => FinitePlace.embedding v.1 q)⁻¹
def Psi.Good {S : Finset (FinitePrime F)} (ψ : Psi S) : Prop :=
  (∀ q ∈ SIntegerRing₂ S, ψ.f q = 1) ∧
    ∃ e : 𝓞 F, PrimeTo S e ∧ ∀ x : F, (∀ q ∈ SIntegerRing₂ S, ψ.f (x * q) = 1) → (e : F) * x ∈ SIntegerRing₂ S

def IsPrimeToExceptionalSet (S : Finset (FinitePrime F)) (T : ℕ) : Prop := PrimeTo S (T : 𝓞 F)

variable {S : Finset (FinitePrime F)} {n : ℕ} {𝓛 P : Type} [TopologicalSpace P]

def cellHeightBound (fr : Frames S n 𝓛) (pa : Params F n P) (L : 𝓛) (T : ℕ) (𝔮 : Ideal (𝓞 F)) (p : P) : ℝ :=
  htH (fr.c L) (fr.c' L) * (T : ℝ) ^ Module.finrank ℚ F * Ideal.absNorm 𝔮 * gnorm (pa.g p)

def Lemma42 (fr : Frames S n 𝓛) (pa : Params F n P) (e ς b : ℝ)
    (cf : 𝓛 → ℕ → (Fin n → F) → P → ℂ) : Prop :=
  (∀ L T y, IsPrimeToExceptionalSet S T → Continuous (cf L T y)) ∧
  (∃ Cs : ℝ, ∀ L T y p, IsPrimeToExceptionalSet S T → cf L T y p ≠ 0 → y ≠ 0 ∧ ∀ v ∈ S, ∀ i, finitePlaceAbs₂ v (y i) ≤ Cs) ∧
  ∀ A' : ℝ, 0 ≤ A' → ∃ C : ℝ, ∀ L T (𝔮 : Ideal (𝓞 F)) y p, IsPrimeToExceptionalSet S T → 𝔮 ≠ ⊥ →
    (∀ a ∈ 𝔮, ∀ i, (a : F) * y i ∈ SIntegerRing₂ S) →
    ‖cf L T y p‖ ≤ C * ((pa.u p / (T : ℝ) ^ (n * Module.finrank ℚ F)) ^ e /
        htT (fr.c L) (fr.c' L) T (pa.g p)) ^ ς * cellHeightBound fr pa L T 𝔮 p ^ b *
      archimedeanBracket (fr.c L) (fr.c' L) T (pa.g p) y ^ (-A')

def FrameIndicatorProperties (fr : Frames S n 𝓛) (aA : 𝓛 → (Fin n → F) → 𝓞 F → (Fin n → F) → ℂ) : Prop :=
  (∀ r' N y, PrimeTo S N → ((∀ i, ∃ z ∈ SIntegerRing₂ S, y i = r' i + N * z) → aA fr.X r' N y = 1) ∧
    (¬(∀ i, ∃ z ∈ SIntegerRing₂ S, y i = r' i + N * z) → aA fr.X r' N y = 0)) ∧
  ∃ (e₀ : 𝓞 F) (C : ℝ), PrimeTo S e₀ ∧ ∀ L r' (N N' : 𝓞 F) y, PrimeTo S N → PrimeTo S N' →
    N ∣ N' → (∀ i, (N' : F) * r' i ∈ SIntegerRing₂ S) →
    (aA L r' N y ≠ 0 → ∀ i, (e₀ : F) * N' * y i ∈ SIntegerRing₂ S) ∧
      ‖aA L r' N y‖ ≤ C * (nrm N' / nrm N) ^ ((n : ℝ) / 2)

def gauss (ψ : Psi S) (β : Matrix (Fin n) (Fin n) F) (r' : Fin n → F) (N : 𝓞 F)
    (y : Fin n → F) : ℂ :=
  ((nrm N : ℂ) ^ n)⁻¹ * mean fun z : Fin n → 𝓞 F =>
    ψ.f ((fun i => r' i + N * z i) ⬝ᵥ (β *ᵥ fun i => r' i + N * z i) / 2 +
      (fun i => r' i + N * z i) ⬝ᵥ y)

def BasicIdentity (fr : Frames S n 𝓛) (ψ : Psi S) (b₀ : ℝ)
    (aA : 𝓛 → (Fin n → F) → 𝓞 F → (Fin n → F) → ℂ)
    (cA cB : 𝓛 → ℕ → (Fin n → F) → P → ℂ) : Prop :=
  (∃ (γ₀ : ℂ) (μ : 𝓛 → (Fin n → F) → ℂ), (∀ L y, ‖μ L y‖ = 1) ∧
    ∀ T r' N p, IsPrimeToExceptionalSet S T → PrimeTo S N →
      ∑' Ly : 𝓛 × (Fin n → F), aA Ly.1 r' N Ly.2 * cA Ly.1 T Ly.2 p =
      ∑' Ly : {L // (fr.c L).det ≠ 0} × (Fin n → F),
        γ₀ * gauss ψ ((fr.c Ly.1)⁻¹ * fr.c' Ly.1) r' N Ly.2 *
          (μ Ly.1 Ly.2 * (finiteAbsOutside S (fr.c Ly.1).det ^ (-(1 / 2) : ℝ) : ℝ) *
            cB Ly.1 T (-(fr.c Ly.1 *ᵥ Ly.2)) p)) ∧
  ∃ ϱ' : ℕ → ℂ, ∀ T, IsPrimeToExceptionalSet S T → ‖ϱ' T‖ ≤ ((T : ℝ) ^ Module.finrank ℚ F) ^ (n * b₀) ∧
    ∀ r p, cA fr.X 1 r p = ϱ' T * cA fr.X T (fun i => r i / T) p

structure Series (F : Type) [Field F] (n : ℕ) (𝓛 P : Type) where
  reps : Set (Matrix (Fin n) (Fin n) F)
  w : 𝓛 → ℕ → Matrix (Fin n) (Fin n) F → P → ℂ
  W : 𝓛 → ℝ → Matrix (Fin n) (Fin n) F → ℂ
  Γ : ℝ → ℂ

def Series.coef (se : Series F n 𝓛 P) (S : Finset (FinitePrime F)) (pa : Params F n P) (e ς : ℝ)
    (L : 𝓛) (T : ℕ) (y : Fin n → F) (p : P) : ℂ :=
  ∑' a : {a // a ∈ se.reps ∧ ∀ i : Fin n, i.1 + 1 = n → a i = y},
    se.w L T a p * ((2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ,
      Complex.exp ((e * ς + t * Complex.I) ^ 2) *
        ((pa.u p / (T : ℝ) ^ (n * Module.finrank ℚ F) : ℝ) : ℂ) ^ (e * ς + t * Complex.I) * se.Γ t *
        ((finiteAbsOutside S a.1.det : ℝ) : ℂ) ^ (e * (e * ς + t * Complex.I) + 1 + n / 2) * se.W L t a)

structure Series.Bounds (se : Series F n 𝓛 P) (fr : Frames S n 𝓛) (pa : Params F n P)
    (b₁ κ' : ℝ) : Prop where
  reps_unit : ∀ a ∈ se.reps, a.det ≠ 0
  reps_ineq : ∀ a ∈ se.reps, ∀ a' ∈ se.reps, ∀ ν : Matrix (Fin n) (Fin n) F,
    ν.BlockTriangular id → (∀ i, ν i i = 1) → a' = ν * a → a' = a
  Γ_cont : Continuous se.Γ
  Γ_growth : ∃ (C : ℝ) (m : ℕ), ∀ t, ‖se.Γ t‖ ≤ C * (1 + |t|) ^ m
  W_cont : ∀ L a, Continuous fun t => se.W L t a
  W1_supp : ∃ Cv : FinitePrime F → ℝ, {v | Cv v ≠ 1}.Finite ∧ ∀ L t, ∀ a ∈ se.reps, se.W L t a ≠ 0 →
    ∀ v ∉ S, ∀ i j : Fin n, j.1 = i.1 + 1 → finiteTorusAbs v a i / finiteTorusAbs v a j ≤ Cv v
  W1_size : ∃ C : ℝ, ∀ L t, ∀ a ∈ se.reps, ‖se.W L t a‖ ≤
    C * (∏ᶠ (v : FinitePrime F) (_ : v ∉ S), ∏ i, max (finiteTorusAbs v a i) (finiteTorusAbs v a i)⁻¹) ^ b₁
  w_cont : ∀ L T a, Continuous (se.w L T a)
  W2_S : ∃ C : ℝ, ∀ L T p, ∀ a ∈ se.reps, IsPrimeToExceptionalSet S T → se.w L T a p ≠ 0 →
    ∀ v ∈ S, ∀ k < n, C⁻¹ ≤ wedgeF v a k ∧ wedgeF v a k ≤ C
  W2_inf : ∀ A' : ℝ, 0 ≤ A' → ∃ C : ℝ, ∀ L T p, ∀ a ∈ se.reps, IsPrimeToExceptionalSet S T →
    ‖se.w L T a p‖ ≤ C * ∏ σ : RPl F, ∏ i : Fin n,
      (realTorusAbs (fr.c L) (fr.c' L) T (pa.g p) σ a i ^ (n - i.1) *
        min (realTorusAbs (fr.c L) (fr.c' L) T (pa.g p) σ a i)
          (realTorusAbs (fr.c L) (fr.c' L) T (pa.g p) σ a i)⁻¹ ^ κ' *
        if i.1 + 1 = n then (1 + realTorusAbs (fr.c L) (fr.c' L) T (pa.g p) σ a i) ^ (-A') else 1)

def CellEstimateTheorem : Prop :=
  ∀ (n d n₀ : ℕ) (b₀ b₁ : ℝ), 1 ≤ n → 0 ≤ b₀ → 0 ≤ b₁ →
    ∃ ς₀ : ℝ, ∀ ς ≥ ς₀, ∃ κ₀ M : ℝ, ∀ κ' ≥ κ₀,
      ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S : Finset (FinitePrime F)),
        Module.finrank ℚ F = d → S.card = n₀ →
        ∀ (𝓛 P : Type) [TopologicalSpace P] (fr : Frames S n 𝓛) (pa : Params F n P) (ψ : Psi S)
          (aA : 𝓛 → (Fin n → F) → 𝓞 F → (Fin n → F) → ℂ) (sA sB : Series F n 𝓛 P),
          ψ.Good → FrameIndicatorProperties fr aA → sA.Bounds fr pa b₁ κ' → sB.Bounds fr pa b₁ κ' →
          BasicIdentity fr ψ b₀ aA (sA.coef S pa 1 ς) (sB.coef S pa (-1) ς) →
          Prop46 S n pa.parameterSizeBound (sA.coef S pa 1 ς fr.X 1) M
end CellEstimates
