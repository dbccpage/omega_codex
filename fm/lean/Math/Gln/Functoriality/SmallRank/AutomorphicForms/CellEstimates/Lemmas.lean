import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.Statement
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace CellEstimates
section
variable {F : Type} [Field F] [NumberField F] {S : Finset (FinitePrime F)} {n : ℕ} {𝓛 : Type}

structure Lemma41 (fr : Frames S n 𝓛) (d : ℕ) (c₀ C : ℝ) : Prop where
  c₀_pos : 0 < c₀
  one_le_C : 1 ≤ C
  gnorm_ge : ∀ g : ArchimedeanComponent₃ F n, (∀ σ, (g σ).det ≠ 0) → c₀ ≤ gnorm g
  H_ge : ∀ L, c₀ ≤ htH (fr.c L) (fr.c' L)
  H_le_A : ∀ L T, 1 ≤ T → htH (fr.c L) (fr.c' L) ≤ htA (fr.c L) (fr.c' L) T
  A_ge : ∀ L (T : ℕ), 1 ≤ T → L ≠ fr.X → c₀ * (T : ℝ) ^ (2 * d) ≤ htA (fr.c L) (fr.c' L) T
  H_le_B : ∀ L (T : ℕ), 1 ≤ T →
    htH (fr.c L) (fr.c' L) ≤ htB (fr.c L) (fr.c' L) T * (T : ℝ) ^ (2 * n * d)
  δ_ge : ∀ L, (fr.c L).det ≠ 0 → c₀ ≤ htδ (fr.c L)
  δ_le_B : ∀ L T, 1 ≤ T → htδ (fr.c L) ≤ htB (fr.c L) (fr.c' L) T
  δ_le_H : ∀ L, htδ (fr.c L) ≤ htH (fr.c L) (fr.c' L)
  gram_pos : ∀ L T (g : ArchimedeanComponent₃ F n) σ, 1 ≤ T → (∀ σ, (g σ).det ≠ 0) →
    (gram (fr.c L) (fr.c' L) T g σ).PosDef
  A_le_T : ∀ L (T : ℕ) (g : ArchimedeanComponent₃ F n), 1 ≤ T → (∀ σ, (g σ).det ≠ 0) →
    htA (fr.c L) (fr.c' L) T ≤ C * gnorm g ^ (n * d) * (T : ℝ) ^ (n * d) * htT (fr.c L) (fr.c' L) T g
  B_le_T : ∀ L (T : ℕ) (g : ArchimedeanComponent₃ F n), 1 ≤ T → (∀ σ, (g σ).det ≠ 0) →
    htB (fr.c L) (fr.c' L) T * (T : ℝ) ^ (n * d) ≤ C * gnorm g ^ (n * d) * htT (fr.c L) (fr.c' L) T g
  gram_le : ∀ L (T : ℕ) (g : ArchimedeanComponent₃ F n) σ, 1 ≤ T → (∀ σ, (g σ).det ≠ 0) →
    entrySupNorm (gram (fr.c L) (fr.c' L) T g σ) ≤ (C * htH (fr.c L) (fr.c' L) * T * gnorm g) ^ 2 ∧
    entrySupNorm (gram (fr.c L) (fr.c' L) T g σ)⁻¹ ≤ (C * htH (fr.c L) (fr.c' L) * T * gnorm g) ^ 2
  y_le : ∀ L (T : ℕ) (g : ArchimedeanComponent₃ F n) y (σ : RPl F) i, 1 ≤ T → (∀ σ, (g σ).det ≠ 0) →
    |σ (y i)| ≤ C * htH (fr.c L) (fr.c' L) * T * gnorm g * realPlaceEuclideanNorm (fr.c L) (fr.c' L) T g y σ
  summable : Summable fun L => htH (fr.c L) (fr.c' L) ^ (-(2 * n ^ 2 * d + 1 : ℝ))
  β_symm : ∀ L, (fr.c L).det ≠ 0 → ((fr.c L)⁻¹ * fr.c' L).IsSymm
  den_ne : ∀ L, (fr.c L).det ≠ 0 → den S ((fr.c L)⁻¹ * fr.c' L) ≠ ⊥
  den_le : ∀ L, (fr.c L).det ≠ 0 →
    (Ideal.absNorm (den S ((fr.c L)⁻¹ * fr.c' L)) : ℝ) ≤ C * htδ (fr.c L)
  abs_finite_det : ∀ L, (fr.c L).det ≠ 0 →
    0 < finiteAbsOutside S (fr.c L).det ∧ (finiteAbsOutside S (fr.c L).det)⁻¹ ≤ C * htδ (fr.c L)
  at_S : ∀ L, (fr.c L).det ≠ 0 → ∀ v ∈ S, ∀ i j,
    finitePlaceAbs₂ v (((fr.c L)⁻¹ * fr.c' L) i j) ≤ C * htδ (fr.c L) ∧ finitePlaceAbs₂ v ((fr.c L)⁻¹ i j) ≤ C * htδ (fr.c L)
  β_le : ∀ L (T : ℕ) (σ : RPl F) i j, 1 ≤ T → (fr.c L).det ≠ 0 →
    |σ (((fr.c L)⁻¹ * fr.c' L) i j)| / (T : ℝ) ^ 2 ≤ C * htB (fr.c L) (fr.c' L) T
  y_le_B : ∀ L (T : ℕ) (g : ArchimedeanComponent₃ F n) y (σ : RPl F) i, 1 ≤ T → (∀ σ, (g σ).det ≠ 0) →
    (fr.c L).det ≠ 0 → |σ (y i)| / T ≤ C * htB (fr.c L) (fr.c' L) T * gnorm g *
      realPlaceEuclideanNorm (fr.c L) (fr.c' L) T g (-(fr.c L *ᵥ y)) σ

def BalancedSmoothFamilyBound (S : Finset (FinitePrime F)) (n : ℕ) {P : Type} [TopologicalSpace P] (sz : P → ℝ)
    (c : (Fin n → F) → P → ℂ) (C₀ C₃ : ℝ) (i₀ K : ℕ) (ε b'' C M : ℝ) : Prop :=
  ∀ D : 𝓞 F, PrimeTo S D → Balanced C₀ D → ∃ G : Rn S n → P → ℂ,
    Continuous (Function.uncurry G) ∧ (∀ x₂ p, ContDiff ℝ K fun x₁ => G (x₁, x₂) p) ∧
    (∀ Λ p, 2 ≤ Λ → sz p ≤ Λ → ∀ ζ : Fin n → SIntegerRing₂ S,
      emb S (fun i => (ζ i : F) / D) ∈ box S n i₀ Λ →
      ‖c (fun i => (ζ i : F) / D) p - G (emb S fun i => (ζ i : F) / D) p‖ ≤ C * Λ ^ M * (nrm D)⁻¹) ∧
    (∀ Λ p, 2 ≤ Λ → sz p ≤ Λ → ∀ k ≤ K, ∀ x ∈ box S n i₀ Λ,
      ‖iteratedFDeriv ℝ k (fun x₁ => G (x₁, x.2) p) x.1‖ ≤ C * Λ ^ M * nrm D ^ b'') ∧
    (∀ x₁ p, ∀ x₂ ∈ Omega S n i₀, ∀ x₂' ∈ Omega S n i₀,
      (∀ i v, ‖x₂ i v - x₂' i v‖ ≤ (C₃ * nrm D ^ ε)⁻¹) → G (x₁, x₂) p = G (x₁, x₂') p)
end

def StLemma41 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S : Finset (FinitePrime F)) (n : ℕ) (𝓛 : Type)
    (fr : Frames S n 𝓛), 1 ≤ n → ∃ c₀ C, Lemma41 fr (Module.finrank ℚ F) c₀ C

def StSzCont : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (P : Type) [TopologicalSpace P]
    (pa : Params F n P), Continuous pa.parameterSizeBound ∧ ∀ p, 0 ≤ gnorm (pa.g p)

def StDirichlet : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F], ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ D : 𝓞 F, D ≠ 0 → ∃ u : (𝓞 F)ˣ, Balanced C₀ ((u : 𝓞 F) * D)

def StCount : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S : Finset (FinitePrime F)) (n : ℕ)
    (𝓛 P : Type) [TopologicalSpace P] (fr : Frames S n 𝓛) (pa : Params F n P) (Cs : ℝ), 1 ≤ n →
    ∃ C : ℝ, ∀ L T (𝔮 : Ideal (𝓞 F)) p, IsPrimeToExceptionalSet S T → 𝔮 ≠ ⊥ →
      (Summable fun y : {y : Fin n → F // (∀ a ∈ 𝔮, ∀ i, (a : F) * y i ∈ SIntegerRing₂ S) ∧
          ∀ v ∈ S, ∀ i, finitePlaceAbs₂ v (y i) ≤ Cs} =>
        archimedeanBracket (fr.c L) (fr.c' L) T (pa.g p) y ^ (-(n * Module.finrank ℚ F + 1 : ℝ))) ∧
      ∑' y : {y : Fin n → F // (∀ a ∈ 𝔮, ∀ i, (a : F) * y i ∈ SIntegerRing₂ S) ∧
          ∀ v ∈ S, ∀ i, finitePlaceAbs₂ v (y i) ≤ Cs},
        archimedeanBracket (fr.c L) (fr.c' L) T (pa.g p) y ^ (-(n * Module.finrank ℚ F + 1 : ℝ)) ≤
        C * cellHeightBound fr pa L T 𝔮 p ^ (2 * n * Module.finrank ℚ F)

def StLemma42 : Prop :=
  ∀ (n d : ℕ) (b₁ : ℝ), 1 ≤ n → 0 ≤ b₁ → ∃ b : ℝ, 0 ≤ b ∧ ∀ ς κ' e : ℝ, 0 ≤ ς → ς + b ≤ κ' →
    (e = 1 ∨ e = -1) →
    ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S : Finset (FinitePrime F)),
      Module.finrank ℚ F = d → ∀ (𝓛 P : Type) [TopologicalSpace P] (fr : Frames S n 𝓛)
      (pa : Params F n P) (se : Series F n 𝓛 P), se.Bounds fr pa b₁ κ' →
      Lemma42 fr pa e ς b (se.coef S pa e ς)

def StProp44 : Prop :=
  ∀ (n d : ℕ) (b₀ b : ℝ), 1 ≤ n → 0 ≤ b₀ → 0 ≤ b → ∃ b' b'' : ℝ, 0 ≤ b'' ∧
    ∀ (K : ℕ) (ς : ℝ), 1 ≤ K → 2 * K + b' ≤ ς → ∃ M : ℝ, 0 ≤ M ∧
    ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S : Finset (FinitePrime F)),
      Module.finrank ℚ F = d → ∀ (𝓛 P : Type) [TopologicalSpace P] (fr : Frames S n 𝓛)
      (pa : Params F n P) (ψ : Psi S) (aA : 𝓛 → (Fin n → F) → 𝓞 F → (Fin n → F) → ℂ)
      (cA cB : 𝓛 → ℕ → (Fin n → F) → P → ℂ), ψ.Good → FrameIndicatorProperties fr aA →
      Lemma42 fr pa 1 ς b cA → Lemma42 fr pa (-1) ς b cB → BasicIdentity fr ψ b₀ aA cA cB →
      ∀ C₀ : ℝ, ∃ (C₂ C₃ : ℝ) (i₀ : ℕ) (C : ℝ), 1 ≤ C₃ ∧
        (∀ r p, cA fr.X 1 r p ≠ 0 → (emb S r).2 ∈ Omega S n i₀) ∧
        Prop44 S n pa.parameterSizeBound (cA fr.X 1) C₀ C₂ C₃ i₀ K ς b'' C M

def StStep1 : Prop :=
  ∀ (n d n₀ : ℕ) (b'' : ℝ), 1 ≤ n → 0 ≤ b'' → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ →
    ∃ (K₀ : ℕ) (ς₁ : ℝ), ∀ K ≥ K₀, ∀ ς ≥ ς₁, ∀ M ≥ (0 : ℝ),
    ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S : Finset (FinitePrime F)),
      Module.finrank ℚ F = d → S.card = n₀ → ∀ (P : Type) [TopologicalSpace P] (sz : P → ℝ)
      (c : (Fin n → F) → P → ℂ) (C₀ C₂ C₃ : ℝ) (i₀ : ℕ) (C : ℝ), 1 ≤ C₀ → 1 ≤ C₃ →
      Prop44 S n sz c C₀ C₂ C₃ i₀ K ς b'' C M → ∃ C', BalancedSmoothFamilyBound S n sz c C₀ C₃ i₀ K ε b'' C' M

def StStep2 : Prop :=
  ∀ (n d n₀ : ℕ) (b'' : ℝ), 1 ≤ n → 0 ≤ b'' → ∃ (ε₀ : ℝ) (K₀ : ℕ), 0 < ε₀ ∧
    ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ K ≥ K₀, ∀ M ≥ (0 : ℝ),
    ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S : Finset (FinitePrime F)),
      Module.finrank ℚ F = d → S.card = n₀ → ∀ (P : Type) [TopologicalSpace P] (sz : P → ℝ)
      (c : (Fin n → F) → P → ℂ) (C₀ C₃ : ℝ) (i₀ : ℕ) (C : ℝ), Continuous sz → (∀ p, 0 ≤ sz p) →
      1 ≤ C₀ → (∀ D : 𝓞 F, D ≠ 0 → ∃ u : (𝓞 F)ˣ, Balanced C₀ ((u : 𝓞 F) * D)) → 1 ≤ C₃ →
      (∀ r p, c r p ≠ 0 → (emb S r).2 ∈ Omega S n i₀) →
      BalancedSmoothFamilyBound S n sz c C₀ C₃ i₀ K ε b'' C M → Prop46 S n sz c M

theorem section4_of (hz : StSzCont) (hD : StDirichlet) (h42 : StLemma42) (h44 : StProp44)
    (h1 : StStep1) (h2 : StStep2) : CellEstimateTheorem := by
  intro n d n₀ b₀ b₁ hn hb₀ hb₁
  obtain ⟨b, hb, h42⟩ := h42 n d b₁ hn hb₁
  obtain ⟨b', b'', hb'', h44⟩ := h44 n d b₀ b hn hb₀ hb
  obtain ⟨ε₁, hε₁, h1⟩ := h1 n d n₀ b'' hn hb''
  obtain ⟨ε₂, K₂, hε₂, h2⟩ := h2 n d n₀ b'' hn hb''
  obtain ⟨K₁, ς₁, h1⟩ := h1 (min ε₁ ε₂) (lt_min hε₁ hε₂) (min_le_left _ _)
  set K := max 1 (max K₁ K₂) with hK
  refine ⟨max 0 (max ς₁ (2 * K + b')), fun ς hς => ?_⟩
  have hς0 : 0 ≤ ς := le_trans (le_max_left _ _) hς
  have hς1 : ς₁ ≤ ς := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hς
  have hς2 : 2 * K + b' ≤ ς := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hς
  obtain ⟨M, hM, h44⟩ := h44 K ς (le_max_left _ _) hς2
  refine ⟨ς + b, M, fun κ' hκ F _ _ _ S hd hS 𝓛 P _ fr pa ψ aA sA sB hψ h43 hA hB hI => ?_⟩
  obtain ⟨C₀, hC₀, hbal⟩ := hD F
  obtain ⟨C₂, C₃, i₀, C, hC₃, hsupp, hP⟩ := h44 F S hd 𝓛 P fr pa ψ aA _ _ hψ h43
    (h42 ς κ' 1 hς0 hκ (Or.inl rfl) F S hd 𝓛 P fr pa sA hA)
    (h42 ς κ' (-1) hς0 hκ (Or.inr rfl) F S hd 𝓛 P fr pa sB hB) hI C₀
  obtain ⟨C', h43'⟩ := h1 K (le_trans (le_max_left _ _) (le_max_right _ _)) ς hς1 M hM F S hd hS
    P pa.parameterSizeBound _ C₀ C₂ C₃ i₀ C hC₀ hC₃ hP
  obtain ⟨hc, hg⟩ := hz F n P pa
  exact h2 _ (lt_min hε₁ hε₂) (min_le_right _ _) K (le_trans (le_max_right _ _) (le_max_right _ _))
    M hM F S hd hS P pa.parameterSizeBound _ C₀ C₃ i₀ C' hc
    (fun p => add_nonneg (add_nonneg (hg p) (pa.u_pos p).le) (inv_pos.2 (pa.u_pos p)).le)
    hC₀ hbal hC₃ hsupp h43'
end CellEstimates
