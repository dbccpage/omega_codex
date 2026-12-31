import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part02

noncomputable section
namespace ProPGrothendieck.CurveTowers.V.L
open Filter IntermediateField ProPGrothendieck.CurveTowers.R AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative Polynomial
open ProPGrothendieck.CurveTowers.T.L hiding IsCircleCoordinate ForAllCyclicTowersWithFamily GenusOneLevelParameterLemma D5 D8 GenusOneCoreLemma C2
open ProPGrothendieck.CurveTowers.C (LocalFieldPairCondition)
open ProPGrothendieck.CurveTowers.T.R (ModelParameterBounds)
open AbsoluteGrothendieck.L0 (Qb)
def PowerCoeff {p : ℕ} [Fact p.Prime] (ω : Qb p) (κ m : ℕ) : Qb p := ((C ω + X) ^ κ).coeff m
def HasLinearLead {p : ℕ} [Fact p.Prime] (K : IntermediateField ℚ_[p] (Qb p)) (ϖ β ω : Qb p) (Ψ : (Qb p)[X]) (A i : ℕ) (l γ : ℝ) : Prop := PadicElementCondition ω ∧ ω ≠ 0 ∧ (∃ c ≠ 0, PadicElementCondition c ∧ ∀ m : ℕ, m * l ≤ 1 → ValuationAtLeast₂ (Ψ.coeff m - c * PowerCoeff ω 1 m) γ) ∧ ∃ β₀ ∈ K, ValuationAtLeast₂ (β / (β₀ ^ p ^ i * ϖ ^ A) - 1) γ
def TwoTowerAuxiliaryStatement : Prop := ∀ (q : ℕ) [Fact q.Prime] (s : ℕ → Qb q) (ω₀ : Qb q) (M j : ℕ), (∀ m, ‖s m‖ ≤ 1) → ‖s j‖ = 1 → ¬ q ∣ j → M ≠ 0 → ∃ A₀, ∀ A ≠ A₀, A ≠ 0 → ∀ᶠ i in Filter.atTop, ∃ k, ∀ K E ϖ Z b n d β Ψ R y γ ω c (a : (Qb q)[X]) (t : ℕ → Qb q) (μ : ℝ),
  Ba K E ϖ → GaloisSubgroupCondition K Z → IsModelPolynomialWithSmallRoots K E b n d β X Ψ R → μ = n / E → HasLinearLead K ϖ β ω Ψ A i (μ / q ^ b) γ → ModelParameterBounds q E b d i k M μ γ → ω ^ q ^ y = ω₀ → ‖c‖ = 1 →
  (∀ m, a.coeff m ∈ K ∧ PadicElementCondition (t m) ∧ ValuationAtLeast₂ (ϖ ^ M * a.coeff m - t m) γ ∧ (m * (μ / q ^ b) ≤ 1 → ‖t m ^ q ^ y - c * s m‖ < 1)) →
  ∀ w ∈ R, ∀ w' ∈ R, w' ≠ w → ∀ Y, Y ^ q - Y = a.eval w' - a.eval w → ∃ σ ∈ Z, (∀ z ∈ R, σ z = z) ∧ ‖σ Y - Y‖ = 1
def DerivativeHasPowerLead {p : ℕ} [Fact p.Prime] (K : IntermediateField ℚ_[p] (Qb p)) (ϖ ω t : Qb p) (a : (Qb p)[X]) (M κ : ℕ) (l γ : ℝ) : Prop :=
  ∀ m : ℕ, a.coeff m ∈ K ∧ ‖ϖ ^ M * a.coeff m‖ ≤ 1 ∧ ((m + 1) * l ≤ 1 → ValuationAtLeast₂ (ϖ ^ M * (derivative a).coeff m - t * PowerCoeff ω κ m) γ)
def C2 : Prop := ForAllPolynomialConfigurations fun p _ K E ϖ Z b d μ β S Ψ R m => ∀ A i M κ γ ω ω₁ t a Ψ₁ R₁ a₁, S = X → m X Ψ₁ R₁ → HasLinearLead K ϖ β ω Ψ A i (μ / p ^ b) γ → HasLinearLead K ϖ β ω₁ Ψ₁ A i (μ / p ^ b) γ → ModelParameterBounds p E b d i (8 * p ^ i) M μ γ → ¬ p ^ i ∣ M + (κ + 1) * A →
  PadicElementCondition t → t ≠ 0 → DerivativeHasPowerLead K ϖ ω t a M κ (μ / p ^ b) γ → DerivativeHasPowerLead K ϖ ω₁ t a₁ M κ (μ / p ^ b) γ → ∀ w ∈ R, ∀ w' ∈ R, ∀ z ∈ R₁, ∀ z' ∈ R₁, K⟮z⟯ = K⟮w⟯ → w' ≠ w → z' ≠ z →
  HasValuationEq ((w' - w) * ω ^ κ - (z' - z) * ω₁ ^ κ) (μ / (p ^ b - 1)) → ∀ Y, Y ^ p - Y = a.eval w' - a.eval w - a₁.eval z' + a₁.eval z → ∃ σ ∈ Z, (∀ x ∈ R ∪ R₁, σ x = x) ∧ ‖σ Y - Y‖ = 1
section
variable {p : ℕ} [Fact p.Prime] {Y : Su p} (T : LocalGaloisTower (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ) (D : Derivation (Qb p) T.KK T.KK) (ζ ϱ : ℕ → Qb p) (τ : Y.Q →* Multiplicative ℤ_[p]) (T₀ : Y.Q) (S : T.KK) (e w : ℕ → Y.Q → ℤ_[p])
def HyperellipticCircleData (Q : Prop) : Prop := ‖ϱ 0‖ < 1 ∧ S ∈ fx (Qb p) T.af ⊤ ∧ v S = 1 ∧ (∀ k, ∃ y, Km T ζ (τ.comp (⊤ : Subgroup _).subtype) k y ∧ v (y ^ p ^ k - 1 - ϱ 0 • S) < ‖ϱ 0‖) ∧ IsNormCompatibleFamily τ T₀ e ∧
  Q ∧ ∀ k, LocalSubgroupMapCondition (CyclicTowerLevel₂ τ k) (w k) ∧ ∀ d ∈ CyclicTowerLevel₂ τ k, (p : ℤ_[p]) ∣ w k d - (cj T₀ - 1) (e k) d
def Q0 : Prop := (p : ℝ)⁻¹ < ‖ϱ 0‖ ^ (3 * p) ∧ ∃ m ∈ fx (Qb p) T.af ⊤, ∃ m' ∈ fx (Qb p) T.af ⊤, ∃ (a c : Qb p) (r : ℝ), ‖a‖ ≤ 1 ∧ ‖c‖ = 1 ∧ r < ‖ϱ 0‖ ^ 4 ∧ IsLocalLeadApproximation T v D ζ (τ.comp (⊤ : Subgroup _).subtype) (ϱ 0 • m) r ∧
  IsFormNearOnSubgroup₂ T v D ζ (CyclicTowerLevel₂ τ 0) (e 0) m' r ∧ v (m' / m - algebraMap _ _ a - (c * ϱ 0 ^ 3) • S ^ 2) < ‖ϱ 0‖ ^ 3
def Q1 : Prop := (∃ m ∈ fx (Qb p) T.af ⊤, IsFormNearOnSubgroup₂ T v D ζ (CyclicTowerLevel₂ τ 0) (e 0) m 1) ∧ ∃ c : Qb p, ‖c‖ = 1 ∧ ∀ u φ : ℕ → T.KK, (∀ k ≠ 0, Km T ζ (τ.comp (⊤ : Subgroup _).subtype) k (1 + ϱ k • (u k - 1)) ∧ v (u k) ≤ 1 ∧
  v (1 + ϱ k • (u k - 1)) = 1 ∧ φ k ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ k) ∧ IsFormNearOnSubgroup₂ T v D ζ (CyclicTowerLevel₂ τ k) (e k) (φ k * D (u k) / (1 + ϱ k • (u k - 1))) 1) → ∀ k ≠ 0, ∃ (a : Qb p) (ψ : T.KK), ‖a‖ ≤ 1 ∧ v ψ ≤ 1 ∧ φ k = algebraMap _ _ a + ϱ k ^ 3 • ψ ∧
    ∀ n ≤ 1, v ((dh T D (ϱ k) (u k))^[n + 1] ψ ^ p ^ k - c • S ^ (1 - n)) < 1
end
def D1 : Prop := ForAllCyclicTowers fun _ _ _ T v D ζ ϱ τ T₀ m => ∀ S e w, m = D S → HyperellipticCircleData T v ζ ϱ τ T₀ S e w (Q0 T v D ζ ϱ τ S e) → Q1 T v D ζ ϱ τ S e
def ForAllTwoTowerFamilies (R : ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : LocalGaloisTower (Qb p) Y.Q), AbsoluteValue T.KK ℝ → Derivation (Qb p) T.KK T.KK → (_ _ : ℕ → Qb p) → (Y.Q →* Multiplicative ℤ_[p]) → Y.Q → T.KK → (ℕ → Y.Q → ℤ_[p]) → Prop) : Prop :=
  ForAllCyclicTowers fun p _ Y T v D ζ ϱ τ T₀ m => ∀ S e w, m = D S → HyperellipticCircleData T v ζ ϱ τ T₀ S e w (Q1 T v D ζ ϱ τ S e) → R p Y T v D ζ ϱ τ T₀ S w
def HyperellipticLevelParameterLemma : Prop := ForAllTwoTowerFamilies fun p _ _ T v D ζ ϱ τ _ S _ => ∀ W (ω : Qb p), CurveTowers.T.L.IsUnbranchedDiscParameter₂ T v D W (S - algebraMap _ _ ω) → ∀ k ≠ 0, ∃ u, IsCircleLevelParameter T v ζ ϱ τ W (S - algebraMap _ _ ω) k u
def D5 : Prop := ForAllTwoTowerFamilies fun p _ Y T v D ζ ϱ τ T₀ S w => ∀ W (ω c : Qb p) s (H : OpenSubgroup Y.Q) E (n A C j : ℕ) u, s = S - algebraMap _ _ ω → CurveTowers.T.L.IsUnbranchedDiscParameter₂ T v D W s → ω ^ n = 1 → HasLeadWithZeros T v D ζ S c n A C H E → IsCircleLevelParameter T v ζ ϱ τ W s j u →
  ∃ K₀ : IntermediateField ℚ_[p] (Qb p), FiniteDimensional ℚ_[p] K₀ ∧ ∃ δ > (0 : ℝ), ∀ K₁ ≥ K₀, ∀ (i d h J k : ℕ) (ν : ℝ) (P : ℤ[X]), d ≠ 0 → k + 3 + 4 * d < p ^ i → (k + 3) * p ^ 2 < p ^ j → J ≡ 1 [MOD p - 1] → h ≠ 0 →
    P * (X - 1) = (X ^ p ^ i - 1) ^ ((p - 1) * d) → HasValuationEq ((ζ h - 1) ^ J * ϱ 0 / ((p : Qb p) * c)) ν → 0 < ν → ν ≤ δ → ∀ᶠ b in atTop, ∀ K ε (ϖ β₁ ϱ₁ ω₁ β : Qb p) (μ : ℝ) (l : ↥(H.toSubgroup ⊓ CyclicTowerLevel₂ τ b) →* Multiplicative ℤ_[p]),
      LocalFieldPairCondition K₁ K ε (b - j) ϖ → ‖β₁ ^ p ^ (b - j) - (ζ j - 1)‖ ≤ (p : ℝ)⁻¹ → ‖ϱ₁ ^ p ^ (b - j) - ϱ j‖ ≤ (p : ℝ)⁻¹ → PadicElementCondition ω₁ → ω₁ ^ p ^ b = ω → β = β₁ ^ (J * p ^ (b - h) + (p - 1) * d * p ^ i) * ϱ 0 / ((p : Qb p) * c) * ϱ₁ → HasValuationEq β μ →
      (∀ x, (l x).toAdd = E x + p ^ (b - 1) * aeval (cj T₀) ((X ^ p ^ (b - h) - 1) ^ J * P) (w b) x) → ∃ (Ψ : (Qb p)[X]) (t : Qb p), t ≠ 0 ∧ PadicElementCondition t ∧ (∀ m, Ψ.coeff m ∈ K ∧ ‖Ψ.coeff m‖ ≤ 1 ∧
        (m * (μ / p ^ (b + A - C)) ≤ 1 → ValuationAtLeast₂ (Ψ.coeff m - t * PowerCoeff ω₁ 1 m) (1 / (ε * p ^ (b - j))))) ∧ IsFormNearScaledPolynomial T v D ζ W s l c j b u (X ^ p ^ (b + A - C) + Polynomial.C β * Ψ) (μ / p ^ (b + A - C)) μ (μ + (k + 3) / p ^ b)
def D8 : Prop := ForAllTwoTowerFamilies fun p _ _ T v D ζ ϱ τ T₀ S w => ∀ k j n, 2 ≤ k → k + 3 ≤ j → n ≤ 1 → ∃ c : Qb p, ‖c‖ ≤ (p : ℝ) ^ ((p : ℝ) ^ (k + 1) / p ^ j) ∧ ∀ W (ω : Qb p) s u, s = S - algebraMap _ _ (ω ^ p ^ j) → ‖ω‖ = 1 → CurveTowers.T.L.IsUnbranchedDiscParameter₂ T v D W s → IsCircleLevelParameter T v ζ ϱ τ W s j u →
  ∃ y g a, IsLocalArtinSchreierCovering T v ζ τ W j u (fun d => (((cj T₀ - 1) ^ n) (w k) d).appr 1) y g a c ∧ ∀ i : ℕ, ‖(i + 1) * a (i + 1) / c - PowerCoeff ω (1 - n) i‖ < 1
def HyperellipticCoreLemma : Prop := ForAllTwoTowerFamilies fun p _ Y T v D ζ _ τ T₀ S w => ∀ N (B : Set T.KK) (W : Qb p → ResidueDisc₂ T.KK) c (H : OpenSubgroup Y.Q) E n A C (𝓖 : ℕ → AddSubgroup (Y.Q → ℤ_[p])), HasLeadWithZeros T v D ζ S c n A C H E → CircleFieldAndGroup T v N (W '' {ω | ω ^ n = 1}) →
  (∀ ω, ω ^ n = 1 → S - algebraMap _ _ ω ∈ B ∧ CurveTowers.T.L.IsUnbranchedDiscParameter₂ T v D (W ω) (S - algebraMap _ _ ω) ∧ ∀ ω', ω' ^ n = 1 → ∃ Φ ∈ LocalTowerAutomorphisms T v N, Φ '' LocalDiscRegularFunctions T (W ω) = LocalDiscRegularFunctions T (W ω') ∧ ∃ g : padicAbsGaloisGroup p, ∀ c, Φ (algebraMap _ _ c) = algebraMap _ _ (g c)) →
  Monotone 𝓖 → E ∈ 𝓖 0 → (∀ k a, (cj T₀ ^ a) (w k) ∈ 𝓖 k) → (∀ γ ∉ H, τ γ = 1 → ∃ k, ∃ G ∈ 𝓖 k, ∃ a ∈ H.toSubgroup.normalCore, LocalSubgroupMapCondition (H.toSubgroup ⊓ CyclicTowerLevel₂ τ k) G ∧ τ a = 1 ∧ G (γ * a * γ⁻¹) ≠ G a) →
  (∀ O ≤ H, Y.nn O.toSubgroup * p ^ C = n * p ^ A * O.toSubgroup.index) → ∃ b, ∃ G ∈ 𝓖 b, ∃ l : ↥(H.toSubgroup ⊓ CyclicTowerLevel₂ τ b) →* Multiplicative ℤ_[p], (∀ d, (l d).toAdd = G d) ∧
    HasLocalZeroOrbit T v D ζ l N B fun x y => ∃ G ∈ 𝓖 b, LocalSubgroupMapCondition (H.toSubgroup ⊓ CyclicTowerLevel₂ τ b) G ∧ G x ≠ G y
def OfV : Prop := (R1 → R2 → (T.R.NonPowerTermRamifies → T.R.NP → TwoTowerAuxiliaryStatement) ∧ (R.LoneTermRamifies → C2)) ∧ (AllLocalLayersSmooth → LocalKummerFormExists → LocalDiscPointsLemma → LocalPoleRemovalLemma → LocalKummerRootsExist → LocalDiscEquivariance → T.L.C2 → C3 → D1 ∧ HyperellipticLevelParameterLemma ∧ D8 ∧ (D2 → D5) ∧ (TwoTowerAuxiliaryStatement → C2 → LocalDiscAuxiliaryStatement → HyperellipticLevelParameterLemma → D5 → D6 → C7 → D8 → CharacterReadAtRoot₂ → LocalSheetsToOrbit → HyperellipticCoreLemma))
end ProPGrothendieck.CurveTowers.V.L
