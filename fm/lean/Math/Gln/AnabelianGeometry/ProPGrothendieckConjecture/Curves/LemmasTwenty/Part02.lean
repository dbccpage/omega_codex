import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part07

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.L
open Filter IntermediateField ProPGrothendieck.CurveTowers.R AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative Polynomial
open ProPGrothendieck.CurveTowers.C (LocalFieldPairCondition)
open ProPGrothendieck.CurveTowers.T.R (NegativePowerCoeff HasInverseSquareLead)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] {Y : Su p} (T : LocalGaloisTower (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ) (D : Derivation (Qb p) T.KK T.KK) (ζ ϱ : ℕ → Qb p) (τ : Y.Q →* Multiplicative ℤ_[p]) (T₀ : Y.Q)
def cj : Module.End ℤ (Y.Q → ℤ_[p]) := LinearMap.funLeft ℤ ℤ_[p] fun d => T₀⁻¹ * d * T₀
def IsFormNearOnSubgroup₂ (O : Subgroup Y.Q) (E : Y.Q → ℤ_[p]) (ξ : T.KK) (r : ℝ) : Prop := ∃ e : O →* Multiplicative ℤ_[p], (∀ d, (e d).toAdd = E d) ∧ IsLocalLeadApproximation T v D ζ e ξ r
def IsNormCompatibleFamily (e : ℕ → Y.Q → ℤ_[p]) : Prop := ∀ k, LocalSubgroupMapCondition (CyclicTowerLevel₂ τ k) (e k) ∧ ∀ d ∈ CyclicTowerLevel₂ τ (k + 1), e k d = ∑ i ∈ Finset.range p, (cj T₀ ^ (i * p ^ k)) (e (k + 1)) d
def IsCircleCoordinate (S : T.KK) (e w : ℕ → Y.Q → ℤ_[p]) : Prop := ‖ϱ 0‖ < 1 ∧ S ∈ fx (Qb p) T.af ⊤ ∧ v S = 1 ∧ (∀ k, ∃ y, Km T ζ (τ.comp (⊤ : Subgroup _).subtype) k y ∧ v (y ^ p ^ k - 1 - ϱ 0 • S) < ‖ϱ 0‖) ∧ IsNormCompatibleFamily τ T₀ e ∧
  IsFormNearOnSubgroup₂ T v D ζ (CyclicTowerLevel₂ τ 0) (e 0) (D S / S) 1 ∧ ∀ k, LocalSubgroupMapCondition (CyclicTowerLevel₂ τ k) (w k) ∧ ∀ d ∈ CyclicTowerLevel₂ τ k, (p : ℤ_[p]) ∣ w k d - (cj T₀ - 1) (e k) d
def HasLeadWithZeros (S : T.KK) (c : Qb p) (n A C : ℕ) (H : Subgroup Y.Q) (E : Y.Q → ℤ_[p]) : Prop := ¬ p ∣ n ∧ ‖c‖ ≤ 1 ∧ (p : ℝ)⁻¹ ≤ ‖c‖ ^ 8 ∧ ∃ (ξ : T.KK) (g : ℕ), IsFormNearOnSubgroup₂ T v D ζ H E (c • ξ * D S) ‖c‖ ∧ v (ξ ^ p ^ C * S ^ g - (S ^ n - 1) ^ p ^ A) < 1
variable (W : ResidueDisc₂ T.KK) (s : T.KK)
def IsCircleLevelParameter (k : ℕ) (u : T.KK) : Prop := IsLocalLevelParameter T ζ ϱ τ W k u ∧ v ((u - 1) ^ p ^ k - s) < 1
def IsFormNearScaledPolynomial {O : Subgroup Y.Q} (l : O →* Multiplicative ℤ_[p]) (c : Qb p) (j b : ℕ) (u : T.KK) (f : (Qb p)[X]) (μ ν η : ℝ) : Prop := ∃ r > 0, ∀ a z ρ, IsLocalFormApproximation T v D ζ W s l a r → IsPointOverUnramifiedTower T v W z → IsLocalCoordinateRoot T (b - j) u z ρ →
  (ValuationAtLeast₂ ρ μ → ∃ ε : ℂ_[p], ‖ε‖ = 1 ∧ ‖z a / c - ε * f.eval ρ‖ ≤ (p : ℝ) ^ (-η)) ∧ (¬ ValuationAtLeast₂ ρ μ → (p : ℝ) ^ (-ν) < ‖z a / c‖)
def CircleFieldAndGroup (N : Subgroup (RingAut T.KK)) (𝓦 : Set (ResidueDisc₂ T.KK)) : Prop := ∀ (B : Finset T.KK) (K₀ : IntermediateField ℚ_[p] (Qb p)), FiniteDimensional ℚ_[p] K₀ →
  ∃ K₁ ≥ K₀, ∃ e, ∀ n, ∃ (K : IntermediateField ℚ_[p] (Qb p)) (ϖ : _) (Z : Subgroup (RingAut T.KK)) (r : Z →* (Qb p ≃ₐ[K] Qb p)), LocalFieldPairCondition K₁ K e n ϖ ∧ GaloisSubgroupCondition K r.range ∧ ∀ σ : Z, σ.1 ∈ LocalTowerAutomorphisms T v N ∧ LocalAutomorphismCondition T v σ ∧ (∀ a ∈ B, σ.1 a = a) ∧
    (∀ W ∈ 𝓦, KeepsLocalDiscAndPoints T v W σ) ∧ ∀ c, σ.1 (algebraMap _ _ c) = algebraMap _ _ (r σ c)
end
def D2 : Prop := ForAllCyclicTowers fun p _ _ T v D ζ ϱ τ T₀ m => ∀ (u φ : ℕ → T.KK) b m' e n, b ≠ 0 → IsNormCompatibleFamily τ T₀ e → m' ∈ fx (Qb p) T.af ⊤ → IsFormNearOnSubgroup₂ T v D ζ (CyclicTowerLevel₂ τ 0) (e 0) m' 1 → (∀ k ≠ 0, Km T ζ (τ.comp (⊤ : Subgroup _).subtype) k (1 + ϱ k • (u k - 1)) ∧ v (u k) ≤ 1 ∧
  v (1 + ϱ k • (u k - 1)) = 1 ∧ φ k ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ k) ∧ IsFormNearOnSubgroup₂ T v D ζ (CyclicTowerLevel₂ τ k) (e k) (φ k * D (u k) / (1 + ϱ k • (u k - 1))) 1) → v (φ b) ≤ 1 ∧ v ((dh T D (ϱ b) (u b))^[n] (φ b) ^ p ^ b - (fun a => D a / m)^[n] (m' / m)) < 1 ∧
    ∀ j ≤ b, j ≠ 0 → v ((dh T D (ϱ b) (u b))^[n] (φ b) ^ p ^ (b - j) - (dh T D (ϱ j) (u j))^[n] (φ j)) ^ p ≤ (p : ℝ)⁻¹
def ForAllCyclicTowersWithFamily (R : ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : LocalGaloisTower (Qb p) Y.Q), AbsoluteValue T.KK ℝ → Derivation (Qb p) T.KK T.KK → (_ _ : ℕ → Qb p) → (Y.Q →* Multiplicative ℤ_[p]) → Y.Q → T.KK → (ℕ → Y.Q → ℤ_[p]) → Prop) : Prop :=
  ForAllCyclicTowers fun p _ Y T v D ζ ϱ τ T₀ m => ∀ S e w, m = D S → IsCircleCoordinate T v D ζ ϱ τ T₀ S e w → R p Y T v D ζ ϱ τ T₀ S w
def GenusOneLevelParameterLemma : Prop := ForAllCyclicTowersWithFamily fun p _ _ T v D ζ ϱ τ _ S _ => ∀ W (ω : Qb p), IsUnbranchedDiscParameter₂ T v D W (S - algebraMap _ _ ω) → ∀ k ≠ 0, ∃ u, IsCircleLevelParameter T v ζ ϱ τ W (S - algebraMap _ _ ω) k u
def D5 : Prop := ForAllCyclicTowersWithFamily fun p _ Y T v D ζ ϱ τ T₀ S w => ∀ W (ω c : Qb p) s (H : OpenSubgroup Y.Q) E (n A C j : ℕ) u, s = S - algebraMap _ _ ω → IsUnbranchedDiscParameter₂ T v D W s → ω ^ n = 1 → HasLeadWithZeros T v D ζ S c n A C H E → IsCircleLevelParameter T v ζ ϱ τ W s j u →
  ∃ K₀ : IntermediateField ℚ_[p] (Qb p), FiniteDimensional ℚ_[p] K₀ ∧ ∃ δ > (0 : ℝ), ∀ K₁ ≥ K₀, ∀ (i d h J k : ℕ) (ν : ℝ) (P : ℤ[X]), d ≠ 0 → k + 3 + 4 * d < p ^ i → (k + 3) * p ^ 2 < p ^ j → J ≡ 1 [MOD p - 1] → h ≠ 0 →
    P * (X - 1) = (X ^ p ^ i - 1) ^ ((p - 1) * d) → HasValuationEq ((ζ h - 1) ^ J * ϱ 0 / ((p : Qb p) * c)) ν → 0 < ν → ν ≤ δ → ∀ᶠ b in atTop, ∀ K ε (ϖ β₁ ϱ₁ ω₁ β : Qb p) (μ : ℝ) (l : ↥(H.toSubgroup ⊓ CyclicTowerLevel₂ τ b) →* Multiplicative ℤ_[p]),
      LocalFieldPairCondition K₁ K ε (b - j) ϖ → ‖β₁ ^ p ^ (b - j) - (ζ j - 1)‖ ≤ (p : ℝ)⁻¹ → ‖ϱ₁ ^ p ^ (b - j) - ϱ j‖ ≤ (p : ℝ)⁻¹ → PadicElementCondition ω₁ → ω₁ ^ p ^ b = ω → β = β₁ ^ (J * p ^ (b - h) + (p - 1) * d * p ^ i) * ϱ 0 / ((p : Qb p) * c * ϱ₁ ^ 2) → HasValuationEq β μ →
      (∀ x, (l x).toAdd = E x + p ^ (b - 1) * aeval (cj T₀) ((X ^ p ^ (b - h) - 1) ^ J * P) (w b) x) → ∃ (Ψ : (Qb p)[X]) (t : Qb p), t ≠ 0 ∧ PadicElementCondition t ∧ (∀ m, Ψ.coeff m ∈ K ∧ ‖Ψ.coeff m‖ ≤ 1 ∧
        (m * (μ / p ^ (b + A - C)) ≤ 1 → ValuationAtLeast₂ (Ψ.coeff m - t * NegativePowerCoeff ω₁ 2 m) (1 / (ε * p ^ (b - j))))) ∧ IsFormNearScaledPolynomial T v D ζ W s l c j b u (X ^ p ^ (b + A - C) + Polynomial.C β * Ψ) (μ / p ^ (b + A - C)) μ (μ + (k + 3) / p ^ b)
def D6 : Prop := ForAllLocalCyclicData fun p _ Y T v D ζ ϱ τ _ _ W s => ∀ N (P O : OpenSubgroup Y.Q) (l : O.toSubgroup →* Multiplicative ℤ_[p]) (j b c n m d E : ℕ) u U r K ϖ β c₀ Ψ R (a : _ → _ → Prop), Continuous l → P.toSubgroup ⊓ CyclicTowerLevel₂ τ b ≤ O → j ≤ b → c₀ ≠ 0 →
  IsLocalLevelParameter T ζ ϱ τ W j u → IsLocalLevelParameter T ζ ϱ τ W b U → HasLocalSheetsOfRadius T v D τ W N P b U (n / p ^ b) r → Ba K E ϖ → IsModelPolynomialWithSmallRoots K E c m d β X Ψ R → (m / E : ℝ) * p ^ b / (p ^ c - 1) < n → (n + 3) * p ^ 2 < p ^ j →
  IsFormNearScaledPolynomial T v D ζ W s l c₀ j b u (X ^ p ^ c + C β * Ψ) (m / E / p ^ c) (m / E) (m / E + (n + 3) / p ^ b) → a = PointNearnessCondition T v W (b - j) u ((n + 1) / p ^ b) → (∀ z, IsPointOverUnramifiedTower T v W z → IsLocalSimpleZero T v D ζ W s l z → ∃ w ∈ R, a z w) ∧ ∀ w ∈ R, (∃ z, a z w) ∧ ∀ z, a z w →
    (∀ w' ∈ R, a z w' → w' = w) ∧ (∀ z', a z' w → ∃ κ ∈ LocalLevelSet T v τ b, r z' (z ∘ T.af κ)) ∧ ∃ z', r z z' ∧ a z' w ∧ IsLocalSimpleZero T v D ζ W s l z' ∧ ∀ z'', r z z'' → IsLocalSimpleZero T v D ζ W s l z'' → z'' U = z' U
def D8 : Prop := ForAllCyclicTowersWithFamily fun p _ _ T v D ζ ϱ τ T₀ S w => ∀ k j n, 2 ≤ k → k + 3 ≤ j → n ≤ 1 → ∃ c : Qb p, ‖c‖ ≤ (p : ℝ) ^ ((p : ℝ) ^ (k + 1) / p ^ j) ∧ ∀ W (ω : Qb p) s u, s = S - algebraMap _ _ (ω ^ p ^ j) → ‖ω‖ = 1 → IsUnbranchedDiscParameter₂ T v D W s → IsCircleLevelParameter T v ζ ϱ τ W s j u →
  ∃ y g a, IsLocalArtinSchreierCovering T v ζ τ W j u (fun d => (((cj T₀ - 1) ^ n) (w k) d).appr 1) y g a c ∧ ∀ i : ℕ, ‖(i + 1) * a (i + 1) / c - NegativePowerCoeff ω (n + 2) i‖ < 1
def GenusOneCoreLemma : Prop := ForAllCyclicTowersWithFamily fun p _ Y T v D ζ _ τ T₀ S w => ∀ N (B : Set T.KK) (W : Qb p → ResidueDisc₂ T.KK) c (H : OpenSubgroup Y.Q) E n A C (𝓖 : ℕ → AddSubgroup (Y.Q → ℤ_[p])), HasLeadWithZeros T v D ζ S c n A C H E → CircleFieldAndGroup T v N (W '' {ω | ω ^ n = 1}) →
  (∀ ω, ω ^ n = 1 → S - algebraMap _ _ ω ∈ B ∧ IsUnbranchedDiscParameter₂ T v D (W ω) (S - algebraMap _ _ ω) ∧ ∀ ω', ω' ^ n = 1 → ∃ Φ ∈ LocalTowerAutomorphisms T v N, Φ '' LocalDiscRegularFunctions T (W ω) = LocalDiscRegularFunctions T (W ω') ∧ ∃ g : padicAbsGaloisGroup p, ∀ c, Φ (algebraMap _ _ c) = algebraMap _ _ (g c)) →
  Monotone 𝓖 → E ∈ 𝓖 0 → (∀ k a, (cj T₀ ^ a) (w k) ∈ 𝓖 k) → (∀ γ ∉ H, τ γ = 1 → ∃ k, ∃ G ∈ 𝓖 k, ∃ a ∈ H.toSubgroup.normalCore, LocalSubgroupMapCondition (H.toSubgroup ⊓ CyclicTowerLevel₂ τ k) G ∧ τ a = 1 ∧ G (γ * a * γ⁻¹) ≠ G a) →
  (∀ O ≤ H, Y.nn O.toSubgroup * p ^ C = n * p ^ A * O.toSubgroup.index) → ∃ b, ∃ G ∈ 𝓖 b, ∃ l : ↥(H.toSubgroup ⊓ CyclicTowerLevel₂ τ b) →* Multiplicative ℤ_[p], (∀ d, (l d).toAdd = G d) ∧
    HasLocalZeroOrbit T v D ζ l N B fun x y => ∃ G ∈ 𝓖 b, LocalSubgroupMapCondition (H.toSubgroup ⊓ CyclicTowerLevel₂ τ b) G ∧ G x ≠ G y
def OfC : Prop := AllLocalLayersSmooth → LocalKummerFormExists → LocalDiscPointsLemma → LocalSheetsOfOneRadius → LocalPoleRemovalLemma → LocalKummerRootsExist → LocalDiscEquivariance → C2 → D2 ∧ (C3 → GenusOneLevelParameterLemma ∧ D6 ∧ (D2 → D5 ∧ D8) ∧ (T.R.NonPowerAuxiliaryStatement → T.R.C2 → LocalDiscAuxiliaryStatement → GenusOneLevelParameterLemma → D5 → D6 → C7 → D8 → CharacterReadAtRoot₂ → LocalSheetsToOrbit → GenusOneCoreLemma))
end ProPGrothendieck.CurveTowers.T.L
