import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part06

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.R AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative Polynomial
open ProPGrothendieck.CurveTowers.C (LocalFieldPairCondition)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] {Y : Su p} (T : BranchedGaloisCover (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ) (D : Derivation (Qb p) T.KK T.KK) (x : T.KK) (ζ : ℕ → Qb p) (τ : Y.Q →* Multiplicative ℤ_[p]) (T₀ : Y.Q)
def IsNormCompatibleOverLayer (U : OpenSubgroup Y.Q) (m : T.KK) (e : ∀ k, ↥(OrdinaryCyclicTowerLevel τ k ⊓ U.toSubgroup) →* Multiplicative ℤ_[p]) : Prop := DistinguishedElements T v ⊆ U ∧ v m = 1 ∧ (∃ y, y ^ p ∈ fx (Qb p) T.af U ∧ m = p * D y / y) ∧ IsLeadApproximation T v D ζ (e 0) m 1 ∧ ∀ k, Continuous (e k) ∧
  ∀ (d : ↥(OrdinaryCyclicTowerLevel τ k ⊓ U.toSubgroup)) (d' : Fin p → ↥(OrdinaryCyclicTowerLevel τ (k + 1) ⊓ U.toSubgroup)), (∀ i, (d' i).1 = (T₀ ^ (i * p ^ k))⁻¹ * d * T₀ ^ (i * p ^ k)) → e k d = ∏ i, e (k + 1) (d' i)
def IsPowerDifferenceModP {U : Subgroup Y.Q} {b : ℕ} (a : ℕ) (e : ↥(OrdinaryCyclicTowerLevel τ b ⊓ U) →* Multiplicative ℤ_[p]) (w : OrdinaryCyclicTowerLevel τ b →* Multiplicative ℤ_[p]) : Prop := Continuous w ∧ ∀ (d : OrdinaryCyclicTowerLevel τ b) (d₁ d₂ : ↥(OrdinaryCyclicTowerLevel τ b ⊓ U)), d₁.1 = d → d₂.1 = (T₀ ^ a)⁻¹ * d * T₀ ^ a →
  (p : ℤ_[p]) ∣ (w d).toAdd - ((e d₂).toAdd - (e d₁).toAdd)
variable (W : ValuationSubring T.KK) (s : T.KK)
def IsFormNearUnitMulPolynomial {O : Subgroup Y.Q} (l : O →* Multiplicative ℤ_[p]) (j b : ℕ) (u U : T.KK) (f : (Qb p)[X]) (μ ν η : ℝ) : Prop := ∃ r > 0, ∀ a z ρ, IsOrdinaryFormApproximation T v D x ζ W s l a r → IsOrdinaryPointOver T v x W z → IsOrdinaryCoordinateRoot T (b - j) u z ρ →
  (ValuationAtLeast₂ ρ μ → ∃ c : ℂ_[p], ‖c‖ = 1 ∧ ‖z (a * D s / (p ^ b * D U / U)) - c * f.eval ρ‖ ≤ (p : ℝ) ^ (-η)) ∧ (¬ ValuationAtLeast₂ ρ μ → (p : ℝ) ^ (-ν) < ‖z (a * D s / (p ^ b * D U / U))‖)
def HasLeadWithOneZero (m : T.KK) (n A C : ℕ) {H : Subgroup Y.Q} (e : H →* Multiplicative ℤ_[p]) : Prop := Odd n ∧ ¬ p ∣ n ∧ ∃ ξ, ∃ h ∈ ModelLocalRing (fx (Qb p) T.af ⊤) x W, IsLeadApproximation T v D ζ e ξ 1 ∧ W.valuation h = W.valuation s ^ (n * p ^ A) ∧ v ((ξ / m) ^ p ^ C - h) < 1
def Tm (N : Subfield T.KK) (n : ℕ) : Prop := ∃ Φ ∈ OrdinaryTowerAutomorphisms T v N, KeepsOrdinaryDiscAndPoints T v x W Φ ∧ Φ s = s ∧ ∃ g : padicAbsGaloisGroup p, (∀ c, Φ (algebraMap _ _ c) = algebraMap _ _ (g c)) ∧ OrdinaryAutomorphismCondition T v Φ ∧
  ∀ (c : ℂ_[p]) (i k : ℕ), ‖c‖ ^ (n * p ^ k * (p - 1)) = ((p : ℝ) ^ p ^ i)⁻¹ → ∃ ω : ℂ_[p], IsPrimitiveRoot ω n ∧ ‖g • c / c - ω‖ < 1
def ClassesDetectConjugation : Prop := ∀ (H : OpenSubgroup Y.Q) γ, τ γ = 1 → γ ∉ H → ∃ k E, ∃ a ∈ DistinguishedElements T v, OrdinarySubgroupMapCondition (H.toSubgroup ⊓ OrdinaryCyclicTowerLevel τ k) E ∧ τ a = 1 ∧ a ∈ H.toSubgroup.normalCore ∧ E (γ * a * γ⁻¹) ≠ E a
end
def D2 : Prop := ForAllCoversWithCharacter fun p _ _ T v D _ ζ τ T₀ m => ∀ (u : ℕ → T.KK) b U m' e (φ : ℕ → T.KK) n, b ≠ 0 → (∀ k, Km T ζ (τ.comp (⊤ : Subgroup _).subtype) k (u k) ∧ v (u k) = 1) → IsNormCompatibleOverLayer T v D ζ τ T₀ U m' e →
  (∀ k ≠ 0, φ k ∈ fx (Qb p) T.af (OrdinaryCyclicTowerLevel τ k ⊓ U) ∧ IsLeadApproximation T v D ζ (e k) (φ k * D (u k) / u k) 1) → v ((th T D (u b))^[n] (φ b) ^ p ^ b - (fun a => D a / m)^[n] (m' / m)) < 1 ∧
    ∀ j ≤ b, j ≠ 0 → v ((th T D (u b))^[n] (φ b) ^ p ^ (b - j) - (th T D (u j))^[n] (φ j)) ≤ ‖ζ 1 - 1‖
def D5 : Prop := ForAllOrdinaryCyclicData fun p _ Y T v D x ζ τ T₀ m W s => ∀ V m' e (H : OpenSubgroup Y.Q) (e₀ : H.toSubgroup →* Multiplicative ℤ_[p]) n A C j u ϱ, IsNormCompatibleOverLayer T v D ζ τ T₀ V m' e → W.valuation (D (m' / m) / m) = 1 → W.valuation (D (D (m' / m) / m) / m) = 1 →
  HasLeadWithOneZero T v D x ζ W s m n A C e₀ → IsOrdinaryLevelParameter T x ζ τ W j u → ϱ ^ n = ζ j - 1 → ∃ K₀ : IntermediateField ℚ_[p] (Qb p), FiniteDimensional ℚ_[p] K₀ ∧ ∃ δ > (0 : ℝ), ∀ K₁ ≥ K₀,
    ∀ K ε ϖ i b U β w (l : ↥(H.toSubgroup ⊓ OrdinaryCyclicTowerLevel τ b) →* Multiplicative ℤ_[p]) (ν : ℝ), j + i + C < b → LocalFieldPairCondition K₁ K ε (b - j) ϖ → IsOrdinaryLevelParameter T x ζ τ W b U → ‖β ^ p ^ (b - j) - ϱ‖ ≤ (p : ℝ)⁻¹ → ν = p ^ (i + 1) / (p - 1) → ν / p ^ b ≤ δ →
      IsPowerDifferenceModP τ T₀ (p ^ i) (e b) w → (∀ d (d₀ : H.toSubgroup) (d₁ : OrdinaryCyclicTowerLevel τ b), d₀.1 = d.1 → d₁.1 = d.1 → l d = e₀ d₀ * w d₁ ^ p ^ b) → ∃ Ψ : (Qb p)[X],
        (∀ k, Ψ.coeff k ∈ K ∧ ∃ t, PadicElementCondition t ∧ ValuationAtLeast₂ (Ψ.coeff k - t) (1 / (ε * p ^ (b - j)))) ∧ ‖Ψ.coeff 0‖ = 1 ∧ ‖Ψ.coeff 1‖ = 1 ∧ IsFormNearUnitMulPolynomial T v D x ζ W s l j b u U ((X ^ p ^ (b + A - C)) ^ n + (Polynomial.C (β ^ p ^ i) * Ψ) ^ n)
          (ν / p ^ b / n / p ^ (b + A - C)) (ν / p ^ b) (min δ ((ν + min ν ((p ^ j - p) / (p - 1))) / p ^ b))
def D6 : Prop := ForAllOrdinaryCyclicData fun p _ Y T v D x ζ τ _ _ W s => ∀ N (P O : OpenSubgroup Y.Q) (l : O.toSubgroup →* Multiplicative ℤ_[p]) (j b c k n m d E : ℕ) u U r K ϖ β Ψ (R : Qb p → _) (a : _ → _ → Prop), Continuous l → P.toSubgroup ⊓ OrdinaryCyclicTowerLevel τ b ≤ O → j ≤ b →
  IsOrdinaryLevelParameter T x ζ τ W j u → IsOrdinaryLevelParameter T x ζ τ W b U → HasOrdinarySheetsOfRadius T v D x τ W N P b U (n / p ^ b) r → Ba K E ϖ → Odd k → ¬ p ∣ k → (∀ ω, ω ^ k = 1 → IsModelPolynomialWithSmallRoots K E c m d β X (C ω * Ψ) (R ω)) → (m / E : ℝ) * p ^ b / (p ^ c - 1) < n → (n + 3) * p < p ^ j →
  IsFormNearUnitMulPolynomial T v D x ζ W s l j b u U ((X ^ p ^ c) ^ k + (C β * Ψ) ^ k) (m / E / p ^ c) (k * m / E) (k * m / E + (n + 3) / p ^ b) → a = OrdinaryPointValueCondition T v x W (b - j) u ((n + 1) / p ^ b) →
  (∀ z, IsOrdinaryPointOver T v x W z → IsOrdinarySimpleZero T v D x ζ W s l z → ∃ ω, ω ^ k = 1 ∧ ∃ w ∈ R ω, a z w) ∧ ∀ ω, ω ^ k = 1 → ∀ w ∈ R ω, (∃ z, a z w) ∧ ∀ z, a z w → (∀ w' ∈ R ω, a z w' → w' = w) ∧
    (∀ z', a z' w → ∃ κ ∈ OrdinaryLevelSet T v τ b, r z' (z ∘ T.af κ)) ∧ ∃ z', r z z' ∧ a z' w ∧ IsOrdinarySimpleZero T v D x ζ W s l z' ∧ ∀ z'', r z z'' → IsOrdinarySimpleZero T v D x ζ W s l z'' → z'' U = z' U
def D8 : Prop := ForAllOrdinaryCyclicData fun p _ Y T v D x ζ τ T₀ m W _ => ∀ k j V m' e w (E : Y.Q → ℤ_[p]) u, 2 ≤ k → k + 3 ≤ j → IsNormCompatibleOverLayer T v D ζ τ T₀ V m' e → IsPowerDifferenceModP τ T₀ 1 (e k) w → (∀ d : OrdinaryCyclicTowerLevel τ k, E d = (w d).toAdd) → W.valuation (D (m' / m) / m) = 1 →
  IsOrdinaryLevelParameter T x ζ τ W j u → ∃ y g a, IsOrdinaryArtinSchreierCovering T v x ζ τ W j u (fun d => (E d).appr 1) y g a (a 1) ∧ ‖a 1‖ ≤ (p : ℝ) ^ ((p : ℝ) ^ (k + 1) / p ^ j)
def ConjugationAuxStatement : Prop := AW fun p _ _ T v D x _ _ => ∀ N W s, IsModelSubfield T N → IsOrdinaryFrame T v D x ⊤ → IsUnbranchedDiscParameter T v x W s → ∃ e ≠ 0, ∀ n, n.Coprime (p * e) → Tm T v x W s N n
def MarkedCoreLemma : Prop := ForAllOrdinaryCyclicData fun p _ Y T v D x ζ τ T₀ m W s => ∀ N V m' e (H : OpenSubgroup Y.Q) (e₀ : H.toSubgroup →* Multiplicative ℤ_[p]) n A C, IsModelSubfield T N → IsNormCompatibleOverLayer T v D ζ τ T₀ V m' e → (∀ a, ∀ b ≠ 0, ∃ w, IsPowerDifferenceModP τ T₀ a (e b) w) →
  W.valuation (D (m' / m) / m) = 1 → W.valuation (D (D (m' / m) / m) / m) = 1 → HasLeadWithOneZero T v D x ζ W s m n A C e₀ → Tm T v x W s N n → ClassesDetectConjugation T v τ → (∀ q, ∃ o ∈ H.toSubgroup ⊓ τ.ker, o⁻¹ * q ∈ DistinguishedElements T v) →
  (∀ O ≤ H, Y.nn O.toSubgroup * p ^ C = n * p ^ A * O.toSubgroup.index) → ∃ O ≤ H, ∃ l : O.toSubgroup →* Multiplicative ℤ_[p], HasOrdinaryZeroOrbit T v D x ζ l N fun a b => ∃ e : O.toSubgroup →* Multiplicative ℤ_[p], Continuous e ∧ e a ≠ e b
def CharacterBallWithTails : Prop := AW fun p _ _ T v D x ζ O => ∀ N (l : O →* Multiplicative ℤ_[p]) (c : Finset O), (HasOrdinaryZeroOrbit T v D x ζ l N fun a b => ∃ e : O →* Multiplicative ℤ_[p], Continuous e ∧ e a ≠ e b) →
  (∀ a ∈ c, ∃ e : O →* Multiplicative ℤ_[p], Continuous e ∧ e a ≠ 1) → ContainsCharacterBall p fun ψ => CoverCharacterCondition T N O ψ ∧ ∀ a ∈ c, ψ a ≠ 1
def OfD : Prop := (C4 → ConjugationAuxStatement) ∧ (OrdinaryDiscAuxiliaryLemma → OrdinaryTailsAtZeros → CharacterBallWithTails) ∧ (LayersAreSmooth → OrdinaryKummerFormExists → OrdinaryDiscs → OrdinaryDiscPointsLemma → SheetsOfOneRadius → RemovalOfPoles → OrdinaryKummerRootsExist → OrdinaryDiscEquivariance → C2 → D2 ∧ (C3 → D6 ∧ (D2 → D5 ∧ D8) ∧ (OrdinaryDiscAuxStatement → C4 → D5 → D6 → C7 → D8 → OrdinaryCharacterAtRoot → OrdinarySheetsToOrbit → MarkedCoreLemma)))
end ProPGrothendieck.CurveTowers.A.P
