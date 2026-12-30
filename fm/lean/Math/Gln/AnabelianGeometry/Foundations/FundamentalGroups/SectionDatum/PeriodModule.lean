import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.Tripod
noncomputable section
open Classical Matrix Filter IntermediateField
namespace PadicSections.G.SectionDatumSenTheory
open PadicSections.G.HR
section D
variable {l : ℕ} [Fact l.Prime] (E : PruferCharEmbedding l)
structure PeriodModuleDatum (ψ : Au l → PruferNode l 2 → ℂ_[l]) (p : PruferNode l 2 → ℂ_[l]) : Prop where
  isR : ∀ σ, Iso σ → IsIwasawaFunction₂ E (ψ σ) ∧ ψ σ 0 = 1 ∧ (∀ x, ψ σ x * σ (p x) = p x) ∧
    ∀ τ, Iso τ → ∀ x, ψ (σ * τ) x = ψ σ x * σ (ψ τ x)
  val : ∀ x, (1 ≤ sm x → p x = 0) ∧ (x 0 = 0 ∨ x 1 = 0 → ‖p x‖ = 1)
  od : ∀ θ, HasGrowthOrder E (fr θ) (fun x : PruferNode l 1 => p ![x 0, θ]) ∧ HasGrowthOrder E (fr θ) fun x : PruferNode l 1 => p ![θ, x 0]
  du : ∃ N, Bd E 1 N ∧ (∀ θ, ‖N ![0, θ]‖ = ‖S E θ‖ ∧ ‖N ![θ, 0]‖ = ‖S E θ‖) ∧ ∀ σ, Iso σ → ∀ x, x 0 ≠ 0 → x 1 ≠ 0 →
    chi σ * ψ σ x * ψ σ (-x) * σ (N x / (S E (x 0) * S E (x 1))) = N x / (S E (x 0) * S E (x 1))
  dg : l ≠ 2 → ∀ β : PruferNode l 1 → ℂ_[l], Rts ![4⁻¹] β → HasGrowthOrder E (1 / 2) fun x => β x * p ![x 0, x 0]
def IsPolynomialRepresentation (h : ℝ) (f : PruferGroup l → ℂ_[l]) (P : ℕ → Polynomial ℂ_[l]) : Prop := ∃ K : ℝ, ∀ m : ℕ,
  (∀ i, ‖(P m).coeff i‖ ≤ K * (l : ℝ) ^ (h * m)) ∧ ∀ y, l ^ m • y = 0 → f y = (P m).eval (E.1 y)
def NormalizedNodePolynomial (u : PruferGroup l) (j : ℕ) : Polynomial ℂ_[l] :=
  ∏ a ∈ Finset.Icc 1 j, Polynomial.C (1 - E.1 (-(a • u)))⁻¹ * (Polynomial.X - Polynomial.C (E.1 (-(a • u))))
variable {E}
def IsNormalizedPeriodFamily {e : PruferGroup l → Qb} (X : F3 E e) (ι : Qb →+* ℂ_[l]) (ψ : Au l → PruferNode l 2 → ℂ_[l]) : Prop :=
  ∀ φ g σ U κ, X.Adm φ g σ → (∀ c, ι (g c) = σ (ι c)) → X.Act φ σ U → IsKummerCharacter₄ e X.ρ φ κ → ∀ x, ψ σ x = U x 0 0 * E.1 (κ x)
variable {F : Type} [Field F] {n r s : ℕ} {a : Fin n → Option F} {e : PruferGroup l → F} {q : Fin r → MarkedLineTower l a} {b : Fin s → Fin r}
def IsDerivationInT (D : MarkedLineTower l a → MarkedLineTower l a) : Prop := (∀ y z, D (y + z) = D y + D z ∧ D (y * z) = y * D z + z * D y) ∧
  (∀ c, D (cM l a c) = 0) ∧ D (tM l a) = 1
def rs (ι : F →+* ℂ_[l]) (b : F) (ρ : ℝ) (μ : F →₀ F) : ℂ_[l] := μ.sum fun c v => if ‖ι (c - b)‖ < ρ then ι v else 0
variable (X : FoxCrossedHom E e q b) (ι : F →+* ℂ_[l])
def IsTowerDerivationSetting (_X : FoxCrossedHom E e q b) (ι : F →+* ℂ_[l]) (p u : Fin r → F) (D : MarkedLineTower l a → MarkedLineTower l a) : Prop := IsTowerOverLine e q b ∧
  (∀ y, ι (e y) = E.1 y) ∧ (∀ j, q j = cM l a (u j) * (tM l a - cM l a (p j))) ∧ IsDerivationInT D
def FixesLevel (m : ℕ) (g : MarkedLineGaloisGroup l a) : Prop := ∀ x, l ^ m • x = 0 → X.κ g x = 0
def HasOrdersDivisibleOffCusps (m k : ℕ) (h : MarkedLineTower l a) : Prop := h ≠ 0 ∧ (∀ g, FixesLevel X m g → g h = h) ∧ ∀ W : PuncturedLineTowerPlace l a,
  (∀ c, some c ∉ Set.range a → W.1.valuation (tM l a - cM l a c) < 1 →
    ∃ j : ℤ, W.1.valuation h = W.1.valuation (tM l a - cM l a c) ^ ((l : ℤ) ^ k * j)) ∧
  (tM l a ∉ W.1 → ∃ j : ℤ, W.1.valuation h ^ l ^ m = W.1.valuation (tM l a) ^ ((l : ℤ) ^ k * j))
def IsDlogEigenpartResidue (D : MarkedLineTower l a → MarkedLineTower l a) (m : ℕ) (h : MarkedLineTower l a) (x : PruferNode l r) (μ : F →₀ F) : Prop :=
  ∀ T : Finset (MarkedLineGaloisGroup l a), (∀ g, ∃! f, f ∈ T ∧ FixesLevel X m (f⁻¹ * g)) →
    ∑ f ∈ T, cM l a (e (-X.κ f x)) * f (D h / h) = X.ρ x * μ.sum fun c v => cM l a v / (tM l a - cM l a c)
def KummerCharacterEqFoxCoefficient (i : Fin s) (m k : ℕ) (h : MarkedLineTower l a) : Prop := ∃ (y : MarkedLineTower l a) (w : PruferGroup l), y ≠ 0 ∧ y ^ l ^ k = h ∧
  fr w * (l : ℝ) ^ (k + 1) = 1 ∧ ∀ g, FixesLevel X m g → ∃ j : ℤ, g y = cM l a (e (j • l • w)) * y ∧
    ‖(j : ℂ_[l]) - ((l : ℂ_[l]) ^ (r * m))⁻¹ * ∑ᶠ x ∈ {x : PruferNode l r | l ^ m • x = 0}, X.d g x i‖ ≤ ((l : ℝ) ^ k)⁻¹
def IsPeriodApproximation (D : MarkedLineTower l a → MarkedLineTower l a) (c : F) (δ η K : ℝ) (m₀ : ℕ) {r' : ℕ} (π : PruferNode l r' → PruferNode l r) (β : PruferNode l r' → ℂ_[l]) : Prop :=
  ∀ m ≥ m₀, ∃ K' : ℝ, ∀ k h, HasOrdersDivisibleOffCusps X m k h → ∃ V, Lam E m (K * (l : ℝ) ^ (η * m)) V ∧
    ∀ x μ, l ^ m • x = 0 → IsDlogEigenpartResidue X D m h (π x) μ → ‖β x * rs ι c δ μ - V x‖ ≤ K' / (l : ℝ) ^ k
def Sep (p : Fin r → F) (δ : ℝ) : Prop := 0 < δ ∧ ∀ i j, i ≠ j → δ ≤ ‖ι (p i - p j)‖
def IsLimitOfCuspResidues (p : Fin r → F) (D : MarkedLineTower l a → MarkedLineTower l a) (P : PruferNode l r → Matrix (Fin s) (Fin r) ℂ_[l]) : Prop :=
  ∀ δ, Sep ι p δ → ∀ m, ∃ K : ℝ, ∀ i c k h x μ, KummerCharacterEqFoxCoefficient X i m k h → l ^ m • x = 0 → IsDlogEigenpartResidue X D m h x μ →
    ‖P x i c - rs ι (p c) δ μ‖ ≤ K / (l : ℝ) ^ k
structure Per (p u : Fin r → F) (P : PruferNode l r → Matrix (Fin s) (Fin r) ℂ_[l]) : Prop where
  eqv : ∀ φ g σ U κ, X.Adm φ g σ → (∀ c, ι (g c) = σ (ι c)) → X.Act φ σ U → IsKummerCharacter₄ e X.ρ φ κ →
    ∀ x, E.1 (κ x) • (U x * (P x).map σ) = P x
  momentEqZero : ∀ x i (j : ℕ), j ≤ sm x → ∑ c, P x i c * ι (p c) ^ j = 0
  axs : ∀ x i c v, x c = 0 → (X.W c).1.valuation (X.ρ x - cM l a v) < 1 → ι v * P x i c = -X.d (X.γ c) x i
  od : ∀ i c θ β, Rts (fun j => if j = c then 1 else ι (u j * (p c - p j))) β →
    (HasGrowthOrder E (fr θ) fun x => β x * P (Function.update x c θ) i c) ∧ ∀ (δ : ℝ) (m₀ m : ℕ), 0 < δ →
      (∀ j, j ≠ c → δ ≤ ‖ι (p c - p j)‖) → l ^ m₀ • θ = 0 → m₀ ≤ m →
      Lam E m ((l : ℝ) ^ (m₀ + 3) / (δ * ‖ι (u c)‖) ^ fr θ * (l : ℝ) ^ (fr θ * m)) fun x => β x * P (Function.update x c θ) i c
def IsPolynomialLimitWithDerivative {M : Type} [Field M] [Algebra F M] (t : M) (D : Derivation F M M) (v : AbsoluteValue M ℝ) (y : M) : Prop :=
  ∀ ε > (0 : ℝ), ∃ P : Polynomial F, v (y - Polynomial.aeval t P) ≤ ε ∧ v (D y - Polynomial.aeval t P.derivative) ≤ ε
def IsIrrationalGaussNorm {M : Type} [Field M] [Algebra F M] (t : M) (b : F) (ρ : ℝ) (v : AbsoluteValue M ℝ) : Prop := IsNonarchimedean v ∧
  (∃ α : ℚ, ρ = (l : ℝ) ^ (α - √2)) ∧ ∀ c, v (algebraMap F M c) = ‖ι c‖ ∧ v (t - algebraMap F M c) = max ρ ‖ι (c - b)‖
end D
def TowerDerivationStatement : Prop := ∀ (l n : ℕ) [Fact l.Prime] (F : Type) [Field F] [CharZero F] (a : Fin n → Option F),
  (∃ D : MarkedLineTower l a → MarkedLineTower l a, IsDerivationInT D) ∧ ∀ D : MarkedLineTower l a → MarkedLineTower l a, IsDerivationInT D → ∀ (φ : MarkedLineTower l a ≃+* MarkedLineTower l a) (g : F ≃+* F), FixesLineCoordinate l a φ →
    (∀ c, φ (cM l a c) = cM l a (g c)) → ∀ z, φ (D z) = D (φ z)
def ExistsExtendedDerivation : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] [CharZero F] (t : M), IsAlgClosed F → Transcendental F t → Algebra.IsAlgebraic F⟮t⟯ M →
  ∀ (D : Derivation F M M) (W : ValuationSubring M) (s f : M) (a : ℤ) (b : ℕ), D t ≠ 0 → (∀ c, algebraMap F M c ∈ W) →
  s ≠ 0 → W.valuation s < 1 → W.valuation f ^ b = W.valuation s ^ a → f ≠ 0 →
  D s ≠ 0 ∧ W.valuation (b * (D f / f) / (D s / s) - a) < 1
def RationalFunctionQuotientStatement : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] [CharZero F] (t : M), IsAlgClosed F → Transcendental F t → ∀ R ∈ F⟮t⟯,
  ((∀ W : ValuationSubring M, (∀ c, algebraMap F M c ∈ W) → (t ∉ W → W.valuation R < 1) ∧
      ∀ c, W.valuation (t - algebraMap F M c) < 1 → W.valuation ((t - algebraMap F M c) ^ 2 * R) < 1) →
    ∃! μ : F →₀ F, R = μ.sum fun c v => algebraMap F M v / (t - algebraMap F M c)) ∧
  ∀ μ : F →₀ F, (R = μ.sum fun c v => algebraMap F M v / (t - algebraMap F M c)) →
    ∀ W : ValuationSubring M, (∀ c, algebraMap F M c ∈ W) →
      (∀ c, W.valuation (t - algebraMap F M c) < 1 → W.valuation ((t - algebraMap F M c) * R - algebraMap F M (μ c)) < 1) ∧
      ∀ (i : ℕ) (v : F), t ∉ W → W.valuation (t ^ (i + 1) * R - algebraMap F M v) < 1 → (μ.sum fun c w => w * c ^ i) = v
def GaussNormProlongation : Prop := ∀ (l : ℕ) [Fact l.Prime] (F M : Type) [Field F] [Field M] [Algebra F M] (ι : F →+* ℂ_[l]) (t : M) (b : F),
    IsAlgClosed F → Transcendental F t → Algebra.IsAlgebraic F⟮t⟯ M → ∀ α : ℚ, ∃ v, IsIrrationalGaussNorm ι t b ((l : ℝ) ^ (α - √2)) v
def GaussPointEmbeddingStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (F M : Type) [Field F] [Field M] [Algebra F M] (ι : F →+* ℂ_[l]) (t : M) (b : F),
    IsAlgClosed F → Transcendental F t → ∀ ρ v, IsIrrationalGaussNorm ι t b ρ v → ∀ (P : Polynomial F) (μ : F →₀ F),
  ‖rs ι b ρ μ‖ ≤ ρ * v (Polynomial.aeval t P + μ.sum fun c w => algebraMap F M w / (t - algebraMap F M c)) ∧
  ρ * v (Polynomial.aeval t P.derivative) ≤ v (Polynomial.aeval t P) ∧
  ∀ c, ‖ι (c - b)‖ < ρ → ρ * ‖ι (P.eval c - P.eval b)‖ ≤ v (Polynomial.aeval t P) * ‖ι (c - b)‖ ∧
    ‖ι (P.eval c)‖ ≤ v (Polynomial.aeval t P)
def GaussNormFirstEstimate : Prop := ∀ (l : ℕ) [Fact l.Prime] (F M : Type) [Field F] [Field M] [Algebra F M] (ι : F →+* ℂ_[l]) (t : M) (b : F),
    IsAlgClosed F → Transcendental F t → ∀ ρ v (D : Derivation F M M), IsIrrationalGaussNorm ι t b ρ v → D t = 1 →
  (∀ y z, IsPolynomialLimitWithDerivative t D v y → IsPolynomialLimitWithDerivative t D v z → IsPolynomialLimitWithDerivative t D v (y + z) ∧ IsPolynomialLimitWithDerivative t D v (y * z)) ∧
  ∀ (m : ℕ) (w : M) (A : Polynomial F), w ^ l ^ m = Polynomial.aeval t A → v (w ^ l ^ m - 1) ≤ ((l : ℝ) ^ (m + 2))⁻¹ →
    IsPolynomialLimitWithDerivative t D v w ∧ ∃ ζ : F, ζ ^ l ^ m = 1 ∧ v (w - algebraMap F M ζ) ≤ ((l : ℝ) ^ 2)⁻¹ ∧
      ∀ ε > (0 : ℝ), A.eval b = 1 → ∃ P : Polynomial F, P.eval b = ζ ∧ v (w - Polynomial.aeval t P) ≤ ε
def GaussNormSecondEstimate : Prop := ∀ (l : ℕ) [Fact l.Prime] (F M : Type) [Field F] [Field M] [Algebra F M] (ι : F →+* ℂ_[l]) (t : M) (b : F),
    IsAlgClosed F → Transcendental F t → ∀ ρ v (D : Derivation F M M), IsIrrationalGaussNorm ι t b ρ v → D t = 1 →
  ∀ (n : ℕ) (w : M) (u : F) (y : Fin n → M) (Q : Polynomial F), w ^ n = u • (t - algebraMap F M b) → u ≠ 0 → (∀ i, IsPolynomialLimitWithDerivative t D v (y i)) →
    ρ * ‖(n : ℂ_[l])‖ * v (D ((∑ i, y i * w ^ (i : ℕ)) / Polynomial.aeval t Q)) ≤ v ((∑ i, y i * w ^ (i : ℕ)) / Polynomial.aeval t Q)
def D3 : Prop := ∀ (l n r s : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (F : Type) [Field F] (a : Fin n → Option F) (e : PruferGroup l → F)
    (q : Fin r → MarkedLineTower l a) (b : Fin s → Fin r) (X : FoxCrossedHom E e q b) (ι : F →+* ℂ_[l]) (p u : Fin r → F) (D : MarkedLineTower l a → MarkedLineTower l a),
    IsTowerDerivationSetting X ι p u D → ∀ m k h, HasOrdersDivisibleOffCusps X m k h →
  (∃ R : PruferNode l r →₀ RatFunc F, h = (R.sum fun x c => algebraMap (RatFunc F) (MarkedLineTower l a) c * X.ρ x) ∧
    ∀ x ∈ R.support, ∀ g : MarkedLineGaloisGroup l a, g h = h → X.κ g x = 0) ∧ ∀ x, l ^ m • x = 0 →
  (∃! μ, IsDlogEigenpartResidue X D m h x μ) ∧ ∀ μ, IsDlogEigenpartResidue X D m h x μ →
    (∀ c, some c ∉ Set.range a → ‖ι (μ c)‖ * ∏ j, ‖ι (u j * (c - p j))‖ ^ fr (x j) ≤ ((l : ℝ) ^ k)⁻¹) ∧
    ∀ i : ℕ, i ≤ sm x → ‖ι (μ.sum fun c v => v * c ^ i)‖ * ∏ j, ‖ι (u j)‖ ^ fr (x j) ≤ (l : ℝ) ^ m / (l : ℝ) ^ k
def D4a : Prop := ∀ (l n r s : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (F : Type) [Field F] (a : Fin n → Option F) (e : PruferGroup l → F)
    (q : Fin r → MarkedLineTower l a) (b : Fin s → Fin r) (X : FoxCrossedHom E e q b) (ι : F →+* ℂ_[l]) (p u : Fin r → F) (D : MarkedLineTower l a → MarkedLineTower l a),
    IsTowerDerivationSetting X ι p u D → ∀ δ δ' c θ m₀ β, Sep ι p δ → 0 < δ' → (∀ j, j ≠ c → δ' ≤ ‖ι (p c - p j)‖) → l ^ m₀ • θ = 0 →
  Rts (fun j => if j = c then 1 else ι (u j * (p c - p j))) β →
  IsPeriodApproximation X ι D (p c) δ (fr θ) ((l : ℝ) ^ (m₀ + 3) / (δ' * ‖ι (u c)‖) ^ fr θ) m₀ (fun x => Function.update x c θ) β
def D4b : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (e : PruferGroup l → Qb) (ι : Qb →+* ℂ_[l]) (X : F3 E e) D,
  IsTowerDerivationSetting X ι ![0, 1] ![1, -1] D → l ≠ 2 → ∀ β : PruferNode l 1 → ℂ_[l], Rts ![4⁻¹] β → ∃ K, IsPeriodApproximation X ι D 1 1 (1 / 2) K 0 (fun x => ![x 0, x 0]) β
def D5 : Prop := ∀ (l n r s : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (F : Type) [Field F] (a : Fin n → Option F) (e : PruferGroup l → F)
    (q : Fin r → MarkedLineTower l a) (b : Fin s → Fin r) (X : FoxCrossedHom E e q b) (ι : F →+* ℂ_[l]) (p u : Fin r → F) (D : MarkedLineTower l a → MarkedLineTower l a),
    IsTowerDerivationSetting X ι p u D → ∀ i m k, (∃ h, KummerCharacterEqFoxCoefficient X i m k h) ∧ ∀ h, KummerCharacterEqFoxCoefficient X i m k h → HasOrdersDivisibleOffCusps X m k h ∧
  ∀ x μ c v, l ^ m • x = 0 → IsDlogEigenpartResidue X D m h x μ → x c = 0 → (X.W c).1.valuation (X.ρ x - cM l a v) < 1 →
    ‖ι (v * μ (p c)) + X.d (X.γ c) x i‖ ≤ (l : ℝ) ^ m / (l : ℝ) ^ k
def D6 : Prop := ∀ (l n r s : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (F : Type) [Field F] (a : Fin n → Option F) (e : PruferGroup l → F)
    (q : Fin r → MarkedLineTower l a) (b : Fin s → Fin r) (X : FoxCrossedHom E e q b) (ι : F →+* ℂ_[l]) (p u : Fin r → F) (D : MarkedLineTower l a → MarkedLineTower l a),
    IsTowerDerivationSetting X ι p u D → ∃ P, IsLimitOfCuspResidues X ι p D P
def D7 : Prop := ∀ (l n r s : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (F : Type) [Field F] (a : Fin n → Option F) (e : PruferGroup l → F)
    (q : Fin r → MarkedLineTower l a) (b : Fin s → Fin r) (X : FoxCrossedHom E e q b) (ι : F →+* ℂ_[l]) (p u : Fin r → F) (D : MarkedLineTower l a → MarkedLineTower l a),
    IsTowerDerivationSetting X ι p u D → ∀ P, IsLimitOfCuspResidues X ι p D P → Per X ι p u P
def ExistsTripodNormalizedCharacter : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (e : PruferGroup l → Qb) (ι : Qb →+* ℂ_[l]), (∀ y, ι (e y) = E.1 y) → ∀ X : F3 E e, (∃ ψ, IsNormalizedPeriodFamily X ι ψ) ∧
  (∀ σ, Iso σ → ∃ φ g, X.Adm φ g σ ∧ ∀ c, ι (g c) = σ (ι c)) ∧ ∀ ψ, IsNormalizedPeriodFamily X ι ψ → ∀ σ, Iso σ → IsIwasawaFunction₂ E (ψ σ) ∧ ψ σ 0 = 1 ∧
    ∀ τ, Iso τ → ∀ x, ψ (σ * τ) x = ψ σ x * σ (ψ τ x)
def TripodCharacterFirstProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (e : PruferGroup l → Qb) (ι : Qb →+* ℂ_[l]), (∀ y, ι (e y) = E.1 y) → ∀ (X : F3 E e) ψ, IsNormalizedPeriodFamily X ι ψ →
  ∃ N, Bd E 1 N ∧ (∀ θ, ‖N ![0, θ]‖ = ‖S E θ‖ ∧ ‖N ![θ, 0]‖ = ‖S E θ‖) ∧ ∀ σ, Iso σ → ∀ x, x 0 ≠ 0 → x 1 ≠ 0 →
    chi σ * ψ σ x * ψ σ (-x) * σ (N x / (S E (x 0) * S E (x 1))) = N x / (S E (x 0) * S E (x 1))
def TripodCharacterPeriod : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (e : PruferGroup l → Qb) (ι : Qb →+* ℂ_[l]), (∀ y, ι (e y) = E.1 y) → ∀ (X : F3 E e) ψ, IsNormalizedPeriodFamily X ι ψ → ∃ p, PeriodModuleDatum E ψ p
def SubunitOrderDerivative : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (h : ℝ) (f : PruferGroup l → ℂ_[l]) (P : ℕ → Polynomial ℂ_[l]), h < 1 → IsPolynomialRepresentation E h f P →
  ∀ y, ∃ z, Tendsto (fun m => E.1 y * (P m).derivative.eval (E.1 y)) atTop (nhds z) ∧
    ∀ (σ : Au l) (ψ : PruferGroup l → ℂ_[l]), Iso σ → Bd E 1 (fun x : PruferNode l 1 => ψ (x 0)) → (∀ y, ψ y * σ (f y) = f y) → f y = 0 →
      ψ y * chi σ * σ z = z
def RootOfUnityCoefficientEstimate : Prop := ∀ (l m j : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (u y : PruferGroup l), fr u * (l : ℝ) ^ m = 1 → j < l ^ m → l ^ m • y = 0 →
  (l : ℝ) ^ ((m : ℝ) * j / (l : ℝ) ^ m - 1) ≤ ‖(NormalizedNodePolynomial E u j).leadingCoeff‖ ∧
  (sm ![y, j • u] < 1 → ‖(NormalizedNodePolynomial E u j).eval (E.1 y)‖ = (l : ℝ) ^ (-PP ![y, j • u])) ∧
  (1 ≤ sm ![y, j • u] → ‖(NormalizedNodePolynomial E u j).derivative.eval (E.1 y)‖ = (l : ℝ) ^ (1 / ((l : ℝ) - 1) - PP ![y, j • u]))
def BoundedPolynomialSequenceComparison : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (K : ℝ) (g g' : ℕ → Polynomial ℂ_[l]),
  (∀ m, (∀ i, ‖(g m).coeff i‖ ≤ K ∧ ‖(g' m).coeff i‖ ≤ K) ∧ ‖(g m).eval 1‖ = 1 ∧ ‖(g' m).eval 1‖ = 1) →
  (∀ y, ∀ᶠ m in atTop, ‖(g m).eval (E.1 y) * (g' m).eval (E.1 (-y))‖ = 1) →
  ∀ y, Tendsto (fun m => ‖(g m).eval (E.1 y)‖) atTop (nhds 1)
def UnitNodeFunctionComparison : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (θ : PruferGroup l) (G N : PruferNode l 1 → ℂ_[l]), θ ≠ 0 → HasGrowthOrder E 0 G → Bd E 1 N →
  ‖G 0‖ = 1 → ‖N 0‖ = ‖S E θ‖ → (∀ σ : Au l, Iso σ → ∀ x, x 0 ≠ 0 → x 0 + θ ≠ 0 →
    σ (G x * S E (x 0 + θ)) * N x = G x * S E (x 0 + θ) * σ (N x)) → ∀ x, ‖G x‖ = 1
def P1 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) ψ p, PeriodModuleDatum E ψ p → ∀ x, ∃ y : ℂ_[l], (sm x < 1 → y = p x) ∧
  ‖y‖ = (l : ℝ) ^ ((if 1 ≤ sm x then 1 / ((l : ℝ) - 1) else 0) - PP x) ∧
  ∀ σ, Iso σ → ψ σ x * (if 1 ≤ sm x then chi σ else 1) * σ y = y
def CyclotomicPowerNoBoundedEigenfunction : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (k : FinitePadicSubfield l) (j : ℤ), NoB E k fun σ _ => chi σ ^ j
def WallSupportedOrderDrop : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (f : PruferNode l 3 → ℂ_[l]), HasGrowthOrder E 1 f → (∀ x, x 2 ≠ 0 → f x = 0) →
  HasGrowthOrder E 0 fun x => f (w3 x)
def BoundedWallCocycleStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (k : FinitePadicSubfield l) (β : Au l → PruferNode l 3 → ℂ_[l]),
  (∀ σ, IsIsometryFixingField k σ → Bd E 1 (β σ) ∧ (∀ x, x 2 = 0 ∨ (x 0 = 0 ∧ x 1 = 0) → β σ x = 1) ∧
    ∀ τ, IsIsometryFixingField k τ → ∀ x, β (σ * τ) x = β σ x * σ (β τ x)) → (∀ x, HasPureHodgeTateWeight (fun σ => !![β σ x]) 0) →
  ∃ g, Bd E 1 g ∧ g 0 = 1 ∧ ∀ σ, IsIsometryFixingField k σ → ∀ x, β σ x * σ (g x) = g x
def PeriodModuleBoundedGenerator : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) ψ p, PeriodModuleDatum E ψ p → ∃ g : PruferNode l 3 → ℂ_[l], Bd E 1 g ∧ ‖g 0‖ = 1 ∧
  ∀ σ, Iso σ → ∀ x, ψ σ ![x 2, x 0] * ψ σ ![x 2 + x 0, x 1] * σ (g x) = ψ σ ![x 2, x 0 + x 1] * ψ σ ![x 0, x 1] * g x
def K4 : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l), l ≠ 2 → ∃ r : ℕ, ∀ w ∈ k.1, w ^ l ^ r ≠ 4
def PeriodModuleCocycleStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (k : FinitePadicSubfield l) ψ p (κ : Au l → PruferNode l 2 →+ PruferGroup l) A B, l ≠ 2 → PeriodModuleDatum E ψ p →
  Val E k κ A B → JD E k (fun σ x => ψ σ x * E.1 (-κ σ x)) A B
def WallQuotientKummerTwist : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (e : PruferGroup l → Qb) (ι : Qb →+* ℂ_[l]), (∀ y, ι (e y) = E.1 y) → ∀ (X : F4 E e) (i j w : Fin 3), i ≠ j → i ≠ w → j ≠ w →
  ∃ (ψ : Au l → PruferNode l 2 → ℂ_[l]) (p : PruferNode l 2 → ℂ_[l]) (v : PruferNode l 3 → Fin 2 → ℂ_[l]) (ρ : PruferNode l 2 → MarkedLineTower l a4), PeriodModuleDatum E ψ p ∧
    (∀ x, x w = 0 → v x ⬝ᵥ X.d (X.γ w) x = 0 ∧ v x ⬝ᵥ X.d (X.γ i) x = 1 ∧ ρ ![x i, x j] ≠ 0 ∧
      (w = 2 → i = 0 → ρ ![x i, x j] = X.ρ x)) ∧
    ∀ φ g σ U, X.Adm φ g σ → (∀ c, ∃ c', g (cO c) = cO c' ∧ ι c' = σ (ι c)) → X.Act φ σ U →
      ∃ κ, IsKummerCharacter₄ (fun y => cO (e y)) ρ φ κ ∧ ∀ x, x w = 0 →
        E.1 (κ ![x i, x j]) • (v x ᵥ* U x) = ψ σ ![x i, x j] • fun a => σ (v x a)
def Mem : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (k : FinitePadicSubfield l), l ≠ 2 → ∃ U : Fam l 3, RankTwoModuleDatum E k U 0 0 ∧ H0 U ∧ Rel E k U U
end PadicSections.G.SectionDatumSenTheory
