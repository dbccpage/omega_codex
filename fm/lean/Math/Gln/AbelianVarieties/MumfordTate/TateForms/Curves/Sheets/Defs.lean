import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TorsionTower.Main
import Gln.AbelianVarieties.MumfordTate.TateForms.Statements.AbelianFamily.ArithmeticLemmas

open Matrix IntermediateField
noncomputable section
namespace MumfordTateTateForms.LU
open MumfordTateTateForms.LG
def FixedAlgebraicElement : Prop := ∀ (F : Type) [Field F] [IsAlgClosed F] [CharZero F] (M : Subfield F) (z : F), IsAlgebraic M z →
  (∀ τ : F ≃+* F, (∀ y ∈ M, τ y = y) → τ z = z) → z ∈ M
def SheetAuxiliaryProperty : Prop := AllF fun {_ _ _} Φ K _ _ => ∀ (p : ℕ) [Fact p.Prime] (φ₀ : RegK Φ K →+* ℂ_[p]) (x : ℂ_[p])
  (L : IntermediateField (adjoin ℚ (Set.range φ₀)) ℂ_[p]), x ∈ Set.range φ₀ → Transcendental ℚ x → Algebra.trdeg ℚ (adjoin ℚ (Set.range φ₀)) = 1 →
  FiniteDimensional (adjoin ℚ (Set.range φ₀)) L → ∃ L' : IntermediateField ℚ⟮x⟯ ℂ_[p], FiniteDimensional ℚ⟮x⟯ L' ∧ ∀ y, y ∈ L' ↔ y ∈ L
def OCurve {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] (io : K →+* ℂ_[p]) (x ϑ : ℂ_[p]) (f : MvPolynomial Bool (NumberField.RingOfIntegers K)) : Prop :=
  Prime (f.map (algebraMap _ K)) ∧ (∃ m, 0 < m ∧ (f - .X true ^ m).degreeOf true < m) ∧ f.eval₂ (io.comp (algebraMap _ K)) (cond · ϑ x) = 0 ∧
    ∀ y, f.eval₂ (io.comp (algebraMap _ K)) (cond · y x) = 0 → ‖y‖ ≤ 1
def SheetPrimitiveElement : Prop := ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] (io : K →+* ℂ_[p]) (x : ℂ_[p]) (L : IntermediateField ℚ⟮x⟯ ℂ_[p])
  (m : ℕ) (ω : Fin m → L), ‖x‖ ≤ 1 → Transcendental ℚ x → FiniteDimensional ℚ⟮x⟯ L → ∃ ϑ ∈ L, ∃ f, OCurve io x ϑ f ∧
    ∃ (v : Polynomial ℤ) (R : Fin m → MvPolynomial Bool ℤ), v ≠ 0 ∧ ∀ i, Polynomial.aeval x v * (ω i : ℂ_[p]) = MvPolynomial.aeval (cond · ϑ x) (R i)
def SheetNormStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (x : ℂ_[p]) (L : IntermediateField ℚ⟮x⟯ ℂ_[p]) (m : ℕ) (ω : Module.Basis (Fin m) ℚ⟮x⟯ L), ‖x‖ ≤ 1 →
  Transcendental ℚ x → ∃ C, ∀ (s ρ : ℕ) (P : Fin m → Polynomial ℤ), (∀ i, (P i).natDegree ≤ s ∧ ∀ k, |(P i).coeff k| ≤ 2 ^ s) → Free x (C * (s + 1)) ρ →
    P ≠ 0 → ((p : ℝ) ^ ρ)⁻¹ ≤ ‖∑ i, Polynomial.aeval x (P i) * (ω i : ℂ_[p])‖
def SmallPolynomialPresentation : Prop := AllF fun {_ _ _} Φ K _ _ => ∀ [NumberField K] (p : ℕ) [Fact p.Prime] (io : K →+* ℂ_[p]) (φ₀ : RegK Φ K →+* ℂ_[p]) (x : ℂ_[p])
  (L : IntermediateField (adjoin ℚ (Set.range φ₀)) ℂ_[p]), x ∈ Set.range φ₀ → ‖x‖ ≤ 1 → Transcendental ℚ x → Algebra.trdeg ℚ (adjoin ℚ (Set.range φ₀)) = 1 →
  FiniteDimensional (adjoin ℚ (Set.range φ₀)) L → ∃ ϑ ∈ L, ∃ f, OCurve io x ϑ f ∧ ∃ (u : Polynomial ℤ) (C : ℕ), u ≠ 0 ∧
    ∀ N (X : Tow Φ K N) (φ : X.S →+* ℂ_[p]) s F, φ.comp (Subring.inclusion X.le) = φ₀ → X.HasIntegralSize s F → φ F ∈ L →
      (∃ P, Low (C * (s + 1)) P ∧ MvPolynomial.aeval (cond · ϑ x) P = Polynomial.aeval x u ^ (s + 1) * φ F) ∧
      ∀ ρ, φ F ≠ 0 → Free x (C * (s + 1)) ρ → ((p : ℝ) ^ ρ)⁻¹ ≤ ‖Polynomial.aeval x u ^ (s + 1) * φ F‖
def DeckGroupFreeAction : Prop := ∀ (G A Γ : Type) [Group G] [Finite G] [Group A] [Group Γ] [Finite Γ] (E : G → A → Prop) (res : A →* Γ) (rep : G → G),
  Function.Surjective res → E 1 1 → (∀ γ γ' a a', E γ a → E γ' a' → E (γ * γ') (a * a') ∧ E γ⁻¹ a⁻¹) → (∀ a, E 1 a → res a = 1) →
  (∀ σ σ', rep σ = rep σ' ↔ ∃ a, E (σ * σ'⁻¹) a) → (∀ σ, rep (rep σ) = rep σ) → (∀ a, ∃ γ, E γ a) →
  ∃ (κ : G → Γ) (mv : G → Γ → G), Function.Bijective (fun y : G × Γ => (mv y.1 y.2, κ y.1)) ∧
    (∀ σ c, κ σ = c ↔ ∃ a, res a = c ∧ E (σ * (rep σ)⁻¹) a) ∧
    ∀ γ a σ, E γ a → rep (γ * σ) = rep σ ∧ κ (γ * σ) = res a * κ σ ∧ ∀ c, mv (γ * σ) c = γ * mv σ c
abbrev PadicPowerSeries (n p : ℕ) [Fact p.Prime] := MvPowerSeries (Fin n) ℂ_[p]
def towerPadicTaylorSeries {K₀ : IntermediateField ℚ ℂ} {n g N p : ℕ} [Fact p.Prime] {Φ : Raw K₀ n g} {K} (X : Tow Φ K N) (φ : X.S →+* ℂ_[p]) (f : X.S) : PadicPowerSeries n p :=
  fun β => φ (X.D β f) / (∏ i, (β i).factorial : ℕ)
def SeriesProductCoefficients : Prop := AllF fun {_ n _} Φ K _ _ => ∀ (Ax : Type) [Fintype Ax], ∃ C, ∀ N (X : Tow Φ K N) (p : ℕ) [Fact p.Prime] (φ : X.S →+* ℂ_[p])
  (M s t : ℕ) (a : Ax → ℕ) (d : X.S) (w : Ax → PadicPowerSeries n p), (∀ u, a u ≤ M ∧ t * a u ≤ s) → φ d ≠ 0 →
  (∀ u β, ∃ f : X.S, (∀ y ∈ [d, f], y.1 ∈ RegK Φ K ∧ X.HasIntegralSize t y) ∧ φ d * MvPowerSeries.coeff β (w u) = φ f) →
  ∃ d' : X.S, d'.1 ∈ RegK Φ K ∧ X.HasIntegralSize (C * (s + M * Nat.log 2 (M + 2))) d' ∧ φ d' ≠ 0 ∧ ∀ (F : X.S) (m : Fin n →₀ ℕ) (c e : Ax → ℕ), (∀ i, m i ≤ M) →
    (∀ u, c u ≤ a u ∧ e u ≤ a u) → (∀ β ≤ m, X.HasIntegralSize s (X.D β F)) → ∃ E, X.HasIntegralSize (C * (s + M * Nat.log 2 (M + 2))) E ∧
      ∀ σ : X.G, φ (σ.1 E) = φ d' * MvPowerSeries.coeff m (towerPadicTaylorSeries X φ (σ.1 F) * ∏ u, (w u + c u) ^ e u)
section
variable {n p : ℕ} [Fact p.Prime] (k : IntermediateField ℚ_[p] ℂ_[p])
def OBd (R : ℝ) (f : PadicPowerSeries n p) : Prop := ∀ β, MvPowerSeries.coeff β f ∈ k ∧ ‖MvPowerSeries.coeff β f‖ ≤ R
def oJ {G G' Ax : Type} [Fintype Ax] (d : ℕ) (o : Fin n → ℕ) (a : Ax → ℕ) (e : Fin n ⊕ Ax → ℕ) (b : G → G' → PadicPowerSeries n p) (α : PadicPowerSeries n p) (x : Fin n → ℂ_[p]) (w : Ax → PadicPowerSeries n p) :
    Matrix (((∀ i, Fin (o i)) × G × ∀ u, Fin (a u)) × Fin d) ((G' × Fin d) × ∀ v, Fin (e v)) ℂ_[p] := fun y z =>
  if (y.2 : ℕ) = 0 ∨ y.2 = z.1.2 then MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun i => (y.1.1 i : ℕ)) (b y.1.2.1 z.1.1 * α ^ (z.1.2 - y.2 : ℕ) *
    (∏ i, (MvPowerSeries.C (x i) + .X i) ^ (z.2 (.inl i) : ℕ)) * ∏ u, (w u + (y.1.2.2 u : ℕ)) ^ (z.2 (.inr u) : ℕ)) else 0
end
def SheetInverseFirstPart : Prop := ∀ (n p : ℕ) [Fact p.Prime] (k : IntermediateField ℚ_[p] ℂ_[p]) (G : Type) [Fintype G] [DecidableEq G] (b : Matrix G G (PadicPowerSeries n p))
  (M : Matrix G G ℂ_[p]) (R : ℝ), 1 ≤ R → (∀ σ a, OBd k 1 (b σ a)) → M * b.map MvPowerSeries.constantCoeff = 1 → (∀ a σ, ‖M a σ‖ ≤ R) →
  ∃ b' : Matrix G G (PadicPowerSeries n p), b' * b = 1 ∧ ∀ a σ β, MvPowerSeries.coeff β (b' a σ) ∈ k ∧ ‖MvPowerSeries.coeff β (b' a σ)‖ ≤ R ^ (β.degree + 1)
def SheetInverseNumerators : Prop := ∀ (n p : ℕ) [Fact p.Prime] (k : IntermediateField ℚ_[p] ℂ_[p]) (a N : ℕ) (w : PadicPowerSeries n p), OBd k (p ^ N) w →
  ∃ V : Matrix (Fin a) (Fin a) (PadicPowerSeries n p), V * (Matrix.of fun c e : Fin a => (w + (c : ℕ)) ^ (e : ℕ)) = 1 ∧ ∀ e c, OBd k (p ^ ((N + 1) * a)) (V e c)
def SheetInverseStatement : Prop := ∀ (n p : ℕ) [Fact p.Prime] (k : IntermediateField ℚ_[p] ℂ_[p]) (G Ax : Type) [Fintype G] [DecidableEq G] [Fintype Ax] [DecidableEq Ax]
  (d N : ℕ) (o : Fin n → ℕ) (a : Ax → ℕ) (e : Fin n ⊕ Ax → ℕ) (b : Matrix G G (PadicPowerSeries n p)) (α : PadicPowerSeries n p) (x : Fin n → ℂ_[p]) (w : Ax → PadicPowerSeries n p)
  (M : Matrix G G ℂ_[p]) (R : ℝ), (∀ i, o i = e (.inl i)) → (∀ u, a u = e (.inr u)) → 1 ≤ R → (∀ σ a, OBd k 1 (b σ a)) → OBd k 1 α → (∀ i, x i ∈ k ∧ ‖x i‖ ≤ 1) →
  (∀ u, OBd k (p ^ N) (w u)) → M * b.map MvPowerSeries.constantCoeff = 1 → (∀ a σ, ‖M a σ‖ ≤ R) →
  ∃ J' : Matrix ((G × Fin d) × ∀ v, Fin (e v)) (((∀ i, Fin (o i)) × G × ∀ u, Fin (a u)) × Fin d) ℂ_[p], J' * oJ d o a e b α x w = 1 ∧ ∀ z y, J' z y ∈ k ∧ ‖J' z y‖ ≤ R ^ (∑ i, o i + 1) * p ^ ∑ u, (N + 1) * a u

end MumfordTateTateForms.LU
