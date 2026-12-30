import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TorsionTower.Tower

open Complex Matrix Metric
noncomputable section
namespace MumfordTateTateForms.LG
open Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} (Φ : Raw K₀ n g) (K : IntermediateField ℚ ℂ)
abbrev Fl (g : ℕ) := Fin (g + g) → ℂ
def form (A : MvPolynomial (Φ.ι ⊕ Fin g) ℤ) (x : Fl g) (τ : Fin n → ℂ) : ℂ :=
  MvPolynomial.aeval (Sum.elim (fun i => Φ.Ψ i x τ 0) fun k => pd k (Φ.Ψ Φ.o x τ) 0) A
def at' (τ : Φ.T) : RegK Φ K →+* ℂ := (Pi.evalRingHom _ τ).comp (RegK Φ K).subtype
structure Gens (Z : Set Φ.T) where
  κ : ℕ
  e : ℕ
  A : Option (Fin κ) → MvPolynomial (Φ.ι ⊕ Fin g) ℤ
  hom : (∀ k, (A k).IsHomogeneous e) ∧ A none = MvPolynomial.X (.inl Φ.o) ^ e
  fn : Fin κ → Fl g → (Fin n → ℂ) → ℂ
  fn_eq : ∀ k x τ, fn k x τ = form Φ (A (some k)) x τ / form Φ (A none) x τ
  per : ∀ k x (l : Fin (g + g) → ℤ), ∀ τ ∈ Φ.T, fn k (x + zc l) τ = fn k x τ
  ne : ∀ k, ∀ τ ∈ Z, ∃ x, form Φ (A k) x τ ≠ 0
  span : ∃ C, ∀ α : Fin g →₀ ℕ, ∃ P : MvPolynomial (Fin κ) (RegK Φ K), P.totalDegree ≤ C * α.degree ∧ ∀ (τ : Φ.T) x, Φ.Ψ Φ.o x τ 0 ≠ 0 →
    (∏ i, (α i).factorial : ℕ) * MvPowerSeries.coeff α (tc (Φ.Ψ Φ.o x τ)) = Φ.Ψ Φ.o x τ 0 * P.eval₂ (at' Φ K τ) fun k => fn k x τ
  add : ∀ k (ε : ℤˣ), ∃ P Q : MvPolynomial (Fin κ ⊕ Fin κ) (RegK Φ K), ∀ (τ : Φ.T) x x', Φ.Ψ Φ.o x τ 0 ≠ 0 → Φ.Ψ Φ.o x' τ 0 ≠ 0 →
    Φ.Ψ Φ.o (x + x') τ 0 ≠ 0 → Φ.Ψ Φ.o (x - x') τ 0 ≠ 0 → let v := Sum.elim (fun k => fn k x τ) fun k => fn k x' τ
    Q.eval₂ (at' Φ K τ) v ≠ 0 ∧ Q.eval₂ (at' Φ K τ) v * fn k (x + ε • x') τ = P.eval₂ (at' Φ K τ) v
def ThetaQuotientGenerators [Families] : Prop := AllF fun {_ _ _} Φ K _ _ => ∀ Z : Set Φ.T, Z.Finite → Nonempty (Gens Φ K Z)
def AllG [Families] (P : ∀ {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K Z}, Gens Φ K Z → ℕ → Prop) : Prop :=
  AllF fun {_ _ _} Φ K l _ => ∀ Z (G : Gens Φ K Z), P G l
def hat (F : Fl g → (Fin n → ℂ) → ℂ) (N : ℕ) (m : Fin (g + g) → ℤ) (τ : Fin n → ℂ) : MvPowerSeries (Fin (g + g)) ℂ :=
  tc fun δ => F (rq N (8 • m) + ((2 * Real.pi * I : ℂ) • Φ.per τ)⁻¹ *ᵥ δ) τ
def HatProperty [Families] : Prop := AllG fun {_ _ g Φ K _} G l => ∀ C₀, ∃ C C', ∀ ν ≠ 0, ∀ X : Tow Φ K (l ^ ν),
  (∀ m i α, X.Nice (C₀ * ν) (C₀ * ν * (α.degree + 1) * Nat.log 2 (α.degree + 2)) ⟨_, X.fibreDerivative_mem m i α⟩) →
  ∀ (a : Fin G.κ →₀ ℕ) (d : Fin (g + g) →₀ ℕ) (W : ℕ), a.degree + d.degree < W → ∃ f : (Fin (g + g) → ℤ) → X.S, ∀ m,
    X.Nice (C * (ν + Nat.log 2 (W + 2))) (C * ν * W * Nat.log 2 (W + 2)) (f m) ∧ ∀ (σ : X.G) (m' : Fin (g + g) → ℤ) (τ : Φ.T),
      (fun i => (m' i : ZMod (l ^ ν))) = X.r σ *ᵥ (fun i => (m i : ZMod (l ^ ν))) → Φ.Y (l ^ ν) m' Φ.o τ ≠ 0 →
      (σ.1 (f m)).1 τ = (σ.1 ⟨_, X.fibreDerivative_mem m Φ.o 0⟩).1 τ ^ (C' * W) * W.factorial *
        MvPowerSeries.coeff d (hat Φ (fun x τ => ∏ k, G.fn k x τ ^ a k) (l ^ ν) m' τ)
def shp (z : Fin n → ℂ) (x : Fl g) : ℂ := star (Φ.Ψ Φ.o (star x) z 0)
def BandProperty [Families] : Prop := AllG fun {_ n g Φ _ _} G _ => ∀ z ∈ Φ.T, ∃ (C : ℕ) (r : ℝ), 0 < r ∧ ∀ a : Option (Fin G.κ) →₀ ℕ,
  ∃ c : (Fin (g + g) → ℤ) → Fn n, (∀ lam, AnalyticOnNhd ℂ (c lam) (ball 0 r)) ∧ ∀ ξ ∈ ball (0 : Fin n → ℂ) r,
    (∀ lam, ‖c lam ξ‖ ≤ Real.exp (C * (a.degree + 1) - (∑ i, (lam i : ℝ) ^ 2) / (C * (a.degree + 1) + 1))) ∧ ∀ x : Fl g,
      HasSum (fun lam => c lam ξ * exp (2 * Real.pi * I * (zc lam ⬝ᵥ x))) (∏ k, (form Φ (G.A k) x (Φ.sec z ξ) * shp Φ z x ^ G.e) ^ a k)
def CharactersPolynomialInGenerators [Families] : Prop := AllG fun {_ n g Φ _ _} G _ => ∀ z ∈ Φ.T, ∃ (C : ℕ) (r : ℝ), 0 < r ∧ ∀ (s : Fin (g + g)) (m J : ℕ),
  ∃ P : MvPolynomial (Fin G.κ) (Fn n), P.totalDegree ≤ C * J ∧ (∀ μ, AnalyticOnNhd ℂ (P.coeff μ) (ball 0 r)) ∧
    ∀ ξ ∈ ball (0 : Fin n → ℂ) r, ∀ x : Fl g, ‖x‖ ≤ 2 → Φ.Ψ Φ.o x (Φ.sec z ξ) 0 ≠ 0 → ‖Φ.Ψ Φ.o x (Φ.sec z ξ) 0 ^ m *
      (P.eval₂ (Pi.evalRingHom _ ξ) (fun k => G.fn k x (Φ.sec z ξ)) - exp (2 * Real.pi * I * m * x s))‖ ≤ Real.exp (C * m - J)
def MostTorsionFarFromZeros : Prop := ∀ (s : ℕ) (F : (Fin s → ℂ) → ℂ), AnalyticOnNhd ℂ F Set.univ → F ≠ 0 → ∀ ε > 0, ∃ η > 0, ∀ᶠ N : ℕ in Filter.atTop,
  (Set.ncard {m : Fin s → ZMod N | ‖F (rc (pt N m))‖ < η} : ℝ) ≤ ε * N ^ s
def CauchyEstimateWithInverses : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (F : (σ → ℂ) → ℂ) (r M : ℝ), 0 < r → AnalyticOnNhd ℂ F (closedBall 0 r) →
  (∀ x ∈ closedBall 0 r, ‖F x‖ ≤ M) → ∀ d, ‖MvPowerSeries.coeff d (tc F)‖ ≤ M / r ^ d.degree ∧
    (F 0 ≠ 0 → ‖MvPowerSeries.coeff d (tc F)⁻¹‖ ≤ 2 / ‖F 0‖ * (8 * (Fintype.card σ + 1) * M / (r * ‖F 0‖)) ^ d.degree)

end MumfordTateTateForms.LG
