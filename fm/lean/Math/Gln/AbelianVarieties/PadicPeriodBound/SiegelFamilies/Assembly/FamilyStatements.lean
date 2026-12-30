import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ThetaSeries.ClassicalProperties

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
open Raw

def FieldRow : Prop := (∀ p [Fact p.Prime], Nonempty (ℂ ≃+* ℂ_[p]) ∧ ∀ io : ℂ ≃+* ℂ_[p], Dense (io '' Qb)) ∧
  (∀ (F : Subfield ℂ) x, (∀ σ : ℂ ≃+* ℂ, (∀ z ∈ F, σ z = z) → σ x = x) → x ∈ F) ∧
  (∀ (R : Type) [CommRing R] [Countable R] (φ ψ : R →+* ℂ), RingHom.ker φ = RingHom.ker ψ → ∃ σ : ℂ ≃+* ℂ, ∀ r, σ (φ r) = ψ r) ∧
  ∀ (K : IntermediateField ℚ ℂ), FiniteDimensional ℚ K → ∀ x ∈ K, ∃ M ≠ 0, ∀ b ≠ 0, M ∣ b → x ∈ IntegersAwayFrom₂ K b
def SiegelFamilyDensity : Prop := ∀ (σ : Type) [Fintype σ] (S : Set (MP σ ℂ)) h, Irr S → ¬Van S h → Zs S ⊆ closure {x ∈ Zs S | MvPolynomial.eval x h ≠ 0}
def ThetaNullRelationsSpannedByAlgebraic : Prop := ∀ g e (F : MP (CharacteristicVector₂ (g + g)) ℂ), F.IsHomogeneous e → (∀ Ω, Sieg Ω → MvPolynomial.eval (nul Ω) F = 0) → F ∈ Submodule.span ℂ (XC g)

section
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} (Φ : Raw K₀ n g)
structure Pre : Prop where
  b_ne : Φ.b ≠ 0
  dom : IsOpen Φ.T ∧ IsConnected Φ.T ∧ ∀ y ∈ Φ.T, MvPolynomial.aeval (Φ.y y) Φ.d ≠ 0 ∧ AH.Leg ((2 * Real.pi * I : ℂ) • Φ.per y)
  chart : AnalyticOnNhd ℂ Φ.y Φ.T ∧ ∀ z ∈ Φ.T, AnalyticAt ℂ (Φ.sec z) 0 ∧ Φ.sec z 0 = z ∧ ∀ᶠ ξ in nhds 0, Φ.y (Φ.sec z ξ) = Φ.y z + ξ
  an : AnalyticOnNhd ℂ Φ.a Φ.T ∧ (∀ i j, AnalyticOnNhd ℂ (fun y => Φ.per y i j) Φ.T) ∧
    ∀ i, AnalyticOnNhd ℂ (fun w : (Fin n → ℂ) × (Fin g → ℂ) => Φ.θ i w.1 w.2) (Φ.T ×ˢ Set.univ)
  etale : ∃ A u w : Polynomial (MvPolynomial (Fin n) (IntegersAwayFrom₂ K₀ Φ.b)), A.Monic ∧ u * A + w * A.derivative = Polynomial.C Φ.d ∧
    ∀ y ∈ Φ.T, A.eval₂ (MvPolynomial.aeval (Φ.y y)).toRingHom (Φ.a y) = 0
theorem Bas.pre {Φ : Raw K₀ n g} {l} (h : Bas Φ l) : Pre Φ := ⟨h.b_dvd.2.1, h.dom, h.chart, h.an, h.etale⟩
def grow (K₁ : IntermediateField ℚ ℂ) (b : ℕ) (d : MP (Fin n) (IntegersAwayFrom₂ K₁ b)) : Raw K₁ n g :=
  ⟨Φ.ι, Φ.o, Φ.E, b, d, {τ ∈ Φ.T | MvPolynomial.aeval (Φ.y τ) d ≠ 0}, Φ.y, Φ.sec, Φ.a, Φ.θ, Φ.P, Φ.η⟩
end
def AllR (P : ∀ {K₀ n g}, Raw K₀ n g → Lin n g → Prop) : Prop := ∀ K₀ n g (Φ : Raw K₀ n g) Z c, Std Φ Z c → Pre Φ → P Φ Z
def PreRow : Prop := AllB fun Φ _ _ _ => Pre Φ ∧ Rel Φ Φ.Reg
def BrgRow : Prop := ∀ K₀ n g (Φ : Raw K₀ n g), Φ.b ≠ 0 → ∀ f : Φ.T → ℂ, f ∈ RegK Φ K₀ ↔ ∃ h ∈ Φ.Reg, ∀ τ : Φ.T, f τ = h τ
def ShapeRow : Prop := AllR fun {_ n g} Φ Z => ∃ (β : Φ.ι ≃ CharacteristicVector₂ (g + g)) (ν : Fn n) (A Q : (Fin n → ℂ) → Mat ℂ g), AnalyticOnNhd ℂ ν Φ.T ∧
  (∀ i j, AnalyticOnNhd ℂ (fun τ => A τ i j) Φ.T ∧ AnalyticOnNhd ℂ (fun τ => Q τ i j) Φ.T) ∧ ∀ τ ∈ Φ.T, ν τ ≠ 0 ∧ (A τ).det ≠ 0 ∧ (Q τ).IsSymm ∧
    Φ.P τ = A τ * NormalizedPeriodMatrix (Z τ) ∧ Φ.η τ = Q τ * Φ.P τ + (A τ)⁻¹ᵀ * AH.bot (AH.O₀ (Z τ)) ∧ (∀ i x, Φ.Ψ i (rc x) τ 0 = ν τ * X0 (Z τ) (β i) x) ∧
    ∀ i z, Φ.θ i τ z = ν τ * exp ((z ⬝ᵥ Q τ *ᵥ z) / 2) * AH.hth (Z τ) (ch (β i)) ((A τ)⁻¹ *ᵥ z)
def MinimalPolynomialRootsAreSheets : Prop := AllR fun {K₀ n _} Φ _ => ∃ A : Polynomial (MP (Fin n) K₀), A.Monic ∧
  (∀ B : Polynomial (MP (Fin n) ℂ), (∀ τ ∈ Φ.T, B.eval₂ (MvPolynomial.eval (Φ.y τ)) (Φ.a τ) = 0) ↔ A.map (MvPolynomial.map (algebraMap K₀ ℂ)) ∣ B) ∧
  (∀ x : Fin n → ℂ, MvPolynomial.aeval x Φ.d ≠ 0 → (A.map (MvPolynomial.aeval x).toRingHom).Separable ∧
    ∀ t, A.eval₂ (MvPolynomial.aeval x).toRingHom t = 0 ↔ ∃ τ ∈ Φ.T, Φ.y τ = x ∧ Φ.a τ = t) ∧
  ∀ f ∈ Φ.Reg, ∃ (m : ℕ) (B : Polynomial (MP (Fin n) K₀)), B.degree < A.degree ∧
    ∀ τ ∈ Φ.T, MvPolynomial.aeval (Φ.y τ) Φ.d ^ m * f τ = B.eval₂ (MvPolynomial.aeval (Φ.y τ)).toRingHom (Φ.a τ)
def GrowRow : Prop := ∀ K₀ n g (Φ : Raw K₀ n g) Z c l, Std Φ Z c → Bas Φ l → ∀ K₁ ≥ K₀, FiniteDimensional ℚ K₁ → ∀ b ≠ 0, Φ.b ∣ b →
  ∀ d e : MP (Fin n) (IntegersAwayFrom₂ K₁ b), e ≠ 0 → (∀ x : Fin n → ℂ, MvPolynomial.aeval x d = MvPolynomial.aeval x Φ.d * MvPolynomial.aeval x e) →
    let Φ' := grow Φ K₁ b d
    Std Φ' Z c ∧ Bas Φ' l ∧ (∀ f ∈ Φ.Reg, ∀ m : ℕ, ∃ f' ∈ Φ'.Reg, ∀ τ ∈ Φ'.T, f' τ = f τ / MvPolynomial.aeval (Φ.y τ) e ^ m) ∧
    (Rel Φ Φ.Reg → Rel Φ' Φ'.Reg) ∧ (Nrm Φ → Nrm Φ') ∧ ∀ p [Fact p.Prime] (io : ℂ ≃+* ℂ_[p]) w, Shp Φ io w → Shp Φ' io w
def ZetaRow : Prop := AllB fun {K₀ _ g} _ _ _ _ => 0 < g → ee (1 / 8) ∈ K₀

end MumfordTateTateForms.LG.LevelRing
