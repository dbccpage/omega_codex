import Gln.AbelianVarieties.MumfordTate.TateForms.Curves.Sheets.Defs

open Matrix IntermediateField Classical
noncomputable section
namespace MumfordTateTateForms.LU
open MumfordTateTateForms.LG
def sheetSumMatrix {G Γ I O A D Z F : Type} [Fintype G] [Group Γ] [CommRing F] (κ : G → Γ) (mv : G → Γ → G) (pm : G → Equiv.Perm I) (B : Matrix G G F)
    (J : Matrix ((O × G × A) × D) Z F) (γ : Γ) : Matrix (((I × A) × O × G) × Γ × D) ((I × Z) × Γ) F := fun y z =>
  ∑ σ, if κ σ = γ * y.2.1 ∧ pm σ z.1.1 = y.1.1.1 then B (mv σ z.2) y.1.2.2 * J ((y.1.2.1, σ, y.1.1.2), y.2.2) z.1.2 else 0
def SheetSumProperty : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : IntermediateField ℚ_[p] ℂ_[p]) (G Γ I O A D Z : Type) [Fintype G] [Group Γ] [Fintype Γ] [Fintype I] [Fintype O]
  [Fintype A] [Fintype D] (κ : G → Γ) (mv : G → Γ → G) (pm : G → Equiv.Perm I) (B M : Matrix G G ℂ_[p]) (J : Matrix ((O × G × A) × D) Z ℂ_[p])
  (J' : Matrix Z ((O × G × A) × D) ℂ_[p]) (γ : Γ) (R R' : ℝ), Function.Bijective (fun y : G × Γ => (mv y.1 y.2, κ y.1)) → M * B = 1 → J' * J = 1 →
  (∀ σ a, B σ a ∈ k) → (∀ a σ, ‖M a σ‖ ≤ R) → 0 ≤ R → 0 ≤ R' → (∀ z y, J' z y ∈ k ∧ ‖J' z y‖ ≤ R') →
  (∀ a σ, M a σ ∈ k) ∧ Nat.card {σ // κ σ = γ} * Nat.card Γ = Nat.card G ∧
  (∀ σ σ' c c', κ σ = κ σ' → ∑ a, M a (mv σ c) * B (mv σ' c') a = if σ = σ' ∧ c = c' then 1 else 0) ∧
  (∀ σ c c' i g m s z, κ σ = γ * c' → ∑ a, M a (mv σ c) * sheetSumMatrix κ mv pm B J γ (((pm σ i, g), m, a), c', s) z = if z.1.1 = i ∧ z.2 = c then J ((m, σ, g), s) z.1.2 else 0) ∧
  ∃ T' : Matrix ((I × Z) × Γ) (((I × A) × O × G) × Γ × D) ℂ_[p], T' * sheetSumMatrix κ mv pm B J γ = 1 ∧ ∀ z y, T' z y ∈ k ∧ ‖T' z y‖ ≤ R * R'
section
variable {K₀ : IntermediateField ℚ ℂ} {n g N p : ℕ} [Fact p.Prime] {Φ : Raw K₀ n g} {K} (X : Tow Φ K N) (φ : X.S →+* ℂ_[p])
  {E : IntermediateField ℚ ℂ_[p]} (L : IntermediateField E ℂ_[p]) (rep : X.G → X.G)
def ORep : Prop := (∀ σ σ', rep σ = rep σ' ↔ ∃ τ : ℂ_[p] ≃ₐ[E] ℂ_[p], ∀ f, φ (σ.1 f) = τ (φ (σ'.1 f))) ∧ (∀ σ, rep (rep σ) = rep σ) ∧
  ∀ τ : ℂ_[p] ≃ₐ[E] ℂ_[p], (∀ f, τ (φ f) = φ f) → ∀ x ∈ L, τ x = x
def OCls {Γ : Type} [Group Γ] (res : (ℂ_[p] ≃ₐ[E] ℂ_[p]) →* Γ) (κ : X.G → Γ) (mv : X.G → Γ → X.G) : Prop :=
  Function.Bijective (fun y : X.G × Γ => (mv y.1 y.2, κ y.1)) ∧ (∀ k : Subfield ℂ_[p], (∀ f, φ f ∈ k) → ∀ x ∈ L, x ∈ k) ∧
  ∀ σ τ, κ σ = res τ ↔ ∃ τ' : ℂ_[p] ≃ₐ[E] ℂ_[p], (∀ x ∈ L, τ' x = τ x) ∧ ∀ f, φ (σ.1 f) = τ' (φ ((rep σ).1 f))
end
def SheetSumGaloisStatement : Prop := AllF fun {_ _ _} Φ K _ _ => ∀ (p : ℕ) [Fact p.Prime] (φ₀ : RegK Φ K →+* ℂ_[p]) (L : IntermediateField (adjoin ℚ (Set.range φ₀)) ℂ_[p]),
  FiniteDimensional (adjoin ℚ (Set.range φ₀)) L → Normal (adjoin ℚ (Set.range φ₀)) L → ∃ (Γ : Type) (_ : Group Γ) (_ : Fintype Γ) (res : _ →* Γ),
    (∀ (τ : ℂ_[p] ≃ₐ[adjoin ℚ (Set.range φ₀)] ℂ_[p]), ∀ x ∈ L, τ x ∈ L) ∧
    ∀ N (X : Tow Φ K N) (φ : X.S →+* ℂ_[p]) rep, φ.comp (Subring.inclusion X.le) = φ₀ → ORep X φ L rep → ∃ κ mv, OCls X φ L rep res κ mv ∧
      ∀ (P : X.G → Prop) (c c' : Γ) (b e F : X.S), F = ∑ σ, (if κ σ = c' ∧ P (rep σ) then (mv σ c).1 b * σ.1 e else 0) → φ F ∈ L ∧
        ∀ τ, τ (φ F) = ∑ σ, if κ σ = res τ * c' ∧ P (rep σ) then φ ((mv σ c).1 b) * φ (σ.1 e) else 0
def EntriesAtConjugatePoints : Prop := AllF fun {_ n _} Φ K _ _ => ∀ [NumberField K] (p : ℕ) [Fact p.Prime] (io : K →+* ℂ_[p]) (φ₀ : RegK Φ K →+* ℂ_[p]) (x : ℂ_[p])
  (L : IntermediateField (adjoin ℚ (Set.range φ₀)) ℂ_[p]) (Ax : Type) [Fintype Ax] (d₀ : ℕ), x ∈ Set.range φ₀ → ‖x‖ ≤ 1 → Transcendental ℚ x →
  Algebra.trdeg ℚ (adjoin ℚ (Set.range φ₀)) = 1 → FiniteDimensional (adjoin ℚ (Set.range φ₀)) L → Normal (adjoin ℚ (Set.range φ₀)) L →
  (∀ (f : RegK Φ K) (r : K), f.1 = (fun _ => (r : ℂ)) → φ₀ f = io r) →
  ∃ (ϑ : ℂ_[p]) (f : _) (Γ : Type) (_ : Group Γ) (_ : Fintype Γ) (res : _ →* Γ) (C : ℕ), (∀ τ : ℂ_[p] ≃ₐ[adjoin ℚ (Set.range φ₀)] ℂ_[p], τ ϑ ∈ L ∧ OCurve io x (τ ϑ) f) ∧
    ∀ N (X : Tow Φ K N) (φ : X.S →+* ℂ_[p]) rep (M s t t' ρ S : ℕ) (b b' : X.G → X.S) (α d : X.S) (o : Fin n → ℕ) (a : Ax → ℕ) (e : Fin n ⊕ Ax → ℕ)
      (w : Ax → PadicPowerSeries n p) J, φ.comp (Subring.inclusion X.le) = φ₀ → ORep X φ L rep → (∀ i, o i = e (.inl i)) → (∀ u, a u = e (.inr u) ∧ t' * a u ≤ s) → (∀ v, e v ≤ M) →
      (∀ y, X.HasIntegralSize s (b y) ∧ X.Nice t s (b' y)) → Fintype.card X.G ≤ 2 ^ s → α.1 = (fun τ : Φ.T => Φ.a τ) → φ d ≠ 0 →
      (∀ u β, ∃ f : X.S, (∀ y ∈ [d, f], y.1 ∈ RegK Φ K ∧ X.HasIntegralSize t' y) ∧ φ d * MvPowerSeries.coeff β (w u) = φ f) →
      C * (s + 1 + (t + Nat.log 2 (M + 2)) * M * Nat.log 2 (M + 2)) ≤ S → Free x S ρ →
      J = oJ d₀ o a e (fun (σ : X.G) y => towerPadicTaylorSeries X φ (σ.1 (b' y))) (towerPadicTaylorSeries X φ α) (fun i => φ (X.y i)) w →
      ∃ κ mv c, OCls X φ L rep res κ mv ∧ c ∈ Set.range φ ∧ ((p : ℝ) ^ ρ)⁻¹ ≤ ‖c‖ ∧ (∀ y z, c * J y z ∈ Set.range φ) ∧
        ∀ (I : Type) (pm : X.G → Equiv.Perm I) y z, ∃ P : MvPolynomial Bool ℤ, Low S P ∧
          ∀ τ, MvPolynomial.aeval (cond · (τ ϑ) x) P = c * sheetSumMatrix κ mv (fun σ => pm (rep σ)) (fun σ y => φ (σ.1 (b y))) J (res τ) y z

end MumfordTateTateForms.LU
