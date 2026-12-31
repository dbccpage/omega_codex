import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.StatementsCurveGroup

noncomputable section
namespace ProPGrothendieck.OrbifoldSurfaceGroup
open Multiplicative ProPGrothendieck.CuspidalExtension
open ProPGrothendieck.MeasureValuedCocycles (Pf ArithmeticCharacterCondition)
section
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {B P E : Type} [Group B] [TopologicalSpace B] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E]
def CuspGroupElements {χ : B →* ℤ_[p]ˣ} (N : Mx χ g n P E) : Set E := {x | ∃ b q t, x = N.j (q * N.S.c b t * q⁻¹)}
def IsCuspPowerQuotientWithCusps (L : Lo p n) (a : Fin n → ℤ_[p]) (ψ : L.E →ₜ* E) (C : Set E) : Prop :=
  (∀ e, ψ e = 1 ↔ ∃ q ∈ closure (Subgroup.normalClosure (Set.range fun i => L.N.S.c i (ofAdd (a i))) : Set L.P), L.N.j q = e) ∧
  (∀ x ∈ C, ∃ b q t, a b = 0 ∧ x = ψ (L.N.j (q * L.N.S.c b t * q⁻¹))) ∧ ∀ b, a b = 0 → ∃ t ≠ 1, ψ (L.N.j (L.N.S.c b t)) ∈ C
def IsNormaliserSection (π : E →ₜ* B) (z : Multiplicative ℤ_[p] → E) (r : B →* E) : Prop := Continuous r ∧ (∀ x, π (r x) = x) ∧ ∀ e, e ∈ r.range ↔ ∃ t, e * z (ofAdd 1) * e⁻¹ = z t
end
def OrbifoldSectionLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (B D E W : Type) [Group B] [TopologicalSpace B] [Pf B] [Group D] [TopologicalSpace D] [Pf D] [Group E] [TopologicalSpace E] [Pf E]
  [Nonempty W] (χ : B →* ℤ_[p]ˣ) (j : D →ₜ* E) (π : E →ₜ* B) (m : Fin n → Multiplicative ℤ_[p] →ₜ* D) (a : Fin n → ℤ_[p]) (L : W → Lo p n) (f : ∀ w, (L w).E →ₜ* E)
  (O : Subgroup D) (i : Fin n) (B₁ : Type) [Group B₁] [TopologicalSpace B₁] [Pf B₁] (u : B₁ →* ℤ_[p]ˣ) (g k : ℕ) (M : Mx u g k O E), HasEnoughLocalCurves χ j π m a L f → IsTorsionFreeSubgroup O →
  m i (ofAdd 1) ≠ 1 → a i ≠ 0 → (∀ x, ∃ t, x * m i t ∈ O) → (∀ q, M.j q = j q) → ∃ r, IsNormaliserSection M.π (fun t => j (m i t)) r
def LocalCurveGivesCusp : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (B D E W : Type) [Group B] [TopologicalSpace B] [Pf B] [Group D] [TopologicalSpace D] [Pf D] [Group E] [TopologicalSpace E] [Pf E]
  [Nonempty W] (χ : B →* ℤ_[p]ˣ) (j : D →ₜ* E) (π : E →ₜ* B) (m : Fin n → Multiplicative ℤ_[p] →ₜ* D) (a : Fin n → ℤ_[p]) (L : W → Lo p n) (f : ∀ w, (L w).E →ₜ* E)
  (O : Subgroup D) [Pf O] (i : Fin n) (B₁ : Type) [Group B₁] [TopologicalSpace B₁] [Pf B₁] (u : B₁ →* ℤ_[p]ˣ) (g k : ℕ) (M : Mx u g k O E) (r : B₁ →* E) (w : W), HasEnoughLocalCurves χ j π m a L f →
  IsOpen (O : Set D) → IsTorsionFreeSubgroup O → m i (ofAdd 1) ≠ 1 → a i ≠ 0 → (∀ x, ∃ t, x * m i t ∈ O) → 2 < 2 * g + k → (∀ q, M.j q = j q) → (∀ e, u (M.π (f w e)) = χ (π (f w e))) →
  (∀ b, ∃ c q t, a c = 0 ∧ (M.S.c b (ofAdd 1) : D) = q * m c t * q⁻¹) →
  (∀ c q t, a c = 0 → q * m c t * q⁻¹ ∈ O → ∃ (b : Fin k) (v : O) (s : Multiplicative ℤ_[p]), q * m c t * q⁻¹ = (v * M.S.c b s * v⁻¹ : O)) → IsNormaliserSection M.π (fun t => j (m i t)) r →
  ∃ (B' P' E' : Type) (_ : Group B') (_ : TopologicalSpace B') (_ : Pf B') (_ : Group P') (_ : TopologicalSpace P') (_ : Pf P') (_ : Group E') (_ : TopologicalSpace E') (_ : Pf E')
    (ι : B' →* B₁) (A : AddedCusp M (r.comp ι) P' E') (ψ : (L w).E →ₜ* E'), Continuous ι ∧ Function.Injective ι ∧ IsImageOfCurveGroupOver A.N ⊤ ∧ Function.Surjective ψ ∧
      (∀ e, A.f (ψ e) = f w e) ∧ IsCuspPowerQuotientWithCusps (L w) (Function.update a i 0) ψ (CuspGroupElements A.N)
def CuspGraphLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (B F E P E₁ E₂ B' P' E' : Type) [Group B] [TopologicalSpace B] [Pf B] [Group F] [TopologicalSpace F] [Pf F] [Group E] [TopologicalSpace E] [Pf E]
  [Group P] [TopologicalSpace P] [Pf P] [Group E₁] [TopologicalSpace E₁] [Pf E₁] [Group E₂] [TopologicalSpace E₂] [Pf E₂] [Group B'] [TopologicalSpace B'] [Pf B'] [Group P'] [TopologicalSpace P'] [Pf P'] [Group E'] [TopologicalSpace E'] [Pf E']
  (χ : B →* ℤ_[p]ˣ) (M : Mx χ g n F E) (U : AddedCusp M (MonoidHom.id E) P E₂) (r : B →* E) (A : AddedCusp M r P E₁) (ι : B' →* B) (A' : AddedCusp M (r.comp ι) P' E') (α : P' ≃ₜ* P),
  2 < 2 * g + n → (∀ x, M.π (r x) = x) → Function.Injective ι → IsAddedCuspEquivariantIso A U r ⊤ (.refl P) → IsAddedCuspEquivariantIso A' U (r.comp ι) ⊤ α →
  ∃ κ : E' →ₜ* E₁, Function.Injective κ ∧ (∀ e, A.f (κ e) = A'.f e) ∧ (∀ q, κ (A'.N.j q) = A.N.j (α q)) ∧ κ '' CuspGroupElements A'.N = CuspGroupElements A.N
def CuspMatchingConclusion : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (B D E W : Type) [Group B] [TopologicalSpace B] [Pf B] [Group D] [TopologicalSpace D] [Pf D] [Group E] [TopologicalSpace E] [Pf E]
  [Nonempty W] (χ : B →* ℤ_[p]ˣ) (j : D →ₜ* E) (π : E →ₜ* B) (m : Fin n → Multiplicative ℤ_[p] →ₜ* D) (a : Fin n → ℤ_[p]) (L : W → Lo p n) (f : ∀ w, (L w).E →ₜ* E)
  (i : Fin n) (E₁ : Type) [Group E₁] [TopologicalSpace E₁] [Pf E₁] (γ : E₁ →ₜ* E) (f₁ : ∀ w, (L w).E →ₜ* E₁) (C : Set E₁) (z : Multiplicative ℤ_[p] →ₜ* E₁), p ≠ 2 → HasEnoughLocalCurves χ j π m a L f →
  m i (ofAdd 1) ≠ 1 → Function.Surjective γ → (∀ w e, γ (f₁ w e) = f w e) → (∀ w, IsCuspPowerQuotientWithCusps (L w) (Function.update a i 0) (f₁ w) C ∧ ∀ x, γ x = 1 → x ∈ Set.range (f₁ w)) →
  (∀ e, ∀ x ∈ C, e * x * e⁻¹ ∈ C) → z (ofAdd 1) ∈ C → z (ofAdd 1) ≠ 1 → γ (z (ofAdd 1)) = 1 →
  (∀ e, ∃ (y : E₁) (v : ℤ_[p]ˣ), π (γ y) = 1 ∧ IsOfFinOrder (v / χ (π (γ e))) ∧ e * z (ofAdd 1) * e⁻¹ = y * z (ofAdd (v : ℤ_[p])) * y⁻¹) →
  Up χ j π m (Function.update a i 0) L f
end ProPGrothendieck.OrbifoldSurfaceGroup
