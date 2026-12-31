import Mathlib
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.CompactMatrixGroups
def TestFunctionMomentBound : Prop := ∀ (N k : ℕ) (B ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ (X V : Type) [Fintype X] [Fintype V] [AddCommGroup V] (p : ℕ) (e : X → AddChar V ℂ) (f : Fin N → X → ℂ)
  (w w' : Fin k → Fin N), 2 ≤ p → 1 ≤ δ * Fintype.card X → (∀ i x, ‖f i x‖ ≤ B) →
  (∀ c : X →₀ ℤ, c.support.card ≤ 2 * k → ((c.prod fun x n => e x ^ n) = 1 ↔ ∀ x, (p : ℤ) ∣ c x)) →
  (∀ i j, ‖(∑ x, f i x * star (f j x)) / Fintype.card X - (if i = j then 1 else 0)‖ ≤ δ ∧ (p = 2 → ‖(∑ x, f i x * f j x) / Fintype.card X‖ ≤ δ)) →
  ‖(∑ g, ∏ s, ((∑ x, f (w s) x * e x g) * star (∑ x, f (w' s) x * e x g) / Fintype.card X)) / Fintype.card V -
    Nat.card {s : Equiv.Perm (Fin k) // w ∘ s = w'}‖ ≤ ε
def Grf : Prop := ∀ (ka kb B : Type) [Field ka] [Finite ka] [Field kb] [Algebra ka kb] [IsAlgClosure ka kb] [CommRing B] [Algebra ka B] [Algebra.FiniteType ka B]
  [IsDomain (TensorProduct ka B B)] (a : TensorProduct ka B B), a ≠ 0 → ∃ j₀, ∀ j, j₀ ≤ j → ∃ z : TensorProduct ka B B →ₐ[ka] kb, z a ≠ 0 ∧
    ∀ y, z (1 ⊗ₜ y) = z (y ⊗ₜ 1) ^ Nat.card ka ^ j
def Ext : Prop := ∀ (E G : Type) [Field E] [CharZero E] [IsAlgClosed E] [Group G] (H N : Subgroup G) [H.Normal] [N.Normal] (F : G) (d : ℕ) (ρ : H →* Matrix (Fin d) (Fin d) E) (h : N ≤ H),
  H.index ≠ 0 → H ⊔ Subgroup.zpowers F = ⊤ → (∀ x ∈ H, F * x * F⁻¹ * x⁻¹ ∈ N) → Submodule.span E (Set.range fun x : N => ρ ⟨x, h x.2⟩) = ⊤ →
  (∀ x y : H, (y : G) = F * x * F⁻¹ → (ρ y).trace = (ρ x).trace) → ∃ ρ' : G →* Matrix (Fin d) (Fin d) E, ∀ x : H, ρ' x = ρ x
def Fac : Prop := ∀ (E G : Type) [Field E] [CharZero E] [IsAlgClosed E] [Group G] (N : Subgroup G) [N.Normal] (d e : ℕ) (ρ : G →* Matrix (Fin d) (Fin d) E) (σ : G →* Matrix (Fin e) (Fin e) E),
  Submodule.span E (Set.range ρ) = ⊤ → Submodule.span E (σ '' N) = ⊤ → (∃ u : Matrix (Fin d) (Fin e) E, u ≠ 0 ∧ ∀ x ∈ N, ρ x * u = u * σ x) →
  ∃ (m : ℕ) (τ : G →* Matrix (Fin m) (Fin m) E) (P : Matrix (Fin d) (Fin e × Fin m) E) (P' : Matrix (Fin e × Fin m) (Fin d) E), (∀ x ∈ N, τ x = 1) ∧ P * P' = 1 ∧ P' * P = 1 ∧
    ∀ g, ρ g * P = P * Matrix.kroneckerMap (· * ·) (σ g) (τ g)
def InghamNonvanishingStep : Prop := ∀ (q : ℝ) (B₀ B : Multiset ℂ) (S : ℕ → ℝ), 1 < q → (∀ n, 0 ≤ S n) → (∃ n, 1 ≤ n ∧ S n ≠ 0) →
  (∀ n, 1 ≤ n → (S n : ℂ) = 2 * q ^ n - (B₀.map (· ^ n)).sum - (B.map (· ^ n)).sum - (B.map fun b => star b ^ n).sum) → (q : ℂ) ∉ B ∧ ∀ b ∈ B, ‖b‖ ≤ q
def SemisimpleOfExactInvariants : Prop := ∀ (E G : Type) [Field E] [CharZero E] [Group G] (N : Subgroup G) [N.Normal] (V : Type) [AddCommGroup V] [Module E V] [FiniteDimensional E V] (ρ : Representation E G V),
  (∀ W : Submodule E V, (∀ g, ∀ v ∈ W, ρ g v ∈ W) → ∃ W' : Submodule E V, IsCompl W W' ∧ ∀ g ∈ N, ∀ v ∈ W', ρ g v ∈ W') →
  ∀ W : Submodule E V, (∀ g ∈ N, ∀ v ∈ W, ρ g v ∈ W) → ∃ W' : Submodule E V, IsCompl W W' ∧ ∀ g ∈ N, ∀ v ∈ W', ρ g v ∈ W'
def Ser : Prop := ∀ (F : Type) [Field F] [Finite F] (d : ℕ), ∃ s : Fin d → PowerSeries F, AlgebraicIndependent F s ∧ ∀ i, PowerSeries.constantCoeff (s i) = 0
end PadicSections.G.FunctionFieldLanglands.CompactMatrixGroups
