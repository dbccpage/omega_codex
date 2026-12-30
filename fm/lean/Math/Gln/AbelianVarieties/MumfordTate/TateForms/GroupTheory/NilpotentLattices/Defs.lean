import Gln.AbelianVarieties.MumfordTate.TateForms.FundamentalGroups.PointedCurves.Statement
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.SmallAlgebraicIntegers.FiniteFamilies

open Matrix
open scoped Pointwise

noncomputable section
namespace MumfordTateTateForms.V

structure NilLat (G : Type) [Group G] (s : ℕ) where
  lam : G →* Matrix (Fin s) (Fin s) ℤ
  tri : ∀ γ a b, a ≤ b → lam γ a b = if a = b then 1 else 0
  o : Fin s → ℤ
  cyc : Submodule.span ℤ (Set.range fun γ => lam γ *ᵥ o) = ⊤
  S : Set G
  S_fin : S.Finite
  S_one : 1 ∈ S
  S_inv : ∀ γ ∈ S, γ⁻¹ ∈ S
  S_gen : Subgroup.closure S = ⊤

variable {G : Type} [Group G] {s : ℕ} {K : IntermediateField ℚ ℂ}

def NilLat.red (X : NilLat G s) (N : ℕ) : G →* (Matrix (Fin s) (Fin s) (ZMod N))ˣ :=
  (((Int.castRingHom (ZMod N)).mapMatrix : Matrix (Fin s) (Fin s) ℤ →+* _).toMonoidHom.comp
    X.lam).toHomUnits

structure NilRep (K : IntermediateField ℚ ℂ) (X : NilLat G s) where
  r : (N : ℕ) → (ℂ ≃ₐ[K] ℂ) →* Matrix (Fin s) (Fin s) (ZMod N)
  rep_castHom_compatible : ∀ {M N : ℕ} (h : M ∣ N), N ≠ 0 → ∀ σ, (r N σ).map (ZMod.castHom h (ZMod M)) = r M σ
  r_o : ∀ N σ, r N σ *ᵥ (fun a => (X.o a : ZMod N)) = fun a => (X.o a : ZMod N)

def Gate {R I : Type} [Field R] [Fintype I] (P P₀ : R → Prop) (n : ℝ) (θ : Matrix I I R) : Prop :=
  ∃ (V W : Type) (_ : Fintype V) (_ : Fintype W) (q₁ : Matrix I W R) (q₂ : Matrix V W R)
    (q₃ : Matrix V I R) (u : Matrix W I R), (Fintype.card V : ℝ) ≤ n ∧ (Fintype.card W : ℝ) ≤ n ∧
    (∀ x y, P (q₁ x y)) ∧ (∀ x y, P (q₂ x y)) ∧ (∀ x y, P (q₃ x y)) ∧ (∀ x y, P₀ (u x y)) ∧
    Function.Injective q₂.mulVec ∧ q₂ * u = q₃ ∧ θ = q₁ * u

open Classical in
def JetOperator₂ (L : IntermediateField K ℂ) {Q : Type} [Group Q] [Fintype Q]
    (aut : (ℂ ≃ₐ[K] ℂ) →* MulAut Q) (S : Set Q) (γ : Q) (C c : ℝ) (τ m : ℕ) : Prop :=
  ∃ θ A : Matrix (Q × Fin (τ * m)) (Q × Fin (τ * m)) ℂ,
    Gate (fun z => z ∈ L ∧ IsSmallAlgebraicInteger (Real.exp (C * τ ^ 2 * m * (1 + Real.log (Fintype.card Q)))) z)
      (fun z => z ∈ L) (C * τ * m * Fintype.card Q) θ ∧
    (∀ (σ : ℂ ≃ₐ[K] ℂ) x y, σ (θ x y) = θ (aut σ x.1, x.2) (aut σ y.1, y.2)) ∧
    ((θ - A).rank : ℝ) ≤ C * m * Fintype.card Q ∧
    (∀ x y, ‖A x y - if x.1 * γ = y.1 ∧ x.2 = y.2 then 1 else 0‖
      ≤ Real.exp (C * τ * m - c * τ ^ 2 * m)) ∧
    ∀ (R : ℕ) x y, x.1⁻¹ * y.1 ∉ S ^ R → ‖A x y‖ ≤ Real.exp (C * τ ^ 2 * m - c * m * R)

def Ops (Γ : Subgroup G) [Γ.Normal] [Fintype (G ⧸ Γ)] (aut : (ℂ ≃ₐ[K] ℂ) →* MulAut (G ⧸ Γ))
    (S : Set G) (C c : ℝ) : Prop :=
  ∃ L : IntermediateField K ℂ, FiniteDimensional K L ∧ IsGalois K L ∧
    (∀ σ : ℂ ≃ₐ[K] ℂ, (∀ z ∈ L, σ z = z) → aut σ = 1) ∧
    ∀ τ ≥ 1, ∃ m₀, ∀ m ≥ m₀, ∀ γ ∈ S, JetOperator₂ L aut (QuotientGroup.mk '' S) (γ : G ⧸ Γ) C c τ m

variable {X : NilLat G s}

def NilData (Y : NilRep K X) : Prop :=
  ∃ C c : ℝ, 0 < c ∧ ∀ N : ℕ, N ≠ 0 → ∃ (_ : Fintype (G ⧸ (X.red N).ker))
    (aut : (ℂ ≃ₐ[K] ℂ) →* MulAut (G ⧸ (X.red N).ker)),
    (∀ σ (γ γ' : G), aut σ γ = γ' → Y.r N σ * (X.red N γ).1 = (X.red N γ').1 * Y.r N σ) ∧
    Ops (X.red N).ker aut X.S C c

def FixedMod (r : (N : ℕ) → (ℂ ≃ₐ[K] ℂ) →* Matrix (Fin s) (Fin s) (ZMod N)) {i j : ℕ} (N : ℕ)
    (e : Matrix (Fin i → Fin s) (Fin j → Fin s) ℤ) : Prop :=
  ∀ σ, tensorPowerMatrix i (r N σ) * e.map (Int.cast : ℤ → ZMod N)
    = e.map (Int.cast : ℤ → ZMod N) * tensorPowerMatrix j (r N σ)

def ShortFixed (r : (N : ℕ) → (ℂ ≃ₐ[K] ℂ) →* Matrix (Fin s) (Fin s) (ZMod N)) (l l' : ℕ) : Prop :=
  ∀ (i j b : ℕ) (δ : ℝ), 0 < δ → ∃ a₀ : ℕ, ∀ a ≥ a₀, ∀ e : Matrix (Fin i → Fin s) (Fin j → Fin s) ℤ,
    FixedMod r (l ^ a * l' ^ b) e →
    (∀ x y, |(e x y : ℝ)| ≤ ((l ^ a * l' ^ b : ℕ) : ℝ) ^ (1 - δ)) →
    FixedMod r (l ^ a * l' ^ b * l') e

def Core : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K], Complex.I ∈ K →
    ∀ (G : Type) [Group G] (s : ℕ) (X : NilLat G s) (Y : NilRep K X) (l l' : ℕ),
      l.Prime → l'.Prime → NilData Y → ShortFixed Y.r l l'

open Classical in
def At {G : Type} [Group G] [Fintype G] (θ : Matrix G G ℂ) (k : G) (B : Set G) (ν ε₁ ε₂ : ℝ) : Prop :=
  ∃ t t' b : Matrix G G ℂ, (b.rank : ℝ) ≤ ν * Fintype.card G ∧ (∀ v, b *ᵥ v = 0 → t *ᵥ v = θ *ᵥ v) ∧
    (∀ x y, ‖t x y - if x * k = y then 1 else 0‖ ≤ ε₁) ∧ (∀ x y, ‖t x y - t' x y‖ ≤ ε₂) ∧
    ∀ x y, t' x y ≠ 0 → x⁻¹ * y ∈ B

end MumfordTateTateForms.V
