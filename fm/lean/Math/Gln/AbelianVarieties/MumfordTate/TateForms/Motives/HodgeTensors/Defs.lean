import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSystems.Defs

open Complex Matrix

namespace MumfordTateTateForms

variable {g n : ℕ}

def IsHodgeMatrix (b : Fin n → Fin g → ℂ) (z : ℂ) (h : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ j, z • b j = ∑ i, h i j • b i

def HodgeForms (b : Fin n → Fin g → ℂ) (k : ℕ) : Set ((Fin (2 * k) → Fin n) → ℚ) :=
  {w | ∀ z h, IsHodgeMatrix b z h → FormFixed h (Complex.normSq z) fun i => (w i : ℝ)}

noncomputable abbrev Qb : IntermediateField ℚ ℂ := algebraicClosure ℚ ℂ

def Inert {p : ℕ} [Fact p.Prime] (ι : Qb →+* PadicAlgCl p) (σ : ℂ ≃+* ℂ) : Prop :=
  ∀ x y : Qb, (y : ℂ) = σ x → ‖ι x‖ ≤ 1 → ‖ι y - ι x‖ < 1

def Cont {F : IntermediateField ℚ ℂ} {p : ℕ} [Fact p.Prime] (c : (ℂ ≃ₐ[F] ℂ) →* ℤ_[p]ˣ) : Prop :=
  ∀ ν : ℕ, ∃ F' : IntermediateField ℚ ℂ, FiniteDimensional ℚ F' ∧
    ∀ γ : ℂ ≃ₐ[F] ℂ, (∀ z ∈ F', γ z = z) → PadicInt.toZModPow ν (c γ : ℤ_[p]) = 1

def ev {S J : Type} [CommRing S] [Fintype J] [DecidableEq J] (w : (J → Fin n) → S)
    (v : Matrix (Fin n) (Fin n) S) (I : J → Fin n) : S :=
  ∑ i : J → Fin n, w i * ∏ s, v (i s) (I s)

def der {S J : Type} [CommRing S] [Fintype J] [DecidableEq J] (X : Matrix (Fin n) (Fin n) S)
    (w : (J → Fin n) → S) (I : J → Fin n) : S :=
  ∑ s, ∑ a, w (Function.update I s a) * X a (I s)

structure CMData {A : Type} [AddCommGroup A] (u : (Fin g → ℂ) →+ A)
    (b : Module.Basis (Fin (g + g)) ℤ u.ker) {G : (ℂ ≃+* ℂ) → Prop} (φ : ∀ σ, G σ → A →+ A) where
  surj : Function.Surjective u
  span : Submodule.span ℝ (Set.range fun i => (b i : Fin g → ℂ)) = ⊤
  F : IntermediateField ℚ ℂ
  fin : FiniteDimensional ℚ F
  hG : ∀ γ : ℂ ≃ₐ[F] ℂ, G γ.toRingEquiv
  mul : ∀ γ γ' y, φ _ (hG (γ * γ')) y = φ _ (hG γ) (φ _ (hG γ') y)
  cont : ∀ y, IsOfFinAddOrder y → ∃ F' : IntermediateField ℚ ℂ, FiniteDimensional ℚ F' ∧
    ∀ γ : ℂ ≃ₐ[F] ℂ, (∀ z ∈ F', γ z = z) → φ _ (hG γ) y = y
  a : Matrix (Fin g) (Fin g) ℂ
  α : Matrix (Fin (g + g)) (Fin (g + g)) ℤ
  ha : ∀ j, a *ᵥ (b j : Fin g → ℂ) = ∑ i, α i j • (b i : Fin g → ℂ)
  sep : (α.map (Int.cast : ℤ → ℚ)).charpoly.Separable
  comm : ∀ γ z z', IsOfFinAddOrder (u z) → φ _ (hG γ) (u z) = u z' →
    φ _ (hG γ) (u (a *ᵥ z)) = u (a *ᵥ z')
  ψ : Matrix (Fin (g + g)) (Fin (g + g)) ℚ
  ψ_det : ψ.det ≠ 0
  ψ_hodge : ∀ z h, IsHodgeMatrix (fun i => (b i : Fin g → ℂ)) z h →
    hᵀ * ψ.map (↑) * h = Complex.normSq z • ψ.map (↑)
  ψ_tate : ∀ (l : ℕ) [Fact l.Prime] γ R, IsTateMatrix u (fun i => (b i : Fin g → ℂ)) l (φ _ (hG γ)) R →
    (R.map ((↑) : ℤ_[l] → ℚ_[l]))ᵀ * ψ.map (↑) * R.map (↑)
      = (((cyclotomicCharacter ℂ l γ.toRingEquiv : ℤ_[l]ˣ) : ℤ_[l]) : ℚ_[l]) • ψ.map (↑)
  m₀ : ℕ
  loc : ∀ (p : ℕ) [Fact p.Prime], m₀ < p → ∀ (ι : Qb →+* PadicAlgCl p) (γ : ℂ ≃ₐ[F] ℂ),
    Inert ι γ.toRingEquiv → ∀ (m : ℤ) (c : Qb), (c : ℂ) = a.charpoly.eval (m : ℂ) → ‖ι c‖ = 1 →
      ∀ z, IsOfFinAddOrder (u z) → u (a *ᵥ z) = m • u z → φ _ (hG γ) (u z) = u z
  unr : ∀ (q : ℕ) [Fact q.Prime], m₀ < q → ∀ (ι : Qb →+* PadicAlgCl q) (γ : ℂ ≃ₐ[F] ℂ),
    Inert ι γ.toRingEquiv → ∀ (N : ℕ) y, N.Coprime q → N • y = 0 → φ _ (hG γ) y = y

structure Eigen (b : Fin n → Fin g → ℂ) (a : Matrix (Fin g) (Fin g) ℂ)
    (α : Matrix (Fin n) (Fin n) ℤ) where
  v : Matrix (Fin n) (Fin n) Qb
  lam : Fin n → Qb
  Φ : Finset (Fin n)
  det : v.det ≠ 0
  inj : Function.Injective lam
  eig : α.map (↑) * v = v * diagonal lam
  mem : ∀ i j, v i j ∈ IntermediateField.adjoin ℚ (Set.range lam)
  char : a.charpoly = ∏ i ∈ Φ, (Polynomial.X - Polynomial.C (lam i : ℂ))
  hodge : ∀ z h, IsHodgeMatrix b z h → h.map ((↑) : ℝ → ℂ) * v.map (↑)
    = v.map (↑) * diagonal fun i => if i ∈ Φ then z else (starRingEnd ℂ) z

end MumfordTateTateForms
