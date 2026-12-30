import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.Torsion.Torsion

open Complex Matrix

namespace MumfordTateTateForms

variable {n g : ℕ}

noncomputable def rq (N : ℕ) (m : Fin n → ℤ) : Fin n → ℂ := fun i => (m i : ℂ) / N
def zc (m : Fin n → ℤ) : Fin n → ℂ := fun i => (m i : ℂ)
def rc (x : Fin n → ℝ) : Fin n → ℂ := fun i => (x i : ℂ)
noncomputable def IntMatrixBilinearForm (E : Matrix (Fin n) (Fin n) ℤ) (x y : Fin n → ℂ) : ℂ :=
  ∑ i, ∑ j, x i * (E i j : ℂ) * y j
noncomputable def pd (k : Fin g) (f : (Fin g → ℂ) → ℂ) (b : Fin g → ℂ) : ℂ :=
  fderiv ℂ f b (Pi.single k 1)
def IsSmallAlgebraicInteger (H : ℝ) (x : ℂ) : Prop := IsIntegral ℤ x ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ x‖ ≤ H

structure ThetaSystem₂ {K : IntermediateField ℚ ℂ} (X : GalRep K n) (g : ℕ) (ι : Type) [Fintype ι] where
  o : ι
  Y : ι → (Fin n → ℂ) → (Fin g → ℂ) → ℂ
  an : ∀ i, AnalyticOnNhd ℂ (fun p : (Fin n → ℂ) × (Fin g → ℂ) => Y i p.1 p.2) Set.univ
  E : Matrix (Fin n) (Fin n) ℤ
  per : ∀ i (l : Fin n → ℤ) x b,
    Y i (x + zc (8 • l)) b = exp (8 * Real.pi * I * IntMatrixBilinearForm E x (zc l)) * Y i x b
  per_o : ∀ l : Fin n → ℤ, ∃ ε : ℂ, ‖ε‖ = 1 ∧ ∀ x b,
    Y o (x + zc l) b = ε * exp (Real.pi * I * IntMatrixBilinearForm E x (zc l)) * Y o x b
  W : Fin g → ι → ι → ι → ι → K
  wr : ∀ k i j x b, pd k (Y i x) b * Y j x b - Y i x b * pd k (Y j x) b
    = ∑ p, ∑ q, (W k i j p q : ℂ) * (Y p x b * Y q x b)
  H : Fin g → Fin g → ι → ι → K
  hs : ∀ k l x b, Y o x b * pd k (pd l (Y o x)) b - pd k (Y o x) b * pd l (Y o x) b
    = ∑ p, ∑ q, (H k l p q : ℂ) * (Y p x b * Y q x b)
  B : ι → ι → ι → ι → ι → ι → K
  fe : ∀ i j x x' b b', Y i (x + x') (b + b') * Y j (x - x') (b - b')
    = ∑ p, ∑ q, ∑ r, ∑ s, (B i j p q r s : ℂ) * (Y p x b * Y q x b * (Y r x' b' * Y s x' b'))
  Nu : ι → ι → K
  null : ∀ i x b, Y i x b ^ 4 = ∑ p, (Nu i p : ℂ) * Y p (x + x) (b + b)
  shift : ∀ a : Fin n, ∃ (b : Fin g → ℂ) (κ : ℂ), κ ≠ 0 ∧ ∀ x,
    Y o x b = κ * exp (2 * Real.pi * I * x a) * Y o x 0
  law : ∀ (γ : ℂ ≃ₐ[K] ℂ) (N : ℕ), N ≠ 0 → ∃ U : Matrix (Fin n) (Fin n) ℤ,
    U.map (Int.cast : ℤ → ZMod N) = X.r N γ ∧
      ∀ m i, γ (Y i (rq N m) 0) = Y i (rq N (U *ᵥ m)) 0
  nz : ∀ x, ∃ i, Y i x 0 ≠ 0
  ne : ∃ x : Fin n → ℝ, Y o (rc x) 0 ≠ 0
  inj : ∀ (N : ℕ), N ≠ 0 → ∀ (m m' : Fin n → ℤ) (c : ℂ),
    (∀ i, Y i (rq N m) 0 = c * Y i (rq N m') 0) → ∀ a, (m a : ZMod N) = m' a
  chi : ∀ (N : ℕ), N ≠ 0 → ∀ γ, X.r N γ = 1 → X.χ N γ = 1

noncomputable def tay (Y : (Fin n → ℂ) → (Fin g → ℂ) → ℂ) (v : Fin g → ℂ) (D : ℕ)
    (x : Fin n → ℂ) : ℂ :=
  ∑ j ∈ Finset.range (D + 1), iteratedDeriv j (fun s : ℂ => Y x (s • v)) 0 / (j.factorial : ℂ)

def IsRec {κ : Type} [Fintype κ] (c : κ → κ → κ → ℂ) (T : κ → ℕ → ℂ) : Prop :=
  ∀ i j, T i (j + 1) = ∑ p, ∑ q, c i p q *
    ∑ k ∈ Finset.range (j + 1), (j.choose k : ℂ) * T p k * T q (j - k)

structure Klein (K : IntermediateField ℚ ℂ) (n g : ℕ) (ι : Type) [Fintype ι]
    (Rel : (ℂ ≃+* ℂ) → ℕ → Matrix (Fin n) (Fin n) ℤ → Prop) where
  o : ι
  θ : ι → (Fin g → ℂ) → ℂ
  an : ∀ i, AnalyticOnNhd ℂ (θ i) Set.univ
  P : Matrix (Fin g) (Fin n) ℂ
  η : Matrix (Fin g) (Fin n) ℂ
  onto : ∀ z, ∃ x : Fin n → ℝ, P *ᵥ rc x = z
  E : Matrix (Fin n) (Fin n) ℤ
  unit : IsUnit E
  leg : ∀ x y, (η *ᵥ y) ⬝ᵥ (P *ᵥ x) - (η *ᵥ x) ⬝ᵥ (P *ᵥ y) = 2 * Real.pi * I * IntMatrixBilinearForm E x y
  per : ∀ i (l : Fin n → ℤ), ∃ ε : ℂ, ‖ε‖ = 1 ∧ ((∀ a, 8 ∣ l a) → ε = 1) ∧ ∀ z,
    θ i (z + P *ᵥ zc l) = ε * exp ((η *ᵥ zc l) ⬝ᵥ (z + (1 / 2 : ℂ) • P *ᵥ zc l)) * θ i z
  riemannTheta₂ : ∀ i j, ∃ (p q : ι) (κ : ι → ι → ι → ι → K), θ p 0 ≠ 0 ∧ θ q 0 ≠ 0 ∧ ∀ z c a,
    θ i (z + c) * θ j (z - c) * (θ p a * θ q a)
      = ∑ r, ∑ s, ∑ t, ∑ u, (κ r s t u : ℂ) * (θ r z * θ s z * (θ t (a + c) * θ u (a - c)))
  even : ∀ i, ∃ (j : ι) (u : K), ∀ z, θ i (-z) = u * θ j z
  null : ∀ i, ∃ Nu : ι → K, ∀ z, θ i z ^ 4 = ∑ p, (Nu p : ℂ) * θ p (z + z)
  nz : ∀ z, ∃ i, θ i z ≠ 0
  ne : ∃ z, θ o z ≠ 0
  inj : ∀ (x y : Fin n → ℝ) (c : ℂ), (∀ i, θ i (P *ᵥ rc x) = c * θ i (P *ᵥ rc y)) →
    ∀ a, ∃ m : ℤ, x a - y a = m
  imm : ∀ z v (c : ℂ), (∀ i, fderiv ℂ (θ i) z v = c * θ i z) → v = 0
  dep : ∀ t : Option (Fin g) → ι, ∃ Q : MvPolynomial (Option (Fin g)) ℂ, Q ≠ 0 ∧
    ∀ z, θ o z ≠ 0 → MvPolynomial.eval (fun s => θ (t s) z / θ o z) Q = 0
  law : ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ K, σ z = z) → ∀ N : ℕ, N ≠ 0 → ∃ U, Rel σ N U ∧
    (∀ m i, σ (exp (-(1 / 2) * ((η *ᵥ rq N m) ⬝ᵥ (P *ᵥ rq N m))) * θ i (P *ᵥ rq N m))
      = exp (-(1 / 2) * ((η *ᵥ rq N (U *ᵥ m)) ⬝ᵥ (P *ᵥ rq N (U *ᵥ m))))
        * θ i (P *ᵥ rq N (U *ᵥ m))) ∧
    ∀ m m', σ (exp (2 * Real.pi * I * IntMatrixBilinearForm E (rq N m) (zc m')))
      = exp (2 * Real.pi * I * IntMatrixBilinearForm E (rq N (U *ᵥ m)) (zc (U *ᵥ m')))

def Klein.Jets {K : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] {Rel} (Θ : Klein K n g ι Rel) :
    Prop :=
  (∀ k i j, ∃ W : ι → ι → K, ∀ z, pd k (Θ.θ i) z * Θ.θ j z - Θ.θ i z * pd k (Θ.θ j) z
    = ∑ p, ∑ q, (W p q : ℂ) * (Θ.θ p z * Θ.θ q z)) ∧
  ∀ k l, ∃ H : ι → ι → K, ∀ z,
    Θ.θ Θ.o z * pd k (pd l (Θ.θ Θ.o)) z - pd k (Θ.θ Θ.o) z * pd l (Θ.θ Θ.o) z
      = ∑ p, ∑ q, (H p q : ℂ) * (Θ.θ p z * Θ.θ q z)

def IsTateMatrix {V A : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup A] (u : V →+ A)
    (b : Fin n → V) (l : ℕ) [Fact l.Prime] (φ : A → A) (R : Matrix (Fin n) (Fin n) ℤ_[l]) : Prop :=
  ∀ (ν : ℕ) (j : Fin n), φ (u (((l : ℝ) ^ ν)⁻¹ • b j))
    = u (((l : ℝ) ^ ν)⁻¹ • ∑ i, (PadicInt.toZModPow ν (R i j)).val • b i)

def TateForms {V A : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup A] (u : V →+ A)
    (b : Fin n → V) {G : (ℂ ≃+* ℂ) → Prop} (φ : ∀ σ, G σ → A →+ A) (l : ℕ) [Fact l.Prime] (k : ℕ) :
    Set ((Fin (2 * k) → Fin n) → ℚ_[l]) :=
  {e | ∃ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F ∧ ∀ σ (h : G σ), (∀ z ∈ F, σ z = z) →
    ∀ R, IsTateMatrix u b l (φ σ h) R →
      FormFixed (R.map (↑)) (((cyclotomicCharacter ℂ l σ : ℤ_[l]ˣ) : ℤ_[l]) : ℚ_[l]) e}

noncomputable def padicSpan {J : Type} (W : Submodule ℚ (J → ℚ)) (l : ℕ) [Fact l.Prime] :
    Submodule ℚ_[l] (J → ℚ_[l]) :=
  Submodule.span ℚ_[l] ((fun w i => ((w i : ℚ) : ℚ_[l])) '' (W : Set (J → ℚ)))

end MumfordTateTateForms
