import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.TorsionCongruence.LimitConeStatements

open Filter Topology Matrix Fintype
open scoped NNReal
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone

def LeastNormPointOfOrbitHull : Prop := ∀ (X : Type) [MetricSpace X] [Hadamard X] [HCone X] (ι : Type) (φ : ι → X → X) (F : X),
  (∀ i, Isometry (φ i) ∧ ∀ (c : ℝ≥0) x, φ i (c • x) = c • φ i x) → ∃ u, (∀ i, φ i u = u) ∧ nrm u ^ 2 ≤ ip u F ∧
    ∀ K : Set X, IsClosed K → Hadamard.GConvex K → F ∈ K → (∀ i, ∀ x ∈ K, φ i x ∈ K) → u ∈ K

def FolnerAlmostFixedPoint : Prop := ∀ (X : Type) [MetricSpace X] [Hadamard X] (n : ℕ) (s : (Fin n → ℤ) → X → X),
  (∀ a, Isometry (s a)) → (∀ a b x, s (a + b) x = s a (s b x)) → ∀ (p : X) (δ : ℝ) (ϱ R : ℕ), 0 < ϱ → R ≤ ϱ →
  (∀ a : Fin n → ℤ, (∀ i, |a i| ≤ 2 * (ϱ : ℤ)) → dist p (s a p) ≤ δ) →
  ∃ κ, dist κ p ≤ δ ∧ ∀ a : Fin n → ℤ, (∀ i, |a i| ≤ (R : ℤ)) → dist κ (s a κ) ≤ 2 * δ * n * R / ϱ

section Fourier
variable {n N : ℕ} [NeZero N] {G : Type} [Group G] {R : Type} [Field R]
def chr (ζ : R) (a P : Fin n → ZMod N) : R := ζ ^ (a ⬝ᵥ P).val
def fourierOperator₂ (ζ : R) (s : (Fin n → ZMod N) → G) (f : (Fin n → ZMod N) → R) : Matrix G G R :=
  ∑ a, ((∑ P, f P * chr ζ (-a) P) / (N : R) ^ n) • rightTranslationMatrix₂ R (s a)
end Fourier

open Classical in
structure FourLaws (n N : ℕ) [NeZero N] {G : Type} [Group G] [Fintype G] (s : (Fin n → ZMod N) → G) : Prop where
  prm_mul : ∀ (R : Type) [CommRing R] (k k' : G), rightTranslationMatrix₂ R (k * k') = rightTranslationMatrix₂ R k * rightTranslationMatrix₂ R k' ∧ rightTranslationMatrix₂ R (1 : G) = 1
  prm_bd : ∀ k : G, CBdOn 0 (rightTranslationMatrix₂ ℂ k) 0
  mul : ∀ {R : Type} [Field R] {ζ : R}, IsPrimitiveRoot ζ N → ∀ f f', fourierOperator₂ ζ s (f * f') = fourierOperator₂ ζ s f * fourierOperator₂ ζ s f'
  chr : ∀ {R : Type} [Field R] {ζ : R}, IsPrimitiveRoot ζ N → ∀ a, fourierOperator₂ ζ s (chr ζ a) = rightTranslationMatrix₂ R (s a)
  one : ∀ {R : Type} [Field R] {ζ : R}, IsPrimitiveRoot ζ N → fourierOperator₂ ζ s 1 = 1
  sub : ∀ {R : Type} [Field R] (ζ : R) f f', fourierOperator₂ ζ s (f - f') = fourierOperator₂ ζ s f - fourierOperator₂ ζ s f'
  sum : ∀ {R J : Type} [Field R] [Fintype J] (ζ : R) (c : J → R) (f : J → (Fin n → ZMod N) → R),
    fourierOperator₂ ζ s (fun P => ∑ j, c j * f j P) = ∑ j, c j • fourierOperator₂ ζ s (f j)
  map : ∀ {R R' : Type} [Field R] [Field R'] (σ : R →+* R') (ζ : R) f, (fourierOperator₂ ζ s f).map σ = fourierOperator₂ (σ ζ) s (σ ∘ f)
  int : ∀ {L : Type} [Field L] [NumberField L] {ζ : L}, IsPrimitiveRoot ζ N → ∀ (f : (Fin n → ZMod N) → L) (c : ℝ),
    (∀ P, IsIntegral ℤ (f P) ∧ ∀ σ : L →+* ℂ, ‖σ (f P)‖ ≤ c) → ∀ g g',
    IsIntegral ℤ ((((N : L) ^ n) • fourierOperator₂ ζ s f) g g') ∧ ∀ σ : L →+* ℂ, ‖σ ((((N : L) ^ n) • fourierOperator₂ ζ s f) g g')‖ ≤ N ^ n * c
  bd : ∀ {ζ : ℂ}, IsPrimitiveRoot ζ N → ∀ (f : (Fin n → ZMod N) → ℂ) (h : ℝ), (∀ P, ‖f P‖ ≤ Real.exp h) →
    CBdOn (h + n * Real.log N) (fourierOperator₂ ζ s f) 0
  off : ∀ {ζ : ℂ}, IsPrimitiveRoot ζ N → ∀ (Bad : Finset (Fin n → ZMod N)), ∃ b : Matrix G G ℂ,
    b.rank * N ^ n ≤ Bad.card * card G ∧ ∀ (f : (Fin n → ZMod N) → ℂ) (h : ℝ), (∀ P ∉ Bad, ‖f P‖ ≤ Real.exp h) →
      CBdOn (h + n * Real.log N) (fourierOperator₂ ζ s f) b
def FourierOperatorStatement : Prop := ∀ (n N : ℕ) [NeZero N] {G : Type} [Group G] [Fintype G] (s : (Fin n → ZMod N) → G),
  (∀ a b, s (a + b) = s a * s b) → Function.Injective s → FourLaws n N s

def cell {R : Type} {N : ℕ} (M : R → ℕ) (Z : R → ZMod N) : R → ℕ := fun ρ => (Z ρ).val / M ρ
def res {N : ℕ} (M : ℕ) (z : ZMod N) : ℕ := z.val % M

def BoundedCellShift : Prop := ∀ (Ω R : Type) [Fintype Ω] [Fintype R] (N : ℕ) [NeZero N] (M : R → ℕ), (∀ ρ, M ρ ∣ N) →
  ∀ (Y : Setoid Ω) (Z : Ω → R → ZMod N) (c : ℕ),
  (∀ ω ω', Y ω ω' → ∀ ρ, ∃ d : ℤ, |d| ≤ c * M ρ ∧ Z ω' ρ = Z ω ρ + d) →
  Det ((2 * c + 1) ^ card R) Y (Setoid.ker fun ω => cell M (Z ω))

def ShiftedSumNormUpperBound : Prop := ∀ (A : Arith) (Ω R : Type) [Fintype Ω] [Fintype R] (Ps : PartitionPartySystem A Ω) (N : ℕ) [NeZero N]
  (μ : R → ℕ), (∀ ρ, μ ρ ∣ N) → ∀ (J : ℕ) (Z : Ω → R → ZMod N) (ξ : Ω → Fin J → ∀ ρ, Fin (μ ρ)),
  Unif (fun ω => (Z ω, ξ ω)) → ∀ x : ℕ → A.M.F,
  (∀ j : Fin J, x j = Ps.F (Setoid.ker fun ω ρ => Z ω ρ + ((ξ ω j ρ : ℕ) : ZMod N))) →
  nrm (boxSum x J) ≤ √(J ^ 2 * ∑ ρ, Real.log (N / μ ρ) + J * ∑ ρ, Real.log (μ ρ)) + J * (4 * √(card R))

def FinalConeStatement : Prop := ∀ (R : Type) [Fintype R] (ψ : R → ℤ), (∃ v : R → ℤ, ψ ⬝ᵥ v = 1) → ∃ C₀ : ℝ,
  ∀ (A : Arith) (Ω Γ : Type) [Fintype Ω] [Fintype Γ] (Ps : PartitionPartySystem A Ω) (N lam I N₀ : ℕ) [NeZero N₀],
  N₀ = N * lam ^ I → ∀ (E Z : Ω → R → ZMod N₀) (w : Ω → Γ), Unif (fun ω => (E ω, Z ω, w ω)) →
  ∀ (e η : R → ℤ), (∀ ρ, |e ρ| * lam ^ I ≤ N) →
  ∀ (Y : Ω → ZMod N₀) (E'' : Ω → R → ZMod N₀), (∀ ω, Y ω = ∑ ρ, (ψ ρ : ZMod N₀) * Z ω ρ) →
  (∀ ω ρ, E'' ω ρ = E ω ρ - ((e ρ - N * η ρ : ℤ) : ZMod N₀) * Y ω) →
  ∀ (Pi x x'' : A.M.F),
  Pi = boxSum (fun b => Ps.F (Setoid.ker fun ω => (fun ρ => res (N * lam ^ b) (E'' ω ρ), res (lam ^ b) (Y ω)))) I →
  x = Ps.F (Setoid.ker fun ω => (cell (fun _ => N) (E ω), cell (fun _ => lam ^ I) (Z ω), w ω)) →
  x'' = Ps.F (Setoid.ker fun ω => (cell (fun _ => N) (E'' ω), cell (fun _ => lam ^ I) (Z ω), w ω)) →
  ((∀ ρ, (lam : ℤ) ∣ η ρ) → dist (x ⊞₂ Pi) (x'' ⊞₂ Pi) ≤ C₀) ∧
  ((∃ ρ, IsCoprime (η ρ) lam) → √(2 * I * Real.log lam) - C₀ ≤ dist (x ⊞₂ Pi) (x'' ⊞₂ Pi))

end HeightLimitLattices
