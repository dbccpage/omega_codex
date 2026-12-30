import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.KatzMeasure.Defs
noncomputable section
namespace ArtinSoluble.X.Katz
open Matrix Filter Topology NumberField IsDedekindDomain
open L.Op (AdelicCochain Ker Chain Level IsNeat IsComplexCochain IsAbsoluteCochain IsKer IsClass IsFund Exact cap top low adet eulerAt)
open Z.K (cob padicEmb Witt)
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂ auxiliaryObject₂ IsLevelK HasWeights₂)
open scoped Classical
open Z.K (idem psi Induces)
variable {K : Type} [Field K] [NumberField K] {N p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (Φ : Finset (K →+* ℂ)) (S T : Set (RamanujanSelberg.Pl K))

def IsSchwartzBruhat₂ {R : Type} [Zero R] (h : SquareMatrix₂ N (FiniteAdeles₈ K) → R) : Prop := IsLocallyConstant h ∧ HasCompactSupport h

def mix (u l : SquareMatrix₂ N (FiniteAdeles₈ K)) : SquareMatrix₂ N (FiniteAdeles₈ K) := idem T • u + idem Tᶜ • l

def integralMatricesOff : Set (SquareMatrix₂ N (FiniteAdeles₈ K)) := {y | ∀ w ∉ S, ∀ i j, ‖y i j w‖ ≤ 1}

def selfDual : ℝ := (√(∏ᶠ w ∈ T, (Ideal.absNorm w.asIdeal : ℝ) ^ multiplicity w.asIdeal (differentIdeal ℤ (𝓞 K))))⁻¹

def mean (h : SquareMatrix₂ N (FiniteAdeles₈ K) → ℂ) : ℂ := Classical.epsilon fun c => ∀ Λ Λ₀ : AddSubgroup (SquareMatrix₂ N (FiniteAdeles₈ K)), (Λ₀ : Set (SquareMatrix₂ N (FiniteAdeles₈ K))) = integralMatricesOff ∅ →
  IsOpen (Λ : Set (SquareMatrix₂ N (FiniteAdeles₈ K))) → Λ ≤ Λ₀ → (∀ x, ∀ y ∈ Λ, h (x + y) = h x) → Λ.relIndex Λ₀ * c = ∑ᶠ x : _ ⧸ Λ, h x.out

def ft (h : SquareMatrix₂ N (FiniteAdeles₈ K) → ℂ) (l : SquareMatrix₂ N (FiniteAdeles₈ K)) : ℂ :=
  selfDual T ^ (N * N) * mean ((integralMatricesOff T).indicator fun u => h (mix T u l) * psi K (-(idem T * (u * l).trace)))

def pull (a a' : FiniteAdelicGeneralLinear₂ K N) (y : SquareMatrix₂ N (FiniteAdeles₈ K)) : SquareMatrix₂ N (FiniteAdeles₈ K) := mix T (a'⁻¹.val * y * a.val) (a⁻¹.val * y * a'.val)

def Reads (x : FiniteAdelicGeneralLinear₂ K N) (y : SquareMatrix₂ N (FiniteAdeles₈ K)) : Prop := idem S • y = idem S • mix T x⁻¹.val x.val

def cut {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} {R : Type} [Zero R] (f : U → R) (y : SquareMatrix₂ N (FiniteAdeles₈ K)) : R :=
  if h : y ∈ integralMatricesOff S ∧ ∃ x : U, Reads S T x.1 y then f h.2.choose else 0

def std {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} (κ : U →* ℂˣ) : SquareMatrix₂ N (FiniteAdeles₈ K) → ℂ := ft T (cut S T fun u => (κ u : ℂ))

def per (N : ℕ) (Ω : (K →+* ℂ) → ℂ_[p]) (n : (K →+* ℂ) → ℕ) : ℂ_[p] :=
  ∏ σ ∈ Φ, (Ω σ)⁻¹ ^ (n σ + N * N) * (ι (2 * Real.pi * Complex.I) / Ω σ) ^ n (ComplexEmbedding.conjugate σ)

variable {Φ} in
def move (γ γ' : GL (Fin N) K) (α : Fra Φ N) : Fra Φ N := fun l u =>
  (∏ σ ∈ Φ, σ (γ * γ'⁻¹).val.det) ^ N * α (γ⁻¹ * l * γ') fun σ => γ'⁻¹.val.map σ.1 * u σ * γ.val.map σ.1

structure IsDist {Y : Type} [TopologicalSpace Y] (μ : (Y → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) : Prop where
  bound : ∀ f, Continuous f → HasCompactSupport f → ∀ r : ℝ, (∀ x, ‖f x‖ ≤ r) → ‖μ f‖ ≤ r
  witt : ∀ f, Continuous f → HasCompactSupport f → (∀ x, f x ∈ Witt p) → μ f ∈ Witt p

def places : Set (RamanujanSelberg.Pl K) := {w | ∃ σ ∈ Φ, Induces ι σ w}

def Cocycle (N : ℕ) (Ω : (K →+* ℂ) → ℂ_[p]) : Prop := ∀ a a' : FiniteAdelicGeneralLinear₂ K N,
  ∃ (μ : List (GL (Fin N) K × GL (Fin N) K) → (SquareMatrix₂ N (FiniteAdeles₈ K) → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) (β : List (GL (Fin N) K × GL (Fin N) K) → Fra Φ N →ₛₗ[ι] ℂ_[p]),
    (∀ t, IsDist (μ t)) ∧ (∀ t, ¬ L.Op.Spans (t.map Prod.snd) → μ t = 0) ∧ β [] = 0 ∧
    (∀ γ γ', (∀ w, cpt w (a⁻¹ * iK K N γ * a) ∈ RamanujanSelberg.KO w N) → (∀ w, cpt w (a'⁻¹ * iK K N γ' * a') ∈ RamanujanSelberg.KO w N) →
      ∀ t α, β (t.map ((γ, γ') * ·)) (move γ γ' α) = β t α) ∧
    ∀ h : SquareMatrix₂ N (FiniteAdeles₈ K) → ℂ, IsSchwartzBruhat₂ h → (∀ y, h y ≠ 0 → ∃ x, (∀ w, cpt w x ∈ RamanujanSelberg.KO w N) ∧ Reads (places ι .univ) T x (pull T a a' y)) →
      ∀ (Q : (K →+* ℂ) → MvPolynomial (Fin N × Fin N) ℂ) (n : (K →+* ℂ) → ℕ), (∀ σ, (Q σ).IsHomogeneous (n σ)) → ∀ t, t.length = top K N →
        (μ t fun y => ι (h y) * ∏ σ, ev ι (y.map (padicEmb ι σ)) (Q σ)) =
          per ι Φ N Ω n * (ι (gau t (polynomialWeightFraction Φ (ft T h) Q)) + cob (β · (polynomialWeightFraction Φ (ft T h) Q)) t)

structure IsMod : Prop where
  type : IsType Φ
  fin : S.Finite
  sub : T ⊆ S
  above : ∀ σ w, Induces ι σ w → w ∈ S ∧ (σ ∈ Φ ↔ w ∈ T)

structure IsContinuousOfComponents {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} (f : U → ℂ_[p]) : Prop where
  cont : Continuous f
  dep : ∀ x y : U, (∀ w ∈ S, cpt w x.1 = cpt w y.1) → f x = f y

structure Kernel (p : ℕ) [Fact p.Prime] (U : Subgroup (FiniteAdelicGeneralLinear₂ K N)) where
  m : List (GL (Fin N) K × GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → FiniteAdelicGeneralLinear₂ K N → (U → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]
  bound : ∀ f, IsContinuousOfComponents S f → ∀ r : ℝ, (∀ x, ‖f x‖ ≤ r) → ∀ t a a', ‖m t a a' f‖ ≤ r
  witt : ∀ f, IsContinuousOfComponents S f → (∀ x, f x ∈ Witt p) → ∀ t a a', m t a a' f ∈ Witt p
  deg : ∀ t, t.length ≠ top K N → m t = 0
  rel : ∀ t, ¬ L.Op.Spans (t.map Prod.snd) → m t = 0
  left : ∀ f, IsContinuousOfComponents S f → ∀ γ γ' t a a', m (t.map ((γ, γ') * ·)) (iK K N γ * a) (iK K N γ' * a') f = m t a a' f
  right : ∀ f, IsContinuousOfComponents S f → ∀ (u u' : U) t a a', m t (a * u) (a' * u') f = m t a a' fun x => f (u⁻¹ * x * u')
  closed : ∀ f, IsContinuousOfComponents S f → ∀ a a', cob (m · a a' f) = 0

end ArtinSoluble.X.Katz
