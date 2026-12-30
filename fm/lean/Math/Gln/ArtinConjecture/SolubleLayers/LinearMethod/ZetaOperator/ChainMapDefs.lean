import Gln.ArtinConjecture.GaloisFields.Statements.ZetaTower.ZetaOperator
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.GaussThetaCocycle
noncomputable section
open Matrix Filter Topology NumberField IsDedekindDomain
namespace ArtinSoluble.L.Op
open Z.K (cob)
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂)
variable (K : Type) [Field K] [NumberField K] (N : ℕ) (R δ δ' : Type) [CommRing R] [Fintype δ] [DecidableEq δ] [Fintype δ'] [DecidableEq δ']

abbrev AdelicCochain : Type := List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → δ → R

abbrev Ker : Type := List (GL (Fin N) K × GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → FiniteAdelicGeneralLinear₂ K N → Matrix δ' δ R

abbrev Chain : Type := List (GL (Fin N) K) × FiniteAdelicGeneralLinear₂ K N →₀ ℤ

def top : ℕ := N * N * (Module.finrank ℚ K / 2)

def low : ℕ := N.choose 2 * (Module.finrank ℚ K / 2)

variable {K N} in
structure IsNeat (U : Subgroup (FiniteAdelicGeneralLinear₂ K N)) : Prop where
  isOpen : IsOpen (U : Set (FiniteAdelicGeneralLinear₂ K N))
  compact : IsCompact (U : Set (FiniteAdelicGeneralLinear₂ K N))
  free : ∀ (γ : GL (Fin N) K) (a : FiniteAdelicGeneralLinear₂ K N), a⁻¹ * iK K N γ * a ∈ U → IsOfFinOrder γ → γ = 1

structure Level where
  U : Subgroup (FiniteAdelicGeneralLinear₂ K N)
  neat : IsNeat U
  σ : U →* Matrix δ δ R

variable {K N R δ δ'} {A I I' : Type} [AddCommGroup A]

structure Level.IsCo (L : Level K N R δ) (η : AdelicCochain K N R δ) : Prop where
  nil : η [] = 0
  left : ∀ γ s a, η (s.map (γ * ·)) (iK K N γ * a) = η s a
  right : ∀ (u : L.U) s a, η s (a * u) = η s a ᵥ* L.σ u

def Exact (C : AdelicCochain K N R δ → Prop) (η : AdelicCochain K N R δ) : Prop := ∃ θ, C θ ∧ cob θ = η

def NullHtpy (L : Level K N R δ) (L' : Level K N R δ') (f : AdelicCochain K N R δ' → AdelicCochain K N R δ) : Prop :=
  ∃ D : AdelicCochain K N R δ' →ₗ[R] AdelicCochain K N R δ, ∀ η, L'.IsCo η → L.IsCo (D η) ∧ f η = cob (D η) + D (cob η)

def toCo {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} {ρ : Representation R U (δ → R)} {n : ℕ} (c : (Fin n → GL (Fin N) K) → ArtinGalois.Z.EquivariantFunctions₃ U ρ) : AdelicCochain K N R δ :=
  fun s a => if s.length = n + 1 then (c fun i => (s.getD i 1)⁻¹ * s.getD (i + 1) 1).1 ((iK K N (s.getD 0 1))⁻¹ * a) else 0

structure IsCor (L : Level K N R δ) (L' : Level K N R δ') (h : FiniteAdelicGeneralLinear₂ K N → Matrix δ' δ R) : Prop where
  compact : HasCompactSupport h
  eqv : ∀ (u : L.U) (u' : L'.U) (x : FiniteAdelicGeneralLinear₂ K N), L'.σ u' * h (u * x * u') * L.σ u = h x

def hecke (U' : Subgroup (FiniteAdelicGeneralLinear₂ K N)) (h : FiniteAdelicGeneralLinear₂ K N → Matrix δ' δ R) (η : AdelicCochain K N R δ') : AdelicCochain K N R δ :=
  fun s a => ∑ᶠ x : FiniteAdelicGeneralLinear₂ K N ⧸ U', η s (a * x.out) ᵥ* h x.out

def sph (w : RamanujanSelberg.Pl K) (y : GL (Fin N) (w.adicCompletion K)) (η : AdelicCochain K N R δ) : AdelicCochain K N R δ :=
  fun s a => ∑ᶠ h ∈ MulAction.orbit (RamanujanSelberg.KO w N) (y : _ ⧸ RamanujanSelberg.KO w N), η s (a * finitePlaceInclusion₂ w h.out)

def eigen {F : Type} [Field F] (w : RamanujanSelberg.Pl K) (H : Polynomial F) (j : ℕ) : F :=
  (-1) ^ j * H.coeff j / (Ideal.absNorm w.asIdeal : F) ^ j.choose 2

structure IsClass {F : Type} [Field F] (C : AdelicCochain K N F δ → Prop) (H : RamanujanSelberg.Pl K → Polynomial F) (η : AdelicCochain K N F δ) : Prop where
  mem : C η
  deg : ∀ s, s.length ≠ low K N + 1 → η s = 0
  closed : cob η = 0
  eig : ∀ᶠ w in cofinite, ∀ ϖ, RamanujanSelberg.Unif w ϖ → ∀ j ≤ N, ∃ n, Exact C ((fun θ => sph w (RamanujanSelberg.blockScalarDiagonal j ϖ) θ - eigen w (H w) j • θ)^[n] η)

def Spans (t : List (GL (Fin N) K)) : Prop := ∀ x : Fin N → K, (∀ γ ∈ t, ∀ i : Fin N, i.val = 0 → (x ᵥ* γ.val) i = 0) → x = 0

def ez (c : List (I × I') → A) : List I → List I' → A
  | [], _ => 0
  | _ :: _, [] => 0
  | x :: s, y :: t => (if s.isEmpty ∧ t.isEmpty then c [(x, y)] else 0) + ez (fun r => c ((x, y) :: r)) s (y :: t) +
      (-1 : ℤ) ^ s.length • ez (fun r => c ((x, y) :: r)) (x :: s) t
termination_by s t => s.length + t.length

def integ (f : Chain K N) (c : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → A) : A := f.sum fun x n => n • c x.1 x.2

def cap (f : Chain K N) (k : Ker K N R δ δ') (η : AdelicCochain K N R δ') : AdelicCochain K N R δ := fun s a =>
  (-1 : ℤ) ^ s.length • integ f fun t a' => η (t.take s.length) a' ᵥ* ez k s (t.drop (s.length - 1)) a a'

structure IsKer (L : Level K N R δ) (L' : Level K N R δ') (r : ℕ) (k : Ker K N R δ δ') : Prop where
  deg : ∀ t, t.length ≠ r → k t = 0
  rel : ∀ t, ¬ Spans (t.map Prod.snd) → k t = 0
  left : ∀ γ t a a', k (t.map (γ * ·)) (iK K N (Prod.fst γ) * a) (iK K N (Prod.snd γ) * a') = k t a a'
  right : ∀ (u : L.U) (u' : L'.U) t a a', L'.σ u' * k t (a * u) (a' * u') = k t a a' * L.σ u

structure IsFund (f : Subgroup (FiniteAdelicGeneralLinear₂ K N) → Chain K N) : Prop where
  deg : ∀ U, ∀ x ∈ (f U).support, x.1.length = top K N
  stokes : ∀ U, IsNeat U → ∀ (A : Type) [AddCommGroup A] (c : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → A), (∀ t, ¬ Spans t → c t = 0) →
    (∀ γ t a, ∀ u ∈ U, c (t.map (γ * ·)) (iK K N γ * a * u) = c t a) → integ (f U) (cob c) = 0
  fubini : ∀ U U', IsNeat U → IsNeat U' → ∀ (A : Type) [AddCommGroup A] (c : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → FiniteAdelicGeneralLinear₂ K N → A), cob c = 0 →
    (∀ t, ¬ Spans t → c t = 0) → (∀ γ t a a', ∀ u ∈ U, ∀ u' ∈ U', c (t.map (γ * ·)) (iK K N γ * a * u) (iK K N γ * a' * u') = c t a a') →
    (∃ C, IsCompact C ∧ ∀ t a a', c t a a' ≠ 0 → a⁻¹ * a' ∈ C) →
    (integ (f U) fun t a => ∑ᶠ a' : FiniteAdelicGeneralLinear₂ K N ⧸ U', c t a a'.out) = integ (f U') fun t a' => ∑ᶠ a : FiniteAdelicGeneralLinear₂ K N ⧸ U, c t a.out a'

end ArtinSoluble.L.Op
