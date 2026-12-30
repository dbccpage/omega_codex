import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ShuffleProductCycle.PrismRayForm
import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.DifferentialForms
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.EilenbergZilber.GridPathsSlantProduct
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K ArtinGalois.Z
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.z6cyc2

def affineSimplexMap {F : Type} [AddCommGroup F] [Module ℝ F] {n : ℕ} (V : Fin (n + 1) → F) (u : Fin n → ℝ) : F :=
  V 0 + ∑ i, u i • (V i.succ - V 0)

def SmoothClosedRayForm : Prop := T1a → ThetaDecayAtZero → T2 → ∀ (J : Type) [Fintype J] [DecidableEq J] (α : Frac J), Good α →
  ∀ (n : ℕ) (e : J ≃ Option (Fin n)), ∃ β : (J → J → ℂ) → (J → J → ℂ) [⋀^Fin n]→L[ℝ] ℂ,
    ContDiffOn ℝ ∞ β (Dom J) ∧ (∀ H ∈ Dom J, extDeriv β H = 0) ∧
    ∀ H ∈ Dom J, ∀ v, β H v = ray (e.symm none) α H (fun i => (e i).elim 0 v)

def GaussRay : Prop := T1a → ThetaDecayAtZero → T2 → ∀ (J : Type) [Fintype J] [DecidableEq J] (n : ℕ) (e : J ≃ Option (Fin n))
  (o : J ≃ Fin (n + 1)), ∃ κ : ℤˣ, ∀ α : Frac J, Good α → ∀ V : Fin (n + 1) → J → J → ℂ, (∀ k, V k ∈ Dom J) →
    ∫ u in Setup.simp n, ray (e.symm none) α (affineSimplexMap V u) (fun i => (e i).elim 0 fun m => V m.succ - V 0) =
      (κ : ℂ) * gauss (fun i => Matrix.of (V (o i))) α

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

def PairFormDerivative : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N), ∀ x ∈ X.cone, ∀ x' ∈ X.cone,
  ContDiffAt ℝ ∞ (fun p : X.H × X.H => F0 X p.1 p.2) (x, x') ∧
    ∀ w, fderiv ℝ (fun p : X.H × X.H => F0 X p.1 p.2) (x, x') w = X.formDerivative x x' w

section gen
variable {W E : Type} [AddCommGroup W] [Module ℝ W] [AddCommGroup E] [Module ℝ E]

def curvedCell (G : W × W → E) {n : ℕ} (l : List (W × W)) (u : Fin n → ℝ) : E :=
  G (affineSimplexMap (fun k : Fin (n + 1) => (l.getD k 0).1) u, affineSimplexMap (fun k : Fin (n + 1) => (l.getD k 0).2) u)

def affineCell (G : W × W → E) {n : ℕ} (l : List (W × W)) (u : Fin n → ℝ) : E :=
  affineSimplexMap (fun k : Fin (n + 1) => G (l.getD k 0)) u

def straightLineCellHomotopy (G : W × W → E) {n : ℕ} (l : List (W × W)) (z : ℝ × (Fin n → ℝ)) : E :=
  (1 - z.1) • curvedCell G l z.2 + z.1 • affineCell G l z.2

end gen

def EilenbergZilberPrism : Prop := Tri → HomInv → ∀ (W E : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] (O : Set E) (S : Set W), IsOpen O → Convex ℝ O → Convex ℝ S →
  ∀ G : W × W → E, (∀ x ∈ S, ∀ x' ∈ S, ContDiffAt ℝ ∞ G (x, x') ∧ G (x, x') ∈ O) →
  ∀ (q q' m : ℕ) (h : q + q' = m + 1) (β : E → E [⋀^Fin (q + q')]→L[ℝ] ℂ), ContDiffOn ℝ ∞ β O →
    (∀ H ∈ O, extDeriv β H = 0) → ∀ (y' : Fin (q + 1) → W) (y : Fin (q' + 1) → W), (∀ i, y' i ∈ S) → (∀ i, y i ∈ S) →
    ∫ t in Setup.simp q, ∫ t' in Setup.simp q', β (G (affineSimplexMap y' t, affineSimplexMap y t'))
      (Fin.append (fun i => fderiv ℝ (fun p : (Fin q → ℝ) × (Fin q' → ℝ) => G (affineSimplexMap y' p.1, affineSimplexMap y p.2)) (t, t')
        (Pi.single i 1, 0)) fun i => fderiv ℝ (fun p : (Fin q → ℝ) × (Fin q' → ℝ) => G (affineSimplexMap y' p.1, affineSimplexMap y p.2))
          (t, t') (0, Pi.single i 1)) =
    ArtinGaloisProofs.EilenbergZilberSlant.sh (List.ofFn y') (List.ofFn y) (fun l => simplexFormIntegral β (affineCell G l)) -
      ArtinGaloisProofs.EilenbergZilberSlant.sh (List.ofFn y') (List.ofFn y) (cob fun l => prism (h ▸ β) (straightLineCellHomotopy G l))

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

def rayFormSlotEquiv {J : Type} {q q' : ℕ} (b : J ≃ Fin q ⊕ Fin q' ⊕ Unit) : J ≃ Option (Fin (q + q')) :=
  b.trans ((Equiv.sumAssoc _ _ _).symm.trans (((finSumFinEquiv).sumCongr (Equiv.refl Unit)).trans
    (Equiv.optionEquivSumPUnit _).symm))

def eb (X : Setup K N) (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit) : X.ι ≃ Option (Fin (X.q + X.q')) := rayFormSlotEquiv b

def fractionRayForm (X : Setup K N) (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit) (α : Frac X.ι) (H : X.ι → X.ι → ℂ)
    (v : Fin (X.q + X.q') → X.ι → X.ι → ℂ) : ℂ :=
  ray (j0 X b) α H (fun i => (eb X b i).elim 0 v)

def prR (X : Setup K N) (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit) (α : Frac X.ι) (h : 0 < X.q + X.q')
    (l : List (X.H × X.H)) : ℂ :=
  ∫ s in (0 : ℝ)..1, ∫ t in Setup.simp (X.q + X.q' - 1),
    fractionRayForm X b α (straightLineCellHomotopy (fun p : X.H × X.H => F0 X p.1 p.2) l (s, t)) fun i =>
      (Fin.cons (fderiv ℝ (straightLineCellHomotopy (fun p : X.H × X.H => F0 X p.1 p.2) l) (s, t) (1, 0)) fun k =>
        fderiv ℝ (straightLineCellHomotopy (fun p : X.H × X.H => F0 X p.1 p.2) l) (s, t) (0, Pi.single k 1) :
          Fin (X.q + X.q' - 1 + 1) → X.ι → X.ι → ℂ) (Fin.cast (by omega) i)

def TlR (X : Setup K N) (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit)
    (P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ) (φ : Setup.Test (K := K) (N := N))
    (c : FiniteAdelicGeneralLinear₂ K N × (Fin (X.q' + 1) → X.H)) (v : X.δ → ℂ) (a : FiniteAdelicGeneralLinear₂ K N) (y : Fin X.q → X.H) : X.δ → ℂ :=
  if h : 0 < X.q + X.q' then fun k =>
    ArtinGaloisProofs.EilenbergZilberSlant.sh (List.ofFn y) (List.ofFn c.2) (prR X b (X.frac P φ a c.1 (Pi.single k 1) v) h) else 0

def TrR (X : Setup K N) (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit)
    (P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ) (φ : Setup.Test (K := K) (N := N))
    (c' : FiniteAdelicGeneralLinear₂ K N × (Fin (X.q + 1) → X.H)) (v' : X.δ → ℂ) (a : FiniteAdelicGeneralLinear₂ K N) (y : Fin X.q' → X.H) : X.δ → ℂ :=
  if h : 0 < X.q + X.q' then fun k =>
    ArtinGaloisProofs.EilenbergZilberSlant.sh (List.ofFn c'.2) (List.ofFn y) (prR X b (X.frac P φ c'.1 a v' (Pi.single k 1)) h) else 0

def SideLE : Prop := T1a → ThetaDecayAtZero → T2 → PullbackHasSum → ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N) b P φ,
  X.IsPol P → X.IsTest φ →
  (∀ (h : 0 < X.q + X.q') c v a y v', (∀ i, c.2 i ∈ X.cone) → (∀ i, y i ∈ X.cone) →
    TlR X b P φ c v a y ⬝ᵥ v' = ArtinGaloisProofs.EilenbergZilberSlant.sh (List.ofFn y) (List.ofFn c.2) (prR X b (X.frac P φ a c.1 v' v) h)) ∧
  (∀ (h : 0 < X.q + X.q') c' v' a y v, (∀ i, c'.2 i ∈ X.cone) → (∀ i, y i ∈ X.cone) →
    TrR X b P φ c' v' a y ⬝ᵥ v = ArtinGaloisProofs.EilenbergZilberSlant.sh (List.ofFn c'.2) (List.ofFn y) (prR X b (X.frac P φ c'.1 a v' v) h)) ∧
  (∀ c v, (∀ i, c.2 i ∈ X.cone) → ∀ g a, ∀ u ∈ X.U, ∀ y, (∀ i, y i ∈ X.cone) →
    TlR X b P φ c v (iK K N g * a * u) (fun i => X.act g (y i)) = X.ρ false g *ᵥ TlR X b P φ c v a y) ∧
  (∀ c' v', (∀ i, c'.2 i ∈ X.cone) → ∀ g a, ∀ u ∈ X.U, ∀ y, (∀ i, y i ∈ X.cone) →
    TrR X b P φ c' v' (iK K N g * a * u) (fun i => X.act g (y i)) = X.ρ true g *ᵥ TrR X b P φ c' v' a y)


def SideLin : Prop := T1a → ThetaDecayAtZero → T2 → PullbackHasSum → ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N) b P φ,
  X.IsPol P → X.IsTest φ →
  (∀ (h : 0 < X.q + X.q') c v a y v', (∀ i, c.2 i ∈ X.cone) → (∀ i, y i ∈ X.cone) →
    TlR X b P φ c v a y ⬝ᵥ v' = ArtinGaloisProofs.EilenbergZilberSlant.sh (List.ofFn y) (List.ofFn c.2) (prR X b (X.frac P φ a c.1 v' v) h)) ∧
  (∀ (h : 0 < X.q + X.q') c' v' a y v, (∀ i, c'.2 i ∈ X.cone) → (∀ i, y i ∈ X.cone) →
    TrR X b P φ c' v' a y ⬝ᵥ v = ArtinGaloisProofs.EilenbergZilberSlant.sh (List.ofFn c'.2) (List.ofFn y) (prR X b (X.frac P φ c'.1 a v' v) h))

def SideEqv : Prop := T1a → ThetaDecayAtZero → T2 → PullbackHasSum → ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N) b P φ,
  X.IsPol P → X.IsTest φ →
  (∀ c v, (∀ i, c.2 i ∈ X.cone) → ∀ g a, ∀ u ∈ X.U, ∀ y, (∀ i, y i ∈ X.cone) →
    TlR X b P φ c v (iK K N g * a * u) (fun i => X.act g (y i)) = X.ρ false g *ᵥ TlR X b P φ c v a y) ∧
  (∀ c' v', (∀ i, c'.2 i ∈ X.cone) → ∀ g a, ∀ u ∈ X.U, ∀ y, (∀ i, y i ∈ X.cone) →
    TrR X b P φ c' v' (iK K N g * a * u) (fun i => X.act g (y i)) = X.ρ true g *ᵥ TrR X b P φ c' v' a y)

theorem sideLE_of (hl : SideLin) (he : SideEqv) : SideLE := by
  intro h1 h2 h3 h4 K _ _ N X b P φ hP hφ
  obtain ⟨a1, a2⟩ := hl h1 h2 h3 h4 K N X b P φ hP hφ
  obtain ⟨e1, e2⟩ := he h1 h2 h3 h4 K N X b P φ hP hφ
  exact ⟨a1, a2, e1, e2⟩

end ArtinGaloisProofs.z6cyc2
