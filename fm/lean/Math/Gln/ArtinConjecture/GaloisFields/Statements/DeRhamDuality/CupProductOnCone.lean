import Gln.ArtinConjecture.GaloisFields.Statements.DeRhamDuality.StraightSimplexDeRhamMap
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.CupProductOnCone
open ArtinGalois.Z
variable {K : Type} [Field K] [NumberField K] {N : ℕ}
def determinantSlab (X : Setup K N) (a : FiniteAdelicGeneralLinear₂ K N) : Set X.H :=
  {y | 1 ≤ X.detProduct₂ y * Setup.adet a ∧ X.detProduct₂ y * Setup.adet a ≤ Real.exp 1}
def wedgeProductValue (X : Setup K N) (β : X.ValuedDifferentialForm X.q') (η : X.ValuedDifferentialForm X.q) (x : X.H) (a : FiniteAdelicGeneralLinear₂ K N) (w : Fin (X.q' + X.q) → X.H) : ℂ :=
  ((X.q'.factorial * X.q.factorial : ℕ) : ℂ)⁻¹ * ∑ τ : Equiv.Perm (Fin X.q' ⊕ Fin X.q),
    ((Equiv.Perm.sign τ : ℤ) : ℂ) * (β x a (fun i => w (finSumFinEquiv (τ (.inl i)))) ⬝ᵥ
      η x a (fun i => w (finSumFinEquiv (τ (.inr i)))))
def reindexedSimplexVertices (X : Setup K N) (hm : X.q + X.q' + 1 = Fintype.card X.ι) (σ : Fin (Fintype.card X.ι) → X.Z) :
    Fin (X.q' + X.q + 1) → X.H := fun i => (σ (Fin.cast (by omega) i)).1
def sint (X : Setup K N) (hm : X.q + X.q' + 1 = Fintype.card X.ι) (β : X.ValuedDifferentialForm X.q') (η : X.ValuedDifferentialForm X.q) (a : FiniteAdelicGeneralLinear₂ K N)
    (σ : Fin (Fintype.card X.ι) → X.Z) : ℂ :=
  ∫ t in Setup.simp (X.q' + X.q), wedgeProductValue X β η (X.pt (reindexedSimplexVertices X hm σ) t) a (fun i => reindexedSimplexVertices X hm σ i.succ - reindexedSimplexVertices X hm σ 0)
def capTerm (X : Setup K N) (hm : X.q + X.q' + 1 = Fintype.card X.ι) (β : X.ValuedDifferentialForm X.q') (η : X.ValuedDifferentialForm X.q) (a : FiniteAdelicGeneralLinear₂ K N)
    (σ : Fin (Fintype.card X.ι) → X.Z) : ℂ :=
  let back : Fin (X.q' + 1) → X.H := fun b => (σ ⟨X.q + b.val, by have := b.isLt; omega⟩).1
  ∫ t in Setup.simp X.q', β (X.pt back t) a (fun i => back i.succ - back 0) ⬝ᵥ
    X.straightSimplexDeRhamMap η a (fun i : Fin (X.q + 1) => (σ ⟨i.val, by have := i.isLt; omega⟩).1)
def CupFund : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N) (o : Fin (Fintype.card X.ι) ≃ X.ι)
  (D : Set X.Z) (η : X.ValuedDifferentialForm X.q) (c : ℝ) ch, X.IsStrictFundamentalDomain D → X.Closed false η → X.Std →
    (∀ x ∈ X.cone, ∀ a, X.Short c (x, QuotientGroup.mk a) → η x a = 0) → X.IsFund o c ch →
    ∀ β : X.ValuedDifferentialForm X.q', X.Closed0 true β →
      X.pair D β η = ∑ σ ∈ ch.support, ((ch σ * X.orient o σ : ℤ) : ℂ) *
        ∫ y in X.openSimplexCone σ ∩ determinantSlab X (X.tag σ).out, X.top y (β y (X.tag σ).out) (η y (X.tag σ).out)
def ConeRad : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X₀ : Setup K N)
  (o₀ : Fin (Fintype.card X₀.ι) ≃ X₀.ι), ∃ ε : ℤˣ, ∀ (X : Setup K N) (o : Fin (Fintype.card X.ι) ≃ X.ι)
    (hm : X.q + X.q' + 1 = Fintype.card X.ι), Fix X X₀ → HEq o o₀ →
    ∀ (η : X.ValuedDifferentialForm X.q) (β : X.ValuedDifferentialForm X.q'), X.Closed0 false η → X.Closed0 true β →
    ∀ (a : FiniteAdelicGeneralLinear₂ K N) (σ : Fin (Fintype.card X.ι) → X.Z), (∀ i, (σ i).1 ∈ X.cone) →
      ((X.orient o σ : ℤ) : ℂ) * ∫ y in X.openSimplexCone σ ∩ determinantSlab X a, X.top y (β y a) (η y a) =
        ((ε : ℤ) : ℂ) * sint X hm β η a σ
def AlexanderWhitneyHomotopy : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X₀ : Setup K N), ∃ ε : ℤˣ,
  ∀ (X : Setup K N) (hm : X.q + X.q' + 1 = Fintype.card X.ι), Fix X X₀ →
    ∀ (η : X.ValuedDifferentialForm X.q) (c : ℝ), X.Closed false η → X.Std →
    (∀ x ∈ X.cone, ∀ a, X.Short c (x, QuotientGroup.mk a) → η x a = 0) → ∀ β : X.ValuedDifferentialForm X.q', X.Closed0 true β →
    ∃ G : (Fin (Fintype.card X.ι - 1) → X.Z) → ℂ, (∀ g t, G (fun a => X.vertexAction₂ g (t a)) = G t) ∧
      (∀ t, X.Bdc c (Finset.univ.image t) → G t = 0) ∧
      ∀ (e : Fintype.card X.ι = Fintype.card X.ι - 1 + 1) (σ : Fin (Fintype.card X.ι) → X.Z),
        (∀ i, (σ i).1 ∈ X.cone) → (∀ i j, (σ i).2 = (σ j).2) →
        sint X hm β η (X.tag σ).out σ = ((ε : ℤ) : ℂ) * capTerm X hm β η (X.tag σ).out σ +
          ∑ k : Fin (Fintype.card X.ι - 1 + 1), (-1 : ℂ) ^ k.val * G (fun a => σ (e ▸ k.succAbove a))
def CupConeJ : Prop := CupFund → ConeRad → AlexanderWhitneyHomotopy → CupCone
end ArtinGalois.CupProductOnCone
