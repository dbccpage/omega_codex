import Gln.ArtinConjecture.GaloisFields.Statements.FundamentalChain.CoveringAndTranslation
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.TwistedCoverLabel
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.FundamentalChainRealization ArtinSoluble

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

def twistedNormalizedLength (X : Setup K N) (b : FiniteAdelicGeneralLinear₂ K N) (z : X.Z) (v : Fin N → K) : ℝ :=
  X.columnLength z.1 v * (X.detProduct₂ z.1 * Setup.adet (z.2.out * b)) ^ ((1 : ℝ) / (N * Fintype.card X.Φ))

def ShortT (X : Setup K N) (b : FiniteAdelicGeneralLinear₂ K N) (c : ℝ) (z : X.Z) : Prop :=
  ∃ v : Fin N → K, v ≠ 0 ∧ Setup.InLat (z.2.out * b) v ∧ twistedNormalizedLength X b z v < c

def IsTwistedBoundarySimplex (X : Setup K N) (b : FiniteAdelicGeneralLinear₂ K N) (c : ℝ) (s : Finset X.Z) : Prop :=
  ∃ a : FiniteAdelicGeneralLinear₂ K N, (∀ z ∈ s, z.2 = QuotientGroup.mk a) ∧
    ∃ v : Fin N → K, v ≠ 0 ∧ Setup.InLat (a * b) v ∧ ∀ y ∈ convexHull ℝ (s.image Prod.fst : Set X.H),
      twistedNormalizedLength X b (y, QuotientGroup.mk a) v < c

def twistedSlab (X : Setup K N) (b : FiniteAdelicGeneralLinear₂ K N) (D : Set X.Z) : Set X.Z :=
  {z ∈ D | 1 ≤ X.detProduct₂ z.1 * Setup.adet (z.2.out * b) ∧ X.detProduct₂ z.1 * Setup.adet (z.2.out * b) ≤ Real.exp 1}

def IsFundT (X : Setup K N) (b : FiniteAdelicGeneralLinear₂ K N) (o : Fin (Fintype.card X.ι) ≃ X.ι) (c : ℝ)
    (ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) : Prop :=
    (∀ σ ∈ ch.support, (∀ i, (σ i).1 ∈ X.cone) ∧ ∀ i j, (σ i).2 = (σ j).2) ∧
    (∀ (e : Fintype.card X.ι = Fintype.card X.ι - 1 + 1) (f : (Fin (Fintype.card X.ι - 1) → X.Z) → ℤ),
      (∀ g t, f (fun a => X.vertexAction₂ g (t a)) = f t) → (∀ t, IsTwistedBoundarySimplex X b c (Finset.univ.image t) → f t = 0) →
      ∑ σ ∈ ch.support, ch σ * ∑ k : Fin (Fintype.card X.ι - 1 + 1), (-1) ^ k.val * f (fun a => σ (e ▸ k.succAbove a)) = 0) ∧
    ∀ (D : Set X.Z), X.IsStrictFundamentalDomain D → ∀ f : X.Z → ℂ, (∀ a, ContinuousOn (fun y => f (y, a)) X.cone) →
      (∀ g z, f (X.vertexAction₂ g z) = f z) →
      (∀ z, ShortT X b c z → f z = 0) →
      ∑ σ ∈ ch.support, (ch σ * X.orient o σ : ℤ) *
        ∫ y in X.openSimplexCone σ ∩ {y | 1 ≤ X.detProduct₂ y * Setup.adet ((X.tag σ).out * b) ∧
            X.detProduct₂ y * Setup.adet ((X.tag σ).out * b) ≤ Real.exp 1},
          f (y, X.tag σ) * (X.detProduct₂ y : ℂ) ^ (-(N : ℂ)) =
      ∫ z in twistedSlab X b D, f z * (X.detProduct₂ z.1 : ℂ) ^ (-(N : ℂ)) ∂X.μ

def SmallT (X : Setup K N) (b : FiniteAdelicGeneralLinear₂ K N) {d : ℕ} (σ : Fin d → X.Z) : Prop :=
  ∀ i j (v : Fin N → K), twistedNormalizedLength X b (σ i) v ≤ 2 * twistedNormalizedLength X b (σ j) v

def IsTwistedShortestVectorLabelling (X : Setup K N) (b : FiniteAdelicGeneralLinear₂ K N) (L : X.Z → GL (Fin N) K) : Prop :=
  (∀ g z, z.1 ∈ X.cone → L (X.vertexAction₂ g z) = g * L z) ∧ ∀ z, z.1 ∈ X.cone → col (L z) ⟨0, X.pos⟩ ≠ 0 ∧
    Setup.InLat (z.2.out * b) (col (L z) ⟨0, X.pos⟩) ∧
    ∀ v : Fin N → K, v ≠ 0 → Setup.InLat (z.2.out * b) v → twistedNormalizedLength X b z (col (L z) ⟨0, X.pos⟩) ≤ twistedNormalizedLength X b z v

def IsTwistedLabelledChain (X : Setup K N) (b : FiniteAdelicGeneralLinear₂ K N) (o : Fin (Fintype.card X.ι) ≃ X.ι) (c : ℝ)
    (ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) (L : X.Z → GL (Fin N) K) : Prop :=
  0 < c ∧ c < 1 / (2 * N) ∧ IsFundT X b o c ch ∧ (∀ σ ∈ ch.support, SmallT X b σ) ∧ IsTwistedShortestVectorLabelling X b L

def TwistedLabellingIndependence : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X Y : Setup K N)
  (o : Fin (Fintype.card X.ι) ≃ X.ι) (p : Fin (Fintype.card Y.ι) ≃ Y.ι) (b : FiniteAdelicGeneralLinear₂ K N) (c e : ℝ)
  (ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) (ch' : (Fin (Fintype.card Y.ι) → Y.Z) →₀ ℤ)
  (L : X.Z → GL (Fin N) K) (L' : Y.Z → GL (Fin N) K),
  Y.Φ = X.Φ → HEq p o → X.Std → Y.Std → (∀ u ∈ X.U, ∀ w : RamanujanSelberg.Pl K, cpt w (b⁻¹ * u * b) ∈ RamanujanSelberg.KO w N) →
  IsTwistedLabelledChain X b o c ch L → Pkg Y p e ch' L' → Y.U = X.U →
  ∀ (A : Type) [AddCommGroup A] (d : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → A), ArtinSoluble.Z.K.cob d = 0 →
    (∀ t, ¬ ArtinSoluble.L.Op.Spans t → d t = 0) →
    (∀ γ t a, ∀ u ∈ X.U, d (t.map (γ * ·)) (iK K N γ * a * u) = d t a) →
    ArtinSoluble.L.Op.integ (labelSimplexChain Y L' ch') d = ArtinSoluble.L.Op.integ (labelSimplexChain X L ch) d

def TranslationLabelImplication : Prop := TwistedLabellingIndependence → ArtinGalois.LabelFubiniReduction.LabelTranslationCompat


end ArtinGalois.TwistedCoverLabel
