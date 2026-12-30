import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.AnalyticData
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.Z
namespace Setup
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)
def vertexAction₂ (g : GL (Fin N) K) (z : X.Z) : X.Z := (X.act g z.1, iK K N g • z.2)
def columnLength (x : X.H) (v : Fin N → K) : ℝ :=
  ∑ σ : X.Φ, (star (fun i => σ.1 (v i)) ⬝ᵥ ((hm (x σ))⁻¹ *ᵥ fun i => σ.1 (v i))).re
def InLat (a : FiniteAdelicGeneralLinear₂ K N) (v : Fin N → K) : Prop :=
  ∀ w : RamanujanSelberg.Pl K, ∀ i, ‖(((cpt w a)⁻¹).val *ᵥ fun j => algebraMap K (w.adicCompletion K) (v j)) i‖ ≤ 1
def Std : Prop := ∀ u ∈ X.U, ∀ w : RamanujanSelberg.Pl K, cpt w u ∈ RamanujanSelberg.KO w N
def scaleFreeLength (z : X.Z) (v : Fin N → K) : ℝ := X.columnLength z.1 v * X.m z ^ ((1 : ℝ) / (N * Fintype.card X.Φ))
def Short (c : ℝ) (z : X.Z) : Prop := ∃ v : Fin N → K, v ≠ 0 ∧ InLat z.2.out v ∧ X.scaleFreeLength z v < c
def Bdc (c : ℝ) (s : Finset X.Z) : Prop := ∃ a : FiniteAdelicGeneralLinear₂ K N, (∀ z ∈ s, z.2 = QuotientGroup.mk a) ∧
  ∃ v : Fin N → K, v ≠ 0 ∧ InLat a v ∧ ∀ y ∈ convexHull ℝ (s.image Prod.fst : Set X.H),
    X.scaleFreeLength (y, QuotientGroup.mk a) v < c
def openSimplexCone {d : ℕ} (σ : Fin d → X.Z) : Set X.H := {y | ∃ t : Fin d → ℝ, (∀ i, 0 < t i) ∧ y = ∑ i, t i • (σ i).1}
def tag {d : ℕ} (σ : Fin d → X.Z) : FiniteAdelicGeneralLinear₂ K N ⧸ X.U := if h : 0 < d then (σ ⟨0, h⟩).2 else QuotientGroup.mk 1
def orient {d : ℕ} (o : Fin d ≃ X.ι) (σ : Fin d → X.Z) : ℤ :=
  SignType.sign (Matrix.det (Matrix.of fun i j : Fin d => (σ j).1 (o i).1 (o i).2.1 (o i).2.2)) |>.cast
def IsFund (o : Fin (Fintype.card X.ι) ≃ X.ι) (c : ℝ) (ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) : Prop :=
    (∀ σ ∈ ch.support, (∀ i, (σ i).1 ∈ X.cone) ∧ ∀ i j, (σ i).2 = (σ j).2) ∧
    (∀ (e : Fintype.card X.ι = Fintype.card X.ι - 1 + 1) (f : (Fin (Fintype.card X.ι - 1) → X.Z) → ℤ),
      (∀ g t, f (fun a => X.vertexAction₂ g (t a)) = f t) → (∀ t, X.Bdc c (Finset.univ.image t) → f t = 0) →
      ∑ σ ∈ ch.support, ch σ * ∑ k : Fin (Fintype.card X.ι - 1 + 1), (-1) ^ k.val * f (fun a => σ (e ▸ k.succAbove a)) = 0) ∧
    ∀ (D : Set X.Z), X.IsStrictFundamentalDomain D → ∀ f : X.Z → ℂ, (∀ a, ContinuousOn (fun y => f (y, a)) X.cone) →
      (∀ g z, f (X.vertexAction₂ g z) = f z) →
      (∀ z, X.Short c z → f z = 0) →
      ∑ σ ∈ ch.support, (ch σ * X.orient o σ : ℤ) *
        ∫ y in X.openSimplexCone σ ∩ {y | 1 ≤ X.detProduct₂ y * adet (X.tag σ).out ∧ X.detProduct₂ y * adet (X.tag σ).out ≤ Real.exp 1},
          f (y, X.tag σ) * (X.detProduct₂ y : ℂ) ^ (-(N : ℂ)) =
      ∫ z in X.slab D, f z * (X.detProduct₂ z.1 : ℂ) ^ (-(N : ℂ)) ∂X.μ
end Setup
def FundChain : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N) (o : Fin (Fintype.card X.ι) ≃ X.ι),
  X.Std → ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, 0 < c → c < c₀ → ∃ ch, X.IsFund o c ch
end ArtinGalois.Z
