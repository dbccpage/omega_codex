import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.AbstractAxioms
set_option autoImplicit false
open MeasureTheory Complex Filter Polynomial
open scoped Classical ComplexConjugate ContDiff
noncomputable section
namespace ArtinGalois.HankelTransformContinuation
open ArtinGalois.AW ArtinGalois.AW.Places

def pmul (p : ℂ[X]) (F : ℕ → ℂ) (j : ℕ) : ℂ := ∑ k ∈ Finset.range (j + 1), p.coeff k * F (j - k)
def hankelDet (h : ℕ) (F : ℕ → ℂ) (j : ℕ) : ℂ := (Matrix.of fun i i' : Fin h => F (j + i + i')).det
def SubExp (F : ℕ → ℂ) : Prop := ∀ ε > (0 : ℝ), ∃ K, ∀ j : ℕ, ‖F j‖ ≤ K * Real.exp (ε * j)
def Hadamard : Prop := ∀ (h : ℕ) (γ : ℝ) (F : ℕ → ℂ), 1 ≤ h → 0 < γ → SubExp F →
  (∃ K, ∀ j : ℕ, ‖hankelDet h F j‖ ≤ K * Real.exp (-γ * j)) →
  ∃ p : ℂ[X], p.coeff 0 = 1 ∧ p.natDegree < h ∧ ∃ K, ∀ j : ℕ, ‖pmul p F j‖ ≤ K * Real.exp (-(γ / 5 ^ h) * j)
def Uniform : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (l : ℕ → E →L[ℂ] ℂ)
  (h : ℕ) (γ : ℝ), 1 ≤ h → 0 < γ → (∀ x, SubExp fun j => l j x) →
  (∀ x, ∃ K, ∀ j : ℕ, ‖hankelDet h (fun j => l j x) j‖ ≤ K * Real.exp (-γ * j)) →
  ∃ p : ℂ[X], p.coeff 0 = 1 ∧ p.natDegree < h ∧ ∃ K, ∀ x, ∀ j : ℕ,
    ‖pmul p (fun j => l j x) j‖ ≤ K * Real.exp (-(γ / (2 * 5 ^ h)) * j) * ‖x‖

variable {B : Base}
def dt (B : Base) : Option B.Form → B.P → ℂ | none => B.φ | some π => B.dat π
def cd (B : Base) : Option B.Form → ℝ | none => 1 | some π => B.cond π
def BoundedRankForms (B : Base) (R : ℕ) : Set (Option B.Form) := {ψ | ∃ π, ψ = some π ∧ B.rank π ≤ R}
def Yφ (B : Base) : Set (Option B.Form) := {none}
def IsFormClass₂ (B : Base) (R : ℕ) (Y : Set (Option B.Form)) : Prop := Y = BoundedRankForms B R ∨ Y = Yφ B
def ClearsS (S : Finset B.V) (p : ℂ[X]) (γ C : ℝ) (Y Y' : Set (Option B.Form)) : Prop :=
  ∃ K, ∀ ψ ∈ Y, ∀ ψ' ∈ Y', ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G {z | -γ ≤ z.re ∧ z.re ≤ 1} ∧
    (∀ z : ℂ, 0 < z.re → z.re ≤ 1 → G z = p.eval (exp z) * D (sh (off S (dt B ψ)) z) (st (off S (dt B ψ')))) ∧
    ∀ z : ℂ, -γ ≤ z.re → z.re ≤ 1 → ‖G z‖ ≤ K * (cd B ψ * cd B ψ' * (1 + ‖z‖)) ^ C
def Clears (p : ℂ[X]) (Y Y' : Set (Option B.Form)) : Prop :=
  p ≠ 0 ∧ ∃ γ > (0 : ℝ), ∃ C, ∀ S, ClearsS S p γ C Y Y'
def BaseHypotheses (B : Base) (R : ℕ) : Prop := B.toPlaces.HasBoundedNormMultiplicity ∧ (∀ π, 1 ≤ B.cond π) ∧ (∃ ϑ > (0 : ℝ), ∃ K, ∀ ψ ∈ BoundedRankForms B R ∪ Yφ B, ∀ p,
  ‖dt B ψ p‖ ≤ K * (nm p : ℝ) ^ (-ϑ)) ∧ ∀ ψ ∈ BoundedRankForms B R ∪ Yφ B, ∀ x > (0 : ℝ), Summable fun p => ‖sh (dt B ψ) x p‖ ^ 2
def ClearsIndep : Prop := ∀ (B : Base) (R : ℕ) Y Y', BaseHypotheses B R → IsFormClass₂ B R Y → IsFormClass₂ B R Y' → ∀ (p : ℂ[X]) S γ C, p ≠ 0 → 0 < γ →
  ClearsS S p γ C Y Y' → Clears p Y Y' ∧ Clears (p.map (starRingEnd ℂ)) Y' Y
def ClearsLin : Prop := ∀ (B : Base) (c : Consts) (W : TowerWithFamilies B), W.Ax c →
  BaseHypotheses B c.R ∧ Clears (B := B) (X - 1) (BoundedRankForms B c.R) (BoundedRankForms B c.R)

def SmoothedCoefficientSum (a a' : B.P → ℂ) (η : ℝ → ℂ) (j : ℝ) : ℂ :=
  ∑ᶠ μ : B.P →₀ ℕ, mono (fun p => a p * conj (a' p)) μ / (fact μ : ℂ) * η (Real.log (len μ) - j)
def Test (h : ℝ) (r : ℕ) (b : ℝ) (η : ℝ → ℂ) : Prop := ContDiff ℝ r η ∧ tsupport η ⊆ Set.Icc (-h) h ∧
  ∀ k ≤ r, ∀ ν, ‖iteratedDeriv k η ν‖ ≤ b
def aa (B : Base) : ℕ := 2 * B.C₀ + 2
def A₁ (B : Base) : ℕ := 5 * aa B + 5
def δ₁ (B : Base) : ℝ := 1 / (10 * A₁ B)
def ε₁ (B : Base) : ℝ := δ₁ B / 200
def hh (B : Base) (n₀ : ℕ) : ℕ := 40 * (aa B + 1) * (n₀ + 1)
def ss (S : Finset B.V) (vdm : Bool) (h : ℕ) (ψ : Fin h → Option B.Form) (η : Fin h → ℝ → ℂ) (j : ℤ) : ℂ :=
  if vdm then (Matrix.of fun a b : Fin h => SmoothedCoefficientSum (off S B.φ) (off S (dt B (ψ a))) (η a) (j + (b : ℕ))).det
  else ∏ a, SmoothedCoefficientSum (off S B.φ) (off S (dt B (ψ a))) (η a) j
def Adm (W : TowerWithFamilies B) (i : W.Fam) (Y : Set (Option B.Form)) (n₀ r : ℕ) (vdm : Bool) (ψ : Fin (hh B n₀) → Option B.Form)
    (η : Fin (hh B n₀) → ℝ → ℂ) (j : ℤ) : Prop :=
  (vdm = false → n₀ = 0) ∧ Real.log (W.X i) / 40 ≤ (n₀ + 1) * j ∧ (n₀ + 1) * j ≤ Real.log (W.X i) / 20 ∧
  ∀ a, ψ a ∈ Y ∧ cd B (ψ a) ≤ W.T i ∧ Test (hh B n₀) r 1 (η a)
def HankelDeterminantEstimate : Prop := ∀ (B : Base) (c : Consts) (Y : Set (Option B.Form)) (p : ℂ[X]), 2 * A₁ B / ε₁ B + 1 ≤ c.A →
  IsFormClass₂ B c.R Y → Clears p Y (BoundedRankForms B c.R) → ∃ r N₀ : ℕ, ∀ W : TowerWithFamilies B, N₀ ≤ W.N → W.Ax c →
  W.EventuallyWithUniformConstant fun i K => W.T i ^ (-ε₁ B / 2) ≤ W.TotalGoodMass i → ∀ vdm ψ η j, Adm W i Y p.natDegree r vdm ψ η j →
    ‖ss W.S vdm _ ψ η j‖ ≤ K * W.T i ^ (-ε₁ B)
def HasArbitrarilyLargeRank (B : Base) (c : Consts) : Prop := 2 * A₁ B / ε₁ B + 1 ≤ c.A ∧ ∀ N₀ : ℕ, ∃ W : TowerWithFamilies B, N₀ ≤ W.N ∧ W.Ax c ∧ W.Often
def HankelTransformEstimate (B : Base) (Y : Set (Option B.Form)) (n₀ : ℕ) : Prop := ∃ (S : Finset B.V) (r : ℕ) (γ K : ℝ), 0 < γ ∧
  (∀ ε > (0 : ℝ), ∃ K', ∀ ψ ∈ Y, ∀ η b (j : ℕ), Test (hh B n₀) r b η →
    ‖SmoothedCoefficientSum (off S B.φ) (off S (dt B ψ)) η j‖ ≤ K' * (cd B ψ * Real.exp j) ^ ε * b) ∧
  ∀ (vdm : Bool) (ψ : Fin (hh B n₀) → Option B.Form) η (b : Fin (hh B n₀) → ℝ) (j : ℕ), (vdm = false → n₀ = 0) →
    (∀ a, ψ a ∈ Y ∧ Test (hh B n₀) r (b a) (η a)) → ‖ss S vdm _ ψ η j‖ ≤ K * Real.exp (-γ * j) * ∏ a, cd B (ψ a) * b a
def HankelEstimateOfClears : Prop := ∀ (B : Base) (c : Consts) Y (p : ℂ[X]), HasArbitrarilyLargeRank B c → IsFormClass₂ B c.R Y → Clears p Y (BoundedRankForms B c.R) → HankelTransformEstimate B Y p.natDegree
def Last : Prop := ∀ (B : Base) (R r : ℕ) Y S (γ K : ℝ) (p : ℂ[X]), BaseHypotheses B R → IsFormClass₂ B R Y → 0 < γ → p.coeff 0 = 1 →
  (∀ ψ ∈ Y, ∀ η b (j : ℕ), Test 1 r b η →
    ‖pmul p (fun j => SmoothedCoefficientSum (off S B.φ) (off S (dt B ψ)) η j) j‖ ≤ K * Real.exp (-γ * j) * (cd B ψ * b)) →
  Clears p.reverse (Yφ B) Y
def ClearsOfHankelEstimate : Prop := ∀ (B : Base) (R n₀ : ℕ) Y, BaseHypotheses B R → IsFormClass₂ B R Y → Y.Countable → HankelTransformEstimate B Y n₀ → ∃ p', Clears p' (Yφ B) Y
def PoleClearingTransfer : Prop := ∀ (B : Base) (c : Consts) Y (p : ℂ[X]), HasArbitrarilyLargeRank B c → IsFormClass₂ B c.R Y → Clears p Y (BoundedRankForms B c.R) →
  ∃ p', Clears p' (Yφ B) Y
def Cont (a a' : B.P → ℂ) (G : ℂ → ℂ) : Prop := (∃ U : Set ℂ, IsOpen U ∧ {z | 0 ≤ z.re} ⊆ U ∧ MeromorphicOn G U) ∧
  ∀ z : ℂ, 0 < z.re → G z = D (sh a z) (st a')
def HasPairContinuations (B : Base) : Prop := (∃ G, Cont B.φ B.φ G) ∧ (∀ π, ∃ G, Cont B.φ (B.dat π) G) ∧
  ((∀ π G (t : ℝ), Cont B.φ (B.dat π) G → 0 ≤ meromorphicOrderAt G (t * I)) →
    ∀ G, Cont B.φ B.φ G → 0 ≤ meromorphicOrderAt G 0)
def PairContinuationOfOftenGood : Prop := ∀ B : Base, B.OftenGood → HasPairContinuations B
end ArtinGalois.HankelTransformContinuation
