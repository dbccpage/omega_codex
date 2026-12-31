import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.AbstractAxioms
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.BalanceStatements
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies

def vn {B : Base} (W : TowerWithFamilies B) (i : W.Fam) {I : Type} [Fintype I] (v : I → W.Pt i → ℂ) : ℝ :=
  W.nrm i 2 fun z => (Real.sqrt (∑ t, ‖v t z‖ ^ 2) : ℂ)
def BalanceEstimate : Prop := ∀ ε C' C'' : ℝ, 0 < ε → 0 < C' → ∃ e₀ : ℝ, ∀ e₃ ≥ e₀, ∀ (B : Base) (c : Consts) (W : TowerWithFamilies B), W.Ax c →
  ∀ K₀ p : ℝ, 1 ≤ K₀ → 1 ≤ p → W.EventuallyUpToEpsilonPower fun i K => ∀ (I : Type) [Fintype I] (Dn : ℕ) (w : Fin Dn → I → W.Pt i → ℂ),
    W.T i / K₀ ≤ Fintype.card I → (Fintype.card I : ℝ) ≤ K₀ * W.T i → 1 ≤ Dn → (∀ j t, w j t ∈ W.Len i (K₀ * W.T i ^ C')) →
    ∃ (l : I → ℝ) (P : I → I → W.K → ℂ), (∀ t, 0 ≤ l t ∧ l t ≤ 1) ∧ (∃ t, l t = 1) ∧
      (∀ t t', P t t' ∈ W.LenK i (W.T i ^ e₃) ∧ P t' t = star (P t t') ∧ W.integralLpNorm p (P t t') ≤ K * Dn * W.T i ^ (ε - 1)) ∧
      ∀ j, vn W i (fun t z => ∑ t', P t t' z.2 * l t' * w j t' z - l t * w j t z) ≤
        W.T i ^ (-C'') * vn W i (fun t z => l t * w j t z) + 1 / W.X i

def Balance : Prop := ∀ (I : Type) [Fintype I] [Nonempty I] (M m₀ : ℝ) (m : (I → ℝ) → I → ℝ), 0 < M → 0 < m₀ →
  ContinuousOn m (Set.univ.pi fun _ => Set.Icc (-M) 0) →
  (∀ x ∈ Set.univ.pi fun _ : I => Set.Icc (-M) 0, ∑ t, m x t ≤ Fintype.card I * (m₀ / 2)) →
  ∃ x ∈ Set.univ.pi fun _ : I => Set.Icc (-M) 0, (∃ t, x t = 0) ∧ ∀ t, x t ≠ -M → m x t ≤ m₀

section graded
variable {V : Type} [Fintype V] {G : V → Type} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)]
structure Graded (q : V → ℕ) (E : ∀ v, ℕ → Submodule ℂ (G v → ℂ)) (M : ℕ) (nq : ℕ → ℕ) : Prop where
  two : ∀ v, 2 ≤ q v
  cardFilterLe : ∀ x, (Finset.univ.filter fun v => q v ≤ x).card ≤ nq x
  cont : ∀ v j, ∀ f ∈ E v j, Continuous f
  zero : ∀ v, E v 0 = Submodule.span ℂ {1}
  mono : ∀ v, Monotone (E v)
  mul : ∀ v j j', ∀ f ∈ E v j, ∀ f' ∈ E v j', f * f' ∈ E v (j + j')
  cj : ∀ v j, ∀ f ∈ E v j, star f ∈ E v j
  inv : ∀ v j, ∀ f ∈ E v j, (∀ a b, (fun g => f (a * g * b)) ∈ E v j) ∧ (fun g => f g⁻¹) ∈ E v j
  dim : ∀ v j, Module.Finite ℂ (E v j) ∧ Module.finrank ℂ (E v j) ≤ M * (1 + j) ^ M
def BoundedLengthSpan (q : V → ℕ) (E : ∀ v, ℕ → Submodule ℂ (G v → ℂ)) (l : ℝ) : Submodule ℂ ((∀ v, G v) → ℂ) := Submodule.span ℂ
  {F | ∃ (j : V → ℕ) (f : ∀ v, G v → ℂ), (∀ v, f v ∈ E v (j v)) ∧ ((∏ v, q v ^ j v : ℕ) : ℝ) ≤ l ∧ F = fun g => ∏ v, f v (g v)}
def IsClass {H : Type} [Group H] (f : H → ℂ) : Prop := ∀ a g, f (a * g * a⁻¹) = f g
end graded
def Core : Prop := ∀ (M : ℕ) (nq : ℕ → ℕ) (ς : ℝ), 0 < ς → ∃ K : ℝ, ∀ (V : Type) [Fintype V] (G : V → Type) [∀ v, Group (G v)]
  [∀ v, TopologicalSpace (G v)] [∀ v, IsTopologicalGroup (G v)] [∀ v, CompactSpace (G v)] [∀ v, T2Space (G v)]
  [∀ v, SecondCountableTopology (G v)] [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)] (μ : ∀ v, Measure (G v))
  [∀ v, IsProbabilityMeasure (μ v)] [∀ v, (μ v).IsMulLeftInvariant] (q : V → ℕ) (E : ∀ v, ℕ → Submodule ℂ (G v → ℂ)),
  Graded q E M nq → ∀ (I : Type) [Fintype I] [Nonempty I] (𝒲 : Submodule ℂ (I → (∀ v, G v) → ℂ)) [Module.Finite ℂ 𝒲]
  (Y Y₃ η : ℝ), 1 ≤ Y → 1 ≤ Y₃ → 0 < η → (∀ w ∈ 𝒲, ∀ t, w t ∈ BoundedLengthSpan q E Y ∧ IsClass (w t)) →
  ∃ (l : I → ℝ) (P P₀ : I → I → (∀ v, G v) → ℂ), (∀ t, 0 ≤ l t ∧ l t ≤ 1) ∧ (∃ t, l t = 1) ∧
    (∀ t t', P t t' ∈ BoundedLengthSpan q E Y₃ ∧ IsClass (P t t') ∧ P t' t = star (P t t') ∧ Continuous (P₀ t t') ∧
      ∫ g, ‖P₀ t t' g‖ ∂(Measure.pi μ) ≤ 4 * Module.finrank ℂ 𝒲 * Y ^ ς / Fintype.card I ∧
      ∫ g, ‖P t t' g - P₀ t t' g‖ ^ 2 ∂(Measure.pi μ) ≤ K * Y₃ ^ (-ς / 4)) ∧
    ∀ w ∈ 𝒲, ∀ g, ∑ t, ‖∑ t', P₀ t t' g * l t' * w t' g - l t * w t g‖ ^ 2 ≤ η * ∑ t, ‖w t g‖ ^ 2
def tens {d : ℕ} {I : Type} (k : EuclideanSpace ℂ (Fin d)) (v : I → ℂ) : EuclideanSpace ℂ (Fin d × I) :=
  WithLp.toLp 2 fun x => k x.1 * v x.2
def Kern : Prop := ∀ (M : ℕ) (nq : ℕ → ℕ) (ς : ℝ), 0 < ς → ∃ K : ℝ, ∀ (V : Type) [Fintype V] (G : V → Type) [∀ v, Group (G v)]
  [∀ v, TopologicalSpace (G v)] [∀ v, IsTopologicalGroup (G v)] [∀ v, CompactSpace (G v)] [∀ v, T2Space (G v)]
  [∀ v, SecondCountableTopology (G v)] [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)] (μ : ∀ v, Measure (G v))
  [∀ v, IsProbabilityMeasure (μ v)] [∀ v, (μ v).IsMulLeftInvariant] (q : V → ℕ) (E : ∀ v, ℕ → Submodule ℂ (G v → ℂ)),
  Graded q E M nq → ∀ Y : ℝ, 1 ≤ Y → ∃ (d : ℕ) (k : (∀ v, G v) → EuclideanSpace ℂ (Fin d)), Continuous k ∧ (∀ x, ‖k x‖ = 1) ∧
    (∀ a, ∃ U : EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d), ∀ x, U (k x) = k (a * x * a⁻¹)) ∧
    (∀ (I : Type) [Fintype I] (𝒲 : Submodule ℂ (I → (∀ v, G v) → ℂ)) [Module.Finite ℂ 𝒲], (∀ w ∈ 𝒲, ∀ t, w t ∈ BoundedLengthSpan q E Y) →
      ∫ x, ∑ t, ‖(Submodule.span ℂ {y | ∃ x', ∃ w ∈ 𝒲, y = tens (k x') fun s => w s x'}).starProjection
        (tens (k x) (Pi.single t 1))‖ ^ 2 ∂(Measure.pi μ) ≤ 2 * Module.finrank ℂ 𝒲 * Y ^ ς) ∧
    ∀ (T : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) (Y₃ : ℝ) (h : (∀ v, G v) → ℂ), ‖T‖ ≤ 1 → 1 ≤ Y₃ →
      Continuous h → (∀ f ∈ BoundedLengthSpan q E Y₃, ∫ x, h x * f x ∂(Measure.pi μ) = 0) →
      ‖∫ x, h x * inner ℂ (k x) (T (k x)) ∂(Measure.pi μ)‖ ^ 2 ≤ K * Y₃ ^ (-ς / 4) * ∫ x, ‖h x‖ ^ 2 ∂(Measure.pi μ)
def Deg (n : ℕ) (sp : Prop) : ℕ → Submodule ℂ (grp n sp → ℂ)
  | 0 => Submodule.span ℂ {1}
  | j + 1 => Deg n sp j ⊔ Submodule.span ℂ {F | ∃ f ∈ Deg n sp j, ∃ a b,
      F = (fun g => f g * g.val.val a b) ∨ F = fun g => f g * conj (g.val.val a b)}
def ClassDeg : Prop := ∀ (n : ℕ) (sp : Prop) (j : ℕ), ∀ f ∈ Deg n sp j, IsClass f → f ∈ Submodule.span ℂ
  {F : grp n sp → ℂ | ∃ s : Multiset ℤ, (s.map Int.natAbs).sum ≤ j ∧ F = fun g => (s.map fun m => ((g ^ m).val.val).trace).prod}
def Cpt : Prop := ∀ (n : ℕ) (sp : Prop), CompactSpace (grp n sp)
end ArtinGalois.BalanceStatements
