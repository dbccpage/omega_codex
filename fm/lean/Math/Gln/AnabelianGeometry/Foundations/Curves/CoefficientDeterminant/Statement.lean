import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.Defs

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

def HasLaurentCoefficients (C : Cv K Ω) : Prop :=
  ∀ (V : C.CurvePlace₂) (t : C.F), B.IsUnif V t →
    (∀ f : C.F, ∃! a : ℤ → Ω, C.IsExp V t f a) ∧
    (∀ (j : ℤ) (b : Ω) (f f' : C.F), C.cf V t j (b • f + f') = b * C.cf V t j f + C.cf V t j f') ∧
    (∀ (f : C.F) (N : ℤ), (V.1.valuation f ≤ V.1.valuation t ^ (-N) ↔ ∀ j, N < j → C.cf V t j f = 0)) ∧
    ∀ f ∈ V.1, C.vl V f = C.cf V t 0 f

structure DeterminantComparisonData (Φ : C.Frm) (D : C.Dv) where
  E : C.Dv
  n : ℕ
  f : Module.Basis (Fin n) Ω (B.LSp (2 • E))
  e : Fin n ≃ C.I D (2 • E)
  e₀ : Fin n ≃ C.I Φ.D₀ (2 • E)
  me : Φ.Mono (fun i => (e i).1)
  me₀ : Φ.Mono (fun i => (e₀ i).1)
  hD : D ≤ 2 • E
  hD₀ : Φ.D₀ ≤ 2 • E

def DeterminantComparisonData.dt {Φ : C.Frm} {D : C.Dv} (X : DeterminantComparisonData Φ D) : Ω :=
  (Φ.mat (fun i => (X.e i).1) fun j => (X.f j : C.F)).det

def DeterminantComparisonData.dt₀ {Φ : C.Frm} {D : C.Dv} (X : DeterminantComparisonData Φ D) : Ω :=
  (Φ.mat (fun i => (X.e₀ i).1) fun j => (X.f j : C.F)).det

end Cv

def DeterminantDataExist : Prop :=
  ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω), C.IsCurveModel → C.HasLaurentCoefficients →
    ∀ (Φ : C.Frm) (D : C.Dv), D.deg = (C.g : ℤ) - 1 → Nonempty (Cv.DeterminantComparisonData Φ D)

def DeterminantVanishingCriterion : Prop :=
  ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω), C.IsCurveModel → C.HasLaurentCoefficients →
    ∀ (Φ : C.Frm) (A B' : C.Dv) (n : ℕ) (f : Module.Basis (Fin n) Ω (B.LSp B'))
      (e : Fin n ≃ C.I A B'), A ≤ B' →
      ((Φ.mat (fun i => (e i).1) fun j => (f j : C.F)).det = 0 ↔ C.ℓ A ≠ 0)

def DeterminantRatioIndependent : Prop :=
  ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω), C.IsCurveModel → C.HasLaurentCoefficients →
    ∀ (Φ : C.Frm) (D : C.Dv), D.deg = (C.g : ℤ) - 1 → ∀ X Y : Cv.DeterminantComparisonData Φ D,
      Y.dt * X.dt₀ = X.dt * Y.dt₀

theorem hasLaurentCoefficients_of_isUniversalDomain (hCf : CurveWithFormSecondClause) (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) : C.HasLaurentCoefficients :=
  fun V t ht => hCf p K k Ω hp hU C hC V t ht

theorem j0_of_parts (hCf : CurveWithFormSecondClause) (h1 : DeterminantDataExist) (h2 : DeterminantVanishingCriterion) (h3 : DeterminantRatioIndependent) : J0 := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Φ
  have hc := hasLaurentCoefficients_of_isUniversalDomain hCf p K k Ω hp hU C hC
  let d : C.Dv → Ω := fun D =>
    if h : Nonempty (Cv.DeterminantComparisonData Φ D) then h.some.dt / h.some.dt₀ else 0
  have h0 : ∀ (D : C.Dv) (X : Cv.DeterminantComparisonData Φ D), X.dt₀ ≠ 0 := by
    intro D X
    rw [Cv.DeterminantComparisonData.dt₀, Ne, h2 K Ω C hC hc Φ Φ.D₀ (2 • X.E) X.n X.f X.e₀ X.hD₀, not_not]
    exact Φ.hℓ
  refine ⟨d, ?_, ?_⟩
  · intro D E n f e e₀ me me₀ hdeg hD hD₀ _
    let Y : Cv.DeterminantComparisonData Φ D := ⟨E, n, f, e, e₀, me, me₀, hD, hD₀⟩
    have hne : Nonempty (Cv.DeterminantComparisonData Φ D) := ⟨Y⟩
    have key := h3 K Ω C hC hc Φ D hdeg hne.some Y
    have hX := h0 D hne.some
    change Y.dt = d D * Y.dt₀
    simp only [d, dif_pos hne]
    field_simp
    linear_combination key
  · intro D hdeg
    have hne := h1 K Ω C hC hc Φ D hdeg
    simp only [d, dif_pos hne]
    rw [div_eq_zero_iff, or_iff_left (h0 D hne.some), Cv.DeterminantComparisonData.dt,
      h2 K Ω C hC hc Φ D (2 • hne.some.E) hne.some.n hne.some.f hne.some.e hne.some.hD]

end PadicSections.G.ThetaVarieties
