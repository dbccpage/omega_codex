import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MovingMultiples.Clauses

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

def ExistsFunctionPoleOnlyAtInfinity : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∃ t ∈ C.F₀, t ∉ C.inf.1 ∧ ∀ V : C.CurvePlace₂, V ≠ C.inf → t ∈ V.1

def NonspecialOfValueMatrixInvertible : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∃ f : Fin C.g → C.F, (∀ a, f a ∈ C.F₀ ∧ f a ∈ B.LSp (C.nInf (2 * (C.g : ℤ) - 1)) ∧ ∀ V : C.CurvePlace₂, V ≠ C.inf → f a ∈ V.1) ∧
    LinearIndependent Ω f ∧ ∀ Q : Fin C.g → C.CurvePlace₂, (∀ j, Q j ≠ C.inf) →
      (Matrix.of fun j a => C.vl (Q j) (f a)).det ≠ 0 → C.ℓ (C.nInf (2 * (C.g : ℤ) - 1) - C.PlaceSumDivisor₂ Q) = 0

def GenericValueMatrixInvertible : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ f : Fin C.g → C.F, (∀ a, f a ∈ C.F₀ ∧ ∀ V : C.CurvePlace₂, V ≠ C.inf → f a ∈ V.1) → LinearIndependent Ω f →
  ∀ (L : IntermediateField K Ω) (Q : Fin C.g → C.CurvePlace₂), IsAlgClosedFiniteTrdeg L → C.IsIndependentGenericPoints L Q →
    (∀ j, Q j ≠ C.inf) ∧ (Matrix.of fun j a => C.vl (Q j) (f a)).det ≠ 0

def GenericValuesAlgebraicIndependent : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (L : IntermediateField K Ω) (P : Fin C.g → C.CurvePlace₂) (t : C.F), IsAlgClosedFiniteTrdeg L → C.IsIndependentGenericPoints L P → t ∈ C.F₀ →
    t ∉ C.inf.1 → (∀ V : C.CurvePlace₂, V ≠ C.inf → t ∈ V.1) → AlgebraicIndependent L (fun j => C.vl (P j) t)

def RationalPointOfRationalValue : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (V : C.CurvePlace₂) (t : C.F), t ∈ C.F₀ → t ∉ C.inf.1 → t ∈ V.1 → C.vl V t ∈ k0 K k Ω → C.IsRationalPointOver (k0 K k Ω) V

theorem mapDomain_eq_self_of_support_fixed {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω) (rp : C.CurvePlace₂ → C.CurvePlace₂)
    (D : C.Dv) (h : ∀ V ∈ D.support, rp V = V) : Finsupp.mapDomain rp D = D :=
  (Finsupp.mapDomain_congr (g := id) h).trans Finsupp.mapDomain_id

theorem mapDomain_EP_eq_EP_comp {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω) (rp : C.CurvePlace₂ → C.CurvePlace₂)
    (P : Fin C.g → C.CurvePlace₂) : Finsupp.mapDomain rp (C.PlaceSumDivisor₂ P) = C.PlaceSumDivisor₂ (fun j => rp (P j)) := by
  unfold Cv.PlaceSumDivisor₂
  rw [← Finsupp.mapDomain.addMonoidHom_apply, map_sum]
  simp [Finsupp.mapDomain_single]

theorem specializesTo_det₂ {Ω : Type} [Field Ω] (s : Sp Ω) {n : ℕ} (e e' : Fin n → Fin n → Ω)
    (h : ∀ j a, s.SpecializesTo₂ (e j a) (e' j a)) :
    s.SpecializesTo₂ (Matrix.of e).det (Matrix.of e').det := by
  choose hw hρ using h
  let M : Matrix (Fin n) (Fin n) s.w := Matrix.of fun j a => ⟨e j a, hw j a⟩
  have h1 : (Matrix.of e).det = ((M.det : s.w) : Ω) := by
    have := RingHom.map_det s.w.subtype M
    exact this.symm
  have h2 : (Matrix.of e').det = s.ρ M.det := by
    rw [RingHom.map_det s.ρ M]
    congr 1
    ext j a
    exact (hρ j a).symm
  rw [h1, h2]
  exact ⟨M.det.2, rfl⟩

end PadicSections.G.ThetaVarieties
