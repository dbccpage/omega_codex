import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoefficientDeterminant.BasisIndependence
import Gln.AnabelianGeometry.Foundations.Curves.CoefficientDeterminant.AdjacentRowExpansion

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem laurentCoeff_eq_zero_of_lt (hc : C.HasLaurentCoefficients) (Φ : C.Frm) {B' : C.Dv} {f : C.F} (hf : f ∈ B.LSp B')
    (V : C.CurvePlace₂) (j : ℤ) (hj : B' V < j) : C.cf V (Φ.t V) j f = 0 :=
  ((hc V _ (Φ.ht V)).2.2.1 f (B' V)).1 (curveDivisor_inL_of_mem_riemannRochSpace hf V _ (Φ.ht V)) j hj

theorem add_single_two_apply (B₁ : C.Dv) (V W : C.CurvePlace₂) :
    (B₁ + Finsupp.single V 2 : C.Dv) W = B₁ W + if W = V then 2 else 0 := by
  rw [Finsupp.add_apply, Finsupp.single_apply]
  by_cases h : W = V
  · subst h; simp
  · rw [if_neg (Ne.symm h), if_neg h]

theorem exists_adjacent_positions_of_monotone_enumeration (Φ : C.Frm) {A B₁ : C.Dv} (V : C.CurvePlace₂) (hA : A ≤ B₁) {n : ℕ}
    (e₂ : Fin (n + 2) ≃ C.I A (B₁ + Finsupp.single V 2)) (m₂ : Φ.Mono (fun i => (e₂ i).1)) :
    ∃ k : Fin (n + 1), (e₂ k.castSucc).1 = (V, B₁ V + 1) ∧ (e₂ k.succ).1 = (V, B₁ V + 2) := by
  haveI := Φ.isStrictTotalOrder_frame_lex
  haveI := Φ.strictTotalOrder
  have hV := add_single_two_apply B₁ V V
  rw [if_pos rfl] at hV
  have hAV := hA V
  let x1 : C.I A (B₁ + Finsupp.single V 2) := ⟨(V, B₁ V + 1), by simp only; omega⟩
  let x2 : C.I A (B₁ + Finsupp.single V 2) := ⟨(V, B₁ V + 2), by simp only; omega⟩
  have h12 : Φ.lex x1.1 x2.1 := Or.inr ⟨rfl, by simp [x1, x2]⟩
  set p := e₂.symm x1 with hp
  set q := e₂.symm x2 with hq
  have ep : e₂ p = x1 := by simp [hp]
  have eq' : e₂ q = x2 := by simp [hq]
  have hpq : p < q := by
    rcases lt_trichotomy p q with h | h | h
    · exact h
    · exfalso
      have : x1 = x2 := by rw [← ep, ← eq', h]
      have := congrArg (fun x => x.1.2) this
      simp [x1, x2] at this
    · exfalso
      have h' : Φ.lex (e₂ q).1 (e₂ p).1 := m₂ q p h
      rw [ep, eq'] at h'
      exact asymm_of Φ.lex h12 h'
  have hq1 : (q : ℕ) = (p : ℕ) + 1 := by
    by_contra hne
    have hlt : (p : ℕ) + 1 < q := by
      have := Fin.lt_def.1 hpq
      omega
    let r : Fin (n + 2) := ⟨(p : ℕ) + 1, by omega⟩
    have h1 : Φ.lex (e₂ p).1 (e₂ r).1 := m₂ p r (Fin.lt_def.2 (by simp [r]))
    have h2 : Φ.lex (e₂ r).1 (e₂ q).1 := m₂ r q (Fin.lt_def.2 (by simp [r]; omega))
    rw [ep] at h1
    rw [eq'] at h2
    rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
    · exact asymm_of Φ.lt h1 h2
    · rw [e2] at h1; exact irrefl_of Φ.lt _ h1
    · rw [← e1] at h2; exact irrefl_of Φ.lt _ h2
    · simp only [x1, x2] at h1 h2
      omega
  refine ⟨⟨p, by have := q.2; omega⟩, ?_, ?_⟩
  · have : (⟨p, by have := q.2; omega⟩ : Fin (n + 1)).castSucc = p := Fin.ext rfl
    rw [this, ep]
  · have : (⟨p, by have := q.2; omega⟩ : Fin (n + 1)).succ = q := Fin.ext (by simp [hq1])
    rw [this, eq']

end Cv

end PadicSections.G.ThetaVarieties
