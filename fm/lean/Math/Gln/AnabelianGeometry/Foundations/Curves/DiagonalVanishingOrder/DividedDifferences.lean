import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalVanishingOrder.UniformizerNotPower
import Gln.AnabelianGeometry.Foundations.Curves.DerivationProperties.PreservesRationality
import Gln.AnabelianGeometry.Foundations.Curves.DerivationLifts.DegreeReduction

noncomputable section

open Classical MvPolynomial

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.ThetaVarieties.SpecializationComposition

theorem exists_relation_pderiv_ne_zero {p : ℕ} (hp : p.Prime) {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω)
    (hM : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (g : C.F) (hg : g ∈ C.F₀) :
    ∃ P : MvPolynomial (Fin 2) K, aeval ![Δ.t₀, g] P = 0 ∧ aeval ![Δ.t₀, g] (pderiv 1 P) ≠ 0 := by
  haveI := hU.1
  haveI := hU.2.2.1
  have hlin := hM.2.2.2.2.2.1
  have hv : ∀ j, ![Δ.t₀, g] j ∈ C.F₀ := fun j => by fin_cases j <;> simp [Δ.h₀, hg]
  have hvT : ∀ j, ![Δ.t₀, g] j ∈ (⊤ : Subfield C.F) := fun j => Subfield.mem_top _
  have hdrD : DerOn (⊤ : Subfield C.F) Δ.dr := fun a _ b _ =>
    ⟨Subfield.mem_top _, map_add Δ.dr a b, by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]⟩
  have hdrK : ∀ c : K, algebraMap K C.F c ∈ (⊤ : Subfield C.F) ∧ Δ.dr (algebraMap K C.F c) = 0 :=
    fun c => ⟨Subfield.mem_top _, by rw [IsScalarTower.algebraMap_apply K Ω C.F, Derivation.map_algebraMap]⟩
  obtain ⟨Q, hQ, hQv⟩ := exists_mvPolynomial_aeval_pair_eq_zero hM.1 Δ.t₀ g
  obtain ⟨P₀, hP₀, -, hP₀v⟩ := exists_relation_descent_of_linearDisjoint C.F₀ hlin ![Δ.t₀, g] hv Q hQ hQv
  suffices H : ∀ n : ℕ, ∀ P : MvPolynomial (Fin 2) K, P.totalDegree ≤ n → P ≠ 0 →
      aeval ![Δ.t₀, g] P = 0 →
      ∃ P : MvPolynomial (Fin 2) K, aeval ![Δ.t₀, g] P = 0 ∧ aeval ![Δ.t₀, g] (pderiv 1 P) ≠ 0 from
    H _ P₀ le_rfl hP₀ hP₀v
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro P hPn hP hPv
  have h2 := (derOn_aeval_chain_rule ⊤ Δ.dr hdrD hdrK ![Δ.t₀, g] hvT P).2
  rw [hPv, map_zero, Fin.sum_univ_two] at h2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Δ.h₁, mul_one] at h2
  by_cases hA : aeval ![Δ.t₀, g] (pderiv 1 P) = 0
  · rw [hA, zero_mul, add_zero] at h2
    by_cases hB : pderiv 1 P = 0
    · by_cases hC : pderiv 0 P = 0
      · obtain ⟨P', h0', hv', hlt⟩ := exists_relation_totalDegree_lt p hp C.F₀ hlin ![Δ.t₀, g] hv P hP hPv
          (fun j => by fin_cases j <;> simp [hB, hC])
        exact ih _ (lt_of_lt_of_le hlt hPn) P' le_rfl h0' hv'
      · exact ih _ (lt_of_lt_of_le (totalDegree_pderiv_lt₃ P 0 hC) hPn) _ le_rfl hC h2.symm
    · exact ih _ (lt_of_lt_of_le (totalDegree_pderiv_lt₃ P 1 hB) hPn) _ le_rfl hB hA
  · exact ⟨P, hPv, hA⟩

theorem dividedDifference_aeval_specializes {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (s : Sp Ω)
    (hK : ∀ c : K, s.SpecializesTo₂ (algebraMap K Ω c) (algebraMap K Ω c)) (P : MvPolynomial (Fin 2) K)
    {a₁ a₂ v b₁ b₂ w : Ω} (ha1 : s.SpecializesTo₂ a₁ v) (ha2 : s.SpecializesTo₂ a₂ v) (hb1 : s.SpecializesTo₂ b₁ w) (hb2 : s.SpecializesTo₂ b₂ w) :
    ∃ A B : Ω, aeval ![a₁, b₁] P - aeval ![a₂, b₂] P = (a₁ - a₂) * A + (b₁ - b₂) * B ∧
      s.SpecializesTo₂ A (aeval ![v, w] (pderiv 0 P)) ∧ s.SpecializesTo₂ B (aeval ![v, w] (pderiv 1 P)) ∧
      s.SpecializesTo₂ (aeval ![a₁, b₁] P) (aeval ![v, w] P) ∧ s.SpecializesTo₂ (aeval ![a₂, b₂] P) (aeval ![v, w] P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0, 0, by simp, ?_, ?_, ?_, ?_⟩ <;> simp [ImplicitDifferentiationAtPlace.to_zero, hK]
  | add P Q hP hQ =>
    obtain ⟨A, B, e, tA, tB, t1, t2⟩ := hP
    obtain ⟨A', B', e', tA', tB', t1', t2'⟩ := hQ
    refine ⟨A + A', B + B', ?_, ?_, ?_, ?_, ?_⟩
    · simp only [map_add]; linear_combination e + e'
    · simp only [map_add]; exact ImplicitDifferentiationAtPlace.to_add s tA tA'
    · simp only [map_add]; exact ImplicitDifferentiationAtPlace.to_add s tB tB'
    · simp only [map_add]; exact ImplicitDifferentiationAtPlace.to_add s t1 t1'
    · simp only [map_add]; exact ImplicitDifferentiationAtPlace.to_add s t2 t2'
  | mul_X P n hP =>
    obtain ⟨A, B, e, tA, tB, t1, t2⟩ := hP
    obtain rfl | rfl : n = 0 ∨ n = 1 := by fin_cases n <;> simp
    · refine ⟨A * a₁ + aeval ![a₂, b₂] P, B * a₁, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [map_mul, aeval_X, Matrix.cons_val_zero]
        linear_combination a₁ * e
      · have e0 : aeval ![v, w] (pderiv 0 (P * X 0)) = aeval ![v, w] (pderiv 0 P) * v + aeval ![v, w] P := by
          simp [pderiv_mul]; ring
        rw [e0]; exact ImplicitDifferentiationAtPlace.to_add s (to_mul s tA ha1) t2
      · have e0 : aeval ![v, w] (pderiv 1 (P * X 0)) = aeval ![v, w] (pderiv 1 P) * v := by
          simp [pderiv_mul]; ring
        rw [e0]; exact to_mul s tB ha1
      · simp only [map_mul, aeval_X, Matrix.cons_val_zero]
        exact to_mul s t1 ha1
      · simp only [map_mul, aeval_X, Matrix.cons_val_zero]
        exact to_mul s t2 ha2
    · refine ⟨A * b₁, B * b₁ + aeval ![a₂, b₂] P, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [map_mul, aeval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        linear_combination b₁ * e
      · have e0 : aeval ![v, w] (pderiv 0 (P * X 1)) = aeval ![v, w] (pderiv 0 P) * w := by
          simp [pderiv_mul]; ring
        rw [e0]; exact to_mul s tA hb1
      · have e0 : aeval ![v, w] (pderiv 1 (P * X 1)) = aeval ![v, w] (pderiv 1 P) * w + aeval ![v, w] P := by
          simp [pderiv_mul]; ring
        rw [e0]; exact ImplicitDifferentiationAtPlace.to_add s (to_mul s tB hb1) t2
      · simp only [map_mul, aeval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        exact to_mul s t1 hb1
      · simp only [map_mul, aeval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        exact to_mul s t2 hb2

end PadicSections.G
