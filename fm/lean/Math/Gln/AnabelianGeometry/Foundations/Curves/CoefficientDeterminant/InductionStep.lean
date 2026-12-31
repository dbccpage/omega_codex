import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoefficientDeterminant.LevelComparison
import Gln.AnabelianGeometry.Foundations.Curves.CoefficientDeterminant.AdaptedBasis

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem coeffMatrix_det_mul_eq_of_same_divisor (hc : C.HasLaurentCoefficients) (Φ : C.Frm) {D B' : C.Dv} {n n' : ℕ}
    (f : Module.Basis (Fin n) Ω (B.LSp B')) (e : Fin n ≃ C.I D B')
    (e₀ : Fin n ≃ C.I Φ.D₀ B')
    (f' : Module.Basis (Fin n') Ω (B.LSp B')) (e' : Fin n' ≃ C.I D B')
    (e₀' : Fin n' ≃ C.I Φ.D₀ B')
    (me : Φ.Mono (fun i => (e i).1)) (me₀ : Φ.Mono (fun i => (e₀ i).1))
    (me' : Φ.Mono (fun i => (e' i).1)) (me₀' : Φ.Mono (fun i => (e₀' i).1)) :
    (Φ.mat (fun i => (e' i).1) fun j => (f' j : C.F)).det *
        (Φ.mat (fun i => (e₀ i).1) fun j => (f j : C.F)).det =
      (Φ.mat (fun i => (e i).1) fun j => (f j : C.F)).det *
        (Φ.mat (fun i => (e₀' i).1) fun j => (f' j : C.F)).det := by
  have hn : n' = n := by
    have := Nat.card_congr (e'.trans e.symm)
    simpa using this
  subst hn
  rw [monotone_enumeration_rows_eq Φ e' e me' me, monotone_enumeration_rows_eq Φ e₀' e₀ me₀' me₀,
    mat_basis hc Φ f f', mat_basis hc Φ f f', Matrix.det_mul, Matrix.det_mul]
  ring

theorem det_mul_det_eq_of_add_double_point (hC : C.IsCurveModel) (hc : C.HasLaurentCoefficients) (Φ : C.Frm) {D B₁ B₂ : C.Dv} (V : C.CurvePlace₂)
    (hB : B₂ = B₁ + Finsupp.single V 2) (hD : D ≤ B₁) (hD₀ : Φ.D₀ ≤ B₁) {n m : ℕ}
    (f₁ : Module.Basis (Fin n) Ω (B.LSp B₁)) (e₁ : Fin n ≃ C.I D B₁) (e₁₀ : Fin n ≃ C.I Φ.D₀ B₁)
    (f₂ : Module.Basis (Fin m) Ω (B.LSp B₂)) (e₂ : Fin m ≃ C.I D B₂) (e₂₀ : Fin m ≃ C.I Φ.D₀ B₂)
    (m₁ : Φ.Mono (fun i => (e₁ i).1)) (m₁₀ : Φ.Mono (fun i => (e₁₀ i).1))
    (m₂ : Φ.Mono (fun i => (e₂ i).1)) (m₂₀ : Φ.Mono (fun i => (e₂₀ i).1)) :
    (Φ.mat (fun i => (e₂ i).1) fun j => (f₂ j : C.F)).det *
        (Φ.mat (fun i => (e₁₀ i).1) fun j => (f₁ j : C.F)).det =
      (Φ.mat (fun i => (e₁ i).1) fun j => (f₁ j : C.F)).det *
        (Φ.mat (fun i => (e₂₀ i).1) fun j => (f₂ j : C.F)).det := by
  subst hB
  obtain ⟨g, hg, h11, h12, h21, h22⟩ := exists_basis_adapted_to_double_point hC hc Φ V hD₀ f₁
  have hm : m = n + 2 := by
    have a := Module.finrank_eq_card_basis f₂
    have b := Module.finrank_eq_card_basis g
    simp only [Fintype.card_fin] at a b
    omega
  subst hm
  have k1 := coeffMatrix_det_add_single_two hc Φ V hD f₁ g hg h11 h12 h21 h22 e₁ e₂ m₁ m₂
  have k2 := coeffMatrix_det_add_single_two hc Φ V hD₀ f₁ g hg h11 h12 h21 h22 e₁₀ e₂₀ m₁₀ m₂₀
  have s := coeffMatrix_det_mul_eq_of_same_divisor hc Φ g e₂ e₂₀ f₂ e₂ e₂₀ m₂ m₂₀ m₂ m₂₀
  rw [← k1, ← k2]
  exact s

end Cv

end PadicSections.G.ThetaVarieties
