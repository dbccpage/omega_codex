import Gln.ArtinConjecture.AllFieldsProofs.EveryField.AnnulusArgument.ErrorTerms
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.CoefficientLiftEvaluation
open IsLocalRing ArtinAllFields.EF.EveryFieldAutomorphy

section XPar
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {O B : Type} [CommRing O] [CommRing B] [Algebra O B]
  [IsLocalRing B] [IsAdicComplete (maximalIdeal B) B] {β : B} (hβ : β ∈ maximalIdeal B)

def xM (r : (Matrix (Fin (n + 1)) (Fin (n + 1)) O)) (y : (Matrix (Fin (n + 1)) (Fin (n + 1)) (PowerSeries (ZMod p)))) : (Matrix (Fin (n + 1)) (Fin (n + 1)) B) := r.map (algebraMap O B) + yB hβ y - 1

theorem EntIn.map {I : Ideal O} {r : (Matrix (Fin (n + 1)) (Fin (n + 1)) O)} (h : EntIn I r) : EntIn (I.map (algebraMap O B)) (r.map (algebraMap O B)) :=
  fun i k => Ideal.mem_map_of_mem _ (h i k)

theorem span_map (ϖ : O) : (Ideal.span {ϖ}).map (algebraMap O B) = Ideal.span {algebraMap O B ϖ} := by
  rw [Ideal.map_span, Set.image_singleton]

variable {ϖ : O}

theorem approximate_solution_mul_sub_entries_mem [CharP (B ⧸ Ideal.span {(p : B)}) p] (hp : (p : B) ∈ Ideal.span {algebraMap O B ϖ})
    {r₁ r₂ : (Matrix (Fin (n + 1)) (Fin (n + 1)) O)} {y₁ y₂ y₃ : (Matrix (Fin (n + 1)) (Fin (n + 1)) (PowerSeries (ZMod p)))} (hr₁ : EntIn (Ideal.span {ϖ}) (r₁ - 1)) (hr₂ : EntIn (Ideal.span {ϖ}) (r₂ - 1))
    (ey : y₃ = y₁ * y₂) (h₁ : y₁.map PowerSeries.constantCoeff = 1) (h₂ : y₂.map PowerSeries.constantCoeff = 1)
    (h₃ : y₃.map PowerSeries.constantCoeff = 1) :
    EntIn (Ideal.span {algebraMap O B ϖ * β}) (xM hβ (r₁ * r₂) y₃ - xM hβ r₁ y₁ * xM hβ r₂ y₂) := by
  have e : xM hβ (r₁ * r₂) y₃ - xM hβ r₁ y₁ * xM hβ r₂ y₂ =
      (yB hβ y₃ - yB hβ y₁ * yB hβ y₂) - (r₁.map (algebraMap O B) - 1) * (yB hβ y₂ - 1) -
        (yB hβ y₁ - 1) * (r₂.map (algebraMap O B) - 1) := by
    simp only [xM, Matrix.map_mul]; noncomm_ring
  rw [e]
  have hpβ : Ideal.span {(p : B) * β} ≤ Ideal.span {algebraMap O B ϖ * β} := by
    rw [Ideal.span_singleton_le_span_singleton]
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hp
    exact ⟨c, by rw [← hc]; ring⟩
  have hm : Ideal.span {algebraMap O B ϖ} * Ideal.span {β} = Ideal.span {algebraMap O B ϖ * β} :=
    Ideal.span_singleton_mul_span_singleton _ _
  have hr₁' := (EntIn.map (B := B) hr₁); rw [span_map] at hr₁'
  have hr₂' := (EntIn.map (B := B) hr₂); rw [span_map] at hr₂'
  refine ((((matrixLift_mul_mod hβ ey h₃ h₁ h₂).mono hpβ).sub ?_).sub ?_)
  · have := hr₁'.mul (matrixLift_sub_one_mem hβ h₂)
    rw [hm] at this; simpa [Matrix.map_sub, Matrix.map_one] using this
  · have := (matrixLift_sub_one_mem hβ h₁).mul hr₂'
    rw [mul_comm, hm] at this; simpa [Matrix.map_sub, Matrix.map_one] using this

theorem approxSolution_mul_transpose_mod [CharP (B ⧸ Ideal.span {(p : B)}) p] (hp : (p : B) ∈ Ideal.span {algebraMap O B ϖ})
    {r₁ r₂ : (Matrix (Fin (n + 1)) (Fin (n + 1)) O)} {y₁ y₂ : (Matrix (Fin (n + 1)) (Fin (n + 1)) (PowerSeries (ZMod p)))} (hr₁ : EntIn (Ideal.span {ϖ}) (r₁ - 1)) (hr₂ : EntIn (Ideal.span {ϖ}) (r₂ - 1))
    (er : r₁ * r₂.transpose = 1) (ey : y₁ * y₂.transpose = 1) (h₁ : y₁.map PowerSeries.constantCoeff = 1)
    (h₂ : y₂.map PowerSeries.constantCoeff = 1) :
    EntIn (Ideal.span {algebraMap O B ϖ * β}) (xM hβ r₁ y₁ * (xM hβ r₂ y₂).transpose - 1) := by
  have er' : r₁.map (algebraMap O B) * (r₂.map (algebraMap O B)).transpose = 1 := by
    rw [← Matrix.transpose_map, ← Matrix.map_mul, er, Matrix.map_one _ (map_zero _) (map_one _)]
  have e : xM hβ r₁ y₁ * (xM hβ r₂ y₂).transpose - 1 =
      (yB hβ y₁ * (yB hβ y₂).transpose - 1) + (r₁.map (algebraMap O B) - 1) * (yB hβ y₂ - 1).transpose +
        (yB hβ y₁ - 1) * ((r₂.map (algebraMap O B)).transpose - 1) := by
    have e0 : xM hβ r₁ y₁ * (xM hβ r₂ y₂).transpose - 1 =
        (yB hβ y₁ * (yB hβ y₂).transpose - 1) + (r₁.map (algebraMap O B) - 1) * (yB hβ y₂ - 1).transpose +
        (yB hβ y₁ - 1) * ((r₂.map (algebraMap O B)).transpose - 1) +
        (r₁.map (algebraMap O B) * (r₂.map (algebraMap O B)).transpose - 1) := by
      simp only [xM, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_one]
      noncomm_ring
    rw [e0, er', sub_self, add_zero]
  rw [e]
  have hpβ : Ideal.span {(p : B) * β} ≤ Ideal.span {algebraMap O B ϖ * β} := by
    rw [Ideal.span_singleton_le_span_singleton]
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hp
    exact ⟨c, by rw [← hc]; ring⟩
  have hm : Ideal.span {algebraMap O B ϖ} * Ideal.span {β} = Ideal.span {algebraMap O B ϖ * β} :=
    Ideal.span_singleton_mul_span_singleton _ _
  have hr₁' := (EntIn.map (B := B) hr₁); rw [span_map] at hr₁'
  have hr₂' := (EntIn.map (B := B) hr₂); rw [span_map] at hr₂'
  refine (((matrixLift_mul_transpose_mod hβ ey h₁ h₂).mono hpβ).add ?_).add ?_
  · have h3 : EntIn (Ideal.span {β}) (yB hβ y₂ - 1).transpose := fun i k => matrixLift_sub_one_mem hβ h₂ k i
    have := hr₁'.mul h3
    rw [hm] at this; simpa [Matrix.map_sub, Matrix.map_one] using this
  · have h3 : EntIn (Ideal.span {algebraMap O B ϖ}) ((r₂.map (algebraMap O B)).transpose - 1) := by
      intro i k; have := hr₂' k i; simpa [Matrix.map_sub, Matrix.map_one, Matrix.transpose_apply, Matrix.one_apply,
        eq_comm] using this
    have := (matrixLift_sub_one_mem hβ h₁).mul h3
    rw [mul_comm, hm] at this; exact this

theorem cong_of_ent {I₀ : Ideal B} {J : Submodule B (Matrix (Fin (n + 1)) (Fin (n + 1)) B)} (hJ : ∀ M, EntIn I₀ M → M ∈ J) {a b : (Matrix (Fin (n + 1)) (Fin (n + 1)) B)}
    (hab : EntIn I₀ (a - b)) (hb : IsUnit b.det) : Cong J a b := by
  refine ⟨(a - b) * b⁻¹, hJ _ (hab.mul_right _), ?_⟩
  rw [add_mul, one_mul, mul_assoc, Matrix.nonsing_inv_mul _ hb, mul_one, add_sub_cancel]

end XPar
end ArtinAllFieldsProofs.CoefficientLiftEvaluation
