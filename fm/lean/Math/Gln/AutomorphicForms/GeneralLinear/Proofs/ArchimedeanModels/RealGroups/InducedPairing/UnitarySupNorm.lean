import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.KernelAdjoints
import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.IwasawaFlatSections

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology NNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.InducedPairingRepresentingVector
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels

theorem cs {α : Type} [MeasurableSpace α] (m : Measure α) [IsFiniteMeasure m] (f : α → ℝ) (h1 : Integrable f m)
    (h2 : Integrable (fun x => f x ^ 2) m) : (∫ x, f x ∂m) ^ 2 ≤ m.real Set.univ * ∫ x, f x ^ 2 ∂m := by
  set I := ∫ x, f x ∂m
  set V := m.real Set.univ
  have key : ∀ a : ℝ, 0 ≤ ∫ x, f x ^ 2 ∂m - 2 * a * I + a ^ 2 * V := fun a => by
    have e : ∫ x, (f x - a) ^ 2 ∂m = ∫ x, f x ^ 2 ∂m - 2 * a * I + a ^ 2 * V := by
      have : (fun x => (f x - a) ^ 2) = fun x => f x ^ 2 - 2 * a * f x + a ^ 2 := by funext x; ring
      have i1 : Integrable (fun x => f x ^ 2 - 2 * a * f x) m := h2.sub (h1.const_mul _)
      rw [this, integral_add i1 (integrable_const _), integral_sub h2 (h1.const_mul _),
        integral_const_mul, integral_const, smul_eq_mul]
      ring
    rw [← e]; exact integral_nonneg fun x => sq_nonneg _
  have hV : 0 ≤ V := measureReal_nonneg
  rcases hV.eq_or_lt with h0 | h0
  · have hI : I = 0 := by
      by_contra hne
      have k1 := key ((∫ x, f x ^ 2 ∂m + 1) / (2 * I))
      rw [← h0, mul_zero, add_zero] at k1
      have e2 : 2 * ((∫ x, f x ^ 2 ∂m + 1) / (2 * I)) * I = ∫ x, f x ^ 2 ∂m + 1 := by field_simp
      rw [e2] at k1
      linarith
    rw [hI, ← h0]; simp
  · have k1 := key (I / V)
    have : ∫ x, f x ^ 2 ∂m - 2 * (I / V) * I + (I / V) ^ 2 * V = ∫ x, f x ^ 2 ∂m - I ^ 2 / V := by field_simp; ring
    rw [this] at k1
    have : I ^ 2 / V ≤ ∫ x, f x ^ 2 ∂m := by linarith
    rwa [div_le_iff₀ h0, mul_comm] at this

theorem ext_fun {X E : Type} [AddCommGroup E] [Module ℂ E] (c : E →ₗ[ℂ] (X → ℂ)) (hc : Function.Injective c) (l : E →ₗ[ℂ] ℂ) :
    ∃ Λ : (X → ℂ) →ₗ[ℂ] ℂ, ∀ b, Λ (c b) = l b := by
  obtain ⟨g, hg⟩ := c.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hc)
  exact ⟨l ∘ₗ g, fun b => by
    have := LinearMap.congr_fun hg b
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at this ⊢
    rw [this]⟩

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

lemma CK_of_le {N N' : ℕ} (h : N' ≤ N) {ρ : ℝ} {F : GL (Fin n) 𝕜 → ℂ} (hF : IsCompactlySupportedContDiffKernel N ρ F) : IsCompactlySupportedContDiffKernel N' ρ F :=
  ⟨hF.1, hF.2.1.of_le (by exact_mod_cast h), hF.2.2⟩

lemma fieldWord_append (w w' : List (Fin n × Fin n × Bool)) (f : GL (Fin n) 𝕜 → ℂ) : wordDerivative w (wordDerivative w' f) = wordDerivative (w ++ w') f := by
  unfold wordDerivative; rw [List.foldr_append]

lemma unitary_one_gl : IsUnitaryGL (1 : GL (Fin n) 𝕜) := by unfold IsUnitaryGL; simp

def sK (f : GL (Fin n) 𝕜 → ℂ) : ℝ := sSup ((fun o => ‖f o‖) '' {x : GL (Fin n) 𝕜 | IsUnitaryGL x})

lemma norm_le_unitarySupNorm (hk : IsCompact {x : GL (Fin n) 𝕜 | IsUnitaryGL x}) {f : GL (Fin n) 𝕜 → ℂ} (hf : Continuous f) (o : GL (Fin n) 𝕜) (ho : IsUnitaryGL o) : ‖f o‖ ≤ sK f :=
  le_csSup (hk.bddAbove_image hf.norm.continuousOn) ⟨o, ho, rfl⟩

lemma unitarySupNorm_nonneg (hk : IsCompact {x : GL (Fin n) 𝕜 | IsUnitaryGL x}) {f : GL (Fin n) 𝕜 → ℂ} (hf : Continuous f) : 0 ≤ sK f :=
  (norm_nonneg _).trans (norm_le_unitarySupNorm hk hf 1 unitary_one_gl)

lemma unitarySupNorm_le {f : GL (Fin n) 𝕜 → ℂ} {B : ℝ} (h : ∀ o, IsUnitaryGL o → ‖f o‖ ≤ B) : sK f ≤ B :=
  csSup_le ⟨_, 1, unitary_one_gl, rfl⟩ (by rintro _ ⟨o, ho, rfl⟩; exact h o ho)

end GeneralLinearForms.Proofs₂.InducedPairingRepresentingVector
