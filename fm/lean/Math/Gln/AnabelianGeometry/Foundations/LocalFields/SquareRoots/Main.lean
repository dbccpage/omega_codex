import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.SquareRoots.NearOne
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DeterminantSquareRoot.NormBound
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.IntegerRing
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.GeometricTower.Statements

noncomputable section

namespace PadicSections
namespace G

open FunctionFieldLFunctionRoots

theorem norm_algHom_eq_spectralNorm {l : ℕ} [Fact l.Prime] {E : Type} [Field E] [Algebra ℚ_[l] E]
    (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l) (x : E) : ‖j x‖ = spectralNorm ℚ_[l] E x := by
  rw [← PadicAlgCl.spectralNorm_eq]
  unfold spectralNorm
  rw [minpoly.algHom_eq j j.injective]

theorem norm_eq_one_of_norm_sub_one_le_sq {l : ℕ} [Fact l.Prime] (s : EllAdicAlgClosure l) (h : ‖s - 1‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 2) :
    ‖s‖ = 1 := by
  have h0 := norm_prime_Om_pos l
  have h1 := norm_prime_Om_lt_one l
  have hle := norm_le_one_of_norm_sub_one_le_norm_ell_sq s h
  have hlt : ‖s - 1‖ < 1 := lt_of_le_of_lt h (by nlinarith)
  have : ‖(1 : EllAdicAlgClosure l)‖ ≤ max ‖s‖ ‖s - 1‖ := by
    have h3 := norm_sub_le_max_Om s (s - 1)
    rwa [show s - (s - 1) = 1 by ring] at h3
  rw [norm_one] at this
  rcases le_max_iff.1 this with h2 | h2 <;> linarith

theorem norm_rep_entry_le_one₂ {l : ℕ} [Fact l.Prime] {C E : Type} [Field C] [Field E] [Algebra ℚ_[l] E]
    [TopologicalSpace E] (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l)
    (W : HE.GK C →* Matrix.GeneralLinearGroup (Fin 2) E) (hW : IsUnramifiedOneModCube l W) (g : HE.GK C) (i k : Fin 2) :
    ‖j ((W g : Matrix (Fin 2) (Fin 2) E) i k)‖ ≤ 1 := by
  have h0 := norm_prime_Om_pos l
  have h1 := norm_prime_Om_lt_one l
  have hb := norm_le_pow_of_mem_prime_pow_integral 3 j _ (hW.2 g i k)
  have hb' : ‖j ((W g : Matrix (Fin 2) (Fin 2) E) i k - (1 : Matrix (Fin 2) (Fin 2) E) i k)‖ ≤ 1 :=
    hb.trans (pow_le_one₀ h0.le h1.le)
  have h1' : ‖j ((1 : Matrix (Fin 2) (Fin 2) E) i k)‖ ≤ 1 := by
    by_cases hik : i = k
    · subst hik; simp
    · simp [Matrix.one_apply_ne hik]
  have e : j ((W g : Matrix (Fin 2) (Fin 2) E) i k) =
      j ((W g : Matrix (Fin 2) (Fin 2) E) i k - (1 : Matrix (Fin 2) (Fin 2) E) i k) +
        j ((1 : Matrix (Fin 2) (Fin 2) E) i k) := by rw [map_sub]; ring
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hb' h1')

theorem existsIntegralOrder_holds : ExistsIntegralOrder := by
  intro l _ K _ E _ _ _ _ _ j W hW s _ hs2 hs1
  letI := CoefficientRingDVR.padicIntAlgebra₃ l E
  refine ⟨integralClosure ℤ_[l] E, inferInstance, inferInstance, CoefficientRingDVR.isDiscreteValuationRing_integerRing, inferInstance,
    CoefficientRingDVR.integerRing_finite_padicInt, (j : E →+* EllAdicAlgClosure l).comp (integralClosure ℤ_[l] E).val.toRingHom, ?_, ?_, ?_⟩
  · exact (RingHom.injective (j : E →+* EllAdicAlgClosure l)).comp Subtype.val_injective
  · intro a
    change ‖j (a : E)‖ ≤ 1
    rw [norm_algHom_eq_spectralNorm]
    exact CoefficientRingDVR.norm_le_of_int a.2
  · intro σ i i'
    obtain ⟨e, he⟩ := exists_map_eq_sqrt_of_norm_sub_one_le j _ (s σ : EllAdicAlgClosure l) (hs2 σ) (hs1 σ)
    have hsn := norm_eq_one_of_norm_sub_one_le_sq _ (hs1 σ)
    set y : E := e⁻¹ * (W σ : Matrix (Fin 2) (Fin 2) E) i i' with hy
    have hjy : j y = normalizedRepMatrix j W s σ i i' := by
      simp only [normalizedRepMatrix, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hy, map_mul,
        map_inv₀, he, Units.val_inv_eq_inv_val]
    have hyn : spectralNorm ℚ_[l] E y ≤ 1 := by
      rw [← norm_algHom_eq_spectralNorm j, hy, map_mul, norm_mul, map_inv₀, he, norm_inv, hsn, inv_one, one_mul]
      exact norm_rep_entry_le_one₂ j W hW σ i i'
    exact ⟨⟨y, CoefficientRingDVR.int_of_norm_le hyn⟩, hjy⟩

end G
end PadicSections
