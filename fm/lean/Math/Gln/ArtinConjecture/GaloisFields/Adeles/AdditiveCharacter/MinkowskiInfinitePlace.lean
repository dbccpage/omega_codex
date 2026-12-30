import Gln.ArtinConjecture.GaloisFields.Adeles.AdditiveCharacter.SmallSequence
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter Topology NumberField.mixedEmbedding
noncomputable section
namespace ArtinGaloisProofs.nondeg
variable {K : Type} [Field K] [NumberField K]

theorem rho_inf (w0 : InfinitePlace K) : ∃ ρ : 𝓞 K, ρ ≠ 0 ∧ ∀ w, w ≠ w0 → w (ρ : K) < 1 := by
  classical
  have hb := minkowskiBound_lt_top K 1
  set B : NNReal := (minkowskiBound K 1).toNNReal + 1
  let f : InfinitePlace K → NNReal := fun w => if w = w0 then B else 1
  have hB : 1 ≤ B := le_add_of_nonneg_left (by positivity)
  have hprod : (∏ w, f w ^ w.mult) = B ^ w0.mult := by
    rw [Finset.prod_eq_single w0 (fun w _ hw => by simp [f, hw]) (by simp)]
    simp [f]
  obtain ⟨ρ, h0, hρ⟩ := exists_ne_zero_mem_ringOfIntegers_lt K (f := f) (by
    rw [convexBodyLT_volume]
    convert_to minkowskiBound K 1 < ((convexBodyLTFactor K * B ^ w0.mult : NNReal) : ENNReal)
    · rw [← hprod]; simp only [ENNReal.coe_mul, convexBodyLTFactor, ENNReal.coe_pow]
    rw [← ENNReal.coe_toNNReal hb.ne, ENNReal.coe_lt_coe]
    calc (minkowskiBound K 1).toNNReal < B := lt_add_one _
      _ ≤ B ^ w0.mult := le_self_pow₀ hB (InfinitePlace.mult_pos).ne'
      _ ≤ convexBodyLTFactor K * B ^ w0.mult := le_mul_of_one_le_left (by positivity) (one_le_convexBodyLTFactor K))
  refine ⟨ρ, h0, fun w hw => ?_⟩
  have := hρ w
  simp only [f, hw, if_false, NNReal.coe_one] at this
  exact this

end ArtinGaloisProofs.nondeg
