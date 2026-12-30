import Gln.ArtinConjecture.GaloisFields.Lattices.ShortRegion.CutOff
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open NumberField Matrix IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CuspCutOff
open ArtinGalois.Z ArtinGalois.BorelNearCutoff ArtinSoluble


variable {K : Type} [Field K] [NumberField K]

lemma gl_one_entry_ne_zero₃ {L : Type} [Field L] (g : GL (Fin 1) L) : g.val 0 0 ≠ 0 := by
  rw [← Matrix.det_fin_one g.val]
  have := (Matrix.GeneralLinearGroup.det g).ne_zero
  simpa using this

lemma norm_le_of_inLat (a : FiniteAdelicGeneralLinear₂ K 1) (t : K) (h : Setup.InLat a (fun _ => t)) (w : RamanujanSelberg.Pl K) :
    ‖(algebraMap K (w.adicCompletion K) t)‖ ≤ ‖((cpt w a).val 0 0)‖ := by
  have h1 := h w 0
  simp [Matrix.mulVec, dotProduct] at h1
  have hp : 0 < ‖((cpt w a).val 0 0)‖ := norm_pos_iff.2 (gl_one_entry_ne_zero₃ _)
  rwa [inv_mul_le_iff₀ hp, mul_one] at h1

lemma ev_norm_one (r r' : FiniteAdeles₈ K) (h : r * r' = 1) :
    (Function.mulSupport fun w : RamanujanSelberg.Pl K => ‖r w‖).Finite := by
  have h1 : ∀ᶠ w in Filter.cofinite, r w ∈ HeightOneSpectrum.adicCompletionIntegers K w := r.2
  have h2 : ∀ᶠ w in Filter.cofinite, r' w ∈ HeightOneSpectrum.adicCompletionIntegers K w := r'.2
  have h3 := h1.and h2
  rw [Filter.eventually_cofinite] at h3
  refine h3.subset ?_
  intro w hw
  simp only [Function.mem_mulSupport] at hw
  simp only [Set.mem_ofPred_eq]
  rintro ⟨ha, hb⟩
  apply hw
  have hm : r w * r' w = 1 := by
    have := congrArg (fun x : FiniteAdeles₈ K => x w) h
    exact this
  rw [HeightOneSpectrum.mem_adicCompletionIntegers] at ha hb
  have hv : Valued.v (r w) * Valued.v (r' w) = 1 := by rw [← map_mul, hm, map_one]
  have hv1 : Valued.v (r w) = 1 := by
    apply le_antisymm ha
    calc (1 : _) = Valued.v (r w) * Valued.v (r' w) := hv.symm
      _ ≤ Valued.v (r w) := mul_le_of_le_one_right' hb
  rw [FinitePlace.norm_def, hv1, map_one]
  rfl

lemma cpt_eq (a : FiniteAdelicGeneralLinear₂ K 1) (w : RamanujanSelberg.Pl K) : (cpt w a).val 0 0 = (a.val 0 0 : FiniteAdeles₈ K) w := rfl

lemma finprod_t (t : K) (ht : t ≠ 0) :
    ∏ᶠ w : RamanujanSelberg.Pl K, ‖(algebraMap K (w.adicCompletion K) t)‖ = |(Algebra.norm ℚ t : ℝ)|⁻¹ := by
  have := FinitePlace.prod_eq_inv_abs_norm ht
  rw [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm] at this
  simp only [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.embedding_apply] at this
  convert this using 1
  · rfl
  · rw [Rat.cast_inv, Rat.cast_abs]

lemma inv_abs_norm_le_adet (a : FiniteAdelicGeneralLinear₂ K 1) (t : K) (ht : t ≠ 0) (h : Setup.InLat a (fun _ => t)) :
    |(Algebra.norm ℚ t : ℝ)|⁻¹ ≤ Setup.adet a := by
  rw [← finprod_t t ht]
  unfold Setup.adet
  simp only [Matrix.det_fin_one]
  have hg : (Function.mulSupport fun w : RamanujanSelberg.Pl K => ‖(cpt w a).val 0 0‖).Finite := by
    have := ev_norm_one (a.val 0 0) (a⁻¹.val 0 0) (by
      have h1 : (a * a⁻¹).val 0 0 = (1 : FiniteAdelicGeneralLinear₂ K 1).val 0 0 := by rw [mul_inv_cancel]
      simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one, Units.val_one, Matrix.one_apply_eq] at h1
      exact h1)
    simpa [cpt_eq] using this
  have hf : (Function.mulSupport fun w : RamanujanSelberg.Pl K => ‖(algebraMap K (w.adicCompletion K) t)‖).Finite := by
    have := ev_norm_one (algebraMap K (FiniteAdeles₈ K) t) (algebraMap K (FiniteAdeles₈ K) t⁻¹) (by
      rw [← map_mul, mul_inv_cancel₀ ht, map_one])
    have e : ∀ w : RamanujanSelberg.Pl K, (algebraMap K (FiniteAdeles₈ K) t) w = algebraMap K (w.adicCompletion K) t := fun w => rfl
    simp only [e] at this
    exact this
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := hf.toFinset ∪ hg.toFinset) (by
        intro w hw; simp only [Finset.coe_union, Set.Finite.coe_toFinset]; exact Or.inl hw),
      finprod_eq_prod_of_mulSupport_subset _ (s := hf.toFinset ∪ hg.toFinset) (by
        intro w hw; simp only [Finset.coe_union, Set.Finite.coe_toFinset]; exact Or.inr hw)]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun w _ => norm_le_of_inLat a t h w)

end ArtinGaloisProofs.CuspCutOff
