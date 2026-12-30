import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.CommutingPlaces

open Complex RamanujanSelberg Matrix MeasureTheory Filter
open scoped Classical ComplexConjugate

namespace GeneralLinearForms.Proofs₂.PlaceInductionStep
open GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.GodementJacquet GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.SymmetricFunctions GeneralLinearForms.SatakeSystemBackground

theorem main : GeneralLinearForms.ArchimedeanModels.St_top → SmoothVectorsStableUnderDerivatives → DistinctPlacesCommute → InfinitesimalCharacterOfCoefficients → FunctionalEquationOfCoefficients → St_loc → GeneralLinearForms.ArchimedeanModels.BorelEquivarianceInductionStep := by
  intro top _ cmm stI stF loc k _ _ _ _ 𝕜 _ _ _ μ ι _ A f M 𝒰 𝒱 ℓ₀ S x τ i p p' kL kR hμ hU hV hP hi hinf hL hR nL nR hfe
  have hRs := top k 𝕜 μ ι A f M 𝒰 𝒱 hU hV
  have hI := stI k 𝕜 μ ι A f M 𝒰 𝒱 τ i p p' hU hV hP.ct hinf
  have hF := stF k 𝕜 μ ι A f M 𝒰 𝒱 τ i kL kR hμ hU hV hP.ct hL hR hfe
  have hS : WhittakerFunctionalSetting μ (RepresentationAtInfinitePlace A i) 𝒱 (DerivativeWordsBound A) τ 0 p p' kL kR :=
    { toSmoothVectorSpace := hRs i, ct := hP.ct, ne := hP.ne, ty := hP.ty i hi, ia := fun v hv => (hI v hv).1, ib := fun v hv => (hI v hv).2,
      kl := hL, kr := hR, fe := hF, zl := nL, zr := nR }
  obtain ⟨L, τ', hE, hA, hB, hk⟩ := loc 𝕜 μ f.n (AdelicBoundedContinuous k f.n) (RepresentationAtInfinitePlace A i) 𝒱 (DerivativeWordsBound A) τ 0 p p' kL kR hμ hS
  have comm : ∀ j, j ≠ i → ∀ (g b : GL (Fin f.n) 𝕜) (v : AdelicBoundedContinuous k f.n), RepresentationAtInfinitePlace A i g (RepresentationAtInfinitePlace A j b v) = RepresentationAtInfinitePlace A j b (RepresentationAtInfinitePlace A i g v) := by
    intro j hj g b v
    show RtH (jA A i g) (RtH (jA A j b) v) = RtH (jA A j b) (RtH (jA A i g) v)
    rw [← ContinuousLinearMap.mul_apply, ← map_mul, cmm k 𝕜 ι A f.n i j (Ne.symm hj) g b, map_mul, ContinuousLinearMap.mul_apply]
  refine ⟨L, τ', ⟨hE.2.2.1, hE.2.1, ?_, ?_, ?_⟩, hA, hB⟩
  · intro j hj
    by_cases h : j = i
    · subst h; rw [Function.update_self]; exact hE
    · rw [Function.update_of_ne h]
      obtain ⟨hlen, _, _, heq⟩ := hP.em j (Finset.mem_of_mem_insert_of_ne hj h)
      refine ⟨hlen, hE.2.1, hE.2.2.1, fun v hv y t hy => ?_⟩
      set b := y * dg t with hb
      set c := ∏ a : Fin f.n, ch ((x j).getD a 0) (t a) * mp (t a).val (((f.n : ℂ) - 1) / 2 - a.val) with hc
      have hw : mp b.val.det 0 • RepresentationAtInfinitePlace A j b v - c • v ∈ 𝒱 := 𝒱.sub_mem (𝒱.smul_mem _ ((hRs j).tr v hv b)) (𝒱.smul_mem _ hv)
      have h0 := hk _ hw fun g => by
        have h1 := heq (RepresentationAtInfinitePlace A i g v) ((hRs i).tr v hv g) y t hy
        unfold TwistedWhittakerCoefficient at h1
        rw [map_sub, map_smul, map_smul, map_sub, map_smul, map_smul, comm j h, smul_eq_mul, smul_eq_mul, mul_comm, h1, sub_self]
      rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, sub_eq_zero] at h0
      unfold TwistedWhittakerCoefficient
      rw [mul_comm, h0]
  · intro j hj v hv y hy
    have hji : j ≠ i := fun h => hj (h ▸ Finset.mem_insert_self _ _)
    have hjS : j ∉ S := fun h => hj (Finset.mem_insert_of_mem h)
    have hw : RepresentationAtInfinitePlace A j y v - ek (sup 0 y) • v ∈ 𝒱 := 𝒱.sub_mem ((hRs j).tr v hv y) (𝒱.smul_mem _ hv)
    have h0 := hk _ hw fun g => by
      rw [map_sub, map_smul, map_sub, map_smul, comm j hji, hP.ty j hjS _ ((hRs i).tr v hv g) y hy, smul_eq_mul, sub_self]
    rwa [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h0
  · intro v hv h
    refine hk v hv fun g => hP.ks _ ((hRs i).tr v hv g) fun y => ?_
    have h1 := h (y * A.infinitePlaceEmbedding₃ i g)
    rw [map_mul] at h1
    have h2 : RankinSelbergDefinitions.RightTranslationOperator₂ (jE y * jE (A.infinitePlaceEmbedding₃ i g)) v = RankinSelbergDefinitions.RightTranslationOperator₂ (jE y) (RepresentationAtInfinitePlace A i g v) := by
      show RtH (jE y * jE (A.infinitePlaceEmbedding₃ i g)) v = RtH (jE y) (RtH (jE (A.infinitePlaceEmbedding₃ i g)) v)
      rw [map_mul, ContinuousLinearMap.mul_apply]
    rwa [h2] at h1

end GeneralLinearForms.Proofs₂.PlaceInductionStep
