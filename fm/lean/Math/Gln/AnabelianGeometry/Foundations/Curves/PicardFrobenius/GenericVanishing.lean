import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobenius.DegreeZero

noncomputable section
open Classical

namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

theorem frobeniusCorrespondenceMap_generic_vanishing (hE2 : E2) (hE3 : E3) (hX1 : X1) (hIz : H.PointMapFibreStatement) {l : ℕ} {κ F K L : Type} [Field κ] [Field F]
    [Field K] [Field L] [Algebra κ F] [Algebra κ K] [Algebra K L] [Algebra F L] (hXt : IsConstantFieldExtension₄ l κ F K L) (a : κ)
    (f n N : ℕ) (c : Polynomial ℤ) (u0 w0 : Fin n → PtL a F) (s : ConstantPreservingAut₃ K L) (s0 : ConstantPreservingAut₃ κ F)
    (Qs : HPlace κ F) (Qs' : HPlace K L) (ι : F →ₐ[κ] K) (Qι : HPlace K L) (ha : IsLegendreParameter a)
    (hs0 : ∀ z, s.σ (algebraMap F L z) = algebraMap F L (s0.σ z))
    (hsK : ∀ z : K, s.σ (algebraMap K L z) = algebraMap K L (z ^ l ^ (2 * f)))
    (hsκ : ∀ z : κ, s0.σ (algebraMap κ F z) = algebraMap κ F (z ^ l ^ (2 * f)))
    (hdat : ∀ i, IsNonconstantPoint a (u0 i) ∧ IsNonconstantPoint a (w0 i) ∧ vp a (w0 i) Qs = 0)
    (hQs' : Qs'.1.comap (algebraMap F L) = Qs.1) (hQι : ∀ z, Val Qι (algebraMap F L z) (ι z))
    (hZ : {W : HPlace κ F | FrobeniusCorrespondenceMap a N c s0 u0 w0 (df W Qs) = 0}.Infinite) :
    FrobeniusCorrespondenceMap _ N c s
      (fun i => (im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x') (u0 i) :
        PtL (algebraMap κ K a) L))
      (fun i => (im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x') (w0 i) :
        PtL (algebraMap κ K a) L)) (df Qι Qs') = 0 := by
  obtain ⟨hl, hch, hacκ, hFb, action_eq_on_level, hF, hL, hE, hc⟩ := id hXt
  have := hacκ
  have := action_eq_on_level
  have hy : IsConstantFieldExtension₂ κ F K L := baseChange_setting_of_isConstantFieldExtension hX1 hXt
  have hb : IsLegendreParameter (algebraMap κ K a) := PadicSections.G.LtL_T0_A.admissible_parameter_algebraMap ha
  have hRV := correspondenceReduction_of_hypotheses hE2 hE3 hX1 hIz l κ F K L hXt a f n N c _ _ u0 w0 s s0 Qs Qs' ι Qι ha hs0 hsK hsκ
    (fun i => ⟨isBaseChangePoint_im hc (u0 i), isBaseChangePoint_im hc (w0 i), hdat i⟩) hQs' hQι
  set x := FrobeniusCorrespondenceMap _ N c s
      (fun i => (im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x') (u0 i) :
        PtL (algebraMap κ K a) L))
      (fun i => (im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x') (w0 i) :
        PtL (algebraMap κ K a) L)) (df Qι Qs') with hxdef
  obtain ⟨D, hD⟩ := QuotientAddGroup.mk_surjective x
  have hxP0 : x ∈ P0 K L := by
    rw [hxdef]
    unfold FrobeniusCorrespondenceMap
    refine (P0 K L).sub_mem ((P0 K L).nsmul_mem (aeval_push_mem_p0 s c _ (AddSubgroup.subset_closure ⟨_, _, rfl⟩)) _)
      ((P0 K L).sum_mem fun i _ => ?_)
    obtain ⟨-, -, ⟨d, -, hd⟩, -⟩ := hE3 K L _ hL hb _ (ConstantExtensionPoints.isNonconstantPoint_image hc hE a (u0 i) (hdat i).1)
    exact (hd _).1
  have hdeg : D.deg = 0 := deg_eq_zero_of_mk_mem_p0 hL D (by rw [hD]; exact hxP0)
  have hbad := Filter.eventually_cofinite.1 hRV
  have hinf := hZ.sdiff hbad
  have hPrin := principalOfReductionsPrincipal_of_constantReduction constantReductionOfDivisors_holds divisor_reduction_holds κ F K L F hy hF ι D hdeg (hinf.mono (by
    rintro W ⟨hW0, hWg⟩
    have hWg' : ∀ V : ValuationSubring K, IsRationalValuationSubring (k := κ) V → V.comap ι.toRingHom = W.1 →
        ∀ (D : HDiv K L) (D' : HDiv κ F), (QuotientAddGroup.mk D : Pic K L) = x → IsDivisorReduction₂ V D D' →
          (QuotientAddGroup.mk D' : Pic κ F) = FrobeniusCorrespondenceMap a N c s0 u0 w0 (df W Qs) := by
      by_contra h
      exact hWg h
    intro V hV hVW D' hRd
    have := hWg' V hV hVW D D' hD hRd
    rw [hW0] at this
    exact (QuotientAddGroup.eq_zero_iff D').1 this))
  rw [← hD]
  exact (QuotientAddGroup.eq_zero_iff D).2 hPrin

end PadicSections.G.LocalCurveModels
