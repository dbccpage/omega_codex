import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.RadiusChange.FirstVariable.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.RadiusChange.FirstVariable.Sigma
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.RadiusChange.FirstVariable.DerivationUniqueness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.RadiusChange.FirstVariable.FixedField
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.RadiusChange.FirstVariable.ConstantsAndVariable

namespace AbsoluteGrothendieck.LeafBundles.RadiusChange

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial.TateSliceCompletion MvPowerSeries UniformSpace

noncomputable section

set_option maxHeartbeats 4000000 in
theorem radiusChangeFirstVariable_thm : radiusChangeFirstVariable := by
  intro C' _ _ _ _ g n m d κ ρ ρ' _ _ hsucc h0 hcex hc'ex Z Z' hZD hZ'D he hU hε b A hst b' A' hst'
    k q hq hq' hqA
  obtain ⟨c, hc⟩ := hcex
  obtain ⟨c', hc'⟩ := hc'ex
  obtain ⟨t, rfl⟩ : ∃ t, ρ' = Fin.cons t (fun j : Fin g => ρ j.succ) := by
    refine ⟨ρ' 0, funext fun j => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · simp [hsucc j]
  have hpos : ∀ j, 0 < ρ j := Fact.out
  haveI hρs : Fact (∀ i : Fin g, 0 < ρ i.succ) := ⟨fun i => hpos i.succ⟩
  have hpos' : ∀ j, 0 < (Fin.cons t (fun j : Fin g => ρ j.succ) : Fin (g + 1) → ℝ) j := Fact.out
  haveI hρ's : Fact (∀ i : Fin g, 0 < (Fin.cons t (fun j : Fin g => ρ j.succ) : Fin (g + 1) → ℝ) i.succ) :=
    ⟨fun i => hpos' i.succ⟩
  have ht : t ≤ ρ 0 := h0
  have hle : ∀ i, (Fin.cons t (fun j : Fin g => ρ j.succ) : Fin (g + 1) → ℝ) i ≤ ρ i := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ht
    · exact le_rfl
  obtain ⟨hsub, -⟩ := (tateRestrictionBound_thm (C' := C') (g := g + 1)) ρ _ hpos' hle
  obtain ⟨D1, hD1, hyp124, hcomp1⟩ := sliceTateDerivationExists_thm C' g ρ c hc (tailGaussFieldCompletion C' ρ) (tailGaussFieldToCompletion ρ)
    (rescaledSliceTateHom ρ c hc) (unitGaussFieldCompletion (tailGaussFieldCompletion C' ρ)) tateToGaussCompletion (gaussFieldToIteratedCompletion ρ c hc) (tailGaussFieldToCompletion_norm ρ)
    Completion.denseRange_coe (fun f k hk => rescaledSliceTateHom_coeff ρ c hc f k hk) (rescaledSliceTateHom_gauss ρ c hc)
    tateToGaussCompletion_norm (gaussFieldToIteratedCompletion_norm ρ c hc) (gaussFieldToIteratedCompletion_alg ρ c hc) Z.D Z.D_leib Z.ε0 Z.ε0_nn Z.D_le
  obtain ⟨D2, hD2, hD2le, hcomp2⟩ := sliceTateDerivationExists_thm C' g (Fin.cons t (fun j : Fin g => ρ j.succ)) c' hc'
    (tailGaussFieldCompletion C' (Fin.cons t (fun j : Fin g => ρ j.succ))) (tailGaussFieldToCompletion (Fin.cons t (fun j : Fin g => ρ j.succ)))
    (rescaledSliceTateHom (Fin.cons t (fun j : Fin g => ρ j.succ)) c' hc') (unitGaussFieldCompletion (tailGaussFieldCompletion C' (Fin.cons t (fun j : Fin g => ρ j.succ)))) tateToGaussCompletion
    (gaussFieldToIteratedCompletion (Fin.cons t (fun j : Fin g => ρ j.succ)) c' hc')
    (tailGaussFieldToCompletion_norm (Fin.cons t (fun j : Fin g => ρ j.succ))) Completion.denseRange_coe
    (fun f k hk => rescaledSliceTateHom_coeff (Fin.cons t (fun j : Fin g => ρ j.succ)) c' hc' f k hk)
    (rescaledSliceTateHom_gauss (Fin.cons t (fun j : Fin g => ρ j.succ)) c' hc') tateToGaussCompletion_norm
    (gaussFieldToIteratedCompletion_norm (Fin.cons t (fun j : Fin g => ρ j.succ)) c' hc')
    (gaussFieldToIteratedCompletion_alg (Fin.cons t (fun j : Fin g => ρ j.succ)) c' hc') Z'.D Z'.D_leib Z'.ε0 Z'.ε0_nn Z'.D_le
  have hJD : ∀ a, rescaledSliceTateHom ρ c hc (Z.D a) = D1 (rescaledSliceTateHom ρ c hc a) :=
    tateAlgebra_derivation_intertwine (rescaledSliceTateHom ρ c hc) Z.D Z.D_leib D1 tateToGaussCompletion (inj_iota tateToGaussCompletion tateToGaussCompletion_norm)
      (gaussFieldToIteratedCompletion ρ c hc) (gaussFieldToIteratedCompletion_alg ρ c hc) hcomp1
  have hJD' : ∀ a, rescaledSliceTateHom (Fin.cons t (fun j : Fin g => ρ j.succ)) c' hc' (Z'.D a) =
      D2 (rescaledSliceTateHom (Fin.cons t (fun j : Fin g => ρ j.succ)) c' hc' a) :=
    tateAlgebra_derivation_intertwine (rescaledSliceTateHom (Fin.cons t (fun j : Fin g => ρ j.succ)) c' hc') Z'.D Z'.D_leib D2 tateToGaussCompletion
      (inj_iota tateToGaussCompletion tateToGaussCompletion_norm) (gaussFieldToIteratedCompletion (Fin.cons t (fun j : Fin g => ρ j.succ)) c' hc')
      (gaussFieldToIteratedCompletion_alg (Fin.cons t (fun j : Fin g => ρ j.succ)) c' hc') hcomp2
  have hu : ‖cpmixb_u ρ c c'‖ ≤ 1 := cpmixb_u_norm ρ hc ht hc'
  have hrel : ∀ (f : polyradiusTateAlgebra C' (g + 1) ρ)
      (hf : (f : MvPowerSeries (Fin (g + 1)) C') ∈ polyradiusTateAlgebra C' (g + 1) (Fin.cons t (fun j : Fin g => ρ j.succ))),
      rescaledSliceTateHom (Fin.cons t (fun j : Fin g => ρ j.succ)) c' hc' ⟨f, hf⟩ =
        cpmixb_sig (cpmixb_u ρ c c') hu (rescaledSliceTateHom ρ c hc f) :=
    fun f hf => cpmixb_J_rel ρ t ht c c' hc hc' f hf
  have hker : ∀ f : polyradiusTateAlgebra C' (g + 1) ρ,
      intertwinesDerivationsAt (cpmixb_sig (cpmixb_u ρ c c') hu) D1 D2 (rescaledSliceTateHom ρ c hc f) := by
    intro f
    show D2 (cpmixb_sig (cpmixb_u ρ c c') hu (rescaledSliceTateHom ρ c hc f)) =
      cpmixb_sig (cpmixb_u ρ c c') hu (D1 (rescaledSliceTateHom ρ c hc f))
    have hDeq : Z'.D ⟨f, hsub f.2⟩ = ⟨(Z.D f : MvPowerSeries (Fin (g + 1)) C'), hsub (Z.D f).2⟩ := by
      apply Subtype.ext
      show (Z'.D ⟨f, hsub f.2⟩ : MvPowerSeries (Fin (g + 1)) C') = (Z.D f : MvPowerSeries (Fin (g + 1)) C')
      rw [hZ'D, hZD]
    have e1 := hrel f (hsub f.2)
    have e2 := hJD' ⟨f, hsub f.2⟩
    have e4 := hrel (Z.D f) (hsub (Z.D f).2)
    have e5 := hJD f
    rw [hDeq] at e2
    rw [← e1, ← e2, e4]
    exact congrArg (cpmixb_sig (cpmixb_u ρ c c') hu) e5
  have hcK : ∀ y : tateGaussField C' g (fun i => ρ i.succ), intertwinesDerivationsAt (cpmixb_sig (cpmixb_u ρ c c') hu) D1 D2
      (tateConst (fun _ : Fin 1 => (1 : ℝ)) (tailGaussFieldToCompletion ρ y)) := by
    intro y
    obtain ⟨h, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := polyradiusTateAlgebra C' g (fun i => ρ i.succ)) y
    have hs0 : tailGaussFieldToCompletion ρ (algebraMap _ (tateGaussField C' g (fun i => ρ i.succ)) s) ≠ 0 := by
      rw [map_ne_zero]
      exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs
    have kh := hker ⟨seriesAddFirstVar (h : MvPowerSeries (Fin g) C'), seriesAddFirstVar_mem_tateAlgebra₂ ρ h.2⟩
    rw [image_seriesAddFirstVar_eq_const] at kh
    have ks := hker ⟨seriesAddFirstVar (s : MvPowerSeries (Fin g) C'), seriesAddFirstVar_mem_tateAlgebra₂ ρ s.2⟩
    rw [image_seriesAddFirstVar_eq_const] at ks
    have kinv : intertwinesDerivationsAt (cpmixb_sig (cpmixb_u ρ c c') hu) D1 D2
        (tateConst (fun _ : Fin 1 => (1 : ℝ))
          (tailGaussFieldToCompletion ρ (algebraMap _ (tateGaussField C' g (fun i => ρ i.succ)) s))⁻¹) :=
      intertwinesDerivationsAt_inv _ D1 D2 hD1 hD2 ks (by rw [tateConst_mul, mul_inv_cancel₀ hs0, tateConst_one])
    rw [map_div₀, div_eq_mul_inv, ← tateConst_mul]
    exact intertwinesDerivationsAt_mul _ D1 D2 hD1 hD2 kh kinv
  have hX : intertwinesDerivationsAt (cpmixb_sig (cpmixb_u ρ c c') hu) D1 D2 ⟨X 0, X_mem_tateAlgebra_one⟩ := by
    have k1 := hker ⟨X 0, X_zero_mem_tateAlgebra_succ ρ⟩
    rw [J_X0] at k1
    have hcc : constInTailCompletion ρ c ≠ 0 := by
      rw [← norm_ne_zero_iff, constInTailCompletion_norm, hc]; exact (hpos 0).ne'
    have kinv : intertwinesDerivationsAt (cpmixb_sig (cpmixb_u ρ c c') hu) D1 D2
        (tateConst (fun _ : Fin 1 => (1 : ℝ)) (constInTailCompletion ρ c)⁻¹) := by
      have e : (constInTailCompletion ρ c)⁻¹ = tailGaussFieldToCompletion ρ
          ((algebraMap _ (tateGaussField C' g (fun i => ρ i.succ)) (tateConst (fun i => ρ i.succ) c))⁻¹) := by
        rw [map_inv₀]; rfl
      rw [e]; exact hcK _
    have := intertwinesDerivationsAt_mul _ D1 D2 hD1 hD2 kinv k1
    rwa [← mul_assoc, tateConst_mul, inv_mul_cancel₀ hcc, tateConst_one, one_mul] at this
  have hD2le' : ∀ f, polyradiusGaussNorm (fun _ => (1 : ℝ))
      (D2 f : MvPowerSeries (Fin 1) (tailGaussFieldCompletion C' (Fin.cons t (fun j : Fin g => ρ j.succ)))) ≤
      Z.ε0 * polyradiusGaussNorm (fun _ => (1 : ℝ))
        (f : MvPowerSeries (Fin 1) (tailGaussFieldCompletion C' (Fin.cons t (fun j : Fin g => ρ j.succ)))) := by
    rw [hε]; exact hD2le
  have hΔ : ∀ f, D2 (cpmixb_sig (cpmixb_u ρ c c') hu f) = cpmixb_sig (cpmixb_u ρ c c') hu (D1 f) :=
    fun f => derivation_comp_contraction_of_dense hD1 hD2 (cpmixb_sig_gauss _ hu) Z.ε0_nn hyp124 hD2le'
      (Set.range (tailGaussFieldToCompletion ρ)) Completion.denseRange_coe (by rintro _ ⟨y, rfl⟩; exact hcK y)
      ⟨X 0, X_mem_tateAlgebra_one⟩ rfl hX f
  exact radius_change_one_variable_over_given_field Z Z' hsub he hU hε (rescaledSliceTateHom ρ c hc) (rescaledSliceTateHom_gauss ρ c hc)
    (rescaledSliceTateHom (Fin.cons t (fun j : Fin g => ρ j.succ)) c' hc')
    (rescaledSliceTateHom_gauss (Fin.cons t (fun j : Fin g => ρ j.succ)) c' hc') D1 D2 hD1 hD2 hyp124 hD2le hJD hJD'
    (cpmixb_sig (cpmixb_u ρ c c') hu) (cpmixb_sig_gauss _ hu) (fun f => hrel f (hsub f.2)) hΔ hst hst' k q
    hq hq' hqA

end

end AbsoluteGrothendieck.LeafBundles.RadiusChange
