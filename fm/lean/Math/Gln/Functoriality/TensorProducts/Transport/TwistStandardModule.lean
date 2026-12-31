import Gln.Functoriality.TensorProducts.Transport.TwistArchimedeanModule
open NumberField IsDedekindDomain Matrix Complex Filter
open scoped Classical ContDiff
set_option linter.unusedVariables false
noncomputable section
namespace FontaineMazurTheory
namespace TwistTransport
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands WBC
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK GLFin SquareMatrix₇)
open SymplecticTransfer (rt)
open AutomorphicRepComparison (Fa SubquotientReceivesModule StdAt tw)
open AutomorphicRepComparison.DeterminantTwist₂ (cx flR flC)
open ArchimedeanWeilGroup (IsStandardRealParameter IsStandardComplexParameter)
open AutomorphicRepresentationsGL.Loc (charCompDet cdet_apply_eq_det smoothG_cdet realCharHom contDiffOn_realCharHom realCharHom_apply chR_mul realChar_congr_mod_two complexCharHom contDiffOn_complexCharHom chC_mul mem_prin_congr cdet_mul_mem_prin
  four_mul span_map realStandardModule_eq_span isLieKModule_span_standard Qb isGK_span_prin)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem abs_det_realInclusion (w : RP K) (g : GL (Fin n) ℝ) : abI (adelicDet (jR w g)) = |g.val.det| := by
  rw [AutomorphicRepresentationsGL.Loc.adelicDet_realEmbedding]
  simp [ideleNorm_eq_prod, adelicDet, jR, finiteIdelicNorm_one, Pi.mulSingle_apply, apply_ite]

theorem abs_det_complexInclusion (w : CP K) (g : GL (Fin n) ℂ) : abI (adelicDet (jC w g)) = ‖g.val.det‖ ^ 2 := by
  rw [AutomorphicRepresentationsGL.Loc.adelicDet_complexEmbedding]
  simp [ideleNorm_eq_prod, adelicDet, jC, finiteIdelicNorm_one, Pi.mulSingle_apply, apply_ite]

theorem realStandard_twist (w : RP K) (x : ℝ) {W V : Submodule ℂ (Fa K n)} (sV : ∀ φ ∈ V, RankinSelbergTheory.Sm φ) {φ : ArchimedeanWeilGroup.RealParameter₃}
    (h : IsStandardRealParameter (SubquotientReceivesModule W V (jR w)) φ) : IsStandardRealParameter (SubquotientReceivesModule (tw x W) (tw x V) (jR w)) (φ.map fun a => (a.1, a.2 + x)) := by
  obtain ⟨β, a, ε, a0, a1, rfl, h⟩ := h
  refine ⟨β, fun i => ((a i).1, (a i).2 + x), ε, a0, fun i j hij => by simpa using a1 hij,
    Multiset.map_map _ _ _, ?_⟩
  rw [realStandardModule_eq_span] at h ⊢
  rw [show Qb β (fun i => ((a i).1, (a i).2 + x)) = Qb β a by
    ext i k m; simp only [Qb]; rcases a (β.blk i) with ⟨c | c, y⟩ <;> simp]
  refine recv_mul (flR w) x sV (charCompDet (realCharHom 0 (x : ℂ))) (charCompDet (realCharHom 0 (-(x : ℂ)))) (fun g => ?_)
    (smoothG_cdet (contDiffOn_realCharHom _ _)) (smoothG_cdet (contDiffOn_realCharHom _ _)) (fun g => ?_) (fun f hf => (isLieKModule_span_standard f hf).1)
    (span_map (B := AutomorphicRepresentationsGL.Loc.stdS (realInducingCharacter β a ε) (Qb β a)) (mulFn (charCompDet (realCharHom 0 (-(x : ℂ))) : GL (Fin n) ℝ → ℂ)) fun f hf =>
      ⟨mem_prin_congr (fun i y hy => ?_) (cdet_mul_mem_prin (contDiffOn_realCharHom _ _) hf.1),
      fun a b k h1 h2 => four_mul h1.ne _ (hf.2 _ _ k h1 h2)⟩)
    (span_map (B := AutomorphicRepresentationsGL.Loc.stdS (realInducingCharacter β (fun i => ((a i).1, (a i).2 + x)) ε) (Qb β a)) (mulFn (charCompDet (realCharHom 0 (x : ℂ)) : GL (Fin n) ℝ → ℂ)) fun f hf => ⟨mem_prin_congr (fun i y hy => ?_) (cdet_mul_mem_prin (contDiffOn_realCharHom _ _) hf.1),
      fun a b k h1 h2 => four_mul h1.ne _ (hf.2 _ _ k h1 h2)⟩) h
  · rw [cdet_apply_eq_det, cdet_apply_eq_det, realCharHom_apply, realCharHom_apply, chR_mul _ _ _ _ g.det_ne_zero]
    simp [chR]
  · rw [cx, abs_det_realInclusion, cdet_apply_eq_det, realCharHom_apply]
    simp [chR]
  · simp only [realInducingCharacter, realCharHom_apply]
    rcases a (β.blk i) with ⟨c | c, z⟩ <;> dsimp only
    · rw [chR_mul _ _ _ _ hy]; exact realChar_congr_mod_two (by simp) (by push_cast; ring) hy
    · split_ifs <;> rw [chR_mul _ _ _ _ hy] <;> exact realChar_congr_mod_two (by simp) (by push_cast; ring) hy
  · simp only [realInducingCharacter, realCharHom_apply]
    rcases a (β.blk i) with ⟨c | c, z⟩ <;> dsimp only
    · rw [chR_mul _ _ _ _ hy]; exact realChar_congr_mod_two (by simp) (by push_cast; ring) hy
    · split_ifs <;> rw [chR_mul _ _ _ _ hy] <;> exact realChar_congr_mod_two (by simp) (by push_cast; ring) hy

theorem complexStandard_twist (w : CP K) (x : ℝ) {W V : Submodule ℂ (Fa K n)} (sV : ∀ φ ∈ V, RankinSelbergTheory.Sm φ) {φ : ArchimedeanWeilGroup.ComplexParameter₄}
    (h : IsStandardComplexParameter (SubquotientReceivesModule W V (jC w)) φ) : IsStandardComplexParameter (SubquotientReceivesModule (tw x W) (tw x V) (jC w)) (φ.map fun a => (a.1, a.2 + (x : ℂ))) := by
  obtain ⟨a, a1, rfl, h⟩ := h
  refine ⟨fun i => ((a i).1, (a i).2 + x), fun i j hij => by simpa using a1 hij, Multiset.map_map _ _ _,
    recv_mul (flC w) x sV (charCompDet (complexCharHom 0 (x : ℂ))) (charCompDet (complexCharHom 0 (-(x : ℂ)))) (fun g => ?_) (smoothG_cdet (contDiffOn_complexCharHom _ _))
      (smoothG_cdet (contDiffOn_complexCharHom _ _)) (fun g => ?_) (fun f hf => (isGK_span_prin f hf).1)
      (span_map (mulFn (charCompDet (complexCharHom 0 (-(x : ℂ))) : GL (Fin n) ℂ → ℂ)) fun f hf => mem_prin_congr (fun i y hy => ?_) (cdet_mul_mem_prin (contDiffOn_complexCharHom _ _) hf))
      (span_map (mulFn (charCompDet (complexCharHom 0 (x : ℂ)) : GL (Fin n) ℂ → ℂ)) fun f hf => mem_prin_congr (fun i y hy => ?_) (cdet_mul_mem_prin (contDiffOn_complexCharHom _ _) hf)) h⟩
  · exact (chC_mul _ _ _ _ g.det_ne_zero).trans (by simp [chC])
  · rw [cx, abs_det_complexInclusion, cdet_apply_eq_det]
    show _ = chC 0 (x : ℂ) g.val.det
    rw [chC, zpow_zero, one_mul, Complex.ofReal_pow, ← Complex.cpow_natCast,
      ← Complex.cpow_mul _ (by simp [Complex.log_im, Complex.arg_ofReal_of_nonneg, Real.pi_pos])
        (by simp [Complex.log_im, Complex.arg_ofReal_of_nonneg, Real.pi_pos.le])]
    norm_num
  · exact (chC_mul _ _ _ _ hy).trans (by simp)
  · exact (chC_mul _ _ _ _ hy).trans (by simp [add_comm])

theorem stdAt_tw (x : ℝ) {W V : Submodule ℂ (Fa K n)} (sV : ∀ φ ∈ V, RankinSelbergTheory.Sm φ) {w : InfinitePlace K}
    {re : RP K → ArchimedeanWeilGroup.RealParameter₃} {co : CP K → ArchimedeanWeilGroup.ComplexParameter₄} (h : StdAt W V w re co) :
    StdAt (tw x W) (tw x V) w (fun w => (re w).map fun a => (a.1, a.2 + x))
      (fun w => (co w).map fun a => (a.1, a.2 + (x : ℂ))) :=
  ⟨fun hw => realStandard_twist _ x sV (h.1 hw), fun hw => complexStandard_twist _ x sV (h.2 hw)⟩
end TwistTransport
end FontaineMazurTheory
