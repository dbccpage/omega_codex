import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.Rescaling.ModelAtTwo
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.Rescaling.AlgebraicOrigin
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.Rescaling.Overconvergence

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc

open Filter MumfordTateTateForms.LG MumfordTateTateForms.LG.LevelRing.L Rescale

theorem modelExists_of (ι : ℂ ≃+* ℂ_[2]) (bounded : DerivativesAreBounded) (chart : SeparatingChartExists ι)
    (discs : SmallDiscsExist ι) (isOpen : GoodReductionIsOpenAtTwo ι) (unramified : TateModulesAreUnramified ι) :
    ModelExists ι := by
  intro l g _ Ω hl hg hΩ good
  obtain ⟨K₀, n, Φ, Z, hS, hB, hF, w, hw, rfl, ha, separates⟩ := chart l g Ω hl hg hΩ
  have std : MumfordTateTateForms.LG.Std Φ K₀ l := ⟨hF, le_rfl, hS.fin⟩
  obtain ⟨K, R, finite, hR, inv, models⟩ :=
    exists_hasModels (ι := ι.toRingHom) hB.pre hw hF.b_dvd.1 separates hS (dense_algebraic ι)
  obtain ⟨c, bound⟩ := bounded _ _ _ l Φ std R fun _ h => hR h
  obtain ⟨k, hk⟩ := bound.base _ a_mem
  obtain ⟨J, regular, finJ, hJ⟩ := jet_fin (fam_jet hF).2
  obtain ⟨e, he, clears⟩ := ((eventually_ge_atTop c).and (finJ.eventually_all.2 fun f hf =>
    eventually_pow_mul_mem (f := fun τ : Φ.T => f τ) (hR (reg_mem std ⟨f, regular hf⟩)))).exists
  obtain ⟨M, hM, models⟩ :=
    ((eventually_ge_atTop (k + c + e * 3)).and ((tendsto_add_atTop_nat 2).eventually models)).exists
  obtain ⟨z, hz, sheet, near, K₁, le, finite₁, az, yz, inertia⟩ := exists_origin isOpen unramified hl hg hS hF hw
    (discs _ _ _ Φ Z 0 l hS hF w hw) good ha (2 ^ (M + 2))⁻¹ K
  obtain ⟨Y, hY, sub⟩ := models K₁ le finite₁ (Φ.y z) yz near
  obtain ⟨std', fam⟩ := standard_rescale₂ (e := e) hS hB hF hY (hR.trans (away_mono sub)) (by omega)
  have model := isModel_rescale hY (by omega) fam hJ fun f hf => sub (clears f hf)
  have coord (v i) : (rescale Φ Y (2 ^ e)).y v i = (2 ^ (M + 2))⁻¹ * (Φ.y v i - Φ.y z i) := by
    rw [← hY.s_eq, ← hY.origin]; rfl
  have small {v} (h : ‖ι (Φ.a v)‖ < 1) : ‖ι (Y.κ * Φ.a v)‖ < 1 := by
    rw [map_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (integers_le_valuationSubring (io := ι.toRingHom) hY.κ_mem)).trans_lt h
  refine ⟨K₁, n, rescale Φ Y (2 ^ e), Z, std', isOverconvergent_rescale hF hY model hR sub inv bound hk he (by omega),
    ⟨z, hY.place, hz, funext fun i => by simp [coord], mul_mem hY.adm.mem.2.2 az,
      hY.norm_d _ fun i => by simp [coord], small sheet,
      fun σ fix h => (ProP.Family.Varieties.sends_iff_isTateMatrix std' hz hz).2 (inertia σ fix h)⟩,
    w, hw, rfl, small ha, fun v hv close => good_rescale hY hF.b_dvd.1 sub bound (by omega) hv fun i => ?_⟩
  have centre : ‖ι ((rescale Φ Y (2 ^ e)).y w i)‖ < 1 := coord w i ▸ near i
  simpa using (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (close i) centre)

end MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc
