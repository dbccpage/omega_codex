import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasure.WellDefinedness
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsLemmas.LocalNormLimit
open ArtinAllFieldsProofs.Z

variable {K : Type} [Field K] [NumberField K] {K₁ : Type} [Field K₁] [NumberField K₁] [Algebra K K₁]

theorem exists_mult (w : FinitePlaceType K) (y : K₁) (T : Finset (FinitePlaceType K₁)) (hT : ∀ Q ∈ T, ¬ Over K K₁ Q w) :
    ∃ s : 𝓞 K, s ∉ w.asIdeal ∧ ∀ Q ∈ T,
      Q.valuation K₁ (algebraMap (𝓞 K₁) K₁ (algebraMap (𝓞 K) (𝓞 K₁) s)) * Q.valuation K₁ y ≤ 1 := by
  induction T using Finset.induction with
  | empty => exact ⟨1, fun h => w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩
  | @insert Q T hQT ih =>
    obtain ⟨s, hs, hsT⟩ := ih fun Q' h => hT Q' (Finset.mem_insert_of_mem h)
    have hne : ¬ Q.asIdeal.comap (algebraMap (𝓞 K) (𝓞 K₁)) ≤ w.asIdeal := by
      intro hle
      apply hT Q (Finset.mem_insert_self Q T)
      have h0 : Q.asIdeal.comap (algebraMap (𝓞 K) (𝓞 K₁)) ≠ ⊥ := by
        intro h
        exact Q.ne_bot (Ideal.eq_bot_of_comap_eq_bot h)
      have := Q.isPrime
      exact ((Ideal.IsPrime.isMaximal (Ideal.comap_isPrime _ _) h0).eq_of_le w.isPrime.ne_top hle)
    obtain ⟨t, ht, htw⟩ := SetLike.not_le_iff_exists.1 hne
    have hlt : Q.valuation K₁ (algebraMap (𝓞 K₁) K₁ (algebraMap (𝓞 K) (𝓞 K₁) t)) < 1 :=
      (Q.valuation_lt_one_iff_mem _).2 ht
    obtain ⟨n, hn⟩ : ∃ n : ℕ,
        Q.valuation K₁ (algebraMap (𝓞 K₁) K₁ (algebraMap (𝓞 K) (𝓞 K₁) t)) ^ n * Q.valuation K₁ y ≤ 1 := by
      rcases eq_or_ne (Q.valuation K₁ y) 0 with h | h
      · exact ⟨0, by simp [h]⟩
      · obtain ⟨n, hn⟩ := exists_pow_lt₀ hlt (Units.mk0 _ (inv_ne_zero h))
        exact ⟨n, (mul_le_mul_left hn.le _).trans_eq (inv_mul_cancel₀ h)⟩
    refine ⟨t ^ n * s, ?_, ?_⟩
    · intro h
      rcases w.isPrime.mem_or_mem h with h | h
      · exact htw (w.isPrime.mem_of_pow_mem n h)
      · exact hs h
    · intro Q' hQ'
      simp only [map_mul, map_pow]
      have h1 : ∀ r : 𝓞 K, Q'.valuation K₁ (algebraMap (𝓞 K₁) K₁ (algebraMap (𝓞 K) (𝓞 K₁) r)) ≤ 1 :=
        fun r => Q'.valuation_le_one _
      rcases Finset.mem_insert.1 hQ' with rfl | hQ'
      · rw [mul_right_comm]
        exact mul_le_one' hn (h1 s)
      · rw [mul_assoc]
        exact mul_le_one' (pow_le_one' (h1 t) n) (hsT Q' hQ')

theorem trace_le_one (w : FinitePlaceType K) (y : K₁) (hy : ∀ Q : FinitePlaceType K₁, Over K K₁ Q w → Q.valuation K₁ y ≤ 1) :
    w.valuation K (Algebra.trace K K₁ y) ≤ 1 := by
  have hfin := HeightOneSpectrum.Support.finite (𝓞 K₁) y
  obtain ⟨s, hs, hsT⟩ := exists_mult w y (hfin.toFinset.filter fun Q => ¬ Over K K₁ Q w)
    fun Q hQ => (Finset.mem_filter.1 hQ).2
  have hmem : algebraMap (𝓞 K₁) K₁ (algebraMap (𝓞 K) (𝓞 K₁) s) * y ∈ (algebraMap (𝓞 K₁) K₁).range := by
    apply HeightOneSpectrum.mem_integers_of_valuation_le_one
    intro Q
    rw [map_mul]
    by_cases hQ : Q.valuation K₁ y ≤ 1
    · exact mul_le_one' (Q.valuation_le_one _) hQ
    · exact hsT Q (Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 (not_le.1 hQ), fun h => hQ (hy Q h)⟩)
  obtain ⟨z, hz⟩ := hmem
  have hint : IsIntegral (𝓞 K) (algebraMap (𝓞 K₁) K₁ z) :=
    (Algebra.IsIntegral.isIntegral (R := 𝓞 K) z).algebraMap
  have htr := Algebra.isIntegral_trace (L := K) hint
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.1 htr
  have e : algebraMap (𝓞 K₁) K₁ (algebraMap (𝓞 K) (𝓞 K₁) s) = algebraMap K K₁ (algebraMap (𝓞 K) K s) := by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have e2 : algebraMap (𝓞 K) K r = algebraMap (𝓞 K) K s * Algebra.trace K K₁ y := by
    rw [hr, hz, e, ← Algebra.smul_def, map_smul, smul_eq_mul]
  have h3 : w.valuation K (algebraMap (𝓞 K) K s * Algebra.trace K K₁ y) ≤ 1 := e2 ▸ w.valuation_le_one r
  rwa [map_mul, (w.valuation_eq_one_iff_notMem).2 hs, one_mul] at h3

theorem trace_tendsto (w : FinitePlaceType K) {α : Type} (l : Filter α) (g : α → K₁)
    (hg : ∀ Q : FinitePlaceType K₁, Over K K₁ Q w → Tendsto (fun a => algebraMap K₁ (Q.adicCompletion K₁) (g a)) l (𝓝 0)) :
    Tendsto (fun a => algebraMap K (w.adicCompletion K) (Algebra.trace K K₁ (g a))) l (𝓝 0) := by
  intro S hS
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.1 hS
  have hr : MonoidWithZeroHom.ValueGroup₀.embedding (γ.1) ≠ 0 := by simp
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer K
  have hπ1 : w.valuation K π < 1 := by rw [hπ]; decide
  have hπ0 : π ≠ 0 := by rintro rfl; rw [map_zero] at hπ; exact WithZero.coe_ne_zero hπ.symm
  obtain ⟨n, hn⟩ := exists_pow_lt₀ hπ1 (Units.mk0 _ hr)
  have hev : ∀ Q : FinitePlaceType K₁, Over K K₁ Q w →
      ∀ᶠ a in l, Q.valuation K₁ (g a) ≤ Q.valuation K₁ (algebraMap K K₁ (π ^ n)) := by
    intro Q hQ
    let c : Q.adicCompletion K₁ := algebraMap K₁ _ (algebraMap K K₁ (π ^ n))
    have hc : c ≠ 0 := by simp [c, hπ0]
    have hU : {z : Q.adicCompletion K₁ | Valued.v z < Valued.v c} ∈ 𝓝 (0 : Q.adicCompletion K₁) := by
      refine Valued.mem_nhds_zero.2 ⟨Units.mk0 (Valued.v.restrict c) ?_, ?_⟩
      · rw [ne_eq, Valuation.restrict_eq_zero_iff, map_eq_zero]; exact hc
      · intro z hz
        exact (Valuation.restrict_lt_iff _).1 hz
    filter_upwards [hg Q hQ hU] with a ha
    have ha' : Valued.v (algebraMap K₁ (Q.adicCompletion K₁) (g a)) < Valued.v c := ha
    rw [show c = algebraMap K₁ _ (algebraMap K K₁ (π ^ n)) from rfl] at ha'
    erw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation', HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at ha'
    exact ha'.le
  have hfin : {Q : FinitePlaceType K₁ | Over K K₁ Q w}.Finite := by
    obtain ⟨t, ht, ht0⟩ : ∃ t : 𝓞 K, t ∈ w.asIdeal ∧ t ≠ 0 := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
    apply (HeightOneSpectrum.Support.finite (𝓞 K₁) (algebraMap (𝓞 K₁) K₁ (algebraMap (𝓞 K) (𝓞 K₁) t))⁻¹).subset
    intro Q hQ
    have hu : algebraMap (𝓞 K) (𝓞 K₁) t ≠ 0 :=
      (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).2 ht0
    have hlt : Q.valuation K₁ (algebraMap (𝓞 K₁) K₁ (algebraMap (𝓞 K) (𝓞 K₁) t)) < 1 := by
      apply (Q.valuation_lt_one_iff_mem _).2
      rw [← Ideal.mem_comap, (show Q.asIdeal.comap (algebraMap (𝓞 K) (𝓞 K₁)) = w.asIdeal from hQ)]
      exact ht
    change 1 < Q.valuation K₁ _
    rw [map_inv₀]
    refine (one_lt_inv₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ?_))).2 hlt
    exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).2 hu
  have hall := (hfin.eventually_all).2 hev
  rw [mem_map]
  filter_upwards [hall] with a ha
  apply hγ
  show (Valued.v : Valuation (w.adicCompletion K) _).restrict _ < _
  rw [Valuation.restrict_lt_iff_lt_embedding]
  erw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  refine lt_of_le_of_lt ?_ hn
  have hpn : π ^ n ≠ 0 := pow_ne_zero n hπ0
  have h := trace_le_one w ((π ^ n)⁻¹ • g a) ?_
  · rw [map_smul, smul_eq_mul, map_mul, map_inv₀, map_pow] at h
    have hp : 0 < w.valuation K π ^ n := zero_lt_iff.2 (pow_ne_zero n ((Valuation.ne_zero_iff _).2 hπ0))
    rwa [inv_mul_le_one₀ hp] at h
  · intro Q hQ
    rw [Algebra.smul_def, map_mul, map_inv₀, map_inv₀]
    have hp : 0 < Q.valuation K₁ (algebraMap K K₁ (π ^ n)) :=
      zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hpn))
    rw [inv_mul_le_one₀ hp]
    exact ha Q hQ

theorem norm_exists_limit (w : FinitePlaceType K) (F : Filter K₁)
    (hF : ∀ Q : FinitePlaceType K₁, Over K K₁ Q w → ∃ z, Tendsto (algebraMap K₁ (Q.adicCompletion K₁)) F (𝓝 z)) :
    ∃ L, Tendsto (fun y => algebraMap K (w.adicCompletion K) (Algebra.norm K y)) F (𝓝 L) := by
  rcases eq_or_neBot F with rfl | hne
  · exact ⟨0, tendsto_bot⟩
  have hφ : ∀ φ : K₁ →ₗ[K] K, ∃ L, Tendsto (fun y => algebraMap K (w.adicCompletion K) (φ y)) F (𝓝 L) := by
    intro φ
    obtain ⟨d, hd⟩ : ∃ d : K₁, ∀ y, φ y = Algebra.trace K K₁ (d * y) :=
      ⟨((Algebra.traceForm K K₁).toDual (traceForm_nondegenerate K K₁)).symm φ, fun y => by
        rw [← Algebra.traceForm_apply, LinearMap.BilinForm.apply_toDual_symm_apply]⟩
    apply cauchy_map_iff_exists_tendsto.1
    rw [cauchy_map_iff]
    refine ⟨hne, ?_⟩
    rw [uniformity_eq_comap_nhds_zero, tendsto_comap_iff]
    have e : ((fun p : w.adicCompletion K × w.adicCompletion K => p.2 - p.1) ∘
        fun p : K₁ × K₁ => (algebraMap K (w.adicCompletion K) (φ p.1), algebraMap K (w.adicCompletion K) (φ p.2))) =
        fun p => algebraMap K (w.adicCompletion K) (Algebra.trace K K₁ (d * (p.2 - p.1))) := by
      funext p
      simp [hd, mul_sub]
    rw [e]
    apply trace_tendsto
    intro Q hQ
    obtain ⟨z, hz⟩ := hF Q hQ
    have := ((hz.comp tendsto_snd).sub (hz.comp (tendsto_fst (f := F) (g := F)))).const_mul
      (algebraMap K₁ (Q.adicCompletion K₁) d)
    simpa [Function.comp_def, mul_sub] using this
  let b := Module.finBasis K K₁
  have hent : ∀ i j, ∃ L, Tendsto
      (fun y => algebraMap K (w.adicCompletion K) (Algebra.leftMulMatrix b y i j)) F (𝓝 L) := by
    intro i j
    obtain ⟨L, hL⟩ := hφ ((b.coord i) ∘ₗ LinearMap.mulRight K (b j))
    exact ⟨L, by simpa [Algebra.leftMulMatrix_eq_repr_mul] using hL⟩
  choose L hL using hent
  refine ⟨(Matrix.of L).det, ?_⟩
  have hM : Tendsto (fun y => (Algebra.leftMulMatrix b y).map (algebraMap K (w.adicCompletion K))) F (𝓝 (Matrix.of L)) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => hL i j
  have hd : Continuous fun M : Matrix (Fin (Module.finrank K K₁)) (Fin (Module.finrank K K₁)) (w.adicCompletion K) => M.det :=
    continuous_id.matrix_det
  refine (Tendsto.comp (hd.tendsto _) hM).congr fun y => ?_
  simp [Algebra.norm_eq_matrix_det b, RingHom.map_det, RingHom.mapMatrix_apply]

end ArtinAllFieldsLemmas.LocalNormLimit

open ArtinAllFieldsProofs.Z ArtinAllFieldsLemmas.LocalNormLimit in
theorem ArtinAllFieldsProofs.Z.KatzMeasureLocalInputs.headLocNorm_holds : ArtinAllFieldsProofs.Z.KatzMeasureLocalInputs.HeadLocNorm := by
  unfold ArtinAllFieldsProofs.Z.KatzMeasureLocalInputs.HeadLocNorm
  intro K _ _ K₁ _ _ _ Q w hQ x
  apply tendsto_nhds_limUnder
  apply norm_exists_limit
  intro Q' hQ'
  by_cases h : Q' = Q
  · subst h
    exact ⟨x, tendsto_comap.mono_left inf_le_left⟩
  · exact ⟨1, tendsto_comap.mono_left (inf_le_right.trans (iInf_le_of_le Q' (iInf_le_of_le h (iInf_le _ hQ'))))⟩
