import Gln.ArtinConjecture.GaloisFields.Valuations.GaussNorm.ApproximatingPoints
import Gln.ArtinConjecture.GaloisFields.Valuations.GaussNorm.LargeRoot
import Gln.ArtinConjecture.GaloisFields.Valuations.GaussNorm.IntegralElements
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Filter Topology

namespace ArtinGalois.FA

theorem gauss_norm_lemma_holds : ArtinGalois.FA.PointsOverMixedCharacteristicDVR := by
  intro p _ W _ _ _ _ _ hpW K _ _ _ v hvp hvW e Λ _ _ _ _ _ _ Q _ hQ hpQ
  classical
  open ArtinGaloisProofs.F8A_gauss in
  obtain ⟨φ, hφC, hφfin, hφlt, hφle, hφlim⟩ := points p v hpW hvp hvW (e := e)
  obtain ⟨ϖ, hϖm, hϖdvd, hϖv, hϖ0, n, u, hpu⟩ := ArtinGaloisProofs.F8A_gauss.exists_unif p v hpW hvp hvW
  have hNoeth : IsNoetherianRing Λ :=
    isNoetherianRing_iff.2 (isNoetherian_of_tower (MvPowerSeries (Fin e) W) inferInstance)
  have hinj : Function.Injective (algebraMap (MvPowerSeries (Fin e) W) Λ) :=
    FaithfulSMul.algebraMap_injective _ _
  let P : Ideal (MvPowerSeries (Fin e) W) := RingHom.ker (MvPowerSeries.map (IsLocalRing.residue W))
  have hPmem : ∀ a, a ∈ P ↔ ∀ β, MvPowerSeries.coeff β a ∈ IsLocalRing.maximalIdeal W := fun a => by
    simp only [P, RingHom.mem_ker, MvPowerSeries.ext_iff, MvPowerSeries.coeff_map, map_zero,
      IsLocalRing.residue_eq_zero_iff]
  have hPunit : ∀ a, a ∉ P → ∃ β, IsUnit (MvPowerSeries.coeff β a) := fun a ha => by
    rw [hPmem] at ha
    push Not at ha
    obtain ⟨β, hβ⟩ := ha
    exact ⟨β, by by_contra H; exact hβ ((IsLocalRing.mem_maximalIdeal _).2 H)⟩
  have hPdiv : ∀ a ∈ P, ∃ a', a = MvPowerSeries.C ϖ * a' := fun a ha => by
    rw [hPmem] at ha
    let a' : MvPowerSeries (Fin e) W := fun β => (hϖdvd _ (ha β)).choose
    refine ⟨a', ?_⟩
    ext β
    rw [MvPowerSeries.coeff_C_mul]
    exact (hϖdvd _ (ha β)).choose_spec
  have hϖP : MvPowerSeries.C ϖ ∈ P := by
    rw [hPmem]; intro β
    rw [MvPowerSeries.coeff_C]
    split_ifs
    · exact hϖm
    · exact zero_mem _
  have hϖQ : algebraMap (MvPowerSeries (Fin e) W) Λ (MvPowerSeries.C ϖ) ∈ Q := by
    have h1 : (p : Λ) = algebraMap (MvPowerSeries (Fin e) W) Λ (MvPowerSeries.C ϖ) ^ n * algebraMap (MvPowerSeries (Fin e) W) Λ (MvPowerSeries.C (u : W)) := by
      rw [← map_pow, ← map_mul, ← map_pow, ← map_mul, hpu, map_natCast, map_natCast]
    rw [h1] at hpQ
    rcases Ideal.IsPrime.mem_or_mem ‹_› hpQ with h | h
    · exact Ideal.IsPrime.mem_of_pow_mem ‹_› n h
    · exfalso
      have hu : IsUnit (algebraMap (MvPowerSeries (Fin e) W) Λ (MvPowerSeries.C (u : W))) := (u.isUnit.map _).map _
      exact Ideal.IsPrime.ne_top' (Ideal.eq_top_of_isUnit_mem _ h hu)
  have hPQ : ∀ a ∈ P, algebraMap (MvPowerSeries (Fin e) W) Λ a ∈ Q := fun a ha => by
    obtain ⟨a', rfl⟩ := hPdiv a ha
    rw [map_mul]; exact Ideal.mul_mem_right _ _ hϖQ
  obtain ⟨f, hfQ, hfS⟩ : ∃ f : Λ, f ∉ Q ∧ ∀ Q' : Ideal Λ, Q'.IsPrime →
      Q'.comap (algebraMap (MvPowerSeries (Fin e) W) Λ) = P → Q' ≠ Q → f ∈ Q' := by
    have hfin := Algebra.QuasiFinite.finite_primesOver (R := MvPowerSeries (Fin e) W) (S := Λ) P
    let T : Finset (Ideal Λ) := hfin.toFinset.filter (· ≠ Q)
    have hT : ∀ Q', Q' ∈ T ↔ (Q'.IsPrime ∧ Q'.comap (algebraMap (MvPowerSeries (Fin e) W) Λ) = P) ∧ Q' ≠ Q := by
      intro Q'
      simp only [T, Finset.mem_filter, Set.Finite.mem_toFinset, Ideal.primesOver, Set.mem_ofPred_eq,
        Ideal.liesOver_iff, Ideal.under_def]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2.symm⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2.symm⟩, h3⟩
    by_contra H
    push Not at H
    have hle : T.inf id ≤ Q := by
      intro y hy
      by_contra hyQ
      obtain ⟨Q', hQ'p, hQ'c, hQ'ne, hyQ'⟩ := H y hyQ
      exact hyQ' ((Finset.inf_le (f := id) ((hT Q').2 ⟨⟨hQ'p, hQ'c⟩, hQ'ne⟩)) hy)
    obtain ⟨Q', hQ'T, hQ'le⟩ := (Ideal.IsPrime.inf_le' ‹Q.IsPrime›).1 hle
    obtain ⟨⟨hQ'p, hQ'c⟩, hQ'ne⟩ := (hT Q').1 hQ'T
    have hlt : Q' < Q := lt_of_le_of_ne hQ'le hQ'ne
    have h2 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    have hne : Q' ≠ ⊥ := by
      intro hb
      have : algebraMap (MvPowerSeries (Fin e) W) Λ (MvPowerSeries.C ϖ) ∈ Q' := by
        rw [← Ideal.mem_comap, hQ'c]; exact hϖP
      rw [hb, Ideal.mem_bot, ← map_zero (algebraMap (MvPowerSeries (Fin e) W) Λ)] at this
      exact hϖ0 (MvPowerSeries.C_injective (hinj this |>.trans (map_zero _).symm))
    have h3 : Q'.height ≠ 0 := fun h => hne (Ideal.height_eq_zero_iff_eq_bot.1 h)
    rw [hQ] at h2
    have h4 : 1 ≤ Q'.height := Order.one_le_iff_ne_zero.2 h3
    have : (1 : ℕ∞) + 1 ≤ 1 := le_trans (add_le_add_left h4 1) h2
    exact absurd this (by norm_num)
  have hfint : IsIntegral (MvPowerSeries (Fin e) W) f := Algebra.IsIntegral.isIntegral f
  set m := minpoly (MvPowerSeries (Fin e) W) f with hm
  have hmon : m.Monic := minpoly.monic hfint
  obtain ⟨i, hi, hci⟩ : ∃ i < m.natDegree, m.coeff i ∉ P := by
    by_contra H
    push Not at H
    apply hfQ
    have h0 := minpoly.aeval (MvPowerSeries (Fin e) W) f
    rw [← hm, hmon.as_sum, map_add, map_pow, Polynomial.aeval_X, map_sum] at h0
    have : f ^ m.natDegree = -∑ x ∈ Finset.range m.natDegree,
        (Polynomial.aeval f) (Polynomial.C (m.coeff x) * Polynomial.X ^ x) := eq_neg_of_add_eq_zero_left h0
    refine Ideal.IsPrime.mem_of_pow_mem ‹_› m.natDegree ?_
    rw [this]
    refine (Ideal.neg_mem_iff _).2 (Ideal.sum_mem _ fun k hk => ?_)
    rw [map_mul, Polynomial.aeval_C]
    exact Ideal.mul_mem_right _ _ (hPQ _ (H k (Finset.mem_range.1 hk)))
  choose r hr hrv using fun j => ArtinGaloisProofs.F8A_gauss.exists_big_root v m hmon (φ j) i hi
  choose x hxA hxf using fun j => ArtinGaloisProofs.F8A_gauss.extend_at hinj (φ j) f (r j)
    (by rw [← Polynomial.eval_map]; exact hr j)
  have hxa : ∀ j a, x j (algebraMap (MvPowerSeries (Fin e) W) Λ a) = φ j a := fun j a =>
    RingHom.congr_fun (hxA j) a
  have hxle : ∀ j g, v (x j g) ≤ 1 := fun j g => by
    obtain ⟨Pg, hPm, hPg⟩ := Algebra.IsIntegral.isIntegral (R := MvPowerSeries (Fin e) W) g
    refine ArtinGaloisProofs.F8A_gauss.v_le_one_int v (φ j) (hφle j) Pg hPm (x j g) ?_
    rw [← hxA j, ← Polynomial.hom_eval₂, hPg, map_zero]
  refine ⟨x, fun j w => by rw [hxa]; exact hφC j w, fun j i => by rw [hxa]; exact hφfin j i,
    fun j i => by rw [hxa]; exact hφlt j i, fun g hg => ?_⟩
  rw [Filter.tendsto_iff_ultrafilter]
  intro U hU
  let s : Λ → ℕ → ℝ := fun h j => ((v (x j h) : NNReal) : ℝ)
  have overlap_one_tmul_smul : ∀ h j, s h j ∈ Set.Icc (0 : ℝ) 1 := fun h j =>
    ⟨NNReal.coe_nonneg _, by simpa [s] using hxle j h⟩
  have hex : ∀ h, ∃ L, Tendsto (s h) U (𝓝 L) := fun h => by
    obtain ⟨L, -, hL⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map (s h)) (by
      rw [Ultrafilter.coe_map, Filter.le_principal_iff]
      exact Filter.mem_map.2 (Filter.univ_mem' fun j => overlap_one_tmul_smul h j))
    exact ⟨L, by rwa [Ultrafilter.coe_map] at hL⟩
  choose w hw using hex
  have hmul : ∀ a b, w (a * b) = w a * w b := fun a b => by
    refine tendsto_nhds_unique (hw (a * b)) ?_
    have : s (a * b) = fun j => s a j * s b j := funext fun j => by simp [s]
    rw [this]; exact (hw a).mul (hw b)
  have hnn : ∀ a, 0 ≤ w a := fun a => ge_of_tendsto' (hw a) fun j => (overlap_one_tmul_smul a j).1
  have hle : ∀ a, w a ≤ 1 := fun a => le_of_tendsto' (hw a) fun j => (overlap_one_tmul_smul a j).2
  have hadd : ∀ a b, w (a + b) ≤ max (w a) (w b) := fun a b =>
    le_of_tendsto_of_tendsto' (hw (a + b)) ((hw a).max (hw b)) fun j => by
      simp only [s, map_add]
      exact_mod_cast Valuation.map_add v _ _
  have hconst : ∀ h (c : ℝ), (∀ j, s h j = c) → w h = c := fun h c hc => by
    refine tendsto_nhds_unique (hw h) ?_
    rw [show s h = fun _ => c from funext hc]; exact tendsto_const_nhds
  have h1 : w 1 = 1 := hconst 1 1 fun j => by simp [s]
  have h0 : w 0 = 0 := hconst 0 0 fun j => by simp [s]
  have hwp : w (p : Λ) = (p : ℝ)⁻¹ := hconst _ _ fun j => by simp [s, map_natCast, hvp]
  have hP : ∀ a, w (algebraMap (MvPowerSeries (Fin e) W) Λ a) < 1 ↔ a ∈ P := fun a => by
    constructor
    · intro ha
      by_contra H
      have hl := (hφlim a (hPunit a H)).mono_left hU
      have : w (algebraMap (MvPowerSeries (Fin e) W) Λ a) = 1 := by
        refine tendsto_nhds_unique (hw _) ?_
        simpa [s, hxa] using hl
      rw [this] at ha; exact lt_irrefl _ ha
    · intro ha
      obtain ⟨a', rfl⟩ := hPdiv a ha
      rw [map_mul, hmul]
      have hc : w (algebraMap (MvPowerSeries (Fin e) W) Λ (MvPowerSeries.C ϖ)) =
          ((v (algebraMap W K ϖ) : NNReal) : ℝ) := hconst _ _ fun j => by simp [s, hxa, hφC]
      rw [hc]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (NNReal.coe_nonneg _) (hle _)) (by exact_mod_cast hϖv)
  have hwf : w f = 1 := by
    refine tendsto_nhds_unique (hw f) ?_
    have hl := (hφlim (m.coeff i) (hPunit _ hci)).mono_left hU
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds (fun j => ?_) (fun j => (overlap_one_tmul_smul f j).2)
    have h1' : ((v (φ j (m.coeff i)) : NNReal) : ℝ) ≤ ((v (r j) : NNReal) : ℝ) ^ (m.natDegree - i) := by
      exact_mod_cast hrv j
    have h2' : ((v (r j) : NNReal) : ℝ) ^ (m.natDegree - i) ≤ ((v (r j) : NNReal) : ℝ) :=
      pow_le_of_le_one (NNReal.coe_nonneg _) (by rw [← hxf j]; exact (overlap_one_tmul_smul f j).2) (by omega)
    simp only [s, hxf j]
    exact le_trans h1' h2'
  have hone := ArtinGaloisProofs.F8A_gauss.center_eq P Q w hle hnn hmul hadd h1 h0 hP f hwf hfS
  have hp0 : (p : Λ) ≠ 0 := by
    intro h
    have := congrArg (fun y => v (x 0 y)) h
    simp only [map_natCast, map_zero, hvp] at this
    exact (inv_ne_zero (by exact_mod_cast (Fact.out : p.Prime).ne_zero : (p : NNReal) ≠ 0)) this
  have := ArtinGaloisProofs.F8A_gauss.w_eq p Q hQ w hnn hmul hone hwp hp0 g hg
  rw [← this]
  exact hw g

end ArtinGalois.FA
