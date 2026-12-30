import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.KummerCoveringDisc.DiscExpansion
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.KummerCoveringDisc.GaloisAction

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open IntermediateField AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter Polynomial
open AbsoluteGrothendieck.L0 (Qb)

theorem kummerCoveringDisc_holds : TA := by
  intro p hp N c e z he hz
  have hA := sum_div_sq_ne_zero_of_simple_zeros c e z he hz
  set A : Qb p := ∑ i, e i / (z 0 - c i) ^ 2 with hAd
  have hne : ∀ j i, z j - c i ≠ 0 := fun j i h => (hz j).1 ⟨i, (sub_eq_zero.1 h).symm⟩
  obtain ⟨i₀, -, hκ⟩ := Finset.exists_min_image Finset.univ (fun i => ‖z 0 - c i‖) Finset.univ_nonempty
  set κ := z 0 - c i₀
  have hκ0 : κ ≠ 0 := hne 0 i₀
  set ε : ℝ := min ‖κ‖ ‖A * κ ^ 3‖
  have hε : 0 < ε := lt_min (norm_pos_iff.2 hκ0) (norm_pos_iff.2 (mul_ne_zero hA (pow_ne_zero _ hκ0)))
  have hpn : ‖(p : Qb p)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap']
    exact Padic.norm_p_lt_one
  have hp0 : (p : Qb p) ≠ 0 := Nat.cast_ne_zero.2 hp.1.ne_zero
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hpn).eventually_lt_const
    (mul_pos (pow_pos hε 2) (norm_pos_iff.2 hA))] with m hm
  rintro F _ _ _ k u y π d ⟨hp2, -, -, hπ, hd, hy0, hyk, ζ, hζ, hdy⟩ hck hy h
  have hn0 : 0 < p ^ (m + 1) := pow_pos hp.1.pos _
  set ι := algebraMap (Qb p) F with hι
  have hζK : IsPrimitiveRoot (ζ : Qb p) (p ^ (m + 1)) := hζ.map_of_injective (algebraMap k (Qb p)).injective
  have hζF : IsPrimitiveRoot (ι ζ) (p ^ (m + 1)) := hζK.map_of_injective ι.injective
  have hdy' : d y = ι ζ * y := hdy
  have hdc : ∀ a, d (ι a) = ι a := fun a => by rw [hπ, hd]; rfl
  have hπk : ∀ γ, ∀ a ∈ k, π γ a = a := fun γ a ha => ι.injective (by rw [← hπ]; exact galois_fixes_algebraMap_of_mem γ ha)
  set l : Qb p := (ζ : Qb p) ^ p ^ m - 1 with hl
  have hlk : l ∈ k := sub_mem (pow_mem ζ.2 _) (one_mem _)
  have hl0 : l ≠ 0 := sub_ne_zero.2 (hζK.pow_ne_one_of_pos_of_lt (pow_pos hp.1.pos _).ne' (Nat.pow_lt_pow_right hp.1.one_lt m.lt_succ_self))
  have hl1 : (1 + l) ^ p = 1 := by rw [hl, add_sub_cancel, ← pow_mul, ← pow_succ, hζK.pow_eq_one]
  have hln := norm_lt_one_of_one_add_pow_prime_eq_one hl1
  have hlF : ι l ≠ 0 := (map_ne_zero ι).2 hl0
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (2 * (p ^ (m + 1) * l) / A) two_pos
  have hρA : ρ ^ 2 * A = 2 * (p ^ (m + 1) * l) := by rw [hρ, div_mul_cancel₀ _ hA]
  have hρ0 : ρ ≠ 0 := by
    rintro rfl
    exact mul_ne_zero two_ne_zero (mul_ne_zero (pow_ne_zero _ hp0) hl0) (by rw [← hρA]; ring)
  have hρF : ι ρ ≠ 0 := (map_ne_zero ι).2 hρ0
  have hρε : ‖ρ‖ < ε := by
    refine lt_of_pow_lt_pow_left₀ 2 hε.le (lt_of_mul_lt_mul_right (lt_of_le_of_lt ?_ hm) (norm_nonneg A))
    rw [← norm_pow, ← norm_mul, hρA, show 2 * ((p : Qb p) ^ (m + 1) * l) = p ^ m * ((2 * p : ℕ) * l) by push_cast; ring,
      norm_mul, norm_pow, norm_mul]
    exact mul_le_of_le_one_right (by positivity) (mul_le_one₀ (IsUltrametricDist.norm_natCast_le_one _ _) (norm_nonneg _) hln.le)
  have hf0 : ∀ j, ∏ t, (z j - c t) ^ e t ≠ 0 := fun j => Finset.prod_ne_zero_iff.2 fun t _ => zpow_ne_zero _ (hne j t)
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (∏ t, (z 0 - c t) ^ e t) hn0
  have hα0 : ι α ≠ 0 := (map_ne_zero ι).2 fun h => hf0 0 (by rw [← hα, h, zero_pow hn0.ne'])
  obtain ⟨t, ht⟩ : ∃ t : Qb p, t ^ p - t = 1 := by
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root (X ^ p - (X + C 1) : (Qb p)[X]) (by
      rw [degree_sub_eq_left_of_degree_lt (by rw [degree_X_add_C, degree_X_pow]; exact_mod_cast hp.1.one_lt), degree_X_pow]
      exact_mod_cast hp.1.ne_zero)
    simp only [IsRoot.def, eval_sub, eval_pow, eval_add, eval_X, eval_C] at ht
    exact ⟨t, by linear_combination ht⟩
  have ht1 : ‖t‖ ≤ 1 := by
    refine le_of_not_gt fun h => ?_
    have h1 := IsUltrametricDist.norm_add_le_max 1 t
    rw [← ht, sub_add_cancel, ht, norm_pow, norm_one, max_eq_right h.le] at h1
    exact absurd (lt_self_pow₀ h hp.1.one_lt) h1.not_gt
  set Y := y / ι α with hY
  have hdY : d Y = ι ζ * Y := by rw [hY, map_div₀, hdy', hdc, mul_div_assoc]
  have hdw : ∀ a : ℕ, (d ^ a) ((Y - 1) / ι l) = (ι ζ ^ a * Y - 1) / ι l := fun a => by
    rw [map_div₀, map_sub, map_one, algEquiv_pow_apply_eq_pow_mul₂ d (hdc _) hdY, galois_fixes_algebraMap_of_mem _ hlk]
  have hYn : Y ^ p ^ (m + 1) = y ^ p ^ (m + 1) / ι (∏ t, (z 0 - c t) ^ e t) := by rw [hY, div_pow, ← map_pow, hα]
  refine ⟨(u - ι (z 0)) / ι ρ, (Y - 1) / ι l, le_antisymm ?_ ?_, ?_, ⟨l, hln, ?_⟩, fun U hU => ?_, ?_⟩
  · rw [adjoin_simple_le_iff]
    exact div_mem (sub_mem (mem_adjoin_simple_self _ u) (IntermediateField.algebraMap_mem _ _)) (IntermediateField.algebraMap_mem _ _)
  · rw [adjoin_simple_le_iff]
    have := add_mem (mul_mem (mem_adjoin_simple_self (Qb p) ((u - ι (z 0)) / ι ρ)) (IntermediateField.algebraMap_mem _ ρ)) (IntermediateField.algebraMap_mem _ (z 0))
    rwa [div_mul_cancel₀ _ hρF, sub_add_cancel] at this
  · exact div_mem (sub_mem (div_mem (subset_adjoin _ _ (by simp)) (IntermediateField.algebraMap_mem _ _)) (one_mem _)) (IntermediateField.algebraMap_mem _ _)
  · rw [hdw, Algebra.smul_def, ← hι, show ι ζ ^ p ^ m = 1 + ι l by rw [hl, map_sub, map_pow, map_one]; ring]
    field_simp
    ring
  · have hx : (u - ι (z 0)) / ι ρ ∈ U := (U.valuation_le_one_iff _).1 (by simpa using ((hU 0).2 (by simp)).le)
    have hU' := fun c => (hU c).1
    obtain ⟨G, hG, hGx, hGe⟩ := exists_disc_expansion_prod_zpow U hU' hx (fun i => hκ i (Finset.mem_univ _)) (hz 0).2 hAd.symm hρA
      (hρε.trans_le (min_le_left _ _)) (hρε.trans_le (min_le_right _ _))
    have h1 : Y ^ p ^ (m + 1) = 1 - p ^ (m + 1) * ι l * G := by
      rw [hYn, hy, ← map_natCast ι, ← map_pow, ← map_mul, ← hGe]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← hι, mul_div_cancel₀ _ hρF, map_sub]
      congr 1
      ring
    obtain ⟨⟨a, ha⟩, h2⟩ := kummer_to_artinSchreier_valuation U hp.1 (by rw [← map_natCast ι]; exact (map_ne_zero ι).2 hp0) hlF (valuation_algebraMap_lt_one₂ U hU' hln)
      (by simpa using congrArg ι hl1) hG ((hU' t).2 ht1) (by simpa using congrArg ι ht) hζF h1
    refine ⟨⟨a, by rwa [hdw]⟩, fun hw => ?_⟩
    have := Valuation.map_add_lt _ (h2 hw) hGx
    rwa [sub_add_sub_cancel] at this
  · obtain ⟨γ, hγ⟩ := galois_exists_exponents_fixing_disc_data (π := π) (d := d) (ρ := ι ρ) (z := z) (f := fun a => y ^ p ^ (m + 1) / ι (∏ t, (a - c t) ^ e t))
      (hp.1.odd_of_ne_two hp2).pow hζF (fun γ => galois_fixes_algebraMap_of_mem γ ζ.2) (div_ne_zero hy0 hα0) hd hdY (hdc ρ)
      (fun γ a => by
        rw [map_div₀, hπ, show γ (y ^ p ^ (m + 1)) = _ from γ.commutes ⟨_, hyk⟩]
        simp only [map_prod, map_zpow₀, map_sub, hπk γ _ (hck _)]
        rfl) hYn
      (fun γ h0 => by
        rw [← map_pow, hπ, hρ, hAd]
        simp only [map_div₀, map_mul, map_pow, map_sum, map_sub, map_ofNat, map_natCast, map_intCast, h0, hπk γ _ (hck _), hπk γ l hlk])
      fun i j => ⟨(h i j).1, fun hij => by
        obtain ⟨s, hs, hsz, w, hw, hsw⟩ := (h i j).2 hij
        refine ⟨s, hs, hsz, ι w, ?_, fun h1 => hsw (ι.injective (by rw [← hπ, map_pow ι, h1]))⟩
        rw [div_div_div_cancel_left' _ _ (pow_ne_zero _ hy0), ← map_pow, hw, ← map_div₀, ← Finset.prod_div_distrib]
        simp only [div_zpow]⟩
    refine ⟨γ, fun i j hij => ?_⟩
    obtain ⟨σ, hσ, a, ha, h1⟩ := hγ i j hij
    refine ⟨σ, hσ, a, ha, fun s δ hδ => ?_⟩
    obtain ⟨h2, h3, h4⟩ := h1 s δ hδ
    exact ⟨by rw [map_div₀, map_sub, galois_fixes_coordinate, h3, hπ, h2], by rw [map_div₀, map_sub, h4, map_one, galois_fixes_algebraMap_of_mem _ hlk]⟩

end ProPGrothendieck.AbsoluteGenusZero.N
