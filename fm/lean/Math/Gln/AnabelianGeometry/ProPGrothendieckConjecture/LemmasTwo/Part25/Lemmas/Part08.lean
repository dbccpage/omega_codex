import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.KummerCoveringDisc.Main

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.S
open IntermediateField AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter Polynomial ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.AbsoluteGenusZero.N
open AbsoluteGrothendieck.L0 (Qb)
theorem tt_z {K : Type} [Field K] [CharZero K] {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hs : a + b ≠ 0) : (a / (a + b) : K) ≠ 0 ∧ (a / (a + b) : K) ≠ 1 ∧ (a : K) / (a / (a + b) - 0) + b / (a / (a + b) - 1) = 0 := by
  have a0 : (a : K) ≠ 0 := Int.cast_ne_zero.2 ha
  have b0 : (b : K) ≠ 0 := Int.cast_ne_zero.2 hb
  have s0 : (a + b : K) ≠ 0 := by exact_mod_cast hs
  have e : (a / (a + b) - 1 : K) = -b / (a + b) := by field_simp; ring
  refine ⟨div_ne_zero a0 s0, fun h => b0 ?_, ?_⟩
  · rw [div_eq_one_iff_eq s0] at h
    exact add_eq_left.1 h.symm
  · rw [e, sub_zero]
    field_simp
    ring
theorem tt_holds : TT := by
  intro p hp a b ha hb hs
  obtain ⟨z1, z2, z3⟩ := tt_z (K := Qb p) ha hb hs
  let c : Fin 2 ↪ Qb p := ⟨![0, 1], fun i j h => by fin_cases i <;> fin_cases j <;> simp_all⟩
  let e : Fin 2 → ℤ := ![a, b]
  let z : Fin 1 ↪ Qb p := ⟨fun _ => a / (a + b), fun i j _ => Subsingleton.elim i j⟩
  have he : e ≠ 0 := fun h => ha (congrFun h 0)
  have hz : ∀ j, z j ∉ Set.range c ∧ ∑ i, e i / (z j - c i) = 0 := fun j => ⟨by
    rintro ⟨i, hi⟩
    fin_cases i
    · exact z1 hi.symm
    · exact z2 hi.symm, by rw [Fin.sum_univ_two]; exact z3⟩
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
  rintro F _ _ _ k u y π d γ α ⟨hp2, -, -, hπ, hd, hy0, hyk, ζ, hζ, hdy⟩ hy' hα' hγ hγY
  have hn0 : 0 < p ^ (m + 1) := pow_pos hp.1.pos _
  set ι := algebraMap (Qb p) F with hι
  have hy : y ^ p ^ (m + 1) = ∏ t, (u - ι (c t)) ^ e t := by
    rw [hy', Fin.prod_univ_two]
    show _ = (u - ι 0) ^ a * (u - ι 1) ^ b
    rw [map_zero, map_one, sub_zero]
  have hα : α ^ p ^ (m + 1) = ∏ t, (z 0 - c t) ^ e t := by
    rw [hα', Fin.prod_univ_two]
    show _ = ((a : Qb p) / (a + b) - 0) ^ a * ((a : Qb p) / (a + b) - 1) ^ b
    rw [sub_zero]
  have hck : ∀ i, c i ∈ k := fun i => by
    fin_cases i
    · exact zero_mem k
    · exact one_mem k
  have hzk : z 0 ∈ k := div_mem (intCast_mem k a) (add_mem (intCast_mem k a) (intCast_mem k b))
  have hζK : IsPrimitiveRoot (ζ : Qb p) (p ^ (m + 1)) := hζ.map_of_injective (algebraMap k (Qb p)).injective
  have hζF : IsPrimitiveRoot (ι ζ) (p ^ (m + 1)) := hζK.map_of_injective ι.injective
  have hdy' : d y = ι ζ * y := hdy
  have hdc : ∀ a, d (ι a) = ι a := fun a => by rw [hπ, hd]; rfl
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
  have gY : γ Y = Y := by
    rw [hY, div_eq_inv_mul, ← map_inv₀, hι, ← Algebra.smul_def]
    exact hγY
  have gρ : (γ ^ 2) (ι ρ) = ι ρ := by
    have hk : ρ ^ 2 ∈ k := hρ ▸ div_mem (mul_mem (ofNat_mem k 2) (mul_mem (pow_mem (_root_.natCast_mem k p) _) hlk))
      (sum_mem fun i _ => div_mem (intCast_mem k _) (pow_mem (sub_mem hzk (hck i)) 2))
    have h1 := galois_fixes_algebraMap_of_mem γ hk
    rw [map_pow, map_pow] at h1
    rw [sq, AlgEquiv.mul_apply]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h2 | h2
    · rw [h2, h2]
    · rw [h2, map_neg, h2, neg_neg]
  refine ⟨sq_mem_inertiaSetOfConstants hγ, (u - ι (z 0)) / ι ρ, (Y - 1) / ι l, le_antisymm ?_ ?_, ?_, ⟨l, hln, ?_⟩, fun U hU => ?_, ?_, ?_⟩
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
  · rw [map_div₀, map_sub, galois_fixes_coordinate, galois_fixes_algebraMap_of_mem _ hzk, gρ]
  · rw [map_div₀, map_sub, map_one, galois_fixes_algebraMap_of_mem _ hlk, sq, AlgEquiv.mul_apply, gY, gY]
end ProPGrothendieck.MotivicMarkedExtensions.S
