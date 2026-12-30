import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Section20.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Lemmas.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.X.P
open IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.R ProPGrothendieck.CurveTowers.C ProPGrothendieck.CurveTowers.V
open AbsoluteGrothendieck.L0 (Qb)
theorem ordinaryIndexIsPrimePower_holds : OrdinaryIndexIsPrimePower := by
  rintro p hp Y T v D x auxiliaryFullCondition na vc xL dx N ⟨gd, og⟩ ⟨⟨B₀, hN⟩, hL, nm⟩ nu xN n pn
  refine ⟨p, hp.out.coprime_iff_not_dvd.2 pn, fun τ₀ h₀ z zm => ?_⟩
  have : CharZero T.KK := charZero_of_injective_algebraMap (algebraMap (Qb p) T.KK).injective
  have : IsGalois N T.KK := {}
  have H := ((both_charts_of_good_reduction s0_holds p Y T v D x auxiliaryFullCondition na vc xL dx ⊤ gd).2 x (.inl rfl)).1
  have qv := (y_A5 p Y T v D x auxiliaryFullCondition na vc xL dx ⟨gd, og⟩).1
  have n0 : ∀ c : ℚ_[p], algebraMap (Qb p) T.KK (algebraMap _ _ c) ∈ N := fun c => hN.ge (Subfield.subset_closure (.inr ⟨c, rfl⟩))
  have iL : ∀ (τ : T.KK ≃ₐ[N] T.KK), ∀ a ∈ fx (Qb p) T.af ⊤, τ a ∈ fx (Qb p) T.af ⊤ := fun τ a m => (algEquiv_mem_and_abv_eq H hL n0 xN τ a m).1
  obtain ⟨τ, t1, t2⟩ := SenTheoryCharts.exists_inertia_lift (abvValuationSubring v na) ((fx (Qb p) T.af ⊤).toSubfield.toIntermediateField fun a : N => hL.le (subset_adjoin _ _ a.2)) τ₀ fun a o l => (abvValuationSubring_valuation_lt_one_iff na _).2
    ((abv_map_sub_self_lt_one_of_fixes_tame_roots H hL n0 xN Y.odd nu).2 τ₀ (fun c o => h₀ c (.inl o)) a o l)
  replace t1 : ∀ a, v a ≤ 1 → v (τ a - a) < 1 := fun a l => (abvValuationSubring_valuation_lt_one_iff na _).1 (t1 a l)
  have rt : ∀ a : T.KK, a ^ p = 1 → ∃ c : Qb p, c ^ p = 1 ∧ algebraMap _ _ c = a := fun a o => by
    obtain ⟨ζ, z1⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) p
    obtain ⟨i, -, e⟩ := (z1.map_of_injective (algebraMap (Qb p) T.KK).injective).eq_pow_of_pow_eq_one o
    exact ⟨ζ ^ i, by rw [pow_right_comm, z1.pow_eq_one, one_pow], (map_pow ..).trans e⟩
  obtain rfl | z0 := eq_or_ne z 0
  · simp
  suffices ∀ y, v y = 1 → y ^ p ∈ fx (Qb p) T.af ⊤ → (τ ^ p) y / y ∈ fx (Qb p) T.af ⊤ by
    obtain ⟨c, e⟩ := exists_abv_eq_norm_const gd.1 zm (pow_ne_zero _ z0)
    obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c hp.out.pos
    rw [norm_pow, ← vc, map_pow, pow_left_inj₀ (v.nonneg _) (v.nonneg _) hp.out.ne_zero] at e
    have c0 : algebraMap _ T.KK c ≠ 0 := v.pos_iff.1 (e ▸ v.pos z0)
    have cm := (fx (Qb p) T.af ⊤).algebraMap_mem
    have ag : ∀ (j : ℕ), ∀ a ∈ fx (Qb p) T.af ⊤, (τ₀ ^ j) a = (τ ^ j) a := Nat.rec (fun _ _ => rfl) fun j i a m => by rw [pow_succ, pow_succ, AlgEquiv.mul_apply, AlgEquiv.mul_apply, i _ (iL _ a m), t2 a m]
    have s0 := (map_ne_zero (τ ^ p)).2 z0
    obtain ⟨r, -, hr⟩ := rt ((τ₀ ^ p) z / (τ ^ p) z) (by rw [div_pow, ← map_pow, ag p _ zm, map_pow, div_self (pow_ne_zero _ s0)])
    convert mul_mem (mul_mem (cm r) (this (z / algebraMap _ _ c) (by rw [map_div₀, ← e, div_self (v.pos z0).ne']) (by rw [div_pow]; exact div_mem zm (pow_mem (cm c) _)))) (div_mem (iL (τ ^ p) _ (cm c)) (cm c)) using 1
    have := (map_ne_zero (τ ^ p)).2 c0
    rw [hr, map_div₀]; field_simp
  intro y y1 ym
  have y0 : y ≠ 0 := v.pos_iff.1 (y1 ▸ one_pos)
  have w0 := div_ne_zero ((map_ne_zero τ).2 y0) y0
  have wL : (τ y / y) ^ p ∈ fx (Qb p) T.af ⊤ := by rw [div_pow, ← map_pow]; exact div_mem (iL τ _ ym) ym
  have w1 : v ((τ y / y) ^ p - 1) < 1 := by rw [div_pow, ← map_pow, div_sub_one (pow_ne_zero _ y0), map_div₀, map_pow v, y1, one_pow, div_one]; exact t1 _ (by simp [y1])
  have fi := (fixed_by_inertia_or_reducesToRegularForm (T := T) na vc s0_holds kummerNormalForm_holds y_A1 auxiliaryFullCondition xL dx ⊤ ⟨gd, og⟩ w0 wL).resolve_right (fun o => o.1 (by
    rw [← logDeriv_pow_prime_eq (T := T) w0, map_div₀, abv_eq_one_of_abv_sub_one_lt_one na w1, div_one]
    simpa [dx] using (gd.1.2.2.2.2 _ (sub_mem wL (one_mem _))).2.trans_lt (by simpa [dx] using w1)))
  obtain ⟨w, hw⟩ : ∃ w, τ y / y = w := ⟨_, rfl⟩
  rw [hw] at w0 wL fi
  rw [div_eq_iff y0] at hw
  have uL : τ w / w ∈ fx (Qb p) T.af ⊤ := (tower_mem_fixedField_top_iff T _).2 fun d => by
    obtain ⟨q, -, e⟩ := ((towerGaloisCorrespondence_holds _ _ T).2.1 ⊤ isOpen_univ).2.2 (τ.toRingEquiv⁻¹ * T.af d * τ.toRingEquiv) fun a m => τ.symm_apply_eq.2 ((tower_mem_fixedField_top_iff T _).1 (iL τ a m) d)
    replace e : ∀ y, T.af d (τ y) = τ (T.af q y) := fun y => τ.symm_apply_eq.1 (DFunLike.congr_fun e y)
    have := fi (q⁻¹ * d) trivial (τ.surjective.forall.2 fun y l => by
      have o : v y ≤ 1 := not_lt.1 fun o => by
        have := W.HasSameLeadingTerm₂.eq na (show v (τ y * (τ y⁻¹ - y⁻¹) - 1 - -1) < _ by
          rw [sub_neg_eq_add, sub_add_cancel, map_mul, v.map_neg, map_one]; exact mul_lt_one_of_nonneg_of_lt_one_right l (v.nonneg _) (t1 _ (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ o.le)))
        rw [mul_sub, ← map_mul τ, mul_inv_cancel₀ (v.pos_iff.1 (one_pos.trans o)), map_one, sub_sub_cancel_left, v.map_neg, v.map_neg, map_one, map_mul, map_inv₀, mul_inv_eq_one₀ (one_pos.trans o).ne'] at this
        exact l.not_gt (this ▸ o)
      rw [← qv q, map_sub, ← RingAut.mul_apply, ← map_mul, mul_inv_cancel_left, e]
      simpa using CurveTowers.T.K.absoluteValue_sub_lt_of_lt₂ na (t1 _ ((qv q y).trans_le o)) ((qv q _).trans_lt (t1 y o)))
    obtain ⟨c, c1, hc⟩ := rt (T.af q w / w) (by rw [div_pow, ← map_pow, (tower_mem_fixedField_top_iff T _).1 wL, div_self (pow_ne_zero _ w0)])
    rw [eq_div_iff w0] at hc
    rw [map_div₀, e, ← mul_inv_cancel_left q d, map_mul, RingAut.mul_apply, this, ← hc, map_mul, t2 _ ((fx (Qb p) T.af ⊤).algebraMap_mem c), h₀ c (.inr c1), mul_div_mul_left _ _ ((map_ne_zero _).2 (ne_zero_pow hp.out.ne_zero (c1 ▸ one_ne_zero)))]
  have it : ∀ j : ℕ, (τ ^ j) y / (y * w ^ j) ∈ fx (Qb p) T.af ⊤ := Nat.rec (by simp [y0]) fun j i => by
    convert mul_mem (iL τ _ i) (pow_mem uL j) using 1
    have := (map_ne_zero τ).2 w0
    rw [pow_succ' τ, AlgEquiv.mul_apply, map_div₀, map_mul, map_pow, hw, div_pow, pow_succ w]; field_simp
  convert mul_mem (it p) wL using 1
  field_simp
end ProPGrothendieck.CurveTowers.X.P
