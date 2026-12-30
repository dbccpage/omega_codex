import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part09
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.CurveTowers.G
open Polynomial IntermediateField ProPGrothendieck.CurveTowers.F
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {L : IntermediateField (Qb p) F} {W : ValuationSubring F}
  {v : AbsoluteValue F ℝ} (hv : IsNonarchimedean v) (hc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) (σ : F ≃ₐ[L] F) (hi : ∀ a, v (σ a) = v a)

include hc in
theorem abv_prime_lt_one : v p < 1 := by
  rw [← map_natCast (algebraMap (Qb p) F), hc, ← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap']; exact Padic.norm_p_lt_one

include hv hc in
theorem a4_y {ω y G : F} (h : IsPrimitiveRoot ω p) (hG : v G ≤ 1) (e : y ^ p = 1 + (ω - 1) ^ p * G) : v (y - 1) < 1 ∧ v y = 1 := by
  have l2 : v (ω - 1) < 1 := by
    by_contra! c
    exact (abv_prime_lt_one hc).not_ge ((abv_primitiveRoot_sub_one_pow_eq_abv_prime hv h) ▸ one_le_pow₀ c)
  have y1 := (et_y hv h hG e).trans_lt l2
  exact ⟨y1, by simpa using hv.add_eq_right_of_lt (a := y - 1) (b := 1) v.map_neg (by simpa using y1)⟩

include hv hc hi in
theorem a4_loc (h : IsSpecialFibrePoint₂ p v W) {x y₀ y G s : F} {ζ b : Qb p} (hx : x ∈ L) (hζ : IsPrimitiveRoot ζ p) (h0 : y₀ ^ p ∈ L) (hy : y ∈ L⟮y₀⟯) (hσ : σ y = algebraMap _ F ζ * y)
    (hG : G ∈ ModelLocalRing L x W) (e : y ^ p = 1 + (algebraMap _ F ζ - 1) ^ p * G) (hb : W.valuation (G - algebraMap _ F b) < 1) (hs : IsParameterAt L W s)
    (h3 : ∀ a ∈ L, a ∈ W → ∃ b ∈ ModelLocalRing L x W, v (a - b) < 1) (h4 : ∀ b ∈ L, v b ≤ 1 → ∃ N, s ^ N * b ∈ W) (a : F) (ha : a ∈ L⟮y₀⟯) (aW : a ∈ W) :
    (∃ b ∈ ModelLocalRing (L⟮y₀⟯.restrictScalars (Qb p)) x W, v (a - b) < 1) ∧ (W.valuation a < 1 → W.valuation a ≤ W.valuation s) := by
  classical
  obtain ⟨u, uW, hu⟩ : ∃ u ∈ W, u = x ∨ u = x⁻¹ := (W.mem_or_inv_mem x).elim (fun h => ⟨_, h, .inl rfl⟩) fun h => ⟨_, h, .inr rfl⟩
  have iL : ∀ x ∈ L, x ∈ L⟮y₀⟯ := fun x hx => L⟮y₀⟯.algebraMap_mem ⟨x, hx⟩
  have up : ∀ a ∈ ModelLocalRing L x W, a ∈ chartLocalizationAt (L⟮y₀⟯.restrictScalars (Qb p)) u W := fun a => a4_lr (L := L) iL hx uW hu
  have dn : ∀ a ∈ chartLocalizationAt (L⟮y₀⟯.restrictScalars (Qb p)) u W, a ∈ L⟮y₀⟯ ∧ a ∈ W := fun a => a4_W uW h.2.2.1
  obtain ⟨gL, GW⟩ := a4_W uW h.2.2.1 (a4_lr le_rfl hx uW hu hG)
  have bW : v (algebraMap _ F b) ≤ 1 := h.1 _ (by simpa using sub_mem GW ((W.valuation_le_one_iff _).1 hb.le))
  have hω := hζ.map_of_injective (algebraMap (Qb p) F).injective
  have l0 := hω.sub_one_ne_zero hp.out.one_lt
  have l1 := v.pos l0
  have vω : v (algebraMap _ F ζ) = 1 := et_one (by rw [hω.1, map_one])
  have key : ∀ (r : Qb p) (Y : F), r ^ p = 1 + (ζ - 1) ^ p * b → Y ^ p = y ^ p →
      ∏ i ∈ Finset.range p, ((Y - algebraMap _ F (ζ ^ i * r)) / (algebraMap _ F ζ - 1)) = G - algebraMap _ F b := fun r Y hr hY => by
    have := congrArg (aeval Y) (X_pow_sub_C_eq_prod hζ hp.out.pos hr)
    simp only [map_sub, map_pow, aeval_X, aeval_C, map_prod, hY, e, map_add, map_one, map_mul (algebraMap (Qb p) F) _ b] at this
    rw [Finset.prod_div_distrib, ← this, Finset.prod_const, Finset.card_range]
    field_simp
    ring
  obtain ⟨r, hr, vw⟩ : ∃ r, r ^ p = 1 + (ζ - 1) ^ p * b ∧ W.valuation ((y - algebraMap _ F r) / (algebraMap _ F ζ - 1)) < 1 := by
    by_contra! c
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (1 + (ζ - 1) ^ p * b) hp.out.pos
    rw [← key r y hr rfl, map_prod] at hb
    exact hb.not_ge (Finset.one_le_prod' fun i _ => c _ (by rw [mul_pow, ← pow_mul, mul_comm i, pow_mul, hζ.1, one_pow, one_mul, hr]))
  have vr := (a4_y hv hc (y := algebraMap _ F r) hω bW (by rw [← map_pow, hr]; simp)).2
  obtain ⟨y1, vy⟩ := a4_y hv hc hω (h.1 _ GW) e
  have y2 : W.valuation y = 1 := by simpa using W.valuation.map_eq_of_sub_lt (x := 1) (y := y) (by simpa using a4_lt h y1)
  obtain ⟨c, dc⟩ : ∃ c : ℕ → Qb p, ∀ i, algebraMap _ F (c i) = (1 - algebraMap _ F ζ ^ i) * algebraMap _ F r / (algebraMap _ F ζ - 1) :=
    ⟨fun i => (1 - ζ ^ i) * r / (ζ - 1), by simp⟩
  have c1 : ∀ i, ‖c i‖ ≤ 1 := fun i => by
    rw [← hc, dc, map_div₀, map_mul, vr, mul_one, v.map_sub]; exact div_le_one_of_le₀ (abv_pow_sub_one_le_abv_sub_one hv vω.le i) l1.le
  have c2 : ∀ i ∈ (Finset.range p).erase 0, ‖c i‖ = 1 := fun i hi => by
    simp only [Finset.mem_erase, Finset.mem_range] at hi
    rw [← hc, dc, map_div₀, map_mul, vr, mul_one, v.map_sub, abv_primitiveRoot_pow_sub_one_eq hv hω (by omega) hi.2, div_self l1.ne']
  have fx : ∀ n : ℕ, ∀ x ∈ L, (σ ^ n) x = x := fun n x hx => (σ ^ n).commutes ⟨x, hx⟩
  have fc : ∀ (n : ℕ) c, (σ ^ n) (algebraMap (Qb p) F c) = algebraMap (Qb p) F c := fun n c => fx n _ (L.algebraMap_mem c)
  have sy : ∀ n : ℕ, (σ ^ n) y = algebraMap _ F ζ ^ n * y := pow_apply_eq_algebraMap_pow_mul₂ σ (c := ⟨_, L.algebraMap_mem ζ⟩) hσ
  obtain ⟨w, dw⟩ : ∃ w, w = (y - algebraMap _ F r) / (algebraMap _ F ζ - 1) := ⟨_, rfl⟩
  rw [← dw] at vw
  have sw : ∀ n : ℕ, (σ ^ n) w = (algebraMap _ F ζ ^ n * y - algebraMap _ F r) / (algebraMap _ F ζ - 1) := fun n => by simp [dw, sy, fc, -AlgEquiv.coe_pow]
  have k2 : ∀ n : ℕ, ∏ i ∈ Finset.range p, ((σ ^ n) w + algebraMap _ F (c i)) = G - algebraMap _ F b := fun n => by
    rw [← key r (algebraMap _ F ζ ^ n * y) hr (by rw [mul_pow, ← pow_mul, mul_comm n, pow_mul, hω.1, one_pow, one_mul])]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [sw, dc, map_mul, map_pow]; ring
  have wA : ∀ n : ℕ, (σ ^ n) w ∈ chartLocalizationAt (L⟮y₀⟯.restrictScalars (Qb p)) u W := fun n => by
    have m := fun c => iL _ (L.algebraMap_mem c)
    refine a4_int (sw n ▸ L⟮y₀⟯.div_mem (sub_mem (mul_mem (pow_mem (m _) _) hy) (m _)) (sub_mem (m _) (one_mem _)))
      (IsIntegral.of_aeval_monic (monic_prod_of_monic (Finset.range p) (fun i => X + C ⟨_, a4_con (c1 i)⟩) fun i _ => monic_X_add_C _) ?_ ?_)
    · rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_add_C _]; simpa using hp.out.ne_zero
    · simp only [map_prod, map_add, aeval_X, aeval_C]
      erw [k2 n]
      exact isIntegral_algebraMap (x := (⟨_, sub_mem (up _ hG) (a4_con (hc b ▸ bW))⟩ : chartLocalizationAt _ u W))
  have wW := fun n => (dn _ (wA n)).2
  have df : ∀ i j : Fin p, i ≠ j → v ((σ ^ i.1) w - (σ ^ j.1) w) = 1 ∧ W.valuation ((σ ^ i.1) w - (σ ^ j.1) w) = 1 := fun i j n => by
    have e1 : (σ ^ i.1) w - (σ ^ j.1) w = algebraMap _ F ((ζ ^ i.1 - ζ ^ j.1) / (ζ - 1)) * y := by
      rw [sw, sw, map_div₀, map_sub, map_sub, map_pow, map_pow, map_one]; ring
    have e2 : ‖(ζ ^ i.1 - ζ ^ j.1) / (ζ - 1)‖ = 1 := by
      rw [← hc, map_div₀, map_sub, map_sub, map_pow, map_pow, map_one, map_div₀, et_df hv hω i j n, div_self l1.ne']
    rw [e1, map_mul, map_mul, hc, e2, valuation_algebraMap_eq_one_of_norm_eq_one₂ h e2, vy, y2]; simp
  have sp := et_span hv (K := L) (fun i : Fin p => ((σ ^ i.1 : F ≃ₐ[L] F) : F →+* F)) (fun i c => (σ ^ i.1).commutes c) (fun i => et_iso σ hi i) (c := ⟨_, h0⟩) rfl
    (dn _ (wA 0)).1 (h.1 _ (wW 0)) fun i j n => (df i j n).1.ge
  have ss : ∀ (n : ℕ) (β : Fin p → L), (σ ^ n) (∑ i, (β i).1 * w ^ i.1) = ∑ i, (β i).1 * (σ ^ n) w ^ i.1 := fun n β => by
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_mul, map_pow, fx n _ (β i).2]
  obtain ⟨t, dt⟩ : ∃ t, t = ∏ i ∈ (Finset.range p).erase 0, (w + algebraMap _ F (c i)) := ⟨_, rfl⟩
  have tA : t ∈ chartLocalizationAt (L⟮y₀⟯.restrictScalars (Qb p)) u W := dt ▸ prod_mem fun i _ => add_mem (wA 0) (a4_con (c1 i))
  have vt : W.valuation t = 1 := by
    rw [dt, map_prod]
    exact Finset.prod_eq_one fun i hi => by rw [← valuation_algebraMap_eq_one_of_norm_eq_one₂ h (c2 i hi)]; exact W.valuation.map_add_eq_of_lt_right (valuation_algebraMap_eq_one_of_norm_eq_one₂ h (c2 i hi) ▸ vw)
  have ws : W.valuation w ≤ W.valuation s := by
    have := hs.2.2 _ (sub_mem gL (L.algebraMap_mem b)) hb
    rw [← k2 0, ← Finset.mul_prod_erase _ _ (Finset.mem_range.2 hp.out.pos), map_mul, dc 0] at this
    simpa [← dt, vt] using this
  obtain ⟨q, hq⟩ := (W.valuation_le_iff _ _).1 ws
  obtain ⟨β, eβ, vβ⟩ := sp a ha
  choose N hN using fun i => h4 _ (β i).2 ((vβ i).trans (h.1 _ aW))
  have sW := (W.valuation_le_one_iff _).1 hs.2.1.le
  obtain ⟨γ, eγ, -⟩ := sp _ (mul_mem (pow_mem (dn _ tA).1 (∑ i, N i)) ha)
  replace eβ : a = ∑ i, (β i).1 * w ^ i.1 := eβ
  replace eγ : t ^ (∑ i, N i) * a = ∑ i, (γ i).1 * w ^ i.1 := eγ
  have γW : ∀ i, (γ i).1 ∈ W := by
    refine coeff_mem_subring_of_interpolation_values_mem W.toSubring (fun i : Fin p => (σ ^ i.1) w) (fun i => wW i) (fun i j n => ?_) (fun i j => ?_) _ fun j => ?_
    · by_contra d
      simpa [sub_eq_zero.2 n, -AlgEquiv.coe_pow] using (df i j d).1
    · by_cases d : i = j
      · simp [d]
      · exact (W.valuation_le_one_iff _).1 (by rw [map_inv₀, (df i j d).2, inv_one])
    rw [← ss, ← eγ]
    by_cases d : j.1 = 0
    · rw [d]; exact mul_mem (pow_mem (dn _ tA).2 _) aW
    have e1 : (σ ^ j.1) t = (algebraMap _ F ζ ^ j.1 * q * ∏ i ∈ ((Finset.range p).erase 0).erase j, ((σ ^ j.1) w + algebraMap _ F (c i))) * s := by
      rw [dt, map_prod, ← Finset.mul_prod_erase _ _ (show j.1 ∈ _ by simp [d]), mul_right_comm, mul_assoc _ _ s, hq]
      simp only [map_add, fc]
      rw [sw, dc, dw]; ring
    rw [map_mul, map_pow, e1, mul_pow, mul_assoc, eβ, ss, Finset.mul_sum]
    refine W.mul_mem _ _ (pow_mem (mul_mem (mul_mem (pow_mem (h.2.2.1 _ (by rw [← hc, vω])) _) q.2) (prod_mem fun i _ => add_mem (wW _) (h.2.2.1 _ (c1 i)))) _)
      (sum_mem fun i _ => ?_)
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), pow_add, mul_assoc, ← mul_assoc (s ^ N i)]
    exact mul_mem (pow_mem sW _) (mul_mem (hN i) (pow_mem (wW _) _))
  have w0 : w ∈ W := wW 0
  constructor
  · choose δ δ1 δ2 using fun i => h3 _ (γ i).2 (γW i)
    have ti := a4_inv (pow_mem tA (∑ i, N i)) (by simp [vt])
    have t0 : t ≠ 0 := fun d => by simp [d] at vt
    refine ⟨(∑ i, δ i * w ^ i.1) * (t ^ ∑ i, N i)⁻¹, ⟨u, uW, hu, mul_mem (sum_mem fun i _ => mul_mem (up _ (δ1 i)) (pow_mem (wA 0) _)) ti⟩, ?_⟩
    convert abv_mul_lt_of_lt_of_le_one (abv_sum_lt_one_of_forall_lt_one hv (s := Finset.univ) fun i _ => abv_mul_lt_of_lt_of_le_one (δ2 i) (h.1 _ (pow_mem w0 i.1))) (h.1 _ (dn _ ti).2) using 2
    simp only [sub_mul, Finset.sum_sub_distrib, ← eγ]
    field_simp
  · intro va
    have e1 : W.valuation (∑ i ∈ Finset.univ.erase 0, (γ i).1 * w ^ i.1) ≤ W.valuation s := W.valuation.map_sum_le fun i hi => by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show i.1 ≠ 0 by simpa using hi)
      rw [hk, pow_succ, ← mul_assoc, map_mul]
      exact (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 (mul_mem (γW i) (pow_mem w0 k)))).trans ws
    have e2 : W.valuation a = W.valuation (t ^ (∑ i, N i) * a) := by simp [vt]
    rw [eγ, ← Finset.sum_erase_add _ _ (Finset.mem_univ 0), Fin.val_zero, pow_zero, mul_one] at e2
    rw [e2] at va ⊢
    exact W.valuation.map_add_le e1 (hs.2.2 _ (γ 0).2 (by simpa using W.valuation.map_sub_lt va (e1.trans_lt hs.2.1)))
end ProPGrothendieck.CurveTowers.G
