import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part06

noncomputable section
namespace ProPGrothendieck.CurveTowers.G
open Polynomial IntermediateField ProPGrothendieck.CurveTowers.F
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {L : IntermediateField (Qb p) F} {D : Derivation (Qb p) F F}
  {v : AbsoluteValue F ℝ} (hv : IsNonarchimedean v) (hc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) (σ : F ≃ₐ[L] F) (hi : ∀ a, v (σ a) = v a)
include hv hc

theorem a4_iso [IsGalois L F] (M : IntermediateField L F) (h : ∀ a ∈ M, v (σ a) = v a) : ∃ τ : F ≃ₐ[L] F, (∀ a ∈ M, τ a = σ a) ∧ ∀ a, v (τ a) = v a := by
  obtain ⟨V, v1, -⟩ := exists_valuationSubring_of_isNonarchimedean v hv
  obtain ⟨t, t1, t2⟩ := SenTheoryCharts.exists_fixing_smul_valuationSubring_eq M V (V.comap (σ : F →+* F)) fun a ha => by
    rw [ValuationSubring.mem_comap, v1, v1, ← h a ha]; rfl
  refine ⟨σ * t, fun a ha => congrArg σ (t1 a ha), fun a => ?_⟩
  have k : ∀ a, v ((σ * t) a) ≤ 1 ↔ v a ≤ 1 := fun a => by
    rw [← v1, ← v1, ← ValuationSubring.smul_mem_pointwise_smul_iff (g := t) (x := a), t2]; rfl
  generalize σ * t = τ at k
  obtain ⟨c, c0, e⟩ := (AbsoluteValue.isEquiv_iff_exists_rpow_eq (v := v) (w := v.comp (f := (τ : F →+* F)) τ.injective)).1 (AbsoluteValue.isEquiv_iff_lt_one_iff.2 fun a => by
    by_cases d : a = 0
    · simp [d]
    have := not_congr (k a⁻¹)
    rw [map_inv₀, map_inv₀, map_inv₀, not_le, not_le, one_lt_inv₀ (v.pos d), one_lt_inv₀ (v.pos (by simpa using d))] at this
    exact this.symm)
  have p0 : (p : F) ≠ 0 := by rw [← map_natCast (algebraMap (Qb p) F), _root_.map_ne_zero]; exact_mod_cast hp.out.ne_zero
  have e1 : v p ^ c = v p ^ (1 : ℝ) := by rw [Real.rpow_one]; exact (congrFun e p).trans (congrArg v (map_natCast τ p))
  rw [(Real.rpow_right_inj (v.pos p0) (abv_prime_lt_one hc).ne).1 e1] at e
  exact (congrFun e a).symm.trans (Real.rpow_one _)

include hi in
theorem a4_nil {a : F} (h : v a ≤ 1) (e : (σ ^ p) a = a) : v (((σ.toLinearMap - 1 : Module.End L F) ^ p) a) < 1 := by
  have k : ∀ R : ℤ[X], ∀ a, v a ≤ 1 → v (aeval (σ.toLinearMap : Module.End L F) R a) ≤ 1 := fun R => by
    induction R using Polynomial.induction_on with
    | C m => intro a h; simpa using (show v (m * a) ≤ 1 from mul_mem (intCast_mem (abvIntegerSubring hv) m) h)
    | add P R h1 h2 => intro a h; rw [map_add]; exact (hv _ _).trans (max_le (h1 a h) (h2 a h))
    | monomial n m ih => intro a h; rw [pow_succ, ← mul_assoc, map_mul, aeval_X]; exact ih _ ((hi a).trans_le h)
  obtain ⟨R, hR⟩ := exists_add_pow_prime_eq hp.out (X - 1 : ℤ[X]) 1
  rw [sub_add_cancel, one_pow, mul_one, mul_assoc] at hR
  generalize (X - 1) * R = S at hR
  have := congrArg (fun P => aeval (σ.toLinearMap : Module.End L F) P a) hR
  simp only [map_add, map_pow, map_sub, aeval_X, map_one, map_mul, map_natCast, LinearMap.add_apply, Module.End.one_apply, Module.End.mul_apply,
    Module.End.natCast_apply, nsmul_eq_mul] at this
  rw [← AlgEquiv.pow_toLinearMap, AlgEquiv.toLinearMap_apply, e] at this
  rw [← v.map_neg]
  convert abv_mul_lt_of_lt_of_le_one (abv_prime_lt_one hc) (k S a h) using 2
  linear_combination this

omit hv hc in
include hi in
theorem apply_div_deriv_mem_valuationSubring (hD : ∀ a ∈ L, D a ∈ L) {ξ : F} (h : ∀ W s, IsSpecialFibrePoint₂ p v W → IsParameterAt L W s → ξ / D s ∈ W) (W : ValuationSubring F) (s : F) (w : IsSpecialFibrePoint₂ p v W) (u : IsParameterAt L W s) : σ ξ / D s ∈ W := by
  have fx : ∀ x ∈ L, σ x = x := fun x hx => σ.commutes ⟨x, hx⟩
  have q : (W.comap (σ : F →+* F)).valuation.IsEquiv (W.valuation.comap (σ : F →+* F)) := Valuation.isEquiv_of_val_le_one fun x => by
    rw [Valuation.comap_apply, ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff]; rfl
  have q1 : ∀ a ∈ L, ∀ b ∈ L, (W.comap (σ : F →+* F)).valuation a ≤ (W.comap (σ : F →+* F)).valuation b ↔ W.valuation a ≤ W.valuation b := fun a ha b hb => by
    rw [q a b]; simp [fx a ha, fx b hb]
  have q2 : ∀ a ∈ L, (W.comap (σ : F →+* F)).valuation a < 1 ↔ W.valuation a < 1 := fun a ha => by simpa using not_congr (q1 1 (one_mem _) a ha)
  obtain ⟨a, a1, a2⟩ := w.2.2.2
  have := h (W.comap (σ : F →+* F)) s ⟨fun a ha => (hi a).ge.trans (w.1 _ ha), fun a ha => w.2.1 _ ((hi a).trans_lt ha), fun c hc => by
    have := w.2.2.1 c hc
    rwa [← fx _ (L.algebraMap_mem c)] at this, σ.symm a, by rwa [← hi, σ.apply_symm_apply], by simpa using a2⟩
    ⟨u.1, (q2 s u.1).2 u.2.1, fun a ha h => (q1 a ha s u.1).2 (u.2.2 a ha ((q2 a ha).1 h))⟩
  simpa [fx _ (hD s u.1)] using this

include hi in
theorem a4_core {x y G : F} {ζ : Qb p} (hζ : IsPrimitiveRoot ζ p) (hG : G ∈ L) (vG : v G ≤ 1) (hy : y ^ p = 1 + (algebraMap _ F ζ - 1) ^ p * G) (hσ : σ y = algebraMap _ F ζ * y)
    (hD : ∀ a, D (σ a) = σ (D a)) (dx : D x = 1) (g : Gd v D L x) (sm : IsSmoothWithCoordinate v D (L⟮y⟯.restrictScalars (Qb p)) x) (rd : ∀ t, ResidueNotPthPower v L t → v (D t) = 1)
    (lc : ∀ W, IsSpecialFibrePoint₂ p v W → ∃ s, IsParameterAt L W s ∧ v s = 1 ∧ ∀ a ∈ L⟮y⟯, a ∈ W → (∃ b ∈ ModelLocalRing (L⟮y⟯.restrictScalars (Qb p)) x W, v (a - b) < 1) ∧ (W.valuation a < 1 → W.valuation a ≤ W.valuation s)) :
    Gd v D (L⟮y⟯.restrictScalars (Qb p)) x ∧ (HasNoExactRegularForm v D L → HasNoExactRegularForm v D (L⟮y⟯.restrictScalars (Qb p))) := by
  have vp := abv_prime_lt_one hc
  have hω := hζ.map_of_injective (algebraMap (Qb p) F).injective
  have ωL := L.algebraMap_mem ζ
  generalize algebraMap (Qb p) F ζ = ω at *
  have l1 := v.pos (hω.sub_one_ne_zero hp.out.one_lt)
  have vy := (a4_y hv hc hω vG hy).2
  have fx : ∀ n : ℕ, ∀ x ∈ L, (σ ^ n) x = x := fun n x hx => (σ ^ n).commutes ⟨x, hx⟩
  have sy : ∀ n : ℕ, (σ ^ n) y = ω ^ n * y := pow_apply_eq_algebraMap_pow_mul₂ σ (c := ⟨ω, ωL⟩) hσ
  have iL : ∀ x ∈ L, x ∈ L⟮y⟯ := fun x hx => L⟮y⟯.algebraMap_mem ⟨x, hx⟩
  have ypL : y ^ p ∈ L := hy ▸ add_mem (one_mem _) (mul_mem (pow_mem (sub_mem ωL (one_mem _)) p) hG)
  obtain ⟨z, dz⟩ : ∃ z, z = (y - 1) / (ω - 1) := ⟨_, rfl⟩
  have vz : z ∈ abvIntegerSubring hv := show v z ≤ 1 by rw [dz, map_div₀]; exact div_le_one_of_le₀ (et_y hv hω vG hy) l1.le
  have sz : ∀ n : ℕ, (σ ^ n) z = (ω ^ n * y - 1) / (ω - 1) := fun n => by simp [dz, sy, fx n ω ωL, -AlgEquiv.coe_pow]
  have zL : ∀ n : ℕ, (σ ^ n) z ∈ L⟮y⟯ := fun n => sz n ▸ div_mem (sub_mem (mul_mem (pow_mem (iL _ ωL) n) (mem_adjoin_simple_self L y)) (one_mem _)) (sub_mem (iL _ ωL) (one_mem _))
  have vi := et_iso σ hi
  have hd : ∀ i j : Fin p, i ≠ j → 1 ≤ v ((σ ^ i.1) (z ^ p) - (σ ^ j.1) (z ^ p)) := fun i j e => by
    by_contra! c
    have a : (σ ^ j.1) z ∈ abvIntegerSubring hv := (vi j z).trans_le vz
    have := et_frob hv vp 1 (sub_mem (show (σ ^ i.1) z ∈ abvIntegerSubring hv from (vi i z).trans_le vz) a) a
    rw [v.map_sub, pow_one, sub_add_cancel, ← map_pow (σ ^ i.1), ← map_pow (σ ^ j.1)] at this
    have := et_tr hv this c
    rw [add_sub_cancel_right, map_pow, sz, sz, ← sub_div, sub_sub_sub_cancel_right, ← sub_mul, map_div₀, map_mul, vy, et_df hv hω i j e, mul_one, div_self l1.ne', one_pow] at this
    exact this.false
  have sp : ∀ a ∈ L⟮y⟯, ∃ b : Fin p → L, a = ∑ i, (b i).1 * (z ^ p) ^ i.1 ∧ ∀ i, v (b i).1 ≤ v a := et_span hv (K := L) (fun i : Fin p => ((σ ^ i.1 : F ≃ₐ[L] F) : F →+* F))
    (fun i c => (σ ^ i.1).commutes c) (fun i => vi i) (c := ⟨_, ypL⟩) rfl (pow_mem (zL 0) p) (pow_mem vz p) hd
  have fi := a4_fix hv σ hi (pow_mem vz p) hd
  have hM : ∀ a ∈ L⟮y⟯, σ a ∈ L⟮y⟯ ∧ (σ ^ p) a = a ∧ (σ a = a → a ∈ L) := fun a ha => by
    obtain ⟨b, e, -⟩ := sp a ha
    have ss : ∀ n : ℕ, (σ ^ n) a = ∑ i, (b i).1 * ((σ ^ n) z ^ p) ^ i.1 := fun n => by
      rw [e, map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_mul, map_pow, map_pow, fx n _ (b i).2]
    refine ⟨by rw [← pow_one σ, ss]; exact sum_mem fun i _ => mul_mem (iL _ (b i).2) (pow_mem (pow_mem (zL 1) _) _), by rw [ss, sz, hω.1, one_mul, ← dz, ← e], fun c => ?_⟩
    have := fi b a e
    rw [c, sub_self, map_zero, v.nonpos_iff, sub_eq_zero] at this
    exact this ▸ (b 0).2
  refine ⟨⟨sm, fun u hu => a4_sat hv σ hi hM (by rcases hu with rfl | rfl; exacts [g.1.1.1, inv_mem g.1.1.1]) (g.2.1 u hu), fun W w a ha aW => ?_⟩, fun o H HL vH rg => ?_⟩
  · obtain ⟨s, -, -, h⟩ := lc W w
    exact (h a ha aW).1
  have dL := fun a ha => (g.1.2.2.2.2 a ha).1
  have dM : ∀ a ∈ L⟮y⟯, D a ∈ L⟮y⟯ ∧ v (D a) ≤ v a := fun a ha => by simpa [dx] using sm.2.2.2.2 a ha
  have st : ∀ H ∈ L⟮y⟯, v H ≤ 1 → (∀ W s, IsSpecialFibrePoint₂ p v W → IsParameterAt L W s → D H / D s ∈ W) → v (σ (D H) - D H) < 1 → v (D H) < 1 := fun H HL vH rg h => by
    obtain ⟨b, e, vb⟩ := sp H HL
    have e1 : v (D H - ∑ i, D (b i).1 * (z ^ p) ^ i.1) < 1 := by
      rw [e, map_sum, ← Finset.sum_sub_distrib]
      refine abv_sum_lt_one_of_forall_lt_one hv fun i _ => ?_
      rw [← pow_mul, mul_comm p, pow_mul, D.leibniz, D.leibniz_pow]
      convert abv_mul_lt_of_lt_of_le_one (abv_mul_lt_of_lt_of_le_one (abv_mul_lt_of_lt_of_le_one vp ((vb i).trans vH)) (pow_mem (pow_mem vz i.1) (p - 1))) ((dM _ (pow_mem (zL 0) i.1)).2.trans (pow_mem vz i.1)) using 2
      simp only [smul_eq_mul, nsmul_eq_mul, pow_zero, AlgEquiv.one_apply]
      ring
    have e2 := (fi (fun i => ⟨_, dL _ (b i).2⟩) _ rfl).trans_lt (et_tr hv (by rwa [← map_sub, hi, v.map_sub]) (et_tr hv h e1))
    have e3 : v (D H - D (b 0).1) < 1 := et_tr hv e1 (by rwa [v.map_sub])
    simpa using et_alt hv e3 (o _ (b 0).2 ((vb 0).trans vH) ⟨dL _ (b 0).2, fun W s w u => by
      obtain ⟨s', u', v', -⟩ := lc W w
      simpa [sub_div] using sub_mem (rg W s w u) (w.2.1 ((D H - D (b 0).1) / D s) (by rwa [map_div₀, rd s (residueNotPthPower_of_isParameterAt w u' v' u), div_one]))⟩)
  have ind : ∀ n, ∀ H ∈ L⟮y⟯, v H ≤ 1 → (∀ W s, IsSpecialFibrePoint₂ p v W → IsParameterAt L W s → D H / D s ∈ W) → v (((σ.toLinearMap - 1 : Module.End L F) ^ n) (D H)) < 1 → v (D H) < 1 := fun n => by
    induction n with
    | zero => intro H _ _ _ h; simpa using h
    | succ n ih =>
      intro H HL vH rg h
      have := ih (σ H - H) (sub_mem (hM H HL).1 HL) (sub_mem (show σ H ∈ abvIntegerSubring hv from (hi H).trans_le vH) vH)
      rw [map_sub, hD] at this
      exact st H HL vH rg (this (fun W s w u => by rw [sub_div]; exact sub_mem (apply_div_deriv_mem_valuationSubring σ hi dL rg W s w u) (rg W s w u)) (by rwa [pow_succ] at h))
  refine ind p H HL vH (fun W s w u => rg.2 W s w ⟨iL _ u.1, u.2.1, fun a ha h => ?_⟩) (a4_nil hv hc σ hi ((dM H HL).2.trans vH) (hM _ (dM H HL).1).2.1)
  obtain ⟨s', u', -, k⟩ := lc W w
  exact ((k a ha ((W.valuation_le_one_iff _).1 h.le)).2 h).trans (u.2.2 _ u'.1 u'.2.1)
end

theorem a4_of : S0 → UnramifiedStepLemma → ResidueDiscLemma → A1 → A3 → A4 := by
  intro s0 et ds a1 a3 p hp Y T v D x fu hv hc xT dx O g ζ η G y hζ hG vG hy hη L' hL
  subst hL hη
  have a3 := a3 p Y T v D x fu hv hc xT dx O g ζ _ G y hζ hG vG hy rfl
  have a1 := (a1 p Y T v D x fu hv hc xT dx O g ζ _ G y hζ hG vG hy).2 rfl
  have ds := (ds p Y T v D x fu hv hc xT dx O g).2
  by_cases yL : y ∈ fx (Qb p) T.af O
  · rw [show (fx (Qb p) T.af O)⟮y⟯ = ⊥ from adjoin_simple_eq_bot_iff.2 (mem_bot.2 ⟨⟨y, yL⟩, rfl⟩), restrictScalars_bot_eq_self]
    exact ⟨g, id⟩
  have := tower_isGalois_fixedField_top T
  have ga : IsGalois (fx (Qb p) T.af O) T.KK := IsGalois.tower_top_intermediateField (extendScalars (tower_fixedField_top_le T O))
  have m := tower_mem_fixedField_iff T O.toSubgroup
  generalize fx (Qb p) T.af O = L at *
  have hω := hζ.map_of_injective (algebraMap (Qb p) T.KK).injective
  have hy' : y ^ p = 1 + (algebraMap _ T.KK ζ - 1) ^ p * G := by simp [hy, Algebra.smul_def]
  have y0 : y ≠ 0 := fun c => yL (c ▸ zero_mem _)
  have ypL : y ^ p ∈ L := hy ▸ add_mem (one_mem _) (L.smul_mem hG)
  obtain ⟨d, dO, hd⟩ : ∃ d ∈ O.toSubgroup, T.af d y ≠ y := by simpa using mt (m y).2 yL
  obtain ⟨τ, t1, t2⟩ := a4_iso hv hc (L := L) (AlgEquiv.ofRingEquiv (f := T.af d) fun a => (m a).1 a.2 d dO) L⟮y⟯ (a3 d dO)
  have t3 : τ y ≠ y := t1 y (mem_adjoin_simple_self L y) ▸ hd
  obtain ⟨i, il, ei⟩ := hω.eq_pow_of_pow_eq_one (ξ := τ y / y) (by rw [div_pow, ← map_pow, show τ (y ^ p) = y ^ p from τ.commutes ⟨_, ypL⟩, div_self (pow_ne_zero _ y0)])
  rw [eq_div_iff y0] at ei
  obtain ⟨k, -, ek⟩ := (hω.pow_of_coprime i (Nat.coprime_of_lt_prime (fun c => t3 (by simp [← ei, c])) il hp.out).symm).eq_pow_of_pow_eq_one hω.1
  have hσ : (τ ^ k) y = algebraMap _ T.KK ζ * y := ek ▸ pow_apply_eq_algebraMap_pow_mul₂ τ (c := ⟨_, pow_mem (L.algebraMap_mem ζ) i⟩) ei.symm k
  have hi := et_iso τ t2 k
  generalize τ ^ k = σ at hσ hi
  have hD : ∀ a, D (σ a) = σ (D a) := fun a => by
    have f : ∀ m : L, σ m = m := σ.commutes
    have key : ∀ P : L[X], D (σ (aeval a P)) - σ (D (aeval a P)) = σ (aeval a (derivative P)) * (D (σ a) - σ (D a)) := fun P => by
      induction P using Polynomial.induction_on with
      | C m => simp [IntermediateField.algebraMap_apply, f, f ⟨_, (g.1.2.2.2.2 _ m.2).1⟩]
      | add P R h1 h2 => simp only [map_add]; linear_combination h1 + h2
      | monomial n m ih =>
        rw [pow_succ, ← mul_assoc]
        generalize C m * X ^ n = P at ih
        simp only [derivative_mul, derivative_X, map_mul, map_add, aeval_X, mul_one, Derivation.leibniz, smul_eq_mul]
        linear_combination (σ a) * ih
    have h := key (minpoly _ a)
    rw [minpoly.aeval] at h
    simp only [map_zero, sub_self] at h
    exact sub_eq_zero.1 ((mul_eq_zero.1 h.symm).resolve_left ((_root_.map_ne_zero _).2
      ((Algebra.IsSeparable.isSeparable L a).aeval_derivative_ne_zero (minpoly.aeval _ a))))
  refine a4_core hv hc σ hi hζ hG vG hy' hσ hD dx g (et p T.KK v D L Y.odd hv hc x ζ G y σ g.1 hζ hG vG hy (by rw [hσ, Algebra.smul_def]) hi)
    (fun t h => by simpa [dx] using (((s0 p T.KK v D L Y.odd hv hc x g.1).2 t h.1).2.1 h.2.1).1 h) fun W w => ?_
  obtain ⟨A, s, φ, eA, u, eφ, d1, d2, d3⟩ := ds W w
  obtain ⟨f, fL, G', hG', e⟩ := (a1 W w).1
  have mA : ∀ a, a ∈ A ↔ a ∈ ModelLocalRing L x W := fun a => by rw [← eA]; rfl
  obtain ⟨vs, dv⟩ := exists_pow_mul_mem_of_gauss_norm hv (A := A) (fun a ha aW => by simpa only [mA] using g.2.2 W w a ha aW) s u.1 φ eφ fun a => (d1 a).2.1
  obtain ⟨V, z1, z2⟩ := d2 0 (by simp)
  obtain ⟨b, -, -, hb⟩ := (d3 V 0 z1 z2).2 ⟨G', (mA _).2 hG'⟩
  obtain ⟨c, cW, -, hb⟩ := (mA _).1 hb
  have hb := (W.valuation_le_one_iff _).2 (a4_W cW w.2.2.1 hb).2
  have s0 : s.1 ≠ 0 := fun d => by simp [d] at vs
  rw [map_zero, sub_zero, map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 s0)] at hb
  have f0 : f ≠ 0 := fun h => pow_ne_zero p y0 (by rw [e, h, zero_pow hp.out.ne_zero, zero_mul])
  exact ⟨s, u, vs, a4_loc hv hc σ hi w (y := y / f) g.1.1.1 hζ ypL (div_mem (mem_adjoin_simple_self L y) (L⟮y⟯.algebraMap_mem ⟨f, fL⟩))
    (by rw [map_div₀, hσ, show σ f = f from σ.commutes ⟨f, fL⟩, mul_div_assoc]) hG'
    (by rw [div_pow, e, mul_div_cancel_left₀ _ (pow_ne_zero _ f0)]; simp [Algebra.smul_def]) (hb.trans_lt u.2.1) u (g.2.2 W w) dv⟩
end ProPGrothendieck.CurveTowers.G
