import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SenTheory.Lemmas.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SenTheory.Lemmas.Part05

noncomputable section
namespace ProPGrothendieck.SO.G
open Polynomial IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.T.K ProPGrothendieck.CurveTowers.C Filter
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {s : F}
theorem d0_tr (hG : ∀ c : Qb p, v (s - algebraMap _ _ c) = max 1 ‖c‖) : Transcendental (Qb p) s := fun h => by
  obtain ⟨c, e⟩ := minpoly.mem_range_of_degree_eq_one _ s (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible h.isIntegral))
  have := (hG c).ge
  simp [e, not_le.2 one_pos] at this
theorem d0_ind (P : (Qb p)⟮s⟯ → Prop) (c : ∀ c, P (algebraMap (Qb p) _ c)) (l : ∀ c, P (AdjoinSimple.gen _ s - algebraMap (Qb p) _ c)) (m : ∀ a b, P a → P b → P (a * b)) (i : ∀ a, P a → P a⁻¹) (a) : P a :=
  (CurveTowers.U.adjoin_simple_induction_linear_factors₂ (fun a => ∃ m, P ⟨a, m⟩) (fun x => ⟨_, c x⟩) (fun x => ⟨_, l x⟩) (fun _ _ a b => ⟨_, m _ _ a.2 b.2⟩) (fun _ a => ⟨_, i _ a.2⟩) a.2).2
section
variable {E : Type} [Field E] [Algebra (Qb p) E] {w : AbsoluteValue E ℝ} {j : integralSeriesOverFiniteExtensions p →+* E} (na : IsNonarchimedean w) (e1 : ∀ a, w (j a) = integralSeriesGaussNorm p a) (e2 : ∀ c, algebraMap _ E c.1 = j (d0C p c))
  (e3 : ∀ c, w (algebraMap (Qb p) E c) = ‖c‖) (hc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) (hG : ∀ c : Qb p, v (s - algebraMap _ _ c) = max 1 ‖c‖)
include na e1 e2 e3 hc hG
theorem d0_ps : ∃ ψ : {c : Qb p // ‖c‖ ≤ 1} → (Qb p)⟮s⟯ →ₐ[Qb p] E, (∀ c, ψ c (AdjoinSimple.gen _ s) = j (distinguishedSeries p) + algebraMap _ _ c.1 ∧ ∀ a, w (ψ c a) = v a) ∧ ∀ a : (Qb p)⟮s⟯, v a ≤ 1 → ∀ᶠ c in cofiniteClassFilter p, ψ c a ∈ j.range := by
  have n1 (c : Qb p) (o : ‖c‖ ≤ 1) : w (j (distinguishedSeries p) + algebraMap _ _ c) = 1 := by
    rw [e2 ⟨c, o⟩, ← map_add, e1]
    exact le_antisymm (integralSeriesGaussNorm_le_one _) (le_trans (show 1 ≤ ‖PowerSeries.coeff 1 (PowerSeries.X + PowerSeries.C c)‖ by simp) (norm_coeff_le_integralSeriesGaussNorm (distinguishedSeries p + d0C p ⟨c, o⟩) 1))
  have g (c : {c : Qb p // ‖c‖ ≤ 1}) (d : Qb p) : w (j (distinguishedSeries p) + algebraMap _ _ c.1 - algebraMap _ _ d) = max 1 ‖d‖ := by
    rcases le_or_gt ‖d‖ 1 with o | o
    · rw [add_sub_assoc, ← map_sub, n1 _ (abv_sub_le_of_le_of_le isNonarchimedean_padicAlgClosure c.2 o), max_eq_left o]
    · rw [max_eq_right o.le, w.map_sub, ← e3]
      exact abv_eq_of_abv_sub_lt₂ na (by rwa [sub_sub_cancel_left, w.map_neg, n1 _ c.2, e3])
  obtain ⟨ψ, k⟩ : ∃ ψ : {c : Qb p // ‖c‖ ≤ 1} → (Qb p)⟮s⟯ →ₐ[Qb p] E, ∀ c, ψ c (AdjoinSimple.gen _ s) = j (distinguishedSeries p) + algebraMap _ _ c.1 :=
    ⟨fun c => (val _).comp ((RatFunc.algEquivOfTranscendental s (d0_tr hG)).symm.trans (RatFunc.algEquivOfTranscendental _ (d0_tr (g c)))).toAlgHom, fun c => by simp⟩
  have iso c : ∀ a, w (ψ c a) = v a := d0_ind _ (fun d => by rw [AlgHom.commutes, e3]; exact (hc d).symm) (fun d => by rw [map_sub, k, AlgHom.commutes, g]; exact (hG d).symm)
    (fun a b x y => by simp [x, y]) fun a x => by simp [x]
  refine ⟨ψ, fun c => ⟨k c, iso c⟩, fun a o => (d0_ind (fun a => ∀ᶠ c in cofiniteClassFilter p, ∃ (e : Qb p) (u : (integralSeriesOverFiniteExtensions p)ˣ), ψ c a = algebraMap _ _ e * j u) (fun d => .of_forall fun c => ⟨d, 1, by simp⟩)
    (fun d => (d0_ev d).mono fun c l => ?_) (fun a b x y => (x.and y).mono fun c ⟨⟨e, u, x⟩, e', u', y⟩ => ⟨e * e', u * u', by simp only [map_mul, x, y, Units.val_mul]; ring⟩)
    (fun a x => x.mono fun c ⟨e, u, x⟩ => ⟨e⁻¹, u⁻¹, by simp [x, mul_comm]⟩) a).mono fun c ⟨e, u, x⟩ => ?_⟩
  · have z := norm_pos_iff.1 (one_pos.trans_le l)
    let b : integralElementsSubring₂ (isNonarchimedean_padicAlgClosure (p := p)) := ⟨(c.1 - d)⁻¹, (norm_inv _).trans_le (inv_le_one_of_one_le₀ l)⟩
    refine ⟨c.1 - d, (isUnit_of_norm_seriesEvaluation_eq_one (a := 1 + d0C p b * distinguishedSeries p) (by simp [seriesEvaluation_distinguishedSeries])).unit, ?_⟩
    rw [IsUnit.unit_spec, map_add, map_mul, ← e2, map_one, mul_add, ← mul_assoc, ← map_mul, mul_inv_cancel₀ z, map_sub (ψ c), k, AlgHom.commutes, map_sub, map_one]
    ring
  · have := iso c a
    rw [x, map_mul, e3, e1, (integralSeriesGaussNorm_le_one _).antisymm ((norm_coeff_zero_of_integralSeries_isUnit u.isUnit).ge.trans (norm_coeff_le_integralSeriesGaussNorm _ 0)), mul_one] at this
    exact ⟨d0C p ⟨e, this.trans_le o⟩ * u, by rw [map_mul, ← e2, x]⟩
end
attribute [-simp] adjoin_toSubfield in
theorem d0_em {hv : IsNonarchimedean v} (hc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) (hG : ∀ c : Qb p, v (s - algebraMap _ _ c) = max 1 ‖c‖) {z : abvIntegerSubring hv} {f : (subfieldValuationIntegers hv (Qb p)⟮s⟯.toSubfield)[X]}
    (mo : f.Monic) (fm : f.map (d0j hv _) = minpoly (Qb p)⟮s⟯ z.1) (f0 : aeval z f = 0) (f1 : ¬ v (aeval z (derivative f)).1 < 1) (pd : ∀ a ∈ (Qb p)⟮s⟯⟮z.1⟯, slD (Qb p)⟮s⟯.toSubfield z a)
    {T : Set F} (fT : T.Finite) (hT : ∀ a ∈ T, a ∈ (Qb p)⟮s⟯⟮z.1⟯ ∧ v a ≤ 1) : ∃ c : Qb p, ‖c‖ ≤ 1 ∧ ∃ A : Subring F, CurveTowers.T.B.HasIsometricExpansion v ((Qb p)⟮s⟯⟮z.1⟯.restrictScalars (Qb p)) A (s - algebraMap _ _ c) ∧ T ⊆ A := by
  obtain ⟨E, _, _, w, j, na, ji, e1, e2, e3⟩ := d0_E p
  obtain ⟨ψ, k, gd⟩ := d0_ps na e1 e2 e3 hc hG
  obtain ⟨Q, h, q1, q2, q3, q4, q5⟩ := d0_qr f0 f1
  let π c := (ψ c : (Qb p)⟮s⟯ →+* E).comp (d0j hv (Qb p)⟮s⟯)
  have wπ c a : w (π c a) = v a.1 := (k c).2 _
  have c1 a : NormedField.toAbsoluteValue _ (seriesEvaluation p a) ≤ 1 := (d0_cl a).trans (integralSeriesGaussNorm_le_one a)
  have G (g : (subfieldValuationIntegers hv (Qb p)⟮s⟯.toSubfield)[X]) : ∀ᶠ c in cofiniteClassFilter p, ∃ g' : (integralSeriesOverFiniteExtensions p)[X], g'.map j = g.map (π c) := ((eventually_all_finset g.support).2 fun i _ => gd (d0j hv (Qb p)⟮s⟯ (g.coeff i)) (g.coeff i).1.2).mono fun c o =>
    (lifts_iff_coeff_lifts _).2 fun i => by
      rw [coeff_map]
      by_cases m : i ∈ g.support
      exacts [o i m, ⟨0, by simp [notMem_support_iff.1 m]⟩]
  have sm {c g g'} (e : Polynomial.map j g' = Polynomial.map (π c) g) (o : ∀ i, v (g.coeff i).1 < 1) i : NormedField.toAbsoluteValue _ (seriesEvaluation p (g'.coeff i)) < 1 :=
    (d0_cl _).trans_lt (by rw [← e1, ← coeff_map, e, coeff_map, wπ]; exact o i)
  have U (g : (subfieldValuationIntegers hv (Qb p)⟮s⟯.toSubfield)[X]) (o : v (aeval z g).1 = 1) : ∀ᶠ c in cofiniteClassFilter p, ∃ g' : (integralSeriesOverFiniteExtensions p)[X], g'.map j = g.map (π c) ∧ ∀ Q' : (integralSeriesOverFiniteExtensions p)[X], Q'.map j = Q.map (π c) →
      ∀ y, ‖y‖ ≤ 1 → ‖Q'.eval₂ (seriesEvaluation p) y‖ < 1 → ‖g'.eval₂ (seriesEvaluation p) y‖ = 1 := by
    obtain ⟨α, β, e⟩ := q5 g o
    exact ((G g).and ((G α).and (G β))).mono fun c ⟨⟨g', a⟩, ⟨α', b⟩, β', d⟩ => ⟨g', a, fun Q' q y y1 => abs_eval_eq_one_of_bezout_mod_maximal isNonarchimedean_padicAlgClosure c1 y1 (α := α') (β := β') (sm (c := c) (by simp [a, b, d, q]) e)⟩
  choose! a₁ a₂ a₃ a₄ a₅ a₆ a₇ using pd
  have va a (m : a ∈ (Qb p)⟮s⟯⟮z.1⟯) : v a = v (a₁ a) := by simpa [a₅ a m, a₆ a m] using congrArg v (a₇ a m)
  obtain ⟨c, ⟨Q', hQ⟩, ⟨f', hf⟩, ⟨h', hh, uh⟩, ⟨d', hd, ud⟩, cT⟩ := ((G Q).and ((G f).and ((U h q4).and ((U _ ((aeval z _).2.eq_of_not_lt f1)).and ((eventually_all_finite fT).2 fun a m =>
    (Eventually.of_forall fun _ => (hT a m).1).mp (((gd ⟨_, a₂ a (hT a m).1⟩ ((va a (hT a m).1).ge.trans (hT a m).2)).and ((G (a₃ a)).and (U _ (a₆ a (hT a m).1)))).mono fun c o n =>
      (⟨n, o⟩ : ∃ n, ψ c ⟨_, a₂ a n⟩ ∈ j.range ∧ _))))))).exists
  obtain rfl : d' = derivative f' := map_injective j ji (by rw [hd, ← derivative_map, ← derivative_map, hf])
  have mQ := monic_of_injective ji (hQ ▸ q1.map _)
  have mf := monic_of_injective ji (hf ▸ mo.map _)
  obtain ⟨y₀, r₀⟩ := IsAlgClosed.exists_root (Q'.map (seriesEvaluation p)) (by
    rw [mQ.degree_map, ← mQ.degree_map j, hQ, q1.degree_map]; exact fun o => q2 (natDegree_eq_zero_iff_degree_le_zero.2 o.le))
  rw [IsRoot, eval_map] at r₀
  have y0 := abs_le_one_of_monic_root isNonarchimedean_padicAlgClosure c1 mQ r₀
  obtain ⟨y, r, ny⟩ := exists_root_norm_sub_lt_one_of_monic (mf.map (seriesEvaluation p)) (y := y₀) (by
    have := d0_lt isNonarchimedean_padicAlgClosure y0 (sm (c := c) (g' := f' - Q' * h') (by simp [hf, hQ, hh]) q3)
    rwa [eval₂_sub, eval₂_mul, r₀, zero_mul, sub_zero, ← eval_map] at this)
  have y1 : ‖y‖ ≤ 1 := et_int isNonarchimedean_padicAlgClosure ny y0
  have qy : ‖Q'.eval₂ (seriesEvaluation p) y‖ < 1 := by
    have := d0_nr isNonarchimedean_padicAlgClosure c1 y0 ny Q'
    rwa [r₀, zero_sub, AbsoluteValue.map_neg] at this
  obtain ⟨Y, rY, rfl⟩ := hensel_exists_series_root_of_simple_root mf y1 ((eval_map _ _).symm.trans r) (ud _ hQ y y1 qy)
  have ev {g g'} (e : Polynomial.map j g' = Polynomial.map (π c) g) : g.eval₂ (π c) (j Y) = j (g'.eval Y) := by rw [← eval_map, ← e, eval_map, eval₂_at_apply]
  have un {g' : (integralSeriesOverFiniteExtensions p)[X]} (e : ‖g'.eval₂ (seriesEvaluation p) (seriesEvaluation p Y)‖ = 1) : IsUnit (g'.eval Y) := isUnit_of_norm_seriesEvaluation_eq_one (by rwa [eval₂_at_apply] at e)
  let _ : Algebra (Qb p)⟮s⟯ E := (ψ c : (Qb p)⟮s⟯ →+* E).toAlgebra
  have iz : IsIntegral (Qb p)⟮s⟯ z.1 := ⟨_, mo.map (d0j hv (Qb p)⟮s⟯), by rw [← aeval_def, d0_ae, f0]; rfl⟩
  have ae g : aeval (j Y) (Polynomial.map (d0j hv (Qb p)⟮s⟯) g) = g.eval₂ (π c) (j Y) := eval₂_map ..
  obtain ⟨θ, hθ⟩ : ∃ θ : (Qb p)⟮s⟯⟮z.1⟯ →ₐ[(Qb p)⟮s⟯] E, θ (AdjoinSimple.gen (Qb p)⟮s⟯ z.1) = j Y :=
    ⟨_, algHomAdjoinIntegralEquiv_symm_apply_gen (Qb p)⟮s⟯ iz ⟨_, mem_aroots.2 ⟨minpoly.ne_zero iz, by rw [← fm, ae, ev hf, rY, map_zero]⟩⟩⟩
  obtain ⟨ε, ε1, ε2⟩ : ∃ ε : (subfieldValuationIntegers hv (Qb p)⟮s⟯.toSubfield)[X] → (Qb p)⟮s⟯⟮z.1⟯, (∀ g, (ε g).1 = (aeval z g).1) ∧ ∀ g, θ (ε g) = g.eval₂ (π c) (j Y) :=
    ⟨fun g => aeval (AdjoinSimple.gen (Qb p)⟮s⟯ z.1) (g.map (d0j hv (Qb p)⟮s⟯)), fun g => (aeval_algHom_apply (val _) _ _).symm.trans (d0_ae hv (Qb p)⟮s⟯ z g), fun g => by rw [← aeval_algHom_apply, hθ, ae]⟩
  have Y1 : w (j Y) ≤ 1 := (e1 Y).trans_le (integralSeriesGaussNorm_le_one Y)
  have wQ := d0_lt na (π := π c) Y1 fun i => (wπ c _).trans_lt (q3 i)
  rw [eval₂_sub, eval₂_mul, ev hf, rY, map_zero, zero_sub, w.map_neg, map_mul, ev hh, e1, (integralSeriesGaussNorm_le_one _).antisymm ((norm_coeff_zero_of_integralSeries_isUnit (un (uh _ hQ _ y1 qy))).ge.trans (norm_coeff_le_integralSeriesGaussNorm _ 0)), mul_one] at wQ
  have w1 g (o : v (aeval z g).1 = 1) : w (θ (ε g)) = 1 := by
    obtain ⟨α, β, e⟩ := q5 g o
    exact ε2 g ▸ abs_eval_eq_one_of_bezout_mod_maximal na (fun a => (wπ c a).trans_le a.1.2) Y1 (fun i => (wπ c _).trans_lt (e i)) wQ
  have rp a (m : a ∈ (Qb p)⟮s⟯⟮z.1⟯) : θ ⟨a, m⟩ = ψ c ⟨_, a₂ a m⟩ * θ (ε (a₃ a)) / θ (ε (a₄ a)) := by
    rw [show ψ c _ = θ (algebraMap (Qb p)⟮s⟯ _ ⟨_, a₂ a m⟩) from (θ.commutes _).symm, ← map_mul, ← map_div₀]
    exact congrArg θ (Subtype.ext ((a₇ a m).trans (by rw [← ε1, ← ε1]; rfl)))
  have iso a (m : a ∈ (Qb p)⟮s⟯⟮z.1⟯) : w (θ ⟨a, m⟩) = v a := by rw [rp, map_div₀, map_mul, w1 _ (a₅ a m), w1 _ (a₆ a m), (k c).2, va a m, mul_one, div_one]
  let A := (j.range.comap (θ : (Qb p)⟮s⟯⟮z.1⟯ →+* E)).map ((Qb p)⟮s⟯⟮z.1⟯.val : (Qb p)⟮s⟯⟮z.1⟯ →+* F)
  have mA : ∀ a ∈ A, a ∈ (Qb p)⟮s⟯⟮z.1⟯ := fun _ ⟨b, _, e⟩ => e ▸ b.2
  obtain ⟨g, hg⟩ := CurveTowers.T.B.h1_hom ((θ : (Qb p)⟮s⟯⟮z.1⟯ →+* E).comp (A.subtype.codRestrict (Qb p)⟮s⟯⟮z.1⟯ fun a => mA _ a.2)) _ ji fun ⟨_, b, m, rfl⟩ => m
  have ng a : integralSeriesGaussNorm p (g a) = v a := (e1 _).symm.trans ((congrArg w (hg a)).trans (iso _ (mA _ a.2)))
  have θc (d : Qb p) (o : ‖d‖ ≤ 1) : θ (algebraMap (Qb p)⟮s⟯ _ (algebraMap _ (Qb p)⟮s⟯ d)) = j (d0C p ⟨d, o⟩) := (θ.commutes _).trans (((ψ c).commutes d).trans (e2 ⟨d, o⟩))
  have θs : θ (algebraMap (Qb p)⟮s⟯ _ (AdjoinSimple.gen _ s - algebraMap _ (Qb p)⟮s⟯ c.1)) = j (distinguishedSeries p) := (θ.commutes _).trans ((map_sub (ψ c) _ _).trans (by rw [(k c).1, AlgHom.commutes, add_sub_cancel_right]))
  have ac (d : Qb p) (o : ‖d‖ ≤ 1) : algebraMap _ F d ∈ A := ⟨_, ⟨_, (θc d o).symm⟩, rfl⟩
  have ms : s - algebraMap _ _ c.1 ∈ A := ⟨_, ⟨_, θs.symm⟩, rfl⟩
  refine ⟨c, c.2, A, ⟨mA, ac, fun a m => ?_, ms, (integralSeriesOverFiniteExtensions p).subtype.comp g, (congrArg Subtype.val (ji ((hg ⟨_, ms⟩).trans θs)) :), fun a => ⟨fun d e => ?_, ?_, ?_⟩⟩, fun a m => ?_⟩
  · have cl (d : Qb p) : algebraMap _ F d ∈ Subfield.closure (A : Set F) := by
      rcases le_total ‖d‖ 1 with o | o
      · exact Subfield.subset_closure (ac d o)
      · simpa using inv_mem (Subfield.subset_closure (ac d⁻¹ ((norm_inv d).trans_le (inv_le_one_of_one_le₀ o))))
    have : a ∈ Subfield.closure (A : Set F) := by
      replace m : a ∈ (Qb p)⟮s⟯⟮z.1⟯ := m
      induction m using adjoin_induction with
      | mem _ o => exact Subfield.subset_closure ⟨AdjoinSimple.gen (Qb p)⟮s⟯ z.1, ⟨Y, hθ.symm⟩, o.symm⟩
      | algebraMap b => exact CurveTowers.U.adjoin_simple_induction_linear_factors₂ (· ∈ Subfield.closure (A : Set F)) cl (fun d => by simpa using sub_mem (add_mem (Subfield.subset_closure ms) (cl c)) (cl d)) (fun _ _ => mul_mem) (fun _ => inv_mem) b.2
      | add _ _ _ _ a b => exact add_mem a b
      | inv _ _ a => exact inv_mem a
      | mul _ _ _ _ a b => exact mul_mem a b
    obtain ⟨b, mb, c, mc, rfl⟩ := Subfield.mem_closure_iff.1 this
    rw [Subring.closure_eq] at mb mc
    obtain rfl | c0 := eq_or_ne c 0
    · exact ⟨1, one_mem _, one_ne_zero, by simp⟩
    · exact ⟨c, mc, c0, by rwa [div_mul_cancel₀ _ c0]⟩
  · obtain ⟨a, m⟩ := a
    obtain rfl : a = _ := e
    exact congrArg Subtype.val (ji ((hg ⟨_, m⟩).trans (θc d ((hc d).symm.trans_le ((ng ⟨_, m⟩).symm.trans_le (integralSeriesGaussNorm_le_one _))))))
  · exact ⟨(exists_first_norm_coeff_eq_iSup (g a)).imp fun n e => e.1.trans (ng a), by rintro _ ⟨n, rfl⟩; exact (norm_coeff_le_integralSeriesGaussNorm (g a) n).trans_eq (ng a)⟩
  · obtain ⟨N, _, k⟩ := (g a).2.1
    exact FiniteDimensional.of_injective (inclusion (adjoin_le_iff.2 (Set.range_subset_iff.2 k))).toLinearMap (inclusion_injective (adjoin_le_iff.2 (Set.range_subset_iff.2 k)))
  · obtain ⟨n, ⟨b, b1⟩, ⟨x, b2⟩, u, b3, b4⟩ := cT a m
    obtain ⟨u', b5⟩ := un (b4 _ hQ _ y1 qy)
    exact ⟨⟨a, n⟩, ⟨b * x.eval Y * u'⁻¹.1, by
      rw [map_mul, map_mul, map_units_inv, b5, b1, ← ev b2, ← ev b3, ← ε2, ← ε2, ← div_eq_mul_inv]; exact (rp a n).symm⟩, rfl⟩
end ProPGrothendieck.SO.G
