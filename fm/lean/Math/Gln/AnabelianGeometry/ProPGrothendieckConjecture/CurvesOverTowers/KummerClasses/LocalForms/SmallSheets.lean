import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.LocalForms.Uniqueness

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.HyperbolicCurves Metric Topology NormedSpace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Res
open scoped Pointwise
variable {p r : ℕ} [Fact p.Prime] [Fact r.Prime] {X : ClosedCurveField p} {t b b' f : X.Ω} {J : Subgroup X.Au} {V W : X.ValuationRings} {ρ ρ' : Qb p} {A A₁ : CurveWithCusps X} {η : ℕ → Qb p} {B : Set (Qb p)} {φ φ' : ℕ → ℂ_[p]} {R : ℝ} {z : ℂ_[p]}
  {e e' : X.Au → ℤ_[p]} {c c' : ℤ_[p]}
theorem class_add_smul {l l' : X.Au → ℤ_[r]} (h : A.IsPadicClass r l) (h' : A.IsPadicClass r l') (a : ℤ_[r]) : A.IsPadicClass r (l + a • l') := by
  refine ⟨fun s j g k => by simp only [Pi.add_apply, Pi.smul_apply, h.1 s j g k, h'.1 s j g k, smul_add]; abel, fun s j => by simp [h.2.1 s j, h'.2.1 s j], fun W m => ?_⟩
  obtain ⟨ε, e0, k⟩ := Metric.mem_nhds_iff.1 m
  obtain ⟨H, o, u⟩ := h.2.2 _ (ball_mem_nhds 0 e0)
  obtain ⟨H', o', u'⟩ := h'.2.2 _ (ball_mem_nhds 0 e0)
  exact ⟨_, l2_inf o o', fun s j => k (mem_ball_zero_iff.2 ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (mem_ball_zero_iff.1 (u s j.1))
    (((norm_mul _ _).trans_le (mul_le_of_le_one_left (norm_nonneg _) a.2)).trans_lt (mem_ball_zero_iff.1 (u' s j.2))))))⟩
theorem l2_h0 {M : Type} [AddCommGroup M] {F : Filter M} (h : pure 0 ≤ F) : A.IsHomExtendedByZero F 0 := ⟨by simp, by simp, fun _ m => ⟨_, (curveWithCusps_le_self A).1, fun _ _ => h m⟩⟩
theorem l2_add (hp : p ≠ 2) (h : A.Lo t V ρ b e c φ) (h' : A.Lo t V ρ b e' c' φ') (a : ℤ_[p]) : A.Lo t V ρ b (e + a • e') (c + a * c') (φ + zC p a • φ') := by
  have L {a : ℤ_[p]} := l2_lin h.1 h'.1 (norm_nonneg _) ((norm_padicInt_to_padicComplex₂ a).trans_le a.2)
  refine ⟨L.1, h.2.1, class_add_smul h.2.2.1 h'.2.2.1 a, fun m => ?_⟩
  obtain ⟨y, f, q, o, ei, u⟩ := h.2.2.2 m
  obtain ⟨y', f', q', o', ei', u'⟩ := h'.2.2.2 m
  have ⟨ht, hJ, _, sh, _⟩ := h.2.1
  have t0 : t ≠ 0 := fun z => ht (z ▸ isAlgebraic_zero)
  have E := (ex_holds₂ p ℂ_[p] hp norm_one.le).1
  have ev W (w : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b) := (place_ev_mul w.1.1 (u W w).1 (pow_mem (u' W w).1 (a.appr m))).trans (congrArg _ (place_ev_pow w.1.1 (u' W w).1 _))
  have k : (c + a * c').appr m = (c.appr m + c'.appr m * a.appr m) % p ^ m := by rw [l1_ap, ← ZMod.val_natCast, Nat.cast_add, Nat.cast_mul, natCast_appr_eq_toZModPow₂, natCast_appr_eq_toZModPow₂, natCast_appr_eq_toZModPow₂, map_add, map_mul, mul_comm]
  refine ⟨y * y' ^ a.appr m / t ^ ((c.appr m + c'.appr m * a.appr m) / p ^ m), f * f' ^ a.appr m, ?_, by rw [ev V sh.2.1, o, o']; simp, fun s j => ?_, fun W w => ⟨mul_mem (u W w).1 (pow_mem (u' W w).1 _), ?_⟩⟩
  · rw [div_pow, div_eq_iff (pow_ne_zero _ (pow_ne_zero _ t0)), mul_pow, pow_right_comm, q, q', k, mul_right_comm _ (f * _), ← pow_mul, ← pow_add, Nat.mod_add_div']; ring
  · have : X.ζ m ^ ((e + a • e') s).appr m = X.ζ m ^ ((e s).appr m + (e' s).appr m * a.appr m) := (compatibleRoot_pow_eq_pow_iff_natCast_eq X.ep m).2 (by
      rw [Nat.cast_add, Nat.cast_mul, natCast_appr_eq_toZModPow₂, natCast_appr_eq_toZModPow₂, natCast_appr_eq_toZModPow₂, natCast_appr_eq_toZModPow₂, ← map_mul, ← map_add, mul_comm]; rfl)
    rw [map_div₀, map_mul, map_pow, map_pow, ei s j, ei' s j, mem_Fx_singleton_iff.1 (hJ j), ← map_pow X.c _ (PadicInt.appr ((e + _) s) m), this, map_pow]; ring
  · have n := norm_ev_le_of_mem_sheet h.2.1 w
    have s := norm_ser_le_inv_of_bound h.1 n
    have s' := norm_ser_le_inv_of_bound h'.1 n
    have g := l2_ne hp s (u W w).2
    have g' := l2_ne hp s' (u' W w).2
    have s1 := (IsUltrametricDist.norm_nsmul_le _ (a.appr m)).trans s'
    have s2 : ‖zC p a * ser φ' (X.ev W t)‖ ≤ _ := ((norm_mul _ _).trans_le (mul_le_of_le_one_left (norm_nonneg _) ((norm_padicInt_to_padicComplex₂ a).trans_le a.2))).trans s'
    beta_reduce
    rw [← le_div_iff₀ (pow_pos (Nat.cast_pos.2 (NeZero.pos p)) _), one_div, ← inv_pow, ev W w, L.2 _ n, (E _ _ s s2).2.2 (.all _ _), PadicComplex.coe_eq, map_mul, map_pow, ← PadicComplex.coe_eq, ← PadicComplex.coe_eq,
      show ∀ x y u v : ℂ_[p], x * y - u * v = (x - u) * y + u * ((y - exp (a.appr m • ser φ' (X.ev W t))) + (exp (a.appr m • ser φ' (X.ev W t)) - v)) from fun _ _ _ _ => by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by rw [norm_mul, norm_pow, g'.2.1, one_pow, mul_one]; exact g.1) ?_)
    rw [norm_mul, g.2.2, one_mul]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (padicComplex_exp_pow_eq_exp_nsmul hp s' _ ▸ (norm_pow_sub_pow_le_of_norm_le_one g'.2.1.le g'.2.2.le _).trans g'.1) ?_)
    rw [(E _ _ s1 s2).2.1, nsmul_eq_mul, ← sub_mul, norm_mul, ← map_natCast (zC p), ← map_sub, norm_padicInt_to_padicComplex₂, norm_sub_rev, pow_succ]
    exact mul_le_mul (by simpa using (PadicInt.norm_le_pow_iff_mem_span_pow _ m).2 (PadicInt.appr_spec m a)) s' (norm_nonneg _) (by positivity)
theorem normalizes_inv {g : X.Au} (h : A.NormalisesGroupAndCusps g) : A.NormalisesGroupAndCusps g⁻¹ := ⟨fun s => by simpa [mul_assoc] using (h.1 (g⁻¹ * s * g)).symm, fun V => by simpa using (h.2 (g⁻¹ • V)).symm⟩
theorem normalizes_mul₂ {g g' : X.Au} (h : A.NormalisesGroupAndCusps g) (k : A.NormalisesGroupAndCusps g') : A.NormalisesGroupAndCusps (g * g') := ⟨fun s => by simpa [mul_assoc] using (h.1 _).trans (k.1 s), fun V => by rw [mul_smul, h.2, k.2]⟩
theorem normalizes_of_mem_group {s : X.Au} (j : s ∈ A.J) : A.NormalisesGroupAndCusps s := ⟨fun g => by rw [mul_mem_cancel_right (inv_mem j), mul_mem_cancel_left j], fun V => ⟨fun m => by simpa using (A.st _ m).2 _ (inv_mem j), fun m => (A.st _ m).2 _ j⟩⟩
theorem hom_conjAction_normalizer {M : Type} [AddCommGroup M] {F : Filter M} {l : X.Au → M} (h : A.IsHomExtendedByZero F l) {g : X.Au} (n : A.NormalisesGroupAndCusps g) : A.IsHomExtendedByZero F (cj M g l) := by
  have i s : g⁻¹ * s * g ∈ A.J ↔ s ∈ A.J := (normalizes_inv n).1 s
  refine ⟨fun s a u c => (congrArg l (by group)).trans (h.1 _ ((i s).2 a) _ ((i u).2 c)), fun s a => h.2.1 _ (mt (i s).1 a), fun W m => ?_⟩
  obtain ⟨H, ⟨o, ⟨S, fS, hS⟩, un⟩, u⟩ := h.2.2 W m
  refine ⟨H.comap (MulAut.conj g⁻¹).toMonoidHom, ⟨fun s a => (i s).1 (o a), ⟨g '' S, fS.image _, fun s a => hS _ ?_⟩, fun V v k s j q => un (g⁻¹ • V) (Pl_smul_valuationSubring v _) (mt ((normalizes_inv n).2 V).1 k) _ ((i s).2 j) (by simp [mul_smul, q])⟩, fun s a => u _ a⟩
  rw [Fx_union_eq_inf] at a ⊢
  exact ⟨mem_Fx_iff_forall_apply_eq.2 fun x m => by simp [mem_Fx_iff_forall_apply_eq.1 a.1 _ ⟨x, m, rfl⟩], Fx_Cs_normal.conj_mem _ a.2 _⟩
theorem smul_mem_places_closedBall_iff (g : X.Au) (v : IsPlaceTrivialOnConstants ℚ_[p] V) (m : t ∈ V) : g • W ∈ X.PP (g t) (closedBall (X.ev (g • V) (g t)) ‖X.res g ρ‖) ↔ W ∈ X.PP t (closedBall (X.ev V t) ‖ρ‖) := by
  refine and_congr_left' ⟨fun w => by simpa using Pl_smul_valuationSubring w g⁻¹, fun w => Pl_smul_valuationSubring w g⟩ |>.trans (and_congr_right fun w => (and_congr_left' apply_mem_smul_valuationSubring_iff).trans (and_congr_right fun k => ?_))
  rw [ev_smul_apply_eq_res_ev w g k, ev_smul_apply_eq_res_ev v g m, mem_closedBall_iff_norm, mem_closedBall_iff_norm, ← map_sub, norm_padicAbsGaloisGroup_apply, norm_padicAbsGaloisGroup_apply]
theorem smul_mem_sheet_places_iff {J : Set X.Au} (h : IsSheetOverDisc X t B J V ρ b) (g : X.Au) : g • W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X (g t) (g • V) (X.res g ρ) (g b) ↔ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b :=
  (and_congr_left' (smul_mem_places_closedBall_iff g h.2.1.1.1 h.2.1.1.2.1)).trans (and_congr_right fun w => by rw [ev_smul_apply_eq_res_ev w.1 g (s0_val h W w).1, ← map_one (X.res g), ← map_sub, norm_padicAbsGaloisGroup_apply, map_one])
theorem l2_sh {J J' : Set X.Au} (h : IsSheetOverDisc X t ∅ J V ρ b) (g : X.Au) (i : ∀ s, g⁻¹ * s * g ∈ J ↔ s ∈ J') : IsSheetOverDisc X (g t) ∅ J' (g • V) (X.res g ρ) (g b) := by
  refine ⟨(map_ne_zero _).2 h.1, (smul_mem_sheet_places_iff h g).2 h.2.1, fun s j => by simpa using congrArg g (h.2.2.1 _ ((i s).2 j)), fun z m => ⟨by simp, ?_, fun W w => ?_⟩, fun s k W w w' => (i s).1 (h.2.2.2.2 _ ?_ (g⁻¹ • W) ((smul_mem_sheet_places_iff h g).1 (by simpa)) ((smul_mem_sheet_places_iff h g).1 (by simpa [mul_smul])))⟩
  · obtain ⟨z, rfl⟩ := (X.res g).surjective z
    rw [ev_smul_apply_eq_res_ev h.2.1.1.1 g h.2.1.1.2.1, mem_closedBall_iff_norm, ← map_sub, norm_padicAbsGaloisGroup_apply, norm_padicAbsGaloisGroup_apply, ← mem_closedBall_iff_norm] at m
    obtain ⟨W, w, rfl⟩ := (h.2.2.2.1 z m).2.1
    exact ⟨_, (smul_mem_sheet_places_iff h g).2 w, ev_smul_apply_eq_res_ev w.1.1 g w.1.2.1⟩
  · obtain ⟨W, rfl⟩ := MulAction.surjective g W
    have u := (smul_mem_places_closedBall_iff g h.2.1.1.1 h.2.1.1.2.1).1 (PP_mono (Set.singleton_subset_iff.2 m) w)
    have := s0_val h W u
    rwa [apply_mem_smul_valuationSubring_iff, ev_smul_apply_eq_res_ev u.1 g this.1, ← map_one (X.res g), ← map_sub, norm_padicAbsGaloisGroup_apply, norm_padicAbsGaloisGroup_apply]
  · rw [mem_Fx_insert_iff] at k ⊢
    exact ⟨by simp [k.1], Fx_Cs_normal.conj_mem' _ k.2 _⟩
theorem sheet_smul_of_normalizes (h : A.IsDiscSheet₂ t V ρ b) {g : X.Au} (n : A.NormalisesGroupAndCusps g) : A.IsDiscSheet₂ (g t) (g • V) (X.res g ρ) (g b) := by
  have ⟨ht, hJ, v0, sh, cu⟩ := h
  have i s : g⁻¹ * s * g ∈ A.J ↔ s ∈ A.J := (normalizes_inv n).1 s
  refine ⟨fun a => (isAlgebraic_Qb_iff_mem_Cs.1 a).elim fun x e => ht (isAlgebraic_Qb_iff_mem_Cs.2 ⟨X.res g⁻¹ x, by rw [c_res_eq_apply_c, e]; simp⟩), fun s j => mem_Fx_singleton_iff.2 (by simpa using congrArg g (mem_Fx_singleton_iff.1 (hJ ((i s).2 j)))),
    by rw [ev_smul_apply_eq_res_ev sh.2.1.1.1 g sh.2.1.1.2.1, v0, map_zero], l2_sh sh g i, fun W w k => ?_⟩
  obtain ⟨W, rfl⟩ := MulAction.surjective g W
  have u := (smul_mem_sheet_places_iff sh g).1 w
  rw [ev_smul_apply_eq_res_ev u.1.1 g u.1.2.1, cu W u ((n.2 W).1 k), map_zero]
theorem l2_nat (hp : p ≠ 2) (h : A.Lo t V ρ b e c φ) {g : X.Au} (n : A.NormalisesGroupAndCusps g) : A.Lo (g t) (g • V) (X.res g ρ) (g b) ((X.χ g).1 • cj ℤ_[p] g e) c fun k => X.res g • φ k := by
  have sh := h.2.1.2.2.2.1
  refine ⟨⟨(congrArg _ h.1.1).trans (map_zero (galoisExtendCompletion _)), fun k => by rw [norm_padicAbsGalois_smul, norm_padicAbsGaloisGroup_apply]; exact h.1.2 k⟩, sheet_smul_of_normalizes h.2.1 n, zero_add ((X.χ g).1 • cj ℤ_[p] g e) ▸ class_add_smul (l2_h0 (pure_le_nhds 0)) (hom_conjAction_normalizer h.2.2.1 n) _, fun m => ?_⟩
  obtain ⟨y, f, q, o, ei, u⟩ := h.2.2.2 m
  refine ⟨g y, g f, by rw [← map_pow, q, map_mul, map_pow], by rw [ev_smul_apply_eq_res_ev sh.2.1.1.1 g (u V sh.2.1).1, o, map_one], fun s j => ?_, fun W w => ?_⟩
  · have := congrArg g (ei _ (((normalizes_inv n).1 s).2 j))
    rw [map_mul, map_pow, apply_c_zeta_eq_pow_chi, ← pow_mul, ← map_pow, (compatibleRoot_pow_eq_pow_iff_natCast_eq X.ep m (c := (((X.χ g).1 • cj ℤ_[p] g e) s).appr m)).2 (by rw [← l1_ap, Nat.cast_mul, natCast_appr_eq_toZModPow₂, natCast_appr_eq_toZModPow₂, natCast_appr_eq_toZModPow₂, ← map_mul]; rfl), map_pow] at this
    simpa using this
  · obtain ⟨W, rfl⟩ := MulAction.surjective g W
    have w := (smul_mem_sheet_places_iff sh g).1 w
    have k := norm_ev_le_of_mem_sheet h.2.1 w
    refine ⟨apply_mem_smul_valuationSubring_iff.2 (u W w).1, ?_⟩
    beta_reduce
    rw [ev_smul_apply_eq_res_ev w.1.1 g w.1.2.1, ev_smul_apply_eq_res_ev w.1.1 g (u W w).1, ← padicAbsGalois_smul_coe, ← padicAbsGalois_smul_coe, ← l2_act _ h.1 k, ← show X.res g • exp (ser φ (X.ev W t)) = exp (X.res g • ser φ (X.ev W t)) from act_exp ex_holds₂ hp norm_one.le norm_padicAbsGalois_smul _ (norm_ser_le_inv_of_bound h.1 k), ← dist_eq_norm, dist_padicAbsGalois_smul, dist_eq_norm]
    exact (u W w).2
theorem eventually_norm_ev_sub_ev_le_on_sheet (hp : p ≠ 2) (h : A.IsDiscSheet₂ t V ρ b) (fj : ∀ s ∈ A.J, s f = f) (m : f ∈ V) {ε : ℝ} (e : 0 < ε) : ∀ᶠ r in 𝓝[≠] (0 : Qb p), ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V r b, f ∈ W ∧ ‖X.ev W f - X.ev V f‖ ≤ ε := by
  have ⟨ht, hJ, v0, sh, _⟩ := h
  have le := l1_le hJ
  obtain ⟨δ, d0, hδ⟩ := Metric.mem_nhds_iff.1 (((show Set.Finite _ from eventually_cofinite_mem_of_mem_PP ht f).diff (t := {0})).isClosed.isOpen_compl.mem_nhds (x := 0) (by simp))
  obtain ⟨x, x0, x1⟩ := NormedField.exists_norm_lt (Qb p) (lt_min d0 (norm_pos_iff.2 sh.1))
  obtain ⟨s1, -⟩ := Sh_and_Sp_subset_of_norm_le sh (norm_pos_iff.1 x0) (lt_min_iff.1 x1).2.le
  have fm W (w : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V x b) : f ∈ W := by
    by_cases z : X.ev V t = X.ev W t
    · obtain ⟨s, j, rfl⟩ := exists_smul_eq_of_ev_eq ht s1 s1.2.1 w z; exact fj s j ▸ apply_mem_smul_valuationSubring_iff.2 m
    · exact by_contra fun n => hδ (closedBall_subset_ball (lt_min_iff.1 x1).1 (v0 ▸ w.1.2.2)) ⟨fun q => n (q W ⟨w.1.1, w.1.2.1, rfl⟩), fun q => z (v0.trans (Eq.symm q))⟩
  obtain ⟨M, hM⟩ := exists_norm_ev_le_on_sheet hp ht le s1 fun W w => sub_mem (fm W w) (c_mem_valuationSubring w.1.1 (X.ev V f))
  have ev W (w : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V x b) := (place_ev_sub w.1.1 (fm W w) (c_mem_valuationSubring w.1.1 (X.ev V f))).trans (congrArg _ (placeValue_const w.1.1 _))
  have sz := norm_ev_le_mul_of_ev_centre_eq_zero hp ht le (l1_cs A).2 s1 (fun s j => by rw [map_sub, fj s j, (mem_Fx_insert_Cs_iff.1 (le j)).2]) hM (by rw [ev V s1.2.1, sub_self])
  have T : Tendsto (fun r : Qb p => M * (‖r‖ / ‖x‖)) (𝓝 0) (𝓝 0) := by simpa using (tendsto_norm_zero.div_const ‖x‖).const_mul M
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (T.eventually_le_const e), nhdsWithin_le_nhds (tendsto_norm_zero.eventually_le_const x0)] with r r0 r1 r2 W w
  have k := (Sh_and_Sp_subset_of_norm_le s1 r0 r2).2 w
  refine ⟨fm W k, ev W k ▸ (sz W k).trans (le_trans (mul_le_mul_of_nonneg_left ?_ ((norm_nonneg _).trans (hM W k).2)) r1)⟩
  rw [norm_div]; exact div_le_div_of_nonneg_right (mem_closedBall_iff_norm.1 w.1.2.2) x0.le
theorem div_mem_place_of_sheets (hp : p ≠ 2) {t' : X.Ω} (h : A.IsDiscSheet₂ t V ρ b) (h' : A.IsDiscSheet₂ t' V ρ' b') : t / t' ∈ V := by
  simpa [h'.2.2.1, ← ValuationSubring.valuation_le_one_iff] using div_le_one_of_le₀ (valuation_le_valuation_sub_ev hp h'.1 (l1_le h'.2.1) (l1_cs A).2 h'.2.2.2.1.2.1.1 (fun s k e => h'.2.2.2.1.2.2.2.2 s k _ h'.2.2.2.1.2.1 (e.symm ▸ h'.2.2.2.1.2.1))
    (fun s j => mem_Fx_singleton_iff.1 (h.2.1 j)) ((ev_eq_zero_iff_valuation_lt_one h.2.2.2.1.2.1.1.1 h.2.2.2.1.2.1.1.2.1).1 h.2.2.1)) zero_le
theorem l2_par (hp : p ≠ 2) {t' : X.Ω} (h' : A.IsDiscSheet₂ t' V ρ' b') {a} (k : A.HasValueAtPlace₅ t V e a) : A.HasValueAtPlace₅ t' V e (X.ev V (t / t') * a) := by
  obtain ⟨ρ, b, φ, h, rfl⟩ := k
  obtain ⟨c, φ', k⟩ := (allClassesExpand_of_sheet hp h').2 e h.2.2.1
  obtain rfl := (l1_z X.ep k.2).1.2 ((l1_z X.ep h.2).1.1 rfl)
  refine ⟨_, _, φ', k, ?_⟩
  generalize p ^ 2 * ρ' = ρ' at k
  have ⟨ht, hJ, v0, sh, _⟩ := h.2.1
  have ⟨ht', hJ', v0', sh', cu'⟩ := k.2.1
  obtain ⟨x, ⟨a1, a2, a3⟩, x0⟩ := (((eventually_norm_ev_sub_ev_le_on_sheet hp k.2.1 (fun s j => mem_Fx_singleton_iff.1 (hJ j)) sh.2.1.1.2.1 (norm_pos_iff.2 sh.1)).and ((eventually_norm_ev_sub_ev_le_on_sheet hp k.2.1 sh.2.2.1 (s0_val sh V sh.2.1.1).1 one_half_pos).and
    (nhdsWithin_le_nhds (tendsto_norm_zero.eventually_le_const (norm_pos_iff.2 sh'.1))))).and self_mem_nhdsWithin).exists
  obtain ⟨s1, i1⟩ := Sh_and_Sp_subset_of_norm_le sh' x0 a3
  have k1 : A.Lo t' V x b' e 0 φ' := ⟨l2_bd k.1 (norm_nonneg _) a3, l2_lr' hp k.2 a3 ⟨ht', hJ', v0', s1, fun W w => cu' W (i1 w)⟩⟩
  have i : PadicSimpsonCocycles.SheetPlacesOverDisc X t' V x b' ⊆ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b := fun W w => ⟨⟨w.1.1, (a1 W w).1, mem_closedBall_iff_norm.2 (a1 W w).2⟩,
    sub_add_sub_cancel (X.ev W b) (X.ev V b) 1 ▸ (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ((a2 W w).2.trans_lt one_half_lt_one) sh.2.1.2)⟩
  obtain ⟨ψ, T, hψ⟩ := exists_ser_eq_mul_tendsto_coeff_one h.1 (norm_pos_iff.2 sh.1)
  obtain ⟨ψ', T', hψ'⟩ := exists_ser_eq_mul_tendsto_coeff_one k1.1 (norm_pos_iff.2 x0)
  have sm : ∀ᶠ r in 𝓝[≠] (0 : Qb p), ‖r‖ ≤ (p : ℝ)⁻¹ * ‖x‖ := nhdsWithin_le_nhds (tendsto_norm_zero.eventually_le_const (mul_pos (inv_pos.2 (Nat.cast_pos.2 (NeZero.pos p))) (norm_pos_iff.2 x0)))
  obtain ⟨U, hU⟩ := (sm.mono fun r l => (s1.2.2.2.1 r (by simpa [v0'] using l.trans (mul_le_of_le_one_left (norm_nonneg _) l2_q1.le))).2.1).choice
  have nb {ε} (e : 0 < ε) := (hU.and (eventually_norm_ev_sub_ev_le_on_sheet hp k.2.1 (f := t / t') (fun s j => by rw [map_div₀, mem_Fx_singleton_iff.1 (hJ j), mem_Fx_singleton_iff.1 (hJ' j)]) (div_mem_place_of_sheets hp h.2.1 k.2.1) e)).mono
    fun r ⟨u, q⟩ => q (U r) ⟨⟨u.1.1.1, u.1.1.2.1, by simp [u.2, v0']⟩, u.1.2⟩
  have C := continuous_algebraMap (Qb p) ℂ_[p]
  have Tw := (C.tendsto _).comp ((nhds_basis_closedBall.tendsto_right_iff (f := fun r => X.ev (U r) (t / t'))).2 fun ε e => (nb e).mono fun r q => mem_closedBall_iff_norm.2 q.2)
  have Tr := (C.tendsto' 0 0 (map_zero _)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  refine tendsto_nhds_unique_of_eventuallyEq (T'.comp Tr) (Tw.mul (T.comp (mul_zero (algebraMap (Qb p) ℂ_[p] _) ▸ Tw.mul Tr))) ?_
  filter_upwards [self_mem_nhdsWithin, sm, hU, nb one_pos] with r r0 l u q
  have := l2_cmp hp k1 h (.inr rfl) i u.1 (u.2.symm ▸ l)
  have d : X.ev (U r) t = X.ev (U r) (t / t') * r := by rw [(div_mem_and_ev_div u.1.1.1 (i u.1).1.2.1 u.1.1.2.1 (u.2.symm ▸ r0)).2, u.2, div_mul_cancel₀ _ r0]
  rw [hψ _ (norm_ev_le_of_mem_sheet h.2.1 (i u.1)), hψ' _ (norm_ev_le_of_mem_sheet k1.2.1 u.1), u.2, d, PadicComplex.coe_eq, PadicComplex.coe_eq, map_mul, mul_right_comm, mul_comm] at this
  exact mul_right_cancel₀ ((map_ne_zero _).2 r0) this
theorem l2_holds : L2 := fun _ _ X hp A t V _ _ _ _ _ h => ⟨fun _ _ _ _ => localForm_unique hp h, fun a _ _ _ k => l2_add hp h k a, fun _ _ _ k n s => ⟨l2_bd h.1 (norm_nonneg _) n, l2_lr hp h.2 k n s⟩, fun _ => l2_nat hp h, fun t' _ _ k => by
  have z {t ρ b} (h : A.IsDiscSheet₂ t V ρ b) : t ≠ 0 := fun z => h.1 (z ▸ isAlgebraic_zero)
  have v := k.2.2.2.1.2.1.1.1
  have e : X.ev V (t' / t) * X.ev V (t / t') = 1 := by rw [← place_ev_mul v (div_mem_place_of_sheets hp k h.2.1) (div_mem_place_of_sheets hp h.2.1 k), div_mul_div_cancel₀ (z h.2.1), div_self (z k), placeValue_one v]
  refine ⟨_, right_ne_zero_of_mul_eq_one e, fun _ a => ⟨l2_par hp k, fun q => ?_⟩⟩
  have := l2_par hp h.2.1 q
  rwa [← mul_assoc, PadicComplex.coe_eq, PadicComplex.coe_eq, ← map_mul, e, map_one, one_mul] at this⟩
end ProPGrothendieck.CurvesOverTowers
