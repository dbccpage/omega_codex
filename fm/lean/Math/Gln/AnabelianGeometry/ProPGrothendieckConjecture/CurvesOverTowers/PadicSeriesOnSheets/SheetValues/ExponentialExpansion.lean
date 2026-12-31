import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.SheetValues.PlacesOfSheet

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter Topology ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.HyperbolicCurves NormedSpace PowerSeries AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Metric
open scoped Pointwise
variable {p : ℕ} [hp : Fact p.Prime] {X : ClosedCurveField p} {A U : CurveWithCusps X} {t b b₀ : X.Ω} {B : Set (Qb p)} {z z₀ ρ π : ℂ_[p]} {a r r₀ : Qb p} {V V₀ : X.ValuationRings} {s : X.Au} (p2 : p ≠ 2)
theorem exists_localExpansion_of_not_mem_cusps (al : U.AllClassesExpandOnSheet t V r b) (c : V ∉ U.C) {e} (h : U.IsPadicClass p e) : ∃ φ, U.Lo t V r b e 0 φ := by
  obtain ⟨c', φ, lo⟩ := al.2 e h
  exact ⟨φ, (l1_z X.ep lo.2).1.2 (fun s m o => Hz_apply_eq_zero_of_mem_K h (Subgroup.mem_sInf.2 fun _ k => k.2.2 V al.1.2.2.2.1.2.1.1.1 c s m o)) ▸ lo⟩
include p2
theorem exists_localExpansion_trace_zero_derivCoeff_ne_zero (h : A.IsHyperbolic₂) (le : A.IsCoveringWithSameCusps U) (ht : Transcendental (Qb p) t) (ft : A.J ≤ X.PointwiseFixingSubgroup {t}) (nm : ∀ g ∈ A.J, U.NormalisesGroupAndCusps g) (sJ : s ∈ A.J) (s1 : s ∉ U.J) (s2 : s * s ∉ U.J) (sp : s ^ p ∈ U.J) (al : U.AllClassesExpandOnSheet (t - X.c a) V r b) (c : V ∉ U.C)
    (n : ‖z‖ ≤ ‖r‖) (z0 : z ≠ 0) : ∃ e φ, U.Lo (t - X.c a) V r b e 0 φ ∧ ∑ i ∈ Finset.range p, cj ℤ_[p] (s ^ i) e = 0 ∧ dv φ z ≠ 0 := by
  obtain ⟨B, _, _, rc, nc, -, R, L⟩ := exists_Rc_of_J_le_Fx p2 U ht (le.1.1.trans ft)
  obtain ⟨f, f1, f2⟩ := sheetValue_geo p2 h le ft rc nc sJ s1 s2
  obtain ⟨k, e, w, hz, hw⟩ := L f f1
  by_contra! no
  have gs := fun j : ℕ => l1_le ft (pow_mem sJ j)
  have cz := fun i (j : ℕ) => hom_conjAction_normalizer (class_add_smul (hz i) (hz i) (-1) |> fun _ => hz i) (nm _ (pow_mem sJ j))
  have cm : ∀ (g g' : X.Au) e, cj ℤ_[p] g (cj ℤ_[p] g' e) = cj ℤ_[p] (g * g') e := fun g g' e => funext fun u => congrArg e (by group)
  have cp : ∀ i, cj ℤ_[p] (s ^ p) (e i) = e i := fun i => by simpa using cj_inv_mul_eq_self (hz i) (inv_mem sp) (g := 1) (funext fun u => congrArg (e i) (by group))
  have N : ∀ i (j : ℕ), cj ℤ_[p] (s ^ j) (∑ l ∈ Finset.range p, cj ℤ_[p] (s ^ l) (e i)) = ∑ l ∈ Finset.range p, cj ℤ_[p] (s ^ l) (e i) := fun i j => by
    induction j with
    | zero => exact funext fun u => congrArg (∑ l ∈ Finset.range p, cj ℤ_[p] (s ^ l) (e i)) (by group)
    | succ j ih =>
      rw [pow_succ', ← cm, ih, map_sum, ← sum_range_succ_eq_sum_range_of_apply_eq (fun l => cj ℤ_[p] (s ^ l) (e i)) (n := p) ((cp i).trans (funext fun u => congrArg (e i) (by group)))]
      simp only [cm, pow_succ']
  have S := fun W w i => integralClass_sum_and_value_sum_eq p2 (W := W) (fun e h => (R e h).1) w (Finset.range p) (cz i)
  have K : ∀ i, ∀ᶠ T in 𝓝[≠] 0, ∀ W ∈ sheetPlacesAt t B z 1 T a r V b, p * cr X t 1 (fun s => zC p (e i s)) W = ∑ j ∈ Finset.range p, cr X t 1 (fun s => zC p (e i s)) ((s ^ j)⁻¹ • W) := fun i => by
    obtain ⟨z', zB⟩ := rc.2.1.eventually_cofinite_notMem.exists
    obtain ⟨W, v⟩ := (((ev_holds₂ p X p2).2 _ ht).2.1 z').1
    have u := (S W ⟨v.1, v.2.1, v.2.2 ▸ zB⟩ i).1
    have u' := class_add_smul u (hz i) (-p)
    obtain ⟨φ, lo⟩ := exists_localExpansion_of_not_mem_cusps al c u'
    have := no _ φ lo (by simp only [map_add, N, show ∀ g, cj ℤ_[p] g ((-p : ℤ_[p]) • e i) = (-p : ℤ_[p]) • cj ℤ_[p] g (e i) from fun _ => rfl, Finset.sum_add_distrib, ← Finset.smul_sum]; simp [← Nat.cast_smul_eq_nsmul ℤ_[p]])
    filter_upwards [eventually_seriesHasValueAt_rescale_derivCoeff p2 (ρ := 1) lo (R _ u').1 n z0] with T o W w
    have q := (o W w).unique (show seriesHasValueAt _ T 0 by rw [this, show mk (0 : ℕ → ℂ_[p]) = 0 from rfl, map_zero, ← map_zero C]; exact seriesHasValueAt_C 0 T)
    have y := cr_linear_combination fieldNaturality_holds p2 (mem_PP_compl_of_mem_sheetPlacesAt w) (ψ := 1) (R _ u).1 (R _ (hz i)).1 1 (-p)
    rw [(S W (mem_PP_compl_of_mem_sheetPlacesAt w) i).2, Finset.sum_congr rfl fun j _ => cr_zC_cj_eq_cr_inv_smul p2 (R _ (hz i)).1 (gs j) (mem_PP_compl_of_mem_sheetPlacesAt w)] at y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, map_neg, map_natCast] at q
    simp only [one_mul] at y
    linear_combination y - q
  have fs : ∀ W ∈ X.PP t Bᶜ, ∀ j : ℕ, (s ^ j) f ∈ W := fun W w j => by simpa using (apply_mem_smul_valuationSubring_iff (s := s ^ j)).2 (f1.2.1 _ (smul_mem_PP_of_mem_Fx_insert_Cs (inv_mem (gs j)) w))
  have y0 : p * f - ∑ j ∈ Finset.range p, (s ^ j) f = 0 := by_contra fun y0 => by
    have fin := ((ev_holds₂ p X p2).2 _ ht).2.2 _ y0
    obtain ⟨T, ⟨W, w⟩, o⟩ := ((frequently_sheetPlacesAt_nonempty al.1 n one_ne_zero (rc.2.1.union fin)).and_eventually (eventually_all.2 K)).exists
    have w' : W ∈ sheetPlacesAt t B z 1 T a r V b := ⟨w.1, fun c => w.2.1 (.inl c), w.2.2⟩
    have v := mem_PP_compl_of_mem_sheetPlacesAt w'
    have m := mul_mem (natCast_mem W p) (f1.2.1 W v)
    have m' := sum_mem fun j (_ : j ∈ Finset.range p) => fs W v j
    refine ((valuation_eq_one_iff_mem_and_ev_ne_zero v.1).1 (not_not.1 (fun c => w.2.1 (.inr c)) W ⟨v.1, v.2.1, rfl⟩)).2 ((algebraMap _ ℂ_[p]).injective ?_)
    rw [place_ev_sub v.1 m m', ← map_natCast X.c, place_ev_c_mul v.1 _ (f1.2.1 W v), place_ev_sum v.1 _ _ fun j _ => fs W v j, map_sub, map_mul, map_sum, map_natCast, map_zero, sub_eq_zero, ← coe_Qb_eq_algebraMap, ← hw W v, Finset.mul_sum]
    simp only [mul_left_comm (p : ℂ_[p]), fun i => o i W w', Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => (hw _ (smul_mem_PP_of_mem_Fx_insert_Cs (inv_mem (gs j)) v)).trans (congrArg _ (ev_inv_smul_eq_ev_apply (gs j) v.1 (fs W v j)))
  have := congrArg s (sub_eq_zero.1 y0)
  rw [map_mul, map_natCast, map_sum, Finset.sum_congr rfl fun j _ => (AlgEquiv.mul_apply s (s ^ j) f).symm.trans (by rw [← pow_succ']), sum_range_succ_eq_sum_range_of_apply_eq (fun j => (s ^ j) f) (f1.1 _ sp), ← sub_eq_zero.1 y0] at this
  exact f2 (mul_left_cancel₀ (by rw [← map_natCast X.c]; exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 hp.out.ne_zero)) this)
theorem exists_tateAlgebra_frequently_ev_eq_mul_exp_sq {e φ m} (lo : A.Lo t V₀ r₀ b₀ e 0 φ) (n0 : ‖z₀‖ ≤ ‖r₀‖) (d0 : dv φ z₀ 0 = 0) (k : dv φ z₀ 1 * ρ ^ 2 = 2 * (p ^ (m + 1) * π)) (ρ0 : ρ ≠ 0) (l1 : ‖ρ‖ ≤ ‖r₀‖) (l2 : (‖ρ‖ / ‖r₀‖) ^ 3 ≤ (p : ℝ)⁻¹ ^ (m + 1 + 1)) (π1 : ‖π‖ ≤ 1)
    (le : U.J ≤ A.J) (ke : ∀ u ∈ U.J, (p : ℤ_[p]) ^ (m + 1) ∣ e u) (sh : U.IsDiscSheet₂ (t - X.c a) V r b) (sub : PadicSimpsonCocycles.SheetPlacesOverDisc X (t - X.c a) V r b ⊆ PadicSimpsonCocycles.SheetPlacesOverDisc X t V₀ r₀ b₀) (zz : z + a = z₀) (n : ‖z‖ ≤ ‖r‖) (fB : B.Finite) :
    ∃ y, (∀ u ∈ A.J, u y = X.c (X.ζ (m + 1) ^ (e u).appr (m + 1)) * y) ∧ (∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V₀ r₀ b₀, y ∈ W ∧ X.ev W y ≠ 0) ∧ (∀ H, (∀ u ∈ A.J, u (y ^ p) = y ^ p → u H = H) → (∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V₀ r₀ b₀, H ∈ W) →
      ∃ f ∈ TateSubalgebra p, ∀ᶠ T in 𝓝[≠] 0, ∀ W ∈ sheetPlacesAt t B z ρ T a r V b, seriesHasValueAt f T (X.ev W H)) ∧ ∃ f ∈ TateSubalgebra p, ∃ᶠ T in 𝓝[≠] 0, ∃ W ∈ sheetPlacesAt t B z ρ T a r V b, ∃ x, seriesHasValueAt f T x ∧ X.ev W y = x * exp (π * T ^ 2) := by
  let i := algebraMap (Qb p) ℂ_[p]
  have q := inv_prime_lt_one_real (p := p)
  have q0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (zero_lt_one.trans one_lt_prime_real₃)
  have s0 := lo.2.1
  have R0 := norm_pos_iff.2 s0.2.2.2.1.1
  have N0 := pow_ne_zero (m + 1) hp.out.ne_zero
  obtain ⟨y, F, ey, -, hy, Fy⟩ := lo.2.2.2 (m + 1)
  rw [show (0 : ℤ_[p]).appr (m + 1) = 0 by rw [l1_ap]; simp, pow_zero, one_mul] at ey
  simp only [← map_pow] at hy
  have F1 := fun W w => l2_ne p2 (norm_ser_le_inv_of_bound lo.1 (norm_ev_le_of_mem_sheet s0 w)) (Fy W w).2
  have yW : ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V₀ r₀ b₀, y ∈ W ∧ X.ev W y ^ p ^ (m + 1) = X.ev W F ∧ X.ev W F ≠ 0 := fun W w => have m := mem_place_of_pow_mem N0 (ey ▸ (Fy W w).1)
    ⟨m, by rw [← place_ev_pow w.1.1 m, ey], fun o => by simpa [o] using (F1 W w).2.1⟩
  have y0 := fun W w => ne_zero_pow N0 ((yW W w).2.1 ▸ (yW W w).2.2)
  have nκ : ‖(p : ℂ_[p]) ^ (m + 1) * π‖ ≤ (p : ℝ)⁻¹ ^ (m + 1) := by rw [norm_mul, norm_pow, padicComplex_norm_prime₄]; exact mul_le_of_le_one_right (by positivity) π1
  have δ1 : (p : ℝ)⁻¹ ^ (m + 1) ≤ (p : ℝ)⁻¹ := pow_le_of_le_one q0.le q.le m.succ_ne_zero
  have Q := fun W (w : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V₀ r₀ b₀) T (l : ‖T‖ ≤ 1) (o : i (X.ev W t) = z₀ + ρ * T) => norm_inv_exp_mul_mul_exp_neg_sq_sub_one_le p2 R0 lo.1 n0 d0 k l1 l2 (pow_le_pow_of_le_one q0.le q.le (Nat.le_succ _)) nκ δ1 l (F := i (X.ev W F)) (o ▸ (F1 W w).1)
  have pt : ∀ {T W}, W ∈ sheetPlacesAt t B z ρ T a r V b → i (X.ev W t) = z₀ + ρ * T := fun w => by rw [← zz, add_right_comm, ← w.2.2, map_sub]; exact (sub_add_cancel _ _).symm
  have pr : (p : Qb p) * r ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 hp.out.ne_zero) sh.2.2.2.1.1
  have sm := (eventually_norm_mul_le_norm pr ρ).and ((eventually_norm_mul_le_norm (r := p) (Nat.cast_ne_zero.2 hp.out.ne_zero) 1).mono fun T o => by rwa [one_mul, norm_prime_padicAlgClosure] at o : ∀ᶠ T : ℂ_[p] in 𝓝[≠] 0, ‖T‖ ≤ (p : ℝ)⁻¹)
  have fr := (frequently_sheetPlacesAt_nonempty sh n ρ0 fB).and_eventually sm
  obtain ⟨T₀, ⟨W₀, w₀⟩, t1, t2⟩ := fr.exists
  obtain ⟨c, hc⟩ := denseRange_algebraMap_padicComplex.exists_dist_lt ρ (norm_pos_iff.2 ρ0)
  have nc : ‖c‖ = ‖ρ‖ := (norm_eq_of_algebraMap_eq rfl).trans (norm_eq_of_norm_sub_lt_ultrametric₂ (by rwa [dist_eq_norm'] at hc))
  have c0 : c ≠ 0 := norm_pos_iff.1 (nc ▸ norm_pos_iff.2 ρ0)
  obtain ⟨h0, i0⟩ := Sh_recenter s0.2.2.2.1 (sub w₀.1) c0 (nc.trans_le l1)
  have S : ∀ {W T}, i (X.ev W t) = z₀ + ρ * T → i ((X.ev W t - X.ev W₀ t) / c) = -(ρ / i c * T₀) + ρ / i c * T := fun o => by rw [map_div₀, map_sub, o, pt w₀]; ring
  have nα : ‖ρ / i c‖ = 1 := by rw [norm_div, ← norm_eq_of_algebraMap_eq rfl, nc, div_self (norm_pos_iff.2 ρ0).ne']
  have Sn : ∀ {W T}, i (X.ev W t) = z₀ + ρ * T → (‖(X.ev W t - X.ev W₀ t) / c‖ ≤ 1 ↔ ‖T‖ ≤ 1) := fun {W T} o => by
    rw [norm_eq_of_algebraMap_eq (S o), ← mul_neg, ← mul_add, norm_mul, nα, one_mul]
    exact ⟨fun h => by simpa using norm_add_le_of_norm_le_ultrametric₂ (t2.trans q.le) h, norm_add_le_of_norm_le_ultrametric₂ (by rw [norm_neg]; exact t2.trans q.le)⟩
  have wv : ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V₀ r₀ b₀, (X.c (X.ev W₀ y)⁻¹ * y) ^ p ∈ W ∧ X.ev W ((X.c (X.ev W₀ y)⁻¹ * y) ^ p) ^ p ^ m = X.ev W F / X.ev W₀ F := fun W w => have m := mul_mem (c_mem_valuationSubring w.1.1 _) (yW W w).1
    ⟨pow_mem m p, by rw [place_ev_pow w.1.1 m, ← pow_mul, ← pow_succ', place_ev_c_mul w.1.1 _ (yW W w).1, inv_mul_eq_div, div_pow, (yW W w).2.1, (yW _ (sub w₀.1)).2.1]⟩
  have w1 : X.ev W₀ ((X.c (X.ev W₀ y)⁻¹ * y) ^ p) = 1 := by
    rw [place_ev_pow w₀.1.1.1 (mul_mem (c_mem_valuationSubring w₀.1.1.1 _) (yW _ (sub w₀.1)).1), place_ev_c_mul w₀.1.1.1 _ (yW _ (sub w₀.1)).1, inv_mul_cancel₀ (y0 _ (sub w₀.1)), one_pow]
  have yn : y ≠ 0 := fun o => y0 _ (sub w₀.1) (o ▸ place_ev_zero w₀.1.1.1)
  have fy := fun u j => apply_inv_mul_pow_eq_iff_pow_eq_one ((l1_cs A).1 j) (hy u j) yn (y0 _ (sub w₀.1))
  obtain ⟨gm, b', s', i'⟩ := root_splits_covering_sheet p2 s0.1 (l1_le s0.2.1) (l1_cs A).2 h0 (pow_ne_zero m hp.out.ne_zero) (fun u j => by rw [← pow_mul, fy u j, ← pow_succ', pow_right_comm, (X.ep _).1.pow_eq_one, one_pow]) w1 fun W w => by
    obtain ⟨w, o⟩ := (i0 W).1 w
    have e : i (X.ev W t) = z₀ + ρ * ((i (X.ev W t) - z₀) / ρ) := by rw [mul_div_cancel₀ _ ρ0, add_sub_cancel]
    have u := (Q _ (sub w₀.1) _ (t2.trans q.le) (pt w₀)).2
    have := (norm_div_sub_one_le_max (u.trans_lt (δ1.trans_lt q))).trans (max_le (Q W w _ ((Sn e).1 o) e).2 u)
    rw [mul_div_mul_left _ _ (inv_ne_zero (norm_ne_zero_iff.1 ((norm_exp_eq_one_of_norm_le_inv_p p2 (norm_ser_le_inv_of_bound lo.1 n0)).trans_ne one_ne_zero))), ← map_div₀, ← map_one i, ← map_sub, ← norm_eq_of_algebraMap_eq rfl, pow_succ, ← div_eq_mul_inv, le_div_iff₀ (zero_lt_one.trans one_lt_prime_real₃)] at this
    exact ⟨(wv W w).1, .inl (by rwa [(wv W w).2, Nat.cast_pow, norm_pow, norm_prime_padicAlgClosure])⟩
  have le' := inf_le_left.trans (l1_le s0.2.1) (a := A.J ⊓ X.PointwiseFixingSubgroup {(X.c (X.ev W₀ y)⁻¹ * y) ^ p})
  have ta : ∀ H, (∀ u ∈ A.J, u (y ^ p) = y ^ p → u H = H) → (∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V₀ r₀ b₀, H ∈ W) → ∃ f ∈ TateSubalgebra p, ∀ T, ‖T‖ ≤ 1 → ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t W₀ c b', i (X.ev W t) = z₀ + ρ * T → seriesHasValueAt f T (X.ev W H) := fun H h1 h2 => by
    obtain ⟨M, hM⟩ := exists_norm_ev_le_on_sheet p2 s0.1 le' s' fun W w => h2 W ((i0 W).1 ((i' W).1 w).1).1
    obtain ⟨g, ⟨-, g1, g2⟩, -⟩ := sheetFunctionsSeriesZerosUnits_holds p X p2 _ ⟨t, b', H, W₀, c⟩ s0.1 le' gm s' (fun u j => h1 u j.1 (by
      have := mem_Fx_singleton_iff.1 j.2
      rwa [mul_pow, map_mul, map_pow, mem_Fx_Cs_iff.1 ((l1_cs A).1 j.1), mul_right_inj' (pow_ne_zero _ ((map_ne_zero _).2 (inv_ne_zero (y0 _ (sub w₀.1)))))] at this)) M hM
    obtain ⟨f, f1, f2⟩ := exists_mem_Ta_seriesHasValueAt_affine g1 nα.le (β := -(ρ / i c * T₀)) (by rw [norm_neg, norm_mul, nα, one_mul]; exact t2.trans q.le)
    exact ⟨f, f1, fun T l W w o => by have := f2 T l; rw [← S o] at this; exact (g2 W w).symm ▸ this⟩
  have ins : ∀ᶠ T in 𝓝[≠] 0, ∀ W ∈ sheetPlacesAt t B z ρ T a r V b, W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t W₀ c b' := sm.mono fun T ⟨u1, u2⟩ W w => (i' W).2 ⟨(i0 W).2 ⟨sub w.1, (Sn (pt w)).2 (u2.trans q.le)⟩, .inl (by
    obtain ⟨h1, i1⟩ := Sh_recenter sh.2.2.2.1 w₀.1 sh.2.2.2.1.1 le_rfl
    have d : ‖(X.ev W (t - X.c a) - X.ev W₀ (t - X.c a)) / r‖ ≤ (p : ℝ)⁻¹ := by
      rw [norm_div, div_le_iff₀ (norm_pos_iff.2 sh.2.2.2.1.1), (sub_const_mem_iff_and_ev_sub_const w.1.1.1).2 (mem_PP_compl_of_mem_sheetPlacesAt w).2.1, (sub_const_mem_iff_and_ev_sub_const w₀.1.1.1).2 (mem_PP_compl_of_mem_sheetPlacesAt w₀).2.1, norm_eq_of_algebraMap_eq ((map_sub _ _ _).trans (by rw [w.2.2, w₀.2.2, add_sub_add_left_eq_sub])), ← norm_prime_padicAlgClosure, ← norm_mul]
      exact ultrametric_norm_sub_le₂ u1 t1
    have := ((l1_cmp p2 sh.1 (l1_le sh.2.1) (l1_cs U).2 h1 (pow_ne_zero m hp.out.ne_zero) (fun u j => by rw [fy u (le j), l1_ap, pow_dvd_iff_toZModPow_eq_zero₂.1 (ke u j)]; simp) fun Z o => by
      have o := sub ((i1 Z).1 o).1
      rw [valuation_eq_one_iff_mem_and_ev_ne_zero o.1.1, place_ev_pow o.1.1 (wv Z o).1, (wv Z o).2]
      exact ⟨pow_mem (wv Z o).1 _, div_ne_zero (yW Z o).2.2 (yW _ (sub w₀.1)).2.2⟩).2 W ((i1 W).2 ⟨w.1, d.trans q.le⟩)).2.2.trans d
    rwa [w1, div_one, ← one_div (p : ℝ), le_div_iff₀ (zero_lt_one.trans one_lt_prime_real₃)] at this)⟩
  refine ⟨y, hy, fun W w => ⟨(yW W w).1, y0 W w⟩, fun H h1 h2 => (ta H h1 h2).imp fun f o => ⟨o.1, (ins.and sm).mono fun T u W w => o.2 T (u.2.2.trans q.le) W (u.1 W w) (pt w)⟩, ?_⟩
  obtain ⟨f, f1, f2⟩ := ta F (fun u j _ => by rw [← ey, map_pow, hy u j, mul_pow, ← map_pow, pow_right_comm, (X.ep _).1.pow_eq_one, one_pow, map_one, one_mul]) fun W w => (Fy W w).1
  have kE : ∀ T : ℂ_[p], ‖T‖ ≤ 1 → ‖-((p : ℂ_[p]) ^ (m + 1) * π) * T ^ 2‖ ≤ (p : ℝ)⁻¹ := fun T l => (mul_comm (T ^ 2) _ ▸ norm_mul_le_of_norm_le_one (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) l)).trans (by rw [norm_neg]; exact nκ.trans δ1)
  obtain ⟨g, gT, gR⟩ : ∃ g ∈ TateSubalgebra p, ∀ T, ‖T‖ ≤ 1 → ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t W₀ c b', i (X.ev W t) = z₀ + ρ * T → seriesHasValueAt g T ((exp (ser φ z₀))⁻¹ * i (X.ev W F) * exp (-(p ^ (m + 1) * π) * T ^ 2)) :=
    ⟨_, mul_mem (mul_mem ((TateSubalgebra p).algebraMap_mem _) f1) (by simpa [TateSubalgebra] using (seriesHasValueAt_expSqSeries p2 (kE 1 norm_one.le)).summable.tendsto_atTop_zero), fun T l W w o => ((seriesHasValueAt_C (exp (ser φ z₀))⁻¹ T).mul (f2 T l W w o)).mul (seriesHasValueAt_expSqSeries p2 (kE T l))⟩
  have nb : HasCoeffNormBound (g - 1) ((p : ℝ)⁻¹ ^ (m + 1 + 1)) := Nb_of_values_bounded_on_dense (sub_mem gT (one_mem _)) (dense_algebraic_points_on_line_off_finite ρ0 z₀ Set.finite_empty) (fun T ⟨_, u, _, o⟩ l x h => by
    obtain ⟨W, w, rfl⟩ := (s'.2.2.2.1 u (by
      rw [mem_closedBall_iff_norm, norm_eq_of_algebraMap_eq ((map_sub _ _ _).trans (by rw [o, pt w₀, add_sub_add_left_eq_sub, ← mul_sub])), norm_mul, nc]
      exact mul_le_of_le_one_right (norm_nonneg _) (ultrametric_norm_sub_le₂ l (t2.trans q.le)))).2.1
    rw [h.unique (show seriesHasValueAt (g - 1) T _ by rw [sub_eq_add_neg, ← map_one (C (R := ℂ_[p])), ← map_neg]; exact (gR T l W w o).add (seriesHasValueAt_C (-1) T)), ← sub_eq_add_neg]
    exact (Q W ((i0 W).1 ((i' W).1 w).1).1 T l o).1) (by positivity)
  have g1 : ‖constantCoeff g - 1‖ ≤ (p : ℝ)⁻¹ ^ (m + 1 + 1) := by simpa using nb 0
  have g2 := norm_eq_one_of_norm_sub_one_lt₂ (g1.trans_lt (pow_lt_one₀ q0.le q (by omega)))
  have g0 := norm_ne_zero_iff.1 (g2.trans_ne one_ne_zero)
  obtain ⟨κ, k1, k2⟩ := exists_mem_Ta_pow_eq p2 (mul_mem ((TateSubalgebra p).algebraMap_mem (constantCoeff g)⁻¹) gT) N0 (by simp [g0]) (by
    rw [Nat.cast_pow, norm_pow, padicComplex_norm_prime₄, ← pow_succ, ← one_mul (_ ^ _)]
    convert ((coeffNormBound_C (constantCoeff g)⁻¹).mo (N := 1) (by simp [g2])).mul (nb.add ((coeffNormBound_C (1 - constantCoeff g)).mo (by rwa [norm_sub_rev]))) using 1
    rw [map_sub, map_one, sub_add_sub_cancel, mul_sub, ← map_mul, inv_mul_cancel₀ g0, map_one]; rfl)
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq (constantCoeff g * exp (ser φ z₀)) (Nat.pos_of_ne_zero N0)
  have e0 := norm_ne_zero_iff.1 ((norm_exp_eq_one_of_norm_le_inv_p p2 (norm_ser_le_inv_of_bound lo.1 n0)).trans_ne one_ne_zero)
  have zp := (X.ep (m + 1)).1.map_of_injective i.injective
  have : NeZero (p ^ (m + 1)) := ⟨N0⟩
  obtain ⟨j, hj⟩ : ∃ j : Fin (p ^ (m + 1)), ∃ᶠ T in 𝓝[≠] 0, ∃ W ∈ sheetPlacesAt t B z ρ T a r V b, ∃ x, seriesHasValueAt κ T x ∧ X.ev W y = i (X.ζ (m + 1)) ^ j.1 * γ * x * exp (π * T ^ 2) := frequently_exists.1 ((fr.and_eventually ins).mono fun T ⟨⟨⟨W, w⟩, _, l⟩, u⟩ => by
    have x := seriesHasValueAt_ser_of_mem_Ta k1 (l.trans q.le)
    generalize ser _ T = x' at x
    have πT : ‖π * T ^ 2‖ ≤ (p : ℝ)⁻¹ := (norm_mul_le_of_norm_le_one π1).trans (by rw [norm_pow]; exact (pow_le_of_le_one (norm_nonneg _) (l.trans q.le) two_ne_zero).trans l)
    have h := (k2 ▸ x.pow _).unique ((seriesHasValueAt_C _ T).mul (gR T (l.trans q.le) W (u W w) (pt w)))
    have o : exp (π * T ^ 2) ^ p ^ (m + 1) * exp (-(p ^ (m + 1) * π) * T ^ 2) = 1 := by
      rw [padicComplex_exp_pow_eq_exp_nsmul p2 πT, ← exp_add_of_norm_le_inv_p p2 (by simpa [mul_assoc] using kE T (l.trans q.le)) (kE T (l.trans q.le))]; simp [mul_assoc]
    have F0 := (map_ne_zero i).2 (yW W (sub w.1)).2.2
    have v : (γ * x' * exp (π * T ^ 2)) ^ p ^ (m + 1) = i (X.ev W F) := by
      rw [mul_pow, mul_pow, hγ, h]
      linear_combination i (X.ev W F) * o + i (X.ev W F) * (exp (π * T ^ 2) ^ p ^ (m + 1) * exp (-(p ^ (m + 1) * π) * T ^ 2)) * (mul_inv_cancel₀ e0 + exp (ser φ z₀) * (exp (ser φ z₀))⁻¹ * mul_inv_cancel₀ g0)
    obtain ⟨j, j1, j2⟩ := zp.eq_pow_of_pow_eq_one (ξ := i (X.ev W y) / (γ * x' * exp (π * T ^ 2))) (by rw [div_pow, v, ← map_pow, (yW W (sub w.1)).2.1, div_self F0])
    exact ⟨⟨j, j1⟩, W, w, x', x, by rw [j2, mul_assoc, mul_assoc, ← mul_assoc γ, div_mul_cancel₀ _ (ne_zero_pow N0 (v ▸ F0))]; rfl⟩)
  exact ⟨_, mul_mem ((TateSubalgebra p).algebraMap_mem (i (X.ζ (m + 1)) ^ j.1 * γ)) k1, hj.mono fun T ⟨W, w, x, u, v⟩ => ⟨W, w, _, (seriesHasValueAt_C _ T).mul u, v⟩⟩
end ProPGrothendieck.CurvesOverTowers
