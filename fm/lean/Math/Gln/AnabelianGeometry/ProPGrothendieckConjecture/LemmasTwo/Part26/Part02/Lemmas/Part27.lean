import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Part01.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section11.Part08

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.B
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.W ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative ProPGrothendieck.CurveTowers.T Topology Polynomial
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} (T : BranchedGaloisCover (Qb p) Y.Q) {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {U V : Subgroup Y.Q} {s : T.KK}
theorem total_ramification_eventually {𝓕 : Filter (AbsoluteValue T.KK ℝ)} (ev : ∀ᶠ w : AbsoluteValue T.KK ℝ in 𝓕, IsNonarchimedean w ∧ ∀ c : Qb p, w (algebraMap _ _ c) = ‖c‖) (hv : IsNonarchimedean v) (hc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖)
    (hs : IsSmoothWithCoordinate v D (fx (Qb p) T.af U) s) (b : ∀ ρ > v (D s), ∀ᶠ w in 𝓕, ∃ t, IsSmoothWithCoordinate w D (fx (Qb p) T.af U) t ∧ w (D t) < ρ) (le : V ≤ U) (hV : IsOpen (V : Set Y.Q)) : (∀ a ∈ fx (Qb p) T.af V, Tendsto (· a) 𝓕 (𝓝 (v a))) → (∀ u ∈ U, ∃ d ∈ DistinguishedElements T v, u * d⁻¹ ∈ V) →
      ∃ s', IsSmoothWithCoordinate v D (fx (Qb p) T.af V) s' ∧ ∀ ρ > v (D s'), ∀ᶠ w in 𝓕, (∀ u ∈ U, ∃ d ∈ DistinguishedElements T w, u * d⁻¹ ∈ V) ∧ ∃ t, IsSmoothWithCoordinate w D (fx (Qb p) T.af V) t ∧ w (D t) < ρ := by
  refine induction_zpowers_sup_open_subgroup (fun V => (∀ a ∈ fx (Qb p) T.af V, Tendsto (· a) 𝓕 (𝓝 (v a))) → (∀ u ∈ U, ∃ d ∈ DistinguishedElements T v, u * d⁻¹ ∈ V) → ∃ s', IsSmoothWithCoordinate v D (fx (Qb p) T.af V) s' ∧ ∀ ρ > v (D s'), ∀ᶠ w in 𝓕, (∀ u ∈ U, ∃ d ∈ DistinguishedElements T w, u * d⁻¹ ∈ V) ∧ ∃ t, IsSmoothWithCoordinate w D (fx (Qb p) T.af V) t ∧ w (D t) < ρ)
    (fun _ _ => ⟨s, hs, fun ρ o => (b ρ o).mono fun w k => ⟨fun u m => ⟨1, fun a _ => by simp, by simpa⟩, k⟩⟩) (fun V _ d dU o a n c ih td on => ?_) le hV
  obtain ⟨ζ, hζ, u, u1, u2, u3⟩ := kummer_exists_primitiveRoot_eigenvector_af T o n c a
  obtain ⟨s', m, ih⟩ := ih (fun a m => td a ((tower_mem_fixedField_iff T _ _).2 fun e o => (tower_mem_fixedField_iff T _ _).1 m e (Subgroup.mem_sup_right o))) fun u k => (on u k).imp fun _ => And.imp_right fun x => Subgroup.mem_sup_right x
  have l := (norm_sub_one_pos_and_lt_one hζ).1
  have p0 : 0 < ‖(p : Qb p)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 hp.1.ne_zero)
  rcases exists_inertia_step_val_af_sub_le T hv hc o n c hζ u1 u2 u3 m with ⟨-, z, z1, z2, z3⟩ | ⟨η, z, h1, h2, h3, h4, -, h5, -⟩
  · obtain ⟨x, x1, x2⟩ := on d dU
    have := x1 z z2
    rw [← mul_inv_cancel_left d x, map_mul, RingAut.mul_apply, (tower_mem_fixedField_iff T _ _).1 z1 _ ((n _).2 (by simpa using inv_mem x2)), z3] at this
    exact this.false.elim
  have η0 := l.trans h1
  have z1 : v z = 1 := le_antisymm h3.1.2.1 (by simpa [hp.1.ne_zero] using h3.1.2.2 0 (zero_mem _))
  have d0 : v (T.af d z - z) ≠ 0 := left_ne_zero_of_mul (h5.trans_ne l.ne')
  have dz : T.af d z - z ∈ fx (Qb p) T.af V := sub_mem ((tower_mem_fixedField_iff T _ _).2 fun e k => by
    rw [← RingAut.mul_apply, ← map_mul, show e * d = d * (d⁻¹ * e * d) by group, map_mul, RingAut.mul_apply, (tower_mem_fixedField_iff T _ _).1 h3.1.1 _ ((n _).2 (by simpa [mul_assoc] using k))]) h3.1.1
  have lt : v (D s') < v (D z) := by
    rw [h4, lt_div_iff₀ p0]
    refine mul_lt_mul_of_pos_left (lt_of_le_of_lt ?_ (pow_lt_pow_left₀ h1 l.le (Nat.sub_ne_zero_of_lt hp.1.one_lt))) (v.pos m.2.2.2.1)
    simpa only [← hc, map_sub, map_one, map_natCast] using (abv_primitiveRoot_eq_one_and_abv_prime_le hv (hζ.map_of_injective (algebraMap _ T.KK).injective)).2
  refine ⟨z, h3, fun ρ k => ?_⟩
  obtain ⟨r, r1, r2⟩ := exists_between (lt_min lt (show v (D s') < ρ * ‖(p : Qb p)‖ / η ^ (p - 1) by rwa [lt_div_iff₀ (pow_pos η0 _), ← div_lt_iff₀ p0, ← h4]))
  rw [lt_min_iff, lt_div_iff₀ (pow_pos η0 _), ← div_lt_iff₀ p0] at r2
  filter_upwards [ev, ih r r1, ((td z h3.1.1).mul_const r).eventually_lt (td (D z) (h3.2.2.2.2 z h3.1.1).1) (by rw [z1, one_mul]; exact r2.1), ((((((td z h3.1.1).const_mul ‖ζ - 1‖).div (td _ dz) d0).pow (p - 1)).const_mul r).div_const ‖(p : Qb p)‖).eventually_lt_const
    (by rw [z1, mul_one, ← h5, mul_div_cancel_left₀ _ d0]; exact r2.2)] with w ⟨w1, w2⟩ ⟨w3, t, t1, t2⟩ w4 w5
  rcases exists_inertia_step_val_af_sub_le T w1 w2 o n c hζ u1 u2 u3 t1 with h | ⟨θ, t', g1, -, g3, g4, g5, -, x, x1, x2⟩
  · exact (w4.not_ge ((h.1.2.2.2.2 z h3.1.1).2.trans (mul_le_mul_of_nonneg_left t2.le (w.nonneg _)))).elim
  refine ⟨fun u k => ?_, t', g3, (g4.trans_le (div_le_div_of_nonneg_right (mul_le_mul t2.le (pow_le_pow_left₀ (l.trans g1).le ((le_div_iff₀' (w.pos (v.ne_zero_iff.1 d0))).2 (g5 z h3.1.1)) _) (pow_pos (l.trans g1) _).le
    ((w.nonneg _).trans t2.le)) p0.le)).trans_lt w5⟩
  obtain ⟨I, hI, -⟩ := K.exists_closed_inertia_subgroup T w w1 w2
  rw [← hI] at w3 x1 ⊢
  obtain ⟨e, e1, e2⟩ := w3 u k
  let S : Subgroup Y.Q := ⟨⟨⟨{x | x ∈ Subgroup.normalizer (V : Set Y.Q) ∧ ∃ e ∈ I, x * e⁻¹ ∈ V}, fun {x y} ⟨a, e, f, g⟩ ⟨a', e', f', g'⟩ => ⟨mul_mem a a', e * e', mul_mem f f', by
    convert mul_mem (show x * (y * e'⁻¹) * x⁻¹ ∈ V from (a _).1 g') g using 1; group⟩⟩, one_mem _, 1, one_mem _, by simp⟩, fun {x} ⟨a, e, f, g⟩ => ⟨inv_mem a, e⁻¹, inv_mem f, (a _).2 (by simpa using inv_mem g)⟩⟩
  obtain ⟨-, f, f1, f2⟩ := (sup_le (Subgroup.zpowers_le.2 ⟨n, x, x1, by simpa [mul_assoc] using (n _).1 x2⟩) fun y k => ⟨V.le_normalizer k, 1, one_mem _, by simpa⟩ : _ ≤ S) e2
  exact ⟨f * e, mul_mem f1 e1, by rwa [mul_inv_rev, ← mul_assoc]⟩
end
theorem aux_statement_of_prior_facts (lu : K.SmoothLayersFormModPower) (c1 : GeneralDiscFirstLemma) : RimOfRamifiedLayer := by
  rintro p hp Y T v D s - hv hc - - ζ - - W hζ - - sm dk O on
  let U : OpenSubgroup Y.Q := ⊤
  obtain ⟨⟨I, hI, -, kv⟩, -⟩ := lu p Y T v D ζ U s hv hc hζ sm
  have iv : ∀ f y, ∀ a ∈ fx (Qb p) T.af O, T.af f y = a → v y = v a := fun f y a m e => by
    obtain ⟨d, d1, d2⟩ := on f trivial
    rw [← kv d (hI.ge d1) y, ← (tower_mem_fixedField_iff T _ _).1 m _ (inv_mem d2), ← e, ← RingAut.mul_apply, ← map_mul]
    simp
  classical
  have ⟨pt, un, mA, AW, fr, sA, φ, φs, hφ, ex, st⟩ := dk
  let 𝓕 : Filter (AbsoluteValue T.KK ℝ) := (𝓝[<] (1 : ℝ)).bind fun ρ => 𝓟 {w | ∃ ϖ : Qb p, ‖ϖ‖ = ρ ∧ LiesOverCircle T W s ρ w}
  have ri : ∀ {R}, (∀ᶠ w in 𝓕, R w) → HoldsNearBoundary T W s R := fun h => (eventually_bind.1 h).mono fun ρ o ϖ w a b => o ⟨ϖ, a, b⟩
  have ws : ∀ {ϖ : Qb p} {w}, LiesOverCircle T W s ‖ϖ‖ w → w s = ‖ϖ‖ := fun c => by simpa using (c.2.1 0).2
  have e1 : ∀ᶠ w in 𝓕, ∃ ϖ : Qb p, ϖ ≠ 0 ∧ ‖ϖ‖ < 1 ∧ LiesOverCircle T W s ‖ϖ‖ w := eventually_bind.2 (mem_of_superset (Ioo_mem_nhdsLT one_pos) fun ρ o w ⟨ϖ, a, b⟩ => ⟨ϖ, norm_pos_iff.1 (a ▸ o.1), a ▸ o.2, a ▸ b⟩)
  have ts : Tendsto (· s) 𝓕 (𝓝 1) := fun S o => show ∀ᶠ w in 𝓕, w s ∈ S from eventually_bind.2 (mem_of_superset (mem_nhdsWithin_of_mem_nhds o) fun ρ m w ⟨ϖ, a, b⟩ => by subst a; exact (congrArg (· ∈ S) (ws b)).mpr m)
  clear_value 𝓕
  have ev : ∀ᶠ w : AbsoluteValue T.KK ℝ in 𝓕, IsNonarchimedean w ∧ ∀ c : Qb p, w (algebraMap _ _ c) = ‖c‖ := e1.mono fun w ⟨_, _, _, c⟩ => ⟨c.1, fun x => (c.2.1 x).1⟩
  have e2 : ∀ a : W.A, ∀ᶠ w in 𝓕, w (s * a) < 1 := fun a => e1.mono fun w ⟨_, _, l, c⟩ => (w.map_mul _ _).trans_lt ((mul_le_of_le_one_right (w.nonneg s) (c.2.2 a a.2)).trans_lt (ws c ▸ l))
  have s0 : s ≠ 0 := fun o => sm.2.2.2.1 (by rw [o, map_zero])
  have sp : ∀ a : W.A, ∃ (b : Qb p) (a' : W.A), a.1 = algebraMap _ _ b + s * a' ∧ ‖b‖ ≤ 1 ∧ φ a = PowerSeries.C b + PowerSeries.X * φ a' := fun a => by
    obtain ⟨V, z, l⟩ := ex 0 (by simp)
    obtain ⟨b, -, -, m⟩ := (st V 0 z l).2 a
    rw [map_zero, sub_zero] at m
    have e : (a - ⟨s, sA⟩ * ⟨_, m⟩ : W.A).1 = algebraMap _ _ b := by simp [mul_div_cancel₀ _ s0]
    exact ⟨b, ⟨_, m⟩, by simp [mul_div_cancel₀ _ s0], by rw [← hc, ← e]; exact ((mA _).1 (Subtype.property _)).2.1, by rw [← (hφ _).1 b e, map_sub, map_mul, φs, sub_add_cancel]⟩
  have t1 : ∀ (n : ℕ) (a : W.A), ‖PowerSeries.coeff n (φ a)‖ = 1 → Tendsto (· a.1) 𝓕 (𝓝 1) := fun n => n.strong_induction_on fun n ih a o => by
    obtain ⟨b, a', x, y, z⟩ := sp a
    rcases y.eq_or_lt with y | y
    · exact tendsto_const_nhds.congr' ((ev.and (e2 a')).mono fun w k => ((abv_eq_of_abv_sub_lt₂ k.1.1 (by rw [x, add_sub_cancel_left, k.1.2, y]; exact k.2)).trans ((k.1.2 b).trans y)).symm)
    rcases n with _ | n
    · exact (y.ne (by simpa [z] using o)).elim
    have t := ts.mul (ih n n.lt_succ_self a' (by simpa [z, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C] using o))
    rw [mul_one] at t
    exact t.congr' ((ev.and (t.eventually_const_lt y)).mono fun w k => ((abv_eq_of_abv_sub_lt₂ k.1.1 (by rw [x, add_sub_cancel_right, k.1.2, w.map_mul]; exact k.2)).trans (w.map_mul _ _)).symm)
  have t2 : ∀ a ∈ W.A, Tendsto (· a) 𝓕 (𝓝 (v a)) := fun a m => (eq_or_ne a 0).elim (fun o => by simpa [o] using tendsto_const_nhds) fun a0 => by
    obtain ⟨n, e⟩ := (hφ ⟨a, m⟩).2.1.1
    replace e : ‖PowerSeries.coeff n (φ ⟨a, m⟩)‖ = v a := e
    generalize PowerSeries.coeff n (φ ⟨a, m⟩) = c at e
    have c0 := e ▸ v.pos a0
    have y : v (c⁻¹ • a) = 1 := by rw [abv_smul_eq_norm_mul hc, norm_inv, ← e, inv_mul_cancel₀ c0.ne']
    have x := (mA _).2 ⟨SMulMemClass.smul_mem _ ((mA a).1 m).1, y.le, fun V z => Algebra.smul_def c⁻¹ a ▸ mul_mem (z.1.2 _ (isAlgebraic_algebraMap _)) (((mA a).1 m).2.2 V z)⟩
    obtain ⟨k, z⟩ := (hφ ⟨_, x⟩).2.1.1
    rw [← e, ← mul_one ‖c‖]
    exact ((t1 k _ (z.trans y)).const_mul ‖c‖).congr' (ev.mono fun w k => by simp only [← abv_smul_eq_norm_mul k.2, smul_inv_smul₀ (norm_pos_iff.1 c0)])
  have t3 : ∀ a : fx (Qb p) T.af U, Tendsto (· a.1) 𝓕 (𝓝 (v a)) := fun a => by
    obtain ⟨b, x, b0, y⟩ := (fr a a.2).1
    simpa only [← map_div₀, mul_div_cancel_right₀ _ b0, Pi.div_def] using (t2 _ y).div (t2 b x) (v.pos b0).ne'
  have t4 : ∀ a ∈ fx (Qb p) T.af O, ∀ ρ > v a, ∀ᶠ w in 𝓕, w a < ρ := fun a aO ρ l => by
    have : CompactSpace U.toSubgroup := isCompact_iff_compactSpace.1 U.isClosed.isCompact
    have hO : ∀ z, IsOpen {f | T.af.comp U.toSubgroup.subtype f z = z} := fun z => (T.lin.2 z).preimage continuous_subtype_val
    have hF : ∀ z, (∀ f, T.af.comp U.toSubgroup.subtype f z = z) → z ∈ Set.range (algebraMap (fx (Qb p) T.af U) T.KK) := fun z o => ⟨⟨z, (tower_mem_fixedField_iff T _ _).2 fun d m => o ⟨d, m⟩⟩, rfl⟩
    have := charZero_of_injective_algebraMap (algebraMap (Qb p) T.KK).injective
    have := AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois.isGalois_of_isOpen_stabiliser hO hF
    have i := Algebra.IsIntegral.isIntegral (R := fx (Qb p) T.af U) a
    have mo := minpoly.monic i
    have sl := Normal.splits (F := fx (Qb p) T.af U) inferInstance a
    have z := minpoly.aeval (fx (Qb p) T.af U) a
    have r : ∀ y ∈ (minpoly (fx (Qb p) T.af U) a).aroots T.KK, v y = v a := fun y o => (minpoly.exists_algEquiv_of_root i.isAlgebraic (mem_aroots.1 o).2).elim fun σ e =>
      (AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois.exists_group_element_eq_algEquiv hO hF (fun f m => (tower_mem_fixedField_iff T _ _).1 m.2 _ f.2) σ).elim fun f g => iv f y a aO ((g y).trans e)
    generalize minpoly (fx (Qb p) T.af U) a = P at mo sl z r
    have co : ∀ k < P.natDegree, v (P.coeff k) < ρ ^ (P.natDegree - k) := fun k o => by
      have n := sl.natDegree_eq_card_roots
      rw [natDegree_map] at n
      rw [show (P.coeff k).1 = _ from (coeff_map (p := P) (algebraMap _ T.KK) k).symm, sl.eq_prod_roots_of_monic (mo.map _), Multiset.prod_X_sub_C_coeff _ (n ▸ o.le), v.map_mul, v.map_pow, v.map_neg, v.map_one, one_pow, one_mul, ← n]
      refine (abv_multiset_sum_induction hv (R := (· ≤ v a ^ (P.natDegree - k))) (by positivity) _ (fun _ _ => le_trans) fun t m => ?_).trans_lt (pow_lt_pow_left₀ l (v.nonneg a) (Nat.sub_ne_zero_of_lt o))
      rw [map_multiset_prod, Multiset.map_congr rfl fun y x => r y (Multiset.mem_of_le (Multiset.mem_powersetCard.1 m).1 x), Multiset.map_const', Multiset.prod_replicate, (Multiset.mem_powersetCard.1 m).2]
    filter_upwards [ev, (eventually_all_finset _).2 fun k o => (t3 _).eventually_lt_const (co k (Finset.mem_range.1 o))] with w x y
    refine not_le.1 fun g => ?_
    have w0 := ((v.nonneg a).trans_lt l).trans_le g
    rw [aeval_eq_sum_range, Finset.sum_range_succ, mo.coeff_natDegree, one_smul, add_eq_zero_iff_eq_neg] at z
    refine (Finset.sum_induction _ (w · < w a ^ P.natDegree) (fun _ _ => st_lt x.1) (by simpa using pow_pos w0 _) fun k o => ?_).ne ((congrArg w z).trans ((w.map_neg _).trans (w.map_pow _ _)))
    rw [Algebra.smul_def, w.map_mul, w.map_pow, ← Nat.sub_add_cancel (Finset.mem_range.1 o).le, pow_add]
    exact mul_lt_mul_of_pos_right ((y k o).trans_le (pow_le_pow_left₀ ((v.nonneg a).trans l.le) g _)) (pow_pos w0 k)
  have td : ∀ a ∈ fx (Qb p) T.af O, Tendsto (· a) 𝓕 (𝓝 (v a)) := fun a aO => tendsto_order.2 ⟨fun ρ l => (eq_or_ne a 0).elim (fun o => .of_forall fun w => by simpa [o] using l) fun a0 => (le_or_gt ρ 0).elim (fun o => .of_forall fun w => o.trans_lt (w.pos a0)) fun o =>
    (t4 a⁻¹ (inv_mem aO) ρ⁻¹ (by rw [map_inv₀]; exact inv_strictAnti₀ o l)).mono fun w k => (inv_lt_inv₀ (w.pos a0) o).1 (by rwa [← map_inv₀]), t4 a aO⟩
  have bs : ∀ ρ > v (D s), ∀ᶠ w in 𝓕, ∃ t, IsSmoothWithCoordinate w D (fx (Qb p) T.af U) t ∧ w (D t) < ρ := fun ρ l => by
    filter_upwards [e1, ((t3 ⟨D s, (sm.2.2.2.2 s sm.1.1).1⟩).div ts one_ne_zero).eventually_lt_const (u := ρ) (by rwa [div_one])] with w ⟨ϖ, a, b, c⟩ x
    obtain ⟨⟨m1, m2, m3, -, m4⟩, -⟩ := (c1 p Y T v D ζ U s hv hc hζ sm W dk ϖ a b).2 w (ϖ⁻¹ • s) _ c (smul_inv_smul₀ a s) rfl
    have d0 : D (ϖ⁻¹ • s) ≠ 0 := by rw [D.map_smul]; exact smul_ne_zero (inv_ne_zero a) sm.2.2.2.1
    refine ⟨_, ⟨m1, m2, m3, d0, fun y o => ⟨(sm.2.2.2.2 y o).1, ?_⟩⟩, by rwa [D.map_smul, abv_smul_eq_norm_mul fun x => (c.2.1 x).1, norm_inv, ← ws c, inv_mul_eq_div]⟩
    have := (m4 y o).2
    rwa [Derivation.smul_apply, Derivation.smul_apply, smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ d0, w.map_one, mul_one, w.map_mul, map_inv₀, inv_mul_le_iff₀' (w.pos d0)] at this
  have le : O.toSubgroup ≤ U.toSubgroup := le_top
  refine ⟨?_, fun a m ρ l => ri (t4 a m ρ l), fun e ξ ξO ρ ⟨ce, ld⟩ => ?_⟩
  · obtain ⟨t, -, y⟩ := total_ramification_eventually T ev hv hc sm bs le O.isOpen td on
    exact ri ((y _ (lt_add_one _)).mono fun _ o => o.1)
  obtain ⟨K, k0, k⟩ := exists_uniform_different_bound T D le O.isOpen
  obtain ⟨s', m, -⟩ := k v s hv hc sm
  choose y hy using fun n => ((lu p Y T v D ζ O s' hv hc hζ m).2.2.2 e n ce).1
  have p1 : ‖(p : Qb p)‖ < 1 := by rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap']; exact Padic.norm_p_lt_one
  obtain ⟨n, n1, n2⟩ := (ld.and (((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) p1).mul_const (K * (v (D s) + 1))).eventually_lt_const (ld.exists.elim fun n o => (zero_mul _).trans_lt ((v.nonneg _).trans_lt (o _ (hy n)))))).exists
  obtain ⟨r, r1, r2⟩ := exists_between (max_lt (n1 _ (hy n)) n2)
  refine ⟨r, r2, ri ?_⟩
  filter_upwards [ev, bs _ (lt_add_one _), t4 _ (sub_mem (logDeriv_kummerRoot_mem_and_abv_le hζ m (hy n)).1 ξO) r (max_lt_iff.1 r1).1] with w ⟨w1, w2⟩ ⟨t, a, b⟩ c
  obtain ⟨t', a', b'⟩ := k w t w1 w2 a
  refine ⟨ce, (((lu p Y T w D ζ O t' w1 w2 hζ a').2.2.2 e n ce).2 r _ (hy n) (lt_of_le_of_lt ?_ (max_lt_iff.1 r1).2)).2.mono fun j o x i => sub_add_sub_cancel (_ : T.KK) _ ξ ▸ st_lt w1 (o x i) c⟩
  rw [w.map_mul, w.map_pow, ← map_natCast (algebraMap (Qb p) _), w2]
  exact mul_le_mul_of_nonneg_left (b'.trans (mul_le_mul_of_nonneg_left b.le k0)) (by positivity)
theorem rimOfRamifiedLayer_holds : RimOfRamifiedLayer := aux_statement_of_prior_facts K.lu_holds₂ (x_c1 CurveTowers.T.B.h0_of)
end ProPGrothendieck.MotivicMarkedExtensions.T1.B
