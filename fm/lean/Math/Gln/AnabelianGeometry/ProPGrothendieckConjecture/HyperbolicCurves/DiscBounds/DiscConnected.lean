import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Charts.BoundedRationalFunctions
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.Evaluation

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField Polynomial ProPGrothendieck.SenTheoryCharts Metric IsUltrametricDist
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime]
theorem s0_pol (P : (Qb p)[X]) {z w : Qb p} (h : ∀ a ∈ P.roots, ‖z - a‖ ≤ ‖w - a‖) : ‖P.eval z‖ ≤ ‖P.eval w‖ := by
  rw [(IsAlgClosed.splits P).eq_prod_roots, eval_mul, eval_mul, norm_mul, norm_mul, eval_C, eval_C]
  refine mul_le_mul_of_nonneg_left (Multiset.prod_induction (fun f : (Qb p)[X] => ‖f.eval z‖ ≤ ‖f.eval w‖) _ (fun f g a b => ?_) (by simp) fun f u => ?_) (norm_nonneg _)
  · rw [eval_mul, eval_mul, norm_mul, norm_mul]; gcongr
  · obtain ⟨a, u', rfl⟩ := Multiset.mem_map.1 u
    simpa using h a u'
theorem s0_one {x : Qb p} (h : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  have := norm_sub_eq_max_of_norm_ne_norm (z := x - 1) (a := -1) (by simpa using h.ne)
  simpa [h.le] using this
theorem s0_m1 {x y : Qb p} (h : ‖x - 1‖ < 1) (k : ‖y - 1‖ < 1) : ‖x * y - 1‖ < 1 := by
  rw [show x * y - 1 = x * (y - 1) + (x - 1) by ring]
  exact (norm_add_le_max _ _).trans_lt (max_lt (by rwa [norm_mul, s0_one h, one_mul]) h)
theorem s0_spl {Q : (Qb p)[X]} (h : Q ≠ 0) : ∃ Q0 Q1, Q = Q0 * Q1 ∧ (∀ z, ‖z‖ = 1 → ‖Q0.eval z‖ = 1) ∧ ∀ z, ‖z‖ < 1 → Q1.eval z ≠ 0 := by
  let R : (Qb p)[X] → Prop := fun Q => ∃ Q0 Q1, Q = Q0 * Q1 ∧ (∀ z, ‖z‖ = 1 → ‖Q0.eval z‖ = 1) ∧ ∀ z, ‖z‖ < 1 → Q1.eval z ≠ 0
  have m : ∀ f g, R f → R g → R (f * g) := by
    rintro _ _ ⟨a, b, rfl, c, d⟩ ⟨a', b', rfl, c', d'⟩
    exact ⟨a * a', b * b', by ring, fun z u => by simp [c z u, c' z u], fun z u => by simp [d z u, d' z u]⟩
  rw [(IsAlgClosed.splits Q).eq_prod_roots]
  refine m _ _ ⟨1, _, (one_mul _).symm, by simp, by simp [h]⟩ (Multiset.prod_induction R _ m ⟨1, 1, by simp⟩ fun f u => ?_)
  obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 u
  rcases lt_or_ge ‖a‖ 1 with l | l
  · exact ⟨_, 1, (mul_one _).symm, fun z u => by simp [norm_sub_eq_max_of_norm_ne_norm (u.symm ▸ l.ne' : ‖z‖ ≠ ‖a‖), u, l.le], by simp⟩
  · exact ⟨1, _, (one_mul _).symm, by simp, fun z u e => by
      simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at e
      exact (e ▸ u).not_ge l⟩
variable {X : ClosedCurveField p} {t f : X.Ω} {c r : Qb p}
theorem s0_den {b : X.Ω} (hb : Transcendental (Qb p) b) (f : X.Ω) : ∃ β, ∀ W, IsPlaceTrivialOnConstants ℚ_[p] W → b ∈ W → β ∈ W ∧ (‖X.ev W b‖ = 1 → ‖X.ev W β‖ = 1) ∧ (‖X.ev W b‖ < 1 → β * f ∈ W) := by
  obtain ⟨-, n, a, -, k, e, -⟩ := exists_equation_isSizePredicate_coeff hb f
  choose P Q q _ ea using fun i => exists_monic_coprime_aeval_div hb (k i)
  have q0 : ∏ i ∈ Finset.range n, Q i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => (q i).ne_zero
  obtain ⟨Q0, Q1, e1, h0, h1⟩ := s0_spl q0
  refine ⟨aeval b Q0, fun W v m => ⟨(aeval_mem_and_ev_aeval v m _).1, fun u => (aeval_mem_and_ev_aeval v m Q0).2 ▸ h0 _ u, fun u => ?_⟩⟩
  have vl : ∀ R : (Qb p)[X], W.valuation (aeval b R) ≤ 1 := fun R => (W.valuation_le_one_iff _).2 (aeval_mem_and_ev_aeval v m R).1
  have v1 : W.valuation (aeval b Q1) = 1 := (valuation_eq_one_iff_mem_and_ev_ne_zero v).2 ⟨(aeval_mem_and_ev_aeval v m _).1, (aeval_mem_and_ev_aeval v m Q1).2 ▸ h1 _ u⟩
  have n0 : 0 < W.valuation (aeval b Q0) := by simpa [pos_iff_ne_zero] using aeval_ne_zero_of_transcendental hb (left_ne_zero_of_mul (e1 ▸ q0))
  rw [← W.valuation_le_one_iff, map_mul, ← le_inv_mul_iff₀ n0, mul_one]
  refine valuation_root_le_of_coeff_le _ e fun i l => le_trans ?_ (le_self_pow₀ ((one_le_inv₀ n0).2 (vl _)) (by omega))
  obtain ⟨R, hR⟩ := Finset.dvd_prod_of_mem Q (Finset.mem_range.2 l)
  have := vl (R * P i)
  rw [← mul_one (_⁻¹), le_inv_mul_iff₀ n0, ← mul_one (W.valuation _), ← v1, ← map_mul, ← map_mul, ← map_mul, ← e1, hR, ea, v1]
  convert this using 2
  have := aeval_ne_zero_of_transcendental hb (q i).ne_zero
  simp only [map_mul]; field_simp
theorem inv_smul_mem_places_and_eval_eq {Z : Set (Qb p)} {s : X.Au} (hs : s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) {W : X.ValuationRings} (m : W ∈ X.PP t Z) :
    s⁻¹ • W ∈ X.PP t Z ∧ X.ev (s⁻¹ • W) t = X.ev W t ∧ (f ∈ s⁻¹ • W → s f ∈ W ∧ X.ev W (s f) = X.ev (s⁻¹ • W) f) := by
  have k := smul_mem_PP_of_mem_Fx_insert_Cs (inv_mem hs) m
  refine ⟨k, (smul_mem_PP_of_mem_Fx_insert_Cs (Z := {_}) (inv_mem hs) ⟨m.1, m.2.1, rfl⟩).2.2, fun u => ?_⟩
  have e := ev_smul_apply_of_fixes_c k.1 (mem_Fx_insert_Cs_iff.1 hs).2 u
  have r := (apply_mem_smul_valuationSubring_iff (s := s)).2 u
  rw [smul_inv_smul] at e r
  exact ⟨r, e⟩
variable (hp : p ≠ 2) (ht : Transcendental (Qb p) t) (hr : r ≠ 0)
include hp ht
theorem s0_pt {Z : Set (Qb p)} {z : Qb p} (h : z ∈ Z) : ∃ W ∈ X.PP t Z, X.ev W t = z := by
  obtain ⟨W, v, m, e⟩ := (((ev_holds₂ p X hp).2 t ht).2.1 z).1
  exact ⟨W, ⟨v, m, e ▸ h⟩, e⟩
theorem s0_rat (h : f ∈ (Qb p)⟮t⟯) (y : ∀ W ∈ X.PP t (closedBall c ‖r‖), f ∈ W) : ∃ A : Set (Qb p), A.Finite ∧ ∀ W0 ∈ X.PP t (closedBall c ‖r‖),
    (∀ a ∈ A, ‖X.ev W0 t - a‖ = max ‖r‖ ‖a - c‖) → ∀ W ∈ X.PP t (closedBall c ‖r‖), ‖X.ev W f‖ ≤ ‖X.ev W0 f‖ := by
  obtain ⟨P, Q, q, co, rfl⟩ := exists_monic_coprime_aeval_div ht h
  have n := fun W (m : W ∈ X.PP t (closedBall c ‖r‖)) => denom_eval_ne_zero_of_mem_place ht m.1 m.2.1 q.ne_zero co (y W m)
  refine ⟨_, P.roots.finite_toSet, fun W0 m0 g W m => ?_⟩
  have d : ∀ z a : Qb p, z - a = z - c - (a - c) := fun z a => by ring
  rw [(value_aeval_div m.1 m.2.1 P (n W m)).2, (value_aeval_div m0.1 m0.2.1 P (n W0 m0)).2, norm_div, norm_div]
  refine div_le_div₀ (norm_nonneg _) (s0_pol P fun a u => ?_) (norm_pos_iff.2 (n W0 m0)) (s0_pol Q fun a u => ?_)
  · rw [g a u, d, sub_eq_add_neg]
    exact (norm_add_le_max _ _).trans (max_le_max (mem_closedBall_iff_norm.1 m.2.2) (norm_neg _).le)
  · have l : ‖r‖ < ‖a - c‖ := not_le.1 fun l => by
      obtain ⟨U, u1, rfl⟩ := s0_pt hp ht (mem_closedBall_iff_norm.2 l)
      exact n U u1 ((mem_roots q.ne_zero).1 u)
    have k : ∀ z ∈ closedBall c ‖r‖, ‖z - a‖ = ‖a - c‖ := fun z w => by
      have := (mem_closedBall_iff_norm.1 w).trans_lt l
      rw [d, norm_sub_eq_max_of_norm_ne_norm this.ne, max_eq_right this.le]
    rw [k _ m.2.2, k _ m0.2.2]
include hr
theorem s0_gen {ι : Type} [Finite ι] (a : ι → X.Ω) (h : ∀ i, a i ∈ (Qb p)⟮t⟯) (y : ∀ i, ∀ W ∈ X.PP t (closedBall c ‖r‖), a i ∈ W) : ∃ W0 ∈ X.PP t (closedBall c ‖r‖),
    ‖X.ev W0 t - c‖ = ‖r‖ ∧ ∀ i, ∀ W ∈ X.PP t (closedBall c ‖r‖), ‖X.ev W (a i)‖ ≤ ‖X.ev W0 (a i)‖ := by
  choose A fA hA using fun i => s0_rat hp ht (h i) (y i)
  obtain ⟨z, e, k⟩ := exists_generic_point_on_circle (Set.finite_iUnion fA) c hr
  obtain ⟨W, m, rfl⟩ := s0_pt hp ht (mem_closedBall_iff_norm.2 e.le)
  exact ⟨W, m, e, fun i => hA i W m fun b u => k b (Set.mem_iUnion.2 ⟨i, u⟩)⟩
theorem exists_norm_eval_max_on_circle (y : ∀ W ∈ X.PP t (closedBall c ‖r‖), f ∈ W) : ∃ W0 ∈ X.PP t (closedBall c ‖r‖),
    ‖X.ev W0 t - c‖ = ‖r‖ ∧ ∀ W ∈ X.PP t (closedBall c ‖r‖), ‖X.ev W f‖ ≤ ‖X.ev W0 f‖ := by
  obtain ⟨C, n, a, hC, k, e, b⟩ := exists_equation_isSizePredicate_coeff ht f
  have cj := fun W (m : W ∈ X.PP t (closedBall c ‖r‖)) s hs => (inv_smul_mem_places_and_eval_eq (f := f) (s := s) hs m).2.2 (y _ (inv_smul_mem_places_and_eval_eq (f := f) hs m).1)
  have am := fun W m => b _ 1 (isSizePredicate_mem_place W) fun s hs => (cj W m s hs).1
  obtain ⟨U, u, e1, h⟩ := s0_gen hp ht hr (fun i : Fin n => a i) (fun i => k i) fun i W m => am W m i i.2
  obtain ⟨x, hx, mx⟩ := C.exists_max_image (fun x => ‖X.ev U x‖₊) ⟨f, (hC f).2 ⟨1, one_mem _, rfl⟩⟩
  obtain ⟨s, hs, rfl⟩ := (hC x).1 hx
  refine ⟨_, (inv_smul_mem_places_and_eval_eq (f := f) hs u).1, (inv_smul_mem_places_and_eval_eq (f := f) hs u).2.1 ▸ e1, fun W m => ?_⟩
  rw [← (cj U u s hs).2]
  exact (root_mem_place_and_value_le m.1 e fun i l => ⟨am W m i l, le_trans (h ⟨i, l⟩ W m)
    (b _ _ (sz_at u.1) (fun s' hs' => ⟨(cj U u s' hs').1, mx _ ((hC _).2 ⟨s', hs', rfl⟩)⟩) i l).2⟩).2
theorem exists_place_over_disc_norm_ev_sub_one_lt (y : ∀ W ∈ X.PP t (closedBall c ‖r‖), f ∈ W ∧ (‖X.ev W f‖ < 1 ∨ ‖X.ev W f - 1‖ < 1)) {V} (v : V ∈ X.PP t (closedBall c ‖r‖)) (h : ‖X.ev V f - 1‖ < 1)
    {z} (hz : z ∈ closedBall c ‖r‖) : ∃ W ∈ X.PP t (closedBall c ‖r‖), X.ev W t = z ∧ ‖X.ev W f - 1‖ < 1 := by
  classical
  obtain ⟨C, hC, e⟩ := prod_conjugates_eq_map_minpoly ht f
  have k : ∏ x ∈ C, (1 - x) ∈ (Qb p)⟮t⟯ := by
    have := congrArg (eval 1) e
    rw [eval_one_map, eval_prod] at this
    simp only [eval_sub, eval_X, eval_C] at this
    exact this ▸ Subtype.prop _
  have cj : ∀ W ∈ X.PP t (closedBall c ‖r‖), ∀ x ∈ C, x ∈ W ∧ ∃ U ∈ X.PP t (closedBall c ‖r‖), X.ev U t = X.ev W t ∧ X.ev W x = X.ev U f := fun W m x hx => by
    obtain ⟨s, hs, rfl⟩ := (hC x).1 hx
    obtain ⟨a, b, d⟩ := inv_smul_mem_places_and_eval_eq (f := f) hs m
    exact ⟨(d (y _ a).1).1, _, a, b, (d (y _ a).1).2⟩
  have pm := fun W m => prod_mem (S := W) fun x hx => sub_mem (one_mem _) (cj W m x hx).1
  have ev : ∀ W ∈ X.PP t (closedBall c ‖r‖), X.ev W (∏ x ∈ C, (1 - x)) = ∏ x ∈ C, (1 - X.ev W x) := fun W m => by
    rw [place_ev_prod m.1 _ _ fun x hx => sub_mem (one_mem _) (cj W m x hx).1]
    exact Finset.prod_congr rfl fun x hx => by rw [place_ev_sub m.1 (one_mem _) (cj W m x hx).1, placeValue_one m.1]
  have dc : ∀ W ∈ X.PP t (closedBall c ‖r‖), ∀ x ∈ C, ‖1 - X.ev W x - 1‖ < 1 ∨ ‖X.ev W x - 1‖ < 1 := fun W m x hx => by
    obtain ⟨-, U, u, -, e⟩ := cj W m x hx
    simpa [e] using (y U u).2
  have s0 : ∀ W ∈ X.PP t (closedBall c ‖r‖), ∀ x ∈ C, ‖X.ev W x - 1‖ < 1 → ‖X.ev W (∏ x ∈ C, (1 - x))‖ < 1 := fun W m x hx l => by
    rw [ev W m, ← Finset.mul_prod_erase _ _ hx, norm_mul, norm_prod, norm_sub_rev]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) l (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun x' u =>
      (dc W m x' (Finset.mem_of_mem_erase u)).elim (fun a => (s0_one a).le) fun a => (norm_sub_rev _ _).trans_le a.le)
  have s1 : ∀ W ∈ X.PP t (closedBall c ‖r‖), (∃ x ∈ C, ‖X.ev W x - 1‖ < 1) ∨ ‖X.ev W (∏ x ∈ C, (1 - x)) - 1‖ < 1 := fun W m => or_iff_not_imp_left.2 fun n => by
    rw [ev W m]
    exact Finset.prod_induction _ (fun x : Qb p => ‖x - 1‖ < 1) (fun _ _ => s0_m1) (by simp) fun x hx => (dc W m x hx).resolve_right fun l => n ⟨x, hx, l⟩
  obtain ⟨U, u, -, g⟩ := s0_gen hp ht hr ![∏ x ∈ C, (1 - x), ∏ x ∈ C, (1 - x) - 1] (Fin.forall_fin_two.2 ⟨k, sub_mem k (one_mem _)⟩)
    (Fin.forall_fin_two.2 ⟨pm, fun W m => sub_mem (pm W m) (one_mem _)⟩)
  obtain ⟨W, m, rfl⟩ := s0_pt hp ht hz
  rcases s1 W m with ⟨x, hx, l⟩ | l
  · obtain ⟨-, W', a, b, d⟩ := cj W m x hx
    exact ⟨W', a, b, d ▸ l⟩
  rcases s1 U u with ⟨x, hx, l'⟩ | l'
  · exact absurd (s0_one l) ((g 0 W m).trans_lt (s0 U u x hx l')).ne
  · have := g 1 V v
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, place_ev_sub v.1 (pm V v) (one_mem _), place_ev_sub u.1 (pm U u) (one_mem _), placeValue_one v.1, placeValue_one u.1] at this
    exact absurd (s0_one (this.trans_lt l')) (s0 V v f ((hC f).2 ⟨1, one_mem _, rfl⟩) h).ne
end ProPGrothendieck.HyperbolicCurves
