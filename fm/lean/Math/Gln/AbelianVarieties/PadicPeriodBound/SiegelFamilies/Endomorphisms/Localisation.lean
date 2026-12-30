import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ThetaSeries.ClassicalProperties

open Matrix Filter Topology
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.B
variable {q n n' g : ℕ} [Fact q.Prime] {κ : Type} [Fintype κ] {Y : Amb q n g κ} {Y' : Amb q n' g κ}

def ub (h : ‖(1 : Y.A)‖ = 1) : Subring Y.A where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' a b := (norm_mul_le _ _).trans (mul_le_one₀ a (norm_nonneg _) b)
  one_mem' := h.le
  add_mem' a b := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
  zero_mem' := by simp
  neg_mem' a := by simpa using a
theorem nml {a b : Y.A} (h : ‖a‖ ≤ 1) : ‖a * b‖ ≤ ‖b‖ := (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) h)
theorem norm_add_lt_one_of_lt_one₅ {a b : Y.A} (h : ‖a‖ < 1) (k : ‖b‖ < 1) : ‖a + b‖ < 1 := (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h k)
theorem nq (k : ℕ) (x : Y.A) : ‖(q : Y.A) ^ k * x‖ = (q : ℝ)⁻¹ ^ k * ‖x‖ := by
  rw [← map_natCast (algebraMap ℚ_[q] Y.A), ← map_pow, ← Algebra.smul_def, norm_smul, norm_pow, Padic.norm_p]
theorem tendsto_inv_prime_pow_zero₄ : Tendsto (fun k : ℕ => (q : ℝ)⁻¹ ^ k) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : q.Prime).one_lt))
theorem cont_of {F : Amb.Hm Y Y'} (h : ∀ x, ‖F x‖ ≤ ‖x‖) : Continuous F := AddMonoidHomClass.continuous_of_bound F 1 (by simpa using h)

theorem padicInt_ringHom_ext_of_norm_le_one₂ (f f' : ℤ_[q] →+* Y.A) (h : ∀ x, ‖f x‖ ≤ 1) (h' : ∀ x, ‖f' x‖ ≤ 1) (x) : f x = f' x := by
  refine eq_of_norm_sub_le_zero (ge_of_tendsto' (by simpa using (tendsto_inv_prime_pow_zero₄ (q := q)).mul_const 2) fun k => ?_)
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (PadicInt.appr_spec k x)
  have : f x - f' x = q ^ k * (f y - f' y) := by
    rw [← sub_add_cancel x (x.appr k), ← hy]; simp only [map_add, map_mul, map_pow, map_natCast]; ring
  rw [this, nq, inv_pow]
  gcongr
  linarith [norm_sub_le (f y) (f' y), h y, h' y]

theorem inv_mem {V : Subring Y.A} (c : IsClosed (V : Set Y.A)) {w w' : Y.A} (hw : w ∈ V) (n : ‖1 - w‖ < 1) (e : w' * w = 1) : w' ∈ V := by
  refine c.mem_of_tendsto (b := atTop) (f := fun k => ∑ i ∈ Finset.range k, (1 - w) ^ i) ?_
    (.of_forall fun k => sum_mem fun i _ => pow_mem (sub_mem (one_mem _) hw) i)
  have := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one n).const_sub 1).const_mul w'
  simp only [← mul_neg_geom_sum, sub_sub_cancel, ← mul_assoc, e, one_mul, sub_zero, mul_one] at this
  exact this

section
variable (h : Y.Ok)
include h
theorem localisation_L_le_B (s) : Y.X.L ≤ Y.X.B s := fun _ hx => (h.gen s).1 ▸ Subring.le_topologicalClosure _ (Subring.subset_closure (.inl hx))
theorem uB {s i} (hi : i ∈ s) (j) : Y.X.u i j ∈ Y.X.B s := (h.gen s).1 ▸ Subring.le_topologicalClosure _ (Subring.subset_closure (.inr ⟨i, hi, j, rfl⟩))
theorem localisation_B_le_G (s) : Y.X.B s ≤ Y.X.G s := fun _ hx => (h.gen s).2 ▸ Subring.le_topologicalClosure _ (Subring.subset_closure (.inl hx))
theorem pG {s i} (hi : i ∈ s) (k) : Y.X.ph i k ∈ Y.X.G s := (h.gen s).2 ▸ Subring.le_topologicalClosure _ (Subring.subset_closure (.inr ⟨i, hi, k, rfl⟩))
theorem B_le {s} {V : Subring Y.A} (c : IsClosed (V : Set Y.A)) (hL : Y.X.L ≤ V) (hu : ∀ i ∈ s, ∀ j, Y.X.u i j ∈ V) : Y.X.B s ≤ V :=
  (h.gen s).1 ▸ Subring.topologicalClosure_minimal _ (Subring.closure_le.2 (by rintro _ (a | ⟨i, hi, j, rfl⟩); exacts [hL a, hu i hi j])) c
theorem G_le {s} {V : Subring Y.A} (c : IsClosed (V : Set Y.A)) (hL : Y.X.L ≤ V) (hu : ∀ i ∈ s, ∀ j, Y.X.u i j ∈ V)
    (hp : ∀ i ∈ s, ∀ k, Y.X.ph i k ∈ V) : Y.X.G s ≤ V :=
  (h.gen s).2 ▸ Subring.topologicalClosure_minimal _ (Subring.closure_le.2 (by
    rintro _ (a | ⟨i, hi, j, rfl⟩); exacts [B_le h c hL hu a, hp i hi j])) c
theorem satG (i) : Y.Sat (Y.X.G {i}) := (h.sat.2 {i} ⟨i, rfl⟩).2.1
theorem B_univ (i) : Y.X.B {i} ≤ Y.X.B Set.univ := B_le h (h.sat.2 .univ ⟨i, trivial⟩).1.1 (localisation_L_le_B h _) fun _ _ => uB h (Set.mem_univ _)
theorem nu (i j) : ‖Y.X.u i j‖ ≤ 1 := (satG h i).2.1 _ (localisation_B_le_G h _ (uB h (Set.mem_singleton i) j))

theorem jac_gen (h' : Y'.Ok) {F : Amb.Hm Y Y'} (hF : Amb.Mp F) {M : Mx g Y'.A}
    (hu : ∀ i j t, Y'.X.d t (F (Y.X.u i j)) = ∑ s, F (Y.X.d s (Y.X.u i j)) * M s t)
    (hp : ∀ i k t, Y'.X.d t (F (Y.X.ph i k)) = ∑ s, F (Y.X.d s (Y.X.ph i k)) * M s t) : Amb.Jac F M := by
  let S : Subring Y.A :=
    { carrier := {x | ∀ t, Y'.X.d t (F x) = ∑ s, F (Y.X.d s x) * M s t}
      mul_mem' := fun a b t => by simp [a t, b t, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
      one_mem' := fun t => by simp
      add_mem' := fun a b t => by simp [a t, b t, add_mul, Finset.sum_add_distrib]
      zero_mem' := fun t => by simp
      neg_mem' := fun a t => by simp [a t] }
  have cF := cont_of hF.1
  have c : IsClosed (S : Set Y.A) := by
    change IsClosed {x | ∀ t, _}
    rw [Set.setOf_forall]
    exact isClosed_iInter fun t => isClosed_eq
      ((AddMonoidHomClass.continuous_of_bound (Y'.X.d t) 1 (by simpa using fun x => (h'.bd x).1 t)).comp cF)
      (continuous_finset_sum _ fun s _ => (cF.comp
        (AddMonoidHomClass.continuous_of_bound (Y.X.d s) 1 (by simpa using fun x => (h.bd x).1 s))).mul continuous_const)
  have G : Y.X.G Set.univ ≤ S := G_le h c (fun x hx t => by simp [h.rules.1.base.1 _ x hx, h'.rules.1.base.1 _ _ (hF.2 x hx)])
    (fun i _ => hu i) fun i _ => hp i
  have a : ∀ x, ‖x‖ ≤ 1 → x ∈ S := fun x hx => Subring.topologicalClosure_minimal _ (Subring.closure_le.2 (by
    rintro v (a | ⟨-, w, hw, e⟩)
    · exact G a
    · intro t
      rw [Derivation.leibniz_of_mul_eq_one _ (by rw [← map_mul, e, map_one] : F v * F w = 1), G (localisation_B_le_G h _ hw) t]
      simp [fun s => Derivation.leibniz_of_mul_eq_one (Y.X.d s) e, Finset.mul_sum, mul_assoc])) c (h.top x hx)
  intro x t
  obtain ⟨k, hk⟩ := (((tendsto_inv_prime_pow_zero₄ (q := q)).mul_const ‖x‖).eventually_le_const (u := 1) (by simp)).exists
  have := a _ ((nq k x).trans_le hk) t
  rw [← Nat.cast_pow, ← nsmul_eq_mul] at this
  simp only [map_nsmul, smul_mul_assoc, ← Finset.smul_sum] at this
  simp only [← Nat.cast_smul_eq_nsmul ℚ_[q]] at this
  exact smul_right_injective _ (Nat.cast_ne_zero.2 (pow_ne_zero _ (Fact.out : q.Prime).ne_zero)) this
end

def loc (G : Subring Y.A) (v : Y.A) : Subring Y.A := (Subring.closure (insert v G)).topologicalClosure
theorem le_loc {G : Subring Y.A} {v} : G ≤ loc G v := fun _ hx => Subring.le_topologicalClosure _ (Subring.subset_closure (.inr hx))
theorem v_loc {G : Subring Y.A} {v} : v ∈ loc G v := Subring.le_topologicalClosure _ (Subring.subset_closure (.inl rfl))
theorem cl_loc {G : Subring Y.A} {v} : IsClosed (loc G v : Set Y.A) := Subring.isClosed_topologicalClosure _
theorem loc_le {G V : Subring Y.A} {v} (c : IsClosed (V : Set Y.A)) (h : G ≤ V) (hv : v ∈ V) : loc G v ≤ V :=
  Subring.topologicalClosure_minimal _ (Subring.closure_le.2 (Set.insert_subset hv h)) c
theorem loc_of {G : Subring Y.A} {h v x : Y.A} (e : v * h = 1) (r : ℕ) (hx : h ^ r * x ∈ G) : x ∈ loc G v := by
  have := mul_mem (pow_mem (v_loc (G := G) (v := v)) r) (le_loc hx)
  rwa [← mul_assoc, ← mul_pow, e, one_pow, one_mul] at this

theorem exists_approx_of_mem_localisation {G : Subring Y.A} {h v x : Y.A} (hh : h ∈ G) (e : v * h = 1) (hx : x ∈ loc G v) {ε : ℝ} (e0 : 0 < ε) :
    ∃ y, ‖x - y‖ < ε ∧ ∀ᶠ r in atTop, h ^ r * y ∈ G := by
  obtain ⟨y, hy, d⟩ := Metric.mem_closure_iff.1 hx ε e0
  refine ⟨y, dist_eq_norm x y ▸ d, ?_⟩
  have up : ∀ y, (∃ r, h ^ r * y ∈ G) → ∀ᶠ r in atTop, h ^ r * y ∈ G := fun y ⟨r, hr⟩ => eventually_atTop.2 ⟨r, fun s hs => by
    rw [← Nat.sub_add_cancel hs, pow_add, mul_assoc]; exact mul_mem (pow_mem hh _) hr⟩
  clear d
  induction hy using Subring.closure_induction with
  | mem z hz =>
    obtain rfl | hz := hz
    · exact up _ ⟨1, by rw [pow_one, mul_comm, e]; exact one_mem _⟩
    · exact up _ ⟨0, by simpa using hz⟩
  | zero => simp
  | one => exact up _ ⟨0, by simp⟩
  | add z w _ _ a b => exact (a.and b).mono fun r k => mul_add _ z w ▸ add_mem k.1 k.2
  | neg z _ a => simpa using a
  | mul z w _ _ a b =>
    obtain ⟨r, k⟩ := (a.and b).exists
    exact up _ ⟨r + r, by rw [pow_add, mul_mul_mul_comm]; exact mul_mem k.1 k.2⟩

theorem sat_loc (o : ‖(1 : Y.A)‖ = 1) {G : Subring Y.A} (s : Y.Sat G) {h v : Y.A} (hh : h ∈ G) (e : v * h = 1) (nv : ‖v‖ ≤ 1) : Y.Sat (loc G v) := by
  refine ⟨cl_loc, loc_le (V := ub o) (isClosed_le continuous_norm continuous_const) s.2.1 nv, fun x hx k => ?_⟩
  refine cl_loc.closure_subset (Metric.mem_closure_iff.2 fun ε e0 => ?_)
  have q0 : (0 : ℝ) < (q : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (Fact.out : q.Prime).pos)
  obtain ⟨y, d, hy⟩ := exists_approx_of_mem_localisation hh e k (ε := (q : ℝ)⁻¹ * min ε 1) (by positivity)
  obtain ⟨r, hr⟩ := hy.exists
  obtain ⟨y, rfl⟩ : ∃ y' : Y.A, y = q * y' := ⟨(q : ℚ_[q])⁻¹ • y, by
    rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ_[q], smul_inv_smul₀ (Nat.cast_ne_zero.2 (Fact.out : q.Prime).ne_zero)]⟩
  rw [← mul_sub, ← pow_one (q : Y.A), nq, pow_one, mul_lt_mul_iff_right₀ q0, lt_min_iff] at d
  have ny : y ∈ ub o := by simpa using sub_mem (S := Subring Y.A) (H := ub o) hx d.2.le
  exact ⟨y, loc_of e r (s.2.2 _ ((ub o).mul_mem (s.2.1 _ (pow_mem hh r)) ny) (by rwa [mul_left_comm])), dist_eq_norm x y ▸ d.1⟩

theorem cov_loc {G : Subring Y.A} (s : Y.Sat G) {β : Type} [Fintype β] {h v c : β → Y.A} (hh : ∀ b, h b ∈ G) (e : ∀ b, v b * h b = 1)
    (hc : ∀ b, c b ∈ G) (u : ∑ b, c b * h b = 1) {x} (hx : ∀ b, x ∈ loc G (v b)) : x ∈ G := by
  refine s.1.closure_subset (Metric.mem_closure_iff.2 fun ε e0 => ?_)
  choose y d hy using fun b => exists_approx_of_mem_localisation (hh b) (e b) (hx b) (half_pos e0)
  obtain ⟨r, hr⟩ := (eventually_all.2 hy).exists
  have t : Ideal.span (Set.range fun b => (⟨h b, hh b⟩ : G)) = ⊤ := (Ideal.eq_top_iff_one _).2
    (Ideal.mem_span_range_iff_exists_fun.2 ⟨fun b => ⟨c b, hc b⟩, Subtype.ext (by simpa using u)⟩)
  have t' := Ideal.span_pow_eq_top _ t r
  rw [← Set.range_comp, Ideal.eq_top_iff_one, Ideal.mem_span_range_iff_exists_fun] at t'
  obtain ⟨a, ha⟩ := t'
  have ha' : ∑ b, (a b : Y.A) * h b ^ r = 1 := by simpa using congrArg Subtype.val ha
  refine ⟨∑ b, a b * (h b ^ r * y b), sum_mem fun b _ => mul_mem (a b).2 (hr b), lt_of_le_of_lt ?_ (half_lt_self e0)⟩
  rw [dist_eq_norm, ← one_mul x, ← ha', Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (half_pos e0).le fun b _ => ?_
  rw [← mul_assoc, ← mul_sub]
  exact (nml (s.2.1 _ (mul_mem (a b).2 (pow_mem (hh b) r)))).trans (d b).le

end MumfordTateTateForms.LG.LevelRing.B
