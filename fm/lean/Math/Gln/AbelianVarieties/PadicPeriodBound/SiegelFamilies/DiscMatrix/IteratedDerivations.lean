import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ThetaSeries.ClassicalProperties
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.DiscMatrix.SimpleRoots

open Matrix Filter Topology
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.S
section
variable {M M' : Type} {r : ℕ} {d : Fin r → M → M}
theorem mon_mem (P : M → Prop) (h : ∀ s x, P x → P (d s x)) (a) {x} (hx : P x) : P (mon d a x) := by
  unfold mon
  induction List.finRange r with
  | nil => exact hx
  | cons s l ih => exact Function.Iterate.rec P ih (h s) _
theorem fold_map {d' : Fin r → M' → M'} (f : M → M') (h : ∀ s x, f (d s x) = d' s (f x)) (a : Fin r → ℕ) (x) (l : List (Fin r)) :
    f (l.foldr (fun s => (d s)^[a s]) x) = l.foldr (fun s => (d' s)^[a s]) (f x) := by
  induction l with
  | nil => rfl
  | cons s l ih => rw [List.foldr_cons, List.foldr_cons, ← ih]; exact (Function.Semiconj.iterate_right (h s) _) _
theorem mon_map {d' : Fin r → M' → M'} (f : M → M') (h : ∀ s x, f (d s x) = d' s (f x)) (a x) : f (mon d a x) = mon d' a (f x) :=
  fold_map f h a x _
theorem mon_zero (x) : mon d 0 x = x := by
  unfold mon
  induction List.finRange r with
  | nil => rfl
  | cons s l ih => exact ih
theorem mon_succ (h : ∀ s t x, d s (d t x) = d t (d s x)) (a s x) : mon d (a + Pi.single s 1) x = mon d a (d s x) := by
  have : ∀ l : List (Fin r), l.Nodup → l.foldr (fun t => (d t)^[(a + Pi.single s 1 : Fin r → ℕ) t]) x =
      l.foldr (fun t => (d t)^[a t]) (if s ∈ l then d s x else x) := by
    intro l hl
    induction l with
    | nil => rfl
    | cons t l ih =>
      rw [List.nodup_cons] at hl
      rw [List.foldr_cons, List.foldr_cons, ih hl.2]
      by_cases e : s = t
      · subst e
        simp only [Pi.add_apply, Pi.single_eq_same, hl.1, if_false, List.mem_cons_self, if_true, Function.iterate_succ_apply]
        rw [fold_map (d s) (fun t x => h s t x)]
      · simp [e, Pi.single_eq_of_ne' e]
  simpa [mon] using this _ (List.nodup_finRange r)
theorem split {a : Fin r → ℕ} {s} (h : a s ≠ 0) : ∃ a' : Fin r → ℕ, a = a' + Pi.single s 1 := by
  refine ⟨a - Pi.single s 1, funext fun t => ?_⟩
  by_cases e : t = s
  · subst e; simp; omega
  · simp [e]
theorem sum_succ (a : Fin r → ℕ) (s) : ∑ t, (a + Pi.single s 1 : Fin r → ℕ) t = ∑ t, a t + 1 := by
  simp [Finset.sum_add_distrib]
theorem ind (P : (Fin r → ℕ) → Prop) (h0 : P 0) (h1 : ∀ a s, P a → P (a + Pi.single s 1)) (a) : P a := by
  generalize e : ∑ t, a t = k
  induction k generalizing a with
  | zero => rwa [show a = 0 from funext fun s => Finset.sum_eq_zero_iff.1 e s (Finset.mem_univ s)]
  | succ k ih =>
    obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := a) (by omega)
    obtain ⟨a, rfl⟩ := split hs
    exact h1 _ _ (ih a (by rw [sum_succ] at e; omega))
theorem mon_kill [Zero M] (h : ∀ s t x, d s (d t x) = d t (d s x)) (h0 : ∀ s, d s 0 = 0) {a : Fin r → ℕ} {s x} (ha : a s ≠ 0) (hx : d s x = 0) :
    mon d a x = 0 := by
  obtain ⟨a, rfl⟩ := split ha
  rw [mon_succ h, hx]
  exact mon_mem (· = 0) (fun s x e => by rw [e, h0]) _ rfl
end

open MvPowerSeries in
theorem coeff_zero_iterated_pderiv {R : Type} [CommRing R] {n : ℕ} (a : Fin n → ℕ) (f : MvPowerSeries (Fin n) R) :
    coeff 0 (mon (fun ν => pderiv (R := R) ν) a f) = (∏ s, (a s).factorial : ℕ) * coeff (Finsupp.equivFunOnFinite.symm a) f := by
  classical
  have e : ∀ (k : Fin n) d (f : MvPowerSeries (Fin n) R), coeff d (pderiv (R := R) k f) = coeff (d + Finsupp.single k 1) f * ((d k + 1 : ℕ) : R) :=
    fun k d f => by rw [coeff_pderiv]; push_cast; ring
  induction a using ind generalizing f with
  | h0 =>
    rw [mon_zero, show Finsupp.equivFunOnFinite.symm (0 : Fin n → ℕ) = 0 from Finsupp.ext fun _ => rfl]
    simp
  | h1 a s ih =>
    rw [mon_succ, ih, e]
    · have e1 : Finsupp.equivFunOnFinite.symm (a + Pi.single s 1) = Finsupp.equivFunOnFinite.symm a + Finsupp.single s 1 :=
        Finsupp.ext fun t => by simp [Finsupp.single_eq_pi_single]
      have e2 : ∏ t, ((a + Pi.single s 1 : Fin n → ℕ) t).factorial = (∏ t, (a t).factorial) * (a s + 1) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s), ← Finset.mul_prod_erase _ (fun t => (a t).factorial) (Finset.mem_univ s),
          Finset.prod_congr rfl (g := fun t => (a t).factorial) fun t ht => by simp [Finset.ne_of_mem_erase ht]]
        simp only [Pi.add_apply, Pi.single_eq_same, Nat.factorial_succ]; ring
      rw [e1, e2, Nat.cast_mul]
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply]; ring
    · intro s t x
      by_cases h : s = t
      · rw [h]
      ext d
      simp only [e, Finsupp.add_apply, Finsupp.single_apply, h, Ne.symm h, if_false, add_zero]
      rw [add_right_comm]; ring

variable {q n n' g : ℕ} [Fact q.Prime] {κ : Type} [Fintype κ] {Y : Amb q n g κ} {Y' : Amb q n' g κ}
theorem qi0 : (0 : ℝ) < (q : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (Fact.out : q.Prime).pos)
theorem qi1 : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : q.Prime).one_lt)
def dq (t : Fin n → ℚ_[q]) (a : Fin n → ℕ) : ℚ_[q] := ((∏ s, (a s).factorial : ℕ) : ℚ_[q])⁻¹ * ∏ s, t s ^ a s
theorem dq_le (h : q ≠ 2) {t : Fin n → ℚ_[q]} (ht : ∀ s, ‖t s‖ ≤ (q : ℝ)⁻¹) (a) : ‖dq t a‖ ≤ √(q : ℝ)⁻¹ ^ ∑ s, a s := by
  rw [dq, Nat.cast_prod, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib, norm_prod, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun s _ => ?_
  generalize a s = k
  have h1 := sub_one_mul_padicValNat_factorial (p := q) k
  have h2 := (Fact.out : q.Prime).two_le
  have h3 : 2 * padicValNat q k.factorial ≤ k := (Nat.mul_le_mul_right _ (by omega)).trans (h1.le.trans (Nat.sub_le _ _))
  rw [norm_mul, norm_inv, Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast k.factorial_ne_zero), Padic.valuation_natCast,
    _root_.zpow_neg, _root_.zpow_natCast, ← inv_pow, inv_mul_le_iff₀ (pow_pos qi0 _), norm_pow]
  refine (pow_le_pow_left₀ (norm_nonneg _) (ht s) k).trans ?_
  obtain ⟨r, hr⟩ : ∃ r, r = √(q : ℝ)⁻¹ := ⟨_, rfl⟩
  have e : (q : ℝ)⁻¹ = r ^ 2 := by rw [hr, Real.sq_sqrt qi0.le]
  rw [← hr, e, ← pow_mul, ← pow_mul, ← pow_add]
  exact pow_le_pow_of_le_one (hr ▸ Real.sqrt_nonneg _) (hr ▸ Real.sqrt_le_one.2 qi1.le) (by omega)
theorem sq1 : √(q : ℝ)⁻¹ < 1 := by rw [Real.sqrt_lt' one_pos, one_pow]; exact qi1
theorem summable_dividedPower_smul (h : q ≠ 2) {t : Fin n → ℚ_[q]} (ht : ∀ s, ‖t s‖ ≤ (q : ℝ)⁻¹) {B : Type} [NormedCommRing B] [NormedAlgebra ℚ_[q] B] [IsUltrametricDist B]
    [CompleteSpace B] (v : (Fin n → ℕ) → B) (hv : ∀ a, ‖v a‖ ≤ 1) : Summable fun a => dq t a • v a := by
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (squeeze_zero_norm (fun a => ?_)
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg _) (sq1 (q := q))).comp
      ((tendsto_finsupp_degree_cofinite_atTop₂ (n := n)).comp Finsupp.equivFunOnFinite.symm.injective.tendsto_cofinite)))
  rw [norm_smul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (hv a)).trans ((dq_le h ht a).trans_eq ?_)
  simp [Finsupp.degree_eq_sum]
omit [Fintype κ] in
theorem dp_alg (t : Fin n' → ℚ_[q]) (a) (x : Y.A) : Y.dp (fun s => algebraMap _ _ (t s)) a * x = dq t a • x := by
  simp only [Amb.dp, dq, ← map_pow, ← map_prod, mul_smul, smul_mul_assoc, Algebra.smul_def (∏ s, t s ^ a s)]
theorem alg_fix {B B' : Type} [NormedCommRing B] [NormedAlgebra ℚ_[q] B] [NormedCommRing B'] [NormedAlgebra ℚ_[q] B'] (f : B →+* B') (c : Continuous f) (x) :
    f (algebraMap ℚ_[q] B x) = algebraMap ℚ_[q] B' x :=
  (Padic.denseRange_ratCast q).induction_on x (isClosed_eq (c.comp (continuous_algebraMap _ _)) (continuous_algebraMap _ _)) fun r =>
    DFunLike.congr_fun (RingHom.ext_rat ((f.comp (algebraMap ℚ_[q] B)).comp (Rat.castHom _)) ((algebraMap ℚ_[q] B').comp (Rat.castHom _))) r

theorem norm_prime_pow_mul₂ (k : ℕ) (x : Y.A) : ‖(q : Y.A) ^ k * x‖ = (q : ℝ)⁻¹ ^ k * ‖x‖ := by
  rw [← map_natCast (algebraMap ℚ_[q] Y.A), ← map_pow, ← Algebra.smul_def, norm_smul, norm_pow, Padic.norm_p]
theorem tendsto_inv_prime_pow_zero₅ : Tendsto (fun k : ℕ => (q : ℝ)⁻¹ ^ k) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : q.Prime).one_lt))
theorem cont_of {F : Amb.Hm Y Y'} (h : ∀ x, ‖F x‖ ≤ ‖x‖) : Continuous F := AddMonoidHomClass.continuous_of_bound F 1 (by simpa using h)

theorem padicInt_ringHom_ext_of_norm_le_one₃ (f f' : ℤ_[q] →+* Y.A) (h : ∀ x, ‖f x‖ ≤ 1) (h' : ∀ x, ‖f' x‖ ≤ 1) (x) : f x = f' x := by
  refine eq_of_norm_sub_le_zero (ge_of_tendsto' (by simpa using (tendsto_inv_prime_pow_zero₅ (q := q)).mul_const 2) fun k => ?_)
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (PadicInt.appr_spec k x)
  have : f x - f' x = q ^ k * (f y - f' y) := by
    rw [← sub_add_cancel x (x.appr k), ← hy]; simp only [map_add, map_mul, map_pow, map_natCast]; ring
  rw [this, norm_prime_pow_mul₂, inv_pow]
  gcongr
  linarith [norm_sub_le (f y) (f' y), h y, h' y]

section
variable (h : Y.Ok)
include h
theorem completed_base_le_chartRing (s) : Y.X.L ≤ Y.X.B s := fun _ hx => (h.gen s).1 ▸ Subring.le_topologicalClosure _ (Subring.subset_closure (.inl hx))
theorem uB {s i} (hi : i ∈ s) (j) : Y.X.u i j ∈ Y.X.B s := (h.gen s).1 ▸ Subring.le_topologicalClosure _ (Subring.subset_closure (.inr ⟨i, hi, j, rfl⟩))
theorem completed_chartRing_le_largeRing (s) : Y.X.B s ≤ Y.X.G s := fun _ hx => (h.gen s).2 ▸ Subring.le_topologicalClosure _ (Subring.subset_closure (.inl hx))
theorem pG {s i} (hi : i ∈ s) (k) : Y.X.ph i k ∈ Y.X.G s := (h.gen s).2 ▸ Subring.le_topologicalClosure _ (Subring.subset_closure (.inr ⟨i, hi, k, rfl⟩))
theorem B_le {s} {V : Subring Y.A} (c : IsClosed (V : Set Y.A)) (hL : Y.X.L ≤ V) (hu : ∀ i ∈ s, ∀ j, Y.X.u i j ∈ V) : Y.X.B s ≤ V :=
  (h.gen s).1 ▸ Subring.topologicalClosure_minimal _ (Subring.closure_le.2 (by rintro _ (a | ⟨i, hi, j, rfl⟩); exacts [hL a, hu i hi j])) c
theorem G_le {s} {V : Subring Y.A} (c : IsClosed (V : Set Y.A)) (hL : Y.X.L ≤ V) (hu : ∀ i ∈ s, ∀ j, Y.X.u i j ∈ V)
    (hp : ∀ i ∈ s, ∀ k, Y.X.ph i k ∈ V) : Y.X.G s ≤ V :=
  (h.gen s).2 ▸ Subring.topologicalClosure_minimal _ (Subring.closure_le.2 (by
    rintro _ (a | ⟨i, hi, j, rfl⟩); exacts [B_le h c hL hu a, hp i hi j])) c
theorem satG (i) : Y.Sat (Y.X.G {i}) := (h.sat.2 {i} ⟨i, rfl⟩).2.1
theorem B_univ (i) : Y.X.B {i} ≤ Y.X.B Set.univ := B_le h (h.sat.2 .univ ⟨i, trivial⟩).1.1 (completed_base_le_chartRing h _) fun _ _ => uB h (Set.mem_univ _)
theorem nu (i j) : ‖Y.X.u i j‖ ≤ 1 := (satG h i).2.1 _ (completed_chartRing_le_largeRing h _ (uB h (Set.mem_singleton i) j))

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
      rw [Derivation.leibniz_of_mul_eq_one _ (by rw [← map_mul, e, map_one] : F v * F w = 1), G (completed_chartRing_le_largeRing h _ hw) t]
      simp [fun s => Derivation.leibniz_of_mul_eq_one (Y.X.d s) e, Finset.mul_sum, mul_assoc])) c (h.top x hx)
  intro x t
  obtain ⟨k, hk⟩ := (((tendsto_inv_prime_pow_zero₅ (q := q)).mul_const ‖x‖).eventually_le_const (u := 1) (by simp)).exists
  have := a _ ((norm_prime_pow_mul₂ k x).trans_le hk) t
  rw [← Nat.cast_pow, ← nsmul_eq_mul] at this
  simp only [map_nsmul, smul_mul_assoc, ← Finset.smul_sum] at this
  simp only [← Nat.cast_smul_eq_nsmul ℚ_[q]] at this
  exact smul_right_injective _ (Nat.cast_ne_zero.2 (pow_ne_zero _ (Fact.out : q.Prime).ne_zero)) this
end

end MumfordTateTateForms.LG.LevelRing.S
