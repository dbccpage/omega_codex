import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.StatementPart01

open scoped Classical
noncomputable section
namespace GeneralLinearForms.Steinberg
namespace Layer
variable {m : ℕ}

theorem ex_rot (hm : 4 ≤ m) : ∃ σ : Equiv.Perm (Fin m), ∀ i, (σ i).val = (i.val + 1) % m := by
  have : NeZero m := ⟨by omega⟩
  exact ⟨Equiv.addRight 1, fun i => by simp [Fin.val_add]⟩
theorem succ_mod (i : Fin m) : (i.val + 1) % m = i.val + 1 ∧ i.val + 1 < m ∨ (i.val + 1) % m = 0 ∧ i.val + 1 = m := by
  rcases (Nat.succ_le_of_lt i.2).eq_or_lt with h | h
  · exact .inr ⟨by simp [show i.val + 1 = m from h], h⟩
  · exact .inl ⟨Nat.mod_eq_of_lt h, h⟩
theorem par (he : Even m) {i j : Fin m} (h : Next i j) : i.val % 2 ≠ j.val % 2 := by
  obtain ⟨r, hr⟩ := he
  have := succ_mod i; have := succ_mod j; unfold Next at h; omega

def cls (m t : ℕ) : List (Fin m) := (Finset.univ.filter fun i : Fin m => i.val % 2 = t % 2).toList
theorem mem_cls {t} {i : Fin m} : i ∈ cls m t ↔ i.val % 2 = t % 2 := by simp [cls]

section
variable {V : Type} [AddCommGroup V] [Module ℂ V] (e : Fin m → Module.End ℂ V)
def P (l : List (Fin m)) : Module.End ℂ V := (l.map fun i => 1 - e i).prod
def L : ℕ → Module.End ℂ V
  | 0 => 1
  | t + 1 => P e (cls m t) * L t
theorem P_apply (l : List (Fin m)) (x) : l.foldr (fun i y => y - e i y) x = P e l x := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [P, ih] 
theorem L_apply (t x) : layers (e · ·) t x = L e t x := by
  induction t with
  | zero => rfl
  | succ t ih => rw [layers, ih]; exact P_apply ..
variable {e}
theorem P_comm {A} {l : List (Fin m)} (h : ∀ i ∈ l, Commute A (e i)) : Commute A (P e l) :=
  Commute.list_prod_right _ _ fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact (Commute.one_right A).sub_right (h i hi)
theorem L_comm {A} (h : ∀ i, Commute A (e i)) : ∀ t, Commute A (L e t)
  | 0 => .one_right _
  | t + 1 => (P_comm fun i _ => h i).mul_right (L_comm h t)
theorem L_map {W : Type} [AddCommGroup W] [Module ℂ W] {e' : Fin m → Module.End ℂ W} (A : W →ₗ[ℂ] V) (h : ∀ i x, A (e' i x) = e i (A x)) (t x) :
    A (L e' t x) = L e t (A x) := by
  have (l : List (Fin m)) (x) : A (P e' l x) = P e l (A x) := by
    induction l with
    | nil => rfl
    | cons i l ih => exact (map_sub A _ _).trans (congrArg₂ _ ih ((h _ _).trans (congrArg _ ih)))
  induction t with
  | zero => rfl
  | succ t ih => exact (this _ _).trans (congrArg _ ih)
end

variable {V : Type} [SeminormedAddCommGroup V] [InnerProductSpace ℂ V] {e : Fin m → Module.End ℂ V}

section
variable {p : Module.End ℂ V} (hp : p.IsSymmetric ∧ p * p = p) (x : V)
include hp
theorem pp : p (p x) = p x := congr($(hp.2) x)
theorem sq : (‖p x‖ ^ 2 : ℝ) = inner ℂ (p x) x := by
  conv_rhs => rw [← pp hp, hp.1, inner_self_eq_norm_sq_to_K]
  norm_cast
theorem norm_projection_le₂ : ‖p x‖ ≤ ‖x‖ := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (p x) x
  rw [← sq hp, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h
  by_contra! c
  nlinarith [norm_nonneg x]
theorem co_le : ‖x - p x‖ ≤ ‖x‖ :=
  norm_projection_le₂ (p := 1 - p) ⟨LinearMap.IsSymmetric.id.sub hp.1, by simp [mul_sub, sub_mul, hp.2]⟩ x
end

variable (hp : ∀ i, (e i).IsSymmetric ∧ e i * e i = e i)
include hp
theorem P_le (l : List (Fin m)) (x) : ‖P e l x‖ ≤ ‖x‖ := by
  induction l with
  | nil => rfl
  | cons i l ih => exact (co_le (hp i) _).trans ih
theorem L_le : ∀ t x, ‖L e t x‖ ≤ ‖x‖
  | 0, _ => le_rfl
  | t + 1, x => (P_le hp _ _).trans (L_le t x)
theorem P_sub (l : List (Fin m)) (x) : ‖P e l x - x‖ ≤ (l.map fun i => ‖e i x‖).sum := by
  induction l with
  | nil => simp [P]
  | cons i l ih =>
    have : P e (i :: l) x - x = (P e l x - x - e i (P e l x - x)) - e i x := by simp [P]; abel
    rw [this, List.map_cons, List.sum_cons, add_comm]
    exact (norm_sub_le _ _).trans (add_le_add ((co_le (hp i) _).trans ih) le_rfl)
theorem P_kill {i} {l : List (Fin m)} (h : ∀ j ∈ l, Commute (e i) (e j)) (hi : i ∈ l) : e i * P e l = 0 := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    change e i * ((1 - e j) * P e l) = 0
    rcases List.mem_cons.1 hi with rfl | hi
    · simp [← mul_assoc, mul_sub, (hp i).2]
    · rw [← mul_assoc, ((Commute.one_right _).sub_right (h j (by simp))).eq, mul_assoc, ih (fun a ha => h a (by simp [ha])) hi, mul_zero]

variable {ε : ℝ} (he : Even m) (hm : 4 ≤ m) (h0 : 0 ≤ ε)
  (hr : ∀ i j, if Next i j then ∀ x, e i x = 0 → e j (e i (e j x)) = (ε ^ 2 : ℂ) • e j x else Commute (e i) (e j))
include h0 hr
theorem nb {i j} (h : Next i j) {x} (hx : e i x = 0) : ‖e i (e j x)‖ = ε * ‖e j x‖ := by
  have a := hr i j
  rw [ite_eq_left h] at a
  have b := sq (hp i) (e j x)
  rw [← (hp j).1, a x hx, inner_smul_left, ← sq (hp j)] at b
  have c : ‖e i (e j x)‖ ^ 2 = (ε * ‖e j x‖) ^ 2 := by
    rw [mul_pow]; simp only [map_pow, Complex.conj_ofReal] at b; exact_mod_cast b
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 c
theorem nb' {i j} (h : Next i j) (z) : ‖e i (e j z)‖ ≤ ε * ‖z‖ + ‖e i z‖ := by
  have : e i (e j z) = e i (e j (z - e i z)) + e i (e j (e i z)) := by simp
  rw [this]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_projection_le₂ (hp i) _).trans (norm_projection_le₂ (hp j) _)))
  rw [nb hp h0 hr h (by simp [pp (hp i)])]
  exact mul_le_mul_of_nonneg_left ((norm_projection_le₂ (hp j) _).trans (co_le (hp i) _)) h0
include he hm
theorem step (t x) (hx : ∀ i : Fin m, i.val % 2 ≠ t % 2 → e i x = 0) :
    (∀ i : Fin m, i.val % 2 = t % 2 → e i (P e (cls m t) x) = 0) ∧ ∑ i, ‖e i (P e (cls m t) x)‖ ≤ 4 * ε * ∑ i, ‖e i x‖ := by
  have cm {i j} (h : ¬Next i j) : Commute (e i) (e j) := by simpa [h] using hr i j
  have k (i : Fin m) (hi : i.val % 2 = t % 2) : e i (P e (cls m t) x) = 0 :=
    congr($(P_kill hp (fun j hj => cm fun h => par he h (hi.trans (mem_cls.1 hj).symm)) (mem_cls.2 hi)) x)
  refine ⟨k, ?_⟩
  obtain ⟨σ, hσ⟩ := ex_rot hm
  have nx {i j} : Next i j ↔ j = σ i ∨ j = σ.symm i := by
    rw [Next, ← hσ, ← hσ, Fin.val_inj, Fin.val_inj, Equiv.eq_symm_apply, eq_comm]
  have key (i) : ‖e i (P e (cls m t) x)‖ ≤ ε * ‖e (σ i) x‖ + 3 * ε * ‖e (σ.symm i) x‖ := by
    by_cases hi : i.val % 2 = t % 2
    · rw [k i hi, norm_zero]; positivity
    have n1 := nx.2 (.inl (rfl : σ i = _)); have n2 := nx.2 (.inr (rfl : σ.symm i = _))
    have ne : σ i ≠ σ.symm i := fun h => by
      have a := hσ (σ i); have b := hσ i
      rw [h, σ.apply_symm_apply, ← h] at a
      have := succ_mod i; have := succ_mod (σ i); omega
    have pm : (cls m t).Perm ((cls m t).filter (fun j => ¬Next i j) ++ [σ i, σ.symm i]) := by
      refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) ?_).2 fun j => ?_
      · refine List.nodup_append.2 ⟨(Finset.nodup_toList _).filter _, by simp [ne], fun a ha b hb h => ?_⟩
        simp only [List.mem_filter, decide_eq_true_eq] at ha
        exact ha.2 (nx.2 (by simpa [h] using hb))
      · have := par he (i := i) (j := j)
        simp only [List.mem_append, List.mem_filter, decide_eq_true_eq, mem_cls, List.mem_cons, List.not_mem_nil, or_false]
        by_cases h : Next i j
        · exact iff_of_true (mem_cls.2 (by have := this h; omega)) (.inr (by simpa [nx] using h))
        · simpa [h] using fun a => (h (nx.2 a)).elim
    have e1 : P e (cls m t) = P e ((cls m t).filter fun j => ¬Next i j) * ((1 - e (σ i)) * (1 - e (σ.symm i))) := by
      rw [P, (pm.map _).prod_eq', List.map_append, List.prod_append]; · simp [P]
      refine List.pairwise_map.2 (List.pairwise_of_forall_mem_list fun a ha b hb => ?_)
      exact (Commute.one_left _).sub_left ((Commute.one_right _).sub_right (cm fun h => par he h ((mem_cls.1 ha).trans (mem_cls.1 hb).symm)))
    rw [e1, Module.End.mul_apply, ← Module.End.mul_apply (e i), (P_comm fun j hj => cm (by simpa using (List.mem_filter.1 hj).2)).eq]
    refine (P_le hp _ _).trans ?_
    have e2 : e i (((1 - e (σ i)) * (1 - e (σ.symm i))) x) = e i (e (σ i) (e (σ.symm i) x)) - e i (e (σ i) x) - e i (e (σ.symm i) x) := by
      simp [hx i hi]; abel
    have a := nb hp h0 hr n1 (hx i hi); have b := nb hp h0 hr n2 (hx i hi); have c := nb' hp h0 hr n1 (e (σ.symm i) x)
    rw [e2]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans (by linarith))
  refine (Finset.sum_le_sum fun i _ => key i).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Equiv.sum_comp σ (fun i => ‖e i x‖), Equiv.sum_comp σ.symm (fun i => ‖e i x‖)]; ring

theorem main (h8 : ε ≤ 1 / 8) (x) (hx : ∀ i : Fin m, Odd i.val → e i x = 0) (t) : ∑ i, ‖e i (L e t x)‖ ≤ (4 * ε) ^ t * ∑ i, ‖e i x‖ ∧
    ∀ t' ≥ t, ‖L e t' x - L e t x‖ ≤ 2 * (4 * ε) ^ t * ∑ i, ‖e i x‖ := by
  have a (t) : (∀ i : Fin m, i.val % 2 ≠ t % 2 → e i (L e t x) = 0) ∧ ∑ i, ‖e i (L e t x)‖ ≤ (4 * ε) ^ t * ∑ i, ‖e i x‖ := by
    induction t with
    | zero => exact ⟨fun i hi => hx i (Nat.odd_iff.2 (by omega)), by simp [L]⟩
    | succ t ih =>
      have := step hp he hm h0 hr t _ ih.1
      refine ⟨fun i hi => this.1 i (by omega), this.2.trans ?_⟩
      rw [pow_succ', mul_assoc (4 * ε)]; exact mul_le_mul_of_nonneg_left ih.2 (by positivity)
  refine ⟨(a t).2, fun t' h => ?_⟩
  have s0 : 0 ≤ ∑ i, ‖e i x‖ := by positivity
  have b : ‖L e t' x - L e t x‖ ≤ 2 * ((4 * ε) ^ t - (4 * ε) ^ t') * ∑ i, ‖e i x‖ := by
    induction t', h using Nat.le_induction with
    | base => simp
    | succ s hs ih =>
      have c : ‖L e (s + 1) x - L e s x‖ ≤ (4 * ε) ^ s * ∑ i, ‖e i x‖ := by
        refine (P_sub hp _ _).trans (le_trans ?_ (a s).2)
        rw [cls, Finset.sum_map_toList]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => norm_nonneg _
      have d := norm_sub_le_norm_sub_add_norm_sub (L e (s + 1) x) (L e s x) (L e t x)
      have : 0 ≤ (1 - 8 * ε) * ((4 * ε) ^ s * ∑ i, ‖e i x‖) := mul_nonneg (by linarith) (by positivity)
      rw [pow_succ]; nlinarith
  have : 0 ≤ (4 * ε) ^ t' * ∑ i, ‖e i x‖ := by positivity
  linarith
end Layer

theorem s_layer : St_layer := fun V _ _ m e ε he hm h0 h8 hp hr x hx t => by
  simpa only [Layer.L_apply] using Layer.main hp he hm h0 hr h8 x hx t

end GeneralLinearForms.Steinberg
