import Mathlib
section
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.ChevalleyEilenbergAlgebra
variable {ν R : Type} [Fintype ν] [DecidableEq ν] [Ring R] [Algebra ℂ R]
structure CanonicalAnticommutationRelations₂ (e ι : ν → R) : Prop where
  ee : ∀ i j, e i * e j = -(e j * e i)
  ii : ∀ i j, ι i * ι j = -(ι j * ι i)
  ie : ∀ i j, ι i * e j = (if i = j then 1 else 0) - e j * ι i
theorem half {M : Type} [AddCommGroup M] [Module ℂ M] {x y : M} (h : x + x = y + y) : x = y := by
  have : (2 : ℂ) • x = (2 : ℂ) • y := by simpa [two_smul] using h
  exact smul_right_injective M two_ne_zero this
def om (e : ν → R) (m : ν → ν → ν → ℂ) (k : ν) : R := ∑ i, ∑ j, m i j k • (e i * e j)
def dd (e ι N : ν → R) (m : ν → ν → ν → ℂ) : R := ∑ i, e i * N i - ∑ k, om e m k * ι k
variable {e ι N : ν → R} {m : ν → ν → ν → ℂ}
theorem e_mul_om_comm (h : CanonicalAnticommutationRelations₂ e ι) (k l : ν) : e l * om e m k = om e m k * e l := by
  simp only [om, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, h.ee l i, neg_mul, mul_assoc, h.ee l j, mul_assoc]; simp
theorem om_mul_om_comm (h : CanonicalAnticommutationRelations₂ e ι) (k l : ν) : om e m k * om e m l = om e m l * om e m k := by
  conv_lhs => rw [om]
  conv_rhs => rw [om.eq_1 e m k]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, e_mul_om_comm h, ← mul_assoc, e_mul_om_comm h, mul_assoc]
theorem contraction_mul_om (h : CanonicalAnticommutationRelations₂ e ι) (k n : ν) :
    ι k * om e m n = om e m n * ι k + (∑ l, m k l n • e l - ∑ l, m l k n • e l) := by
  have : ∀ i j, ι k * (e i * e j) = e i * e j * ι k + ((if k = i then e j else 0) - if k = j then e i else 0) := by
    intro i j
    rw [← mul_assoc, h.ie, sub_mul, mul_assoc, h.ie, mul_sub, ← mul_assoc]
    split_ifs <;> simp <;> abel
  simp only [om, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, this, smul_add, smul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  congr 2
  rw [Finset.sum_comm]; simp
theorem mul_om_comm_of_commute (he : ∀ i j, N i * e j = e j * N i) (k l : ν) : N l * om e m k = om e m k * N l := by
  simp only [om, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, he, mul_assoc, he, mul_assoc]
theorem chevalleyEilenberg_differential_sq_eq_zero (h : CanonicalAnticommutationRelations₂ e ι) (he : ∀ i j, N i * e j = e j * N i) (hi : ∀ i j, N i * ι j = ι j * N i)
    (br : ∀ i j, N i * N j - N j * N i = ∑ k, m i j k • N k - ∑ k, m j i k • N k)
    (as : ∀ i j l n, ∑ k, m i j k * m k l n = ∑ k, m j l k * m i k n) :
    dd e ι N m * dd e ι N m = 0 := by
  set d1 := ∑ i, e i * N i with hd1
  set d2 := ∑ k, om e m k * ι k with hd2
  have sw : ∀ x : ν → ν → R, ∑ i, ∑ j, e i * e j * x j i = -∑ i, ∑ j, e i * e j * x i j := by
    intro x; rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [h.ee, neg_mul]
  have e1 : d1 * d1 = ∑ i, ∑ j, e i * e j * (N i * N j) := by
    simp only [hd1, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, ← mul_assoc (N i), he, mul_assoc, mul_assoc]
  have e2 : ∑ k, om e m k * N k = ∑ i, ∑ j, e i * e j * ∑ k, m i j k • N k := by
    simp only [om, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have h1 : d1 * d1 = ∑ k, om e m k * N k := by
    apply half
    have a := sw fun i j => N i * N j
    have b := sw fun i j => ∑ k, m i j k • N k
    have c : ∑ i, ∑ j, e i * e j * (N i * N j - N j * N i) =
        ∑ i, ∑ j, e i * e j * (∑ k, m i j k • N k - ∑ k, m j i k • N k) := by simp only [br]
    simp only [mul_sub, Finset.sum_sub_distrib] at c
    rw [a, b, sub_neg_eq_add, sub_neg_eq_add] at c
    rw [e1, e2, c]
  have h2 : d1 * d2 + d2 * d1 = ∑ k, om e m k * N k := by
    simp only [hd1, hd2, Finset.sum_mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib]
    have : ∀ l, e l * N l * (om e m k * ι k) + om e m k * ι k * (e l * N l) =
        if k = l then om e m k * N l else 0 := by
      intro l
      rw [mul_assoc, ← mul_assoc (N l), mul_om_comm_of_commute he, mul_assoc, hi, ← mul_assoc, e_mul_om_comm h, mul_assoc (om e m k) (ι k),
        ← mul_assoc (ι k), h.ie, mul_assoc, ← mul_add, sub_mul, mul_assoc]
      split_ifs <;> simp
    simp [this]
  have h3 : d2 * d2 = 0 := by
    have a : d2 * d2 = ∑ k, ∑ n, om e m k * om e m n * (ι k * ι n) +
        ∑ n, (∑ k, om e m k * (∑ l, m k l n • e l - ∑ l, m l k n • e l)) * ι n := by
      simp only [hd2, Finset.sum_mul_sum, Finset.sum_mul (s := Finset.univ) (f := fun k => om e m k * (_ - _))]
      rw [Finset.sum_comm (f := fun n k => om e m k * (_ - _) * ι n), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [mul_assoc, ← mul_assoc (ι k), contraction_mul_om h]; noncomm_ring
    have b : ∑ k, ∑ n, om e m k * om e m n * (ι k * ι n) = 0 := by
      apply half
      conv_lhs => arg 1; rw [Finset.sum_comm]
      simp only [← Finset.sum_add_distrib, add_zero]
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun n _ => ?_
      rw [om_mul_om_comm h, h.ii]; simp
    have c : ∀ n, ∑ k, om e m k * (∑ l, m k l n • e l - ∑ l, m l k n • e l) = 0 := by
      intro n
      have c1 : ∑ k, om e m k * ∑ l, m k l n • e l = ∑ i, ∑ j, ∑ l, (∑ k, m i j k * m k l n) • (e i * e j * e l) := by
        simp only [om, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, Finset.sum_smul, smul_smul, Finset.smul_sum]
        calc _ = ∑ k, ∑ i, ∑ j, ∑ l, (m i j k * m k l n) • (e i * e j * e l) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]; simp only [mul_comm]
          _ = _ := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
      have c2 : ∑ k, om e m k * ∑ l, m l k n • e l = ∑ i, ∑ j, ∑ l, (∑ k, m j l k * m i k n) • (e i * e j * e l) := by
        simp only [Finset.mul_sum, mul_smul_comm, ← e_mul_om_comm h]
        simp only [om, Finset.mul_sum, mul_smul_comm, Finset.sum_smul, smul_smul, Finset.smul_sum]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]; simp only [mul_comm, mul_assoc]
      simp only [mul_sub, Finset.sum_sub_distrib, c1, c2, as, sub_self]
    simp [a, b, c]
  rw [dd, ← hd1, ← hd2]
  calc _ = d1 * d1 - (d1 * d2 + d2 * d1) + d2 * d2 := by noncomm_ring
    _ = 0 := by rw [h1, h2, h3]; simp
def HasCommutatorWeight (Θ : R) (s : ℂ) (x : R) : Prop := Θ * x - x * Θ = s • x
theorem HasCommutatorWeight.mul {Θ x y : R} {s t : ℂ} (h : HasCommutatorWeight Θ s x) (h' : HasCommutatorWeight Θ t y) : HasCommutatorWeight Θ (s + t) (x * y) := by
  unfold HasCommutatorWeight at *
  rw [add_smul, ← smul_mul_assoc, ← mul_smul_comm, ← h, ← h']; noncomm_ring
theorem HasCommutatorWeight.add {Θ x y : R} {s : ℂ} (h : HasCommutatorWeight Θ s x) (h' : HasCommutatorWeight Θ s y) : HasCommutatorWeight Θ s (x + y) := by
  unfold HasCommutatorWeight at *; rw [smul_add, ← h, ← h']; noncomm_ring
theorem HasCommutatorWeight.sub {Θ x y : R} {s : ℂ} (h : HasCommutatorWeight Θ s x) (h' : HasCommutatorWeight Θ s y) : HasCommutatorWeight Θ s (x - y) := by
  unfold HasCommutatorWeight at *; rw [smul_sub, ← h, ← h']; noncomm_ring
theorem HasCommutatorWeight.sub' {Θ Θ' x : R} {s t : ℂ} (h : HasCommutatorWeight Θ s x) (h' : HasCommutatorWeight Θ' t x) : HasCommutatorWeight (Θ - Θ') (s - t) x := by
  unfold HasCommutatorWeight at *; rw [sub_smul, ← h, ← h']; noncomm_ring
theorem HasCommutatorWeight.sum {Θ : R} {s : ℂ} {κ : Type} (S : Finset κ) (x : κ → R) (h : ∀ k, HasCommutatorWeight Θ s (x k)) :
    HasCommutatorWeight Θ s (∑ k ∈ S, x k) := by
  unfold HasCommutatorWeight at *; simp only [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, ← Finset.sum_sub_distrib, h]
theorem HasCommutatorWeight.smul {Θ x : R} {s : ℂ} (c : ℂ) (h : c ≠ 0 → HasCommutatorWeight Θ s x) : HasCommutatorWeight Θ s (c • x) := by
  by_cases hc : c = 0
  · simp [hc, HasCommutatorWeight]
  · have := h hc; unfold HasCommutatorWeight at *; rw [smul_comm, ← this]; simp [smul_sub]
theorem HasCommutatorWeight.of {Θ x : R} {s t : ℂ} (h : HasCommutatorWeight Θ s x) (e : s = t) : HasCommutatorWeight Θ t x := e ▸ h
theorem HasCommutatorWeight.comm {Θ x : R} (h : Θ * x = x * Θ) : HasCommutatorWeight Θ 0 x := by simp [HasCommutatorWeight, h]
theorem HasCommutatorWeight.dd {Θ : R} {α : ν → ℂ} {s : ℂ} (he : ∀ i, HasCommutatorWeight Θ (-α i) (e i)) (hi : ∀ i, HasCommutatorWeight Θ (α i) (ι i))
    (hN : ∀ i, HasCommutatorWeight Θ (α i + s) (N i)) (hm : ∀ i j k, m i j k ≠ 0 → α k = α i + α j + s) : HasCommutatorWeight Θ s (dd e ι N m) := by
  refine (HasCommutatorWeight.sum _ _ fun i => ((he i).mul (hN i)).of (by ring)).sub (HasCommutatorWeight.sum _ _ fun k => ?_)
  simp only [om, Finset.sum_mul, smul_mul_assoc]
  exact HasCommutatorWeight.sum _ _ fun i => HasCommutatorWeight.sum _ _ fun j => HasCommutatorWeight.smul _ fun h =>
    (((he i).mul (he j)).mul (hi k)).of (by rw [hm i j k h]; ring)
end UnitaryBaseChange.ChevalleyEilenbergAlgebra
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.ChevalleyEilenbergAlgebra
variable {σ A B : Type} [Fintype σ] [DecidableEq σ] [Ring A] [Ring B] [Algebra ℂ B]
def pr (w : σ → ℤ → B) : List σ → ℤ → B
  | [], _ => 1
  | b :: l, n => w b n * pr w l (n + 1)
def Alt (w : σ → ℤ → B) : Prop := ∀ b c n, w b n * w c (n + 1) = -(w c n * w b (n + 1))
variable {w w' : σ → ℤ → B}
theorem pr_append₂ (l l' : List σ) (n : ℤ) : pr w (l ++ l') n = pr w l n * pr w l' (n + l.length) := by
  induction l generalizing n with
  | nil => simp [pr]
  | cons b l ih => simp [pr, ih, mul_assoc, add_assoc, add_comm (1 : ℤ)]
theorem pr_swap (h : Alt w) (b c : σ) (l : List σ) (n : ℤ) : pr w (b :: c :: l) n = -pr w (c :: b :: l) n := by
  simp only [pr]; rw [← mul_assoc, h, neg_mul, mul_assoc]
theorem exists_sign_pr_of_perm (h : Alt w) (h' : Alt w') {l l' : List σ} (p : l.Perm l') :
    ∃ s : ℤ, s * s = 1 ∧ ∀ n, pr w l' n = s • pr w l n ∧ pr w' l' n = s • pr w' l n := by
  induction p with
  | nil => exact ⟨1, rfl, by simp⟩
  | cons b _ ih => obtain ⟨s, hs, e⟩ := ih; exact ⟨s, hs, fun n => by simp [pr, e, -zsmul_eq_mul]⟩
  | swap b c l => exact ⟨-1, rfl, fun n => by rw [pr_swap h, pr_swap h' b]; simp⟩
  | trans _ _ ih ih' =>
    obtain ⟨s, hs, e⟩ := ih; obtain ⟨t, ht, e'⟩ := ih'
    exact ⟨t * s, by linear_combination s * s * ht + hs, fun n => by simp [e, e', mul_smul]⟩
theorem proj_mem₂ (h : Alt w) {b : σ} {l : List σ} (hb : b ∈ l) (n : ℤ) : pr w (b :: l) n = 0 := by
  obtain ⟨s, -, e⟩ := exists_sign_pr_of_perm h h ((List.perm_cons_erase hb).symm.cons b)
  rw [(e n).1]
  have : pr w (b :: b :: l.erase b) n = 0 := half (by
    conv_lhs => arg 1; rw [pr_swap h]
    simp)
  simp [this]
theorem pr_eq_zero_of_not_nodup (h : Alt w) {l : List σ} (hl : ¬ l.Nodup) (n : ℤ) : pr w l n = 0 := by
  induction l generalizing n with
  | nil => simp at hl
  | cons b l ih =>
    by_cases hb : b ∈ l
    · exact proj_mem₂ h hb n
    · rw [pr, ih (fun x => hl (List.nodup_cons.2 ⟨hb, x⟩)), mul_zero]
theorem mul_pr_of_anticommute {y : B} (h : ∀ b n, y * w b n = -(w b n * y)) (l : List σ) (n : ℤ) :
    y * pr w l n = (-1 : ℤ) ^ l.length • (pr w l n * y) := by
  induction l generalizing n with
  | nil => simp [pr]
  | cons b l ih => rw [pr, ← mul_assoc, h, neg_mul, mul_assoc, ih]; simp [pow_succ, mul_assoc, -zsmul_eq_mul]
theorem mul_pr_of_commute {y : B} (l : List σ) (h : ∀ b ∈ l, ∀ n, y * w b n = w b n * y) (n : ℤ) :
    y * pr w l n = pr w l n * y := by
  induction l generalizing n with
  | nil => simp [pr]
  | cons b l ih =>
    rw [pr, ← mul_assoc, h b (by simp), mul_assoc, ih fun c hc => h c (by simp [hc]), mul_assoc]
theorem pr_theta {y : B} {c d : σ} (h : ∀ b n, y * w b n - w b n * y = if b = c then -w d n else 0)
    {l : List σ} (hc : c ∉ l) (n : ℤ) : y * pr w (c :: l) n - pr w (c :: l) n * y = -pr w (d :: l) n := by
  have := mul_pr_of_commute (w := w) (y := y) l (fun b hb n => by
    rw [← sub_eq_zero, h, if_neg (fun e : b = c => hc (e ▸ hb))]) (n + 1)
  rw [pr, pr, mul_assoc, ← this, ← mul_assoc, ← mul_assoc, ← sub_mul, h, if_pos rfl, neg_mul]
structure IsExteriorTensorAlgebra (φ : A →+* B) (e ι : σ → B) : Prop extends CanonicalAnticommutationRelations₂ e ι where
  inj : Function.Injective φ
  ce : ∀ x a, φ x * e a = e a * φ x
  ci : ∀ x a, φ x * ι a = ι a * φ x
def el (e : σ → B) (l : List σ) : B := pr (fun b _ => e b) l 0
theorem pr_const_eq_el (e : σ → B) (l : List σ) (n : ℤ) : pr (fun b _ => e b) l n = el e l := by
  unfold el
  induction l generalizing n with
  | nil => rfl
  | cons b l ih => rw [pr, pr, ih, ih (0 + 1)]
theorem el_cons_eq_mul (e : σ → B) (b : σ) (l : List σ) : el e (b :: l) = e b * el e l := by rw [el, pr, pr_const_eq_el]
theorem el_append (e : σ → B) (l l' : List σ) : el e (l ++ l') = el e l * el e l' := by rw [el, pr_append₂, pr_const_eq_el, pr_const_eq_el]
variable {φ : A →+* B} {e ι : σ → B}
theorem IsExteriorTensorAlgebra.alt (h : IsExteriorTensorAlgebra φ e ι) : Alt fun b _ => e b := fun b c _ => h.ee b c
theorem IsExteriorTensorAlgebra.cell₃ (h : IsExteriorTensorAlgebra φ e ι) (x : A) (l : List σ) : φ x * el e l = el e l * φ x :=
  mul_pr_of_commute l (fun b _ _ => h.ce x b) 0
theorem IsExteriorTensorAlgebra.zero (h : IsExteriorTensorAlgebra φ e ι) {l : List σ} (hl : l.Nodup) {x : A} (hx : el e l * φ x = 0) : x = 0 := by
  induction l with
  | nil => exact h.inj (by simpa [el, pr] using hx)
  | cons b l ih =>
    rw [List.nodup_cons] at hl
    refine ih hl.2 ?_
    have a : ∀ l : List σ, b ∉ l → ι b * el e l = (-1 : ℤ) ^ l.length • (el e l * ι b) := by
      intro l hb
      induction l with
      | nil => simp [el, pr]
      | cons c l ih =>
        rw [List.mem_cons, not_or] at hb
        rw [el_cons_eq_mul, ← mul_assoc, h.ie, if_neg hb.1, zero_sub, neg_mul, mul_assoc, ih hb.2]; simp [pow_succ, mul_assoc, -zsmul_eq_mul]
    have := congrArg (ι b * ·) hx
    simp only [el_cons_eq_mul, ← mul_assoc, h.ie, if_true, sub_mul, one_mul, mul_zero] at this
    rw [mul_assoc (e b), a l hl.1, mul_smul_comm, smul_mul_assoc, ← mul_assoc, mul_assoc _ (ι b), ← h.ci, ← mul_assoc,
      ← el_cons_eq_mul, hx] at this
    simpa using this
theorem IsExteriorTensorAlgebra.eq (h : IsExteriorTensorAlgebra φ e ι) {l : List σ} (hl : l.Nodup) {x y : A} (hx : el e l * φ x = el e l * φ y) : x = y :=
  sub_eq_zero.1 (h.zero hl (by rw [map_sub, mul_sub, hx, sub_self]))
def Gr (φ : A →+* B) (e : σ → B) (k : ℕ) : AddSubgroup B :=
  AddSubgroup.closure {y | ∃ l x, l.length = k ∧ y = el e l * φ x}
theorem IsExteriorTensorAlgebra.mul_mem_exteriorDegreePiece_add (h : IsExteriorTensorAlgebra φ e ι) {j k : ℕ} {y z : B} (hy : y ∈ Gr φ e j) (hz : z ∈ Gr φ e k) : y * z ∈ Gr φ e (j + k) := by
  induction hy using AddSubgroup.closure_induction with
  | zero => simp
  | add _ _ _ _ a b => rw [add_mul]; exact add_mem a b
  | neg _ _ a => rw [neg_mul]; exact neg_mem a
  | mem y hy =>
    obtain ⟨l, x, hl, rfl⟩ := hy
    induction hz using AddSubgroup.closure_induction with
    | zero => simp
    | add _ _ _ _ a b => rw [mul_add]; exact add_mem a b
    | neg _ _ a => rw [mul_neg]; exact neg_mem a
    | mem z hz =>
      obtain ⟨l', x', hl', rfl⟩ := hz
      refine AddSubgroup.subset_closure ⟨l ++ l', x * x', by simp [hl, hl'], ?_⟩
      rw [el_append, map_mul, mul_assoc, ← mul_assoc (φ x), h.cell₃, mul_assoc, mul_assoc]
theorem IsExteriorTensorAlgebra.g1 (h : IsExteriorTensorAlgebra φ e ι) (a : σ) (x : A) : e a * φ x ∈ Gr φ e 1 :=
  AddSubgroup.subset_closure ⟨[a], x, rfl, by simp [el, pr]⟩
theorem IsExteriorTensorAlgebra.gpr (h : IsExteriorTensorAlgebra φ e ι) (hw : ∀ b n, w b n ∈ Gr φ e 1) (l : List σ) (n : ℤ) : pr w l n ∈ Gr φ e l.length := by
  induction l generalizing n with
  | nil => exact AddSubgroup.subset_closure ⟨[], 1, rfl, by simp [el, pr]⟩
  | cons b l ih => rw [List.length_cons, add_comm]; exact h.mul_mem_exteriorDegreePiece_add (hw b n) (ih _)
theorem perm_full {l l' : List σ} (hl : l.Nodup) (hl' : l'.Nodup) (h : l.length = Fintype.card σ)
    (h' : l'.length = Fintype.card σ) : l.Perm l' := by
  refine List.perm_of_nodup_nodup_toFinset_eq hl hl' ?_
  rw [Finset.eq_univ_of_card _ ((List.toFinset_card_of_nodup hl).trans h),
    Finset.eq_univ_of_card _ ((List.toFinset_card_of_nodup hl').trans h')]
theorem IsExteriorTensorAlgebra.top (h : IsExteriorTensorAlgebra φ e ι) {l : List σ} (hl : l.Nodup) (hN : l.length = Fintype.card σ) {y : B}
    (hy : y ∈ Gr φ e (Fintype.card σ)) : ∃ x, y = el e l * φ x := by
  induction hy using AddSubgroup.closure_induction with
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ a b => obtain ⟨x, rfl⟩ := a; obtain ⟨x', rfl⟩ := b; exact ⟨x + x', by simp [mul_add]⟩
  | neg _ _ a => obtain ⟨x, rfl⟩ := a; exact ⟨-x, by simp⟩
  | mem y hy =>
    obtain ⟨l', x, hl', rfl⟩ := hy
    by_cases hd : l'.Nodup
    · obtain ⟨s, -, e'⟩ := exists_sign_pr_of_perm h.alt h.alt (perm_full hl hd hN hl')
      exact ⟨s • x, by rw [el, (e' 0).1, el]; simp [-zsmul_eq_mul]⟩
    · exact ⟨0, by rw [el, pr_eq_zero_of_not_nodup h.alt hd]; simp⟩
end UnitaryBaseChange.ChevalleyEilenbergAlgebra
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.ChevalleyEilenbergAlgebra
variable {σ A B : Type} [Fintype σ] [DecidableEq σ] [Ring A] [Ring B] [Algebra ℂ B]
def SatisfiesGLCommutationRelations (E : σ → σ → A) : Prop := ∀ a b c d,
  E a b * E c d - E c d * E a b = (if b = c then E a d else 0) - (if d = a then E c b else 0)
def eta (φ : A →+* B) (e : σ → B) (E : σ → σ → A) (b : σ) : B := ∑ a, e a * φ (E a b)
def ww (φ : A →+* B) (e : σ → B) (E : σ → σ → A) (x : A) (b : σ) (n : ℤ) : B := e b * φ (x + n) - eta φ e E b
variable {φ : A →+* B} {e ι : σ → B} {E : σ → σ → A} {x : A}
theorem IsExteriorTensorAlgebra.e_eta (h : IsExteriorTensorAlgebra φ e ι) (a b : σ) : e a * eta φ e E b = -(eta φ e E b * e a) := by
  simp only [eta, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← mul_assoc, h.ee, mul_assoc _ _ (e a), h.ce, neg_mul, mul_assoc]
theorem IsExteriorTensorAlgebra.e_mul_ww_anticomm (h : IsExteriorTensorAlgebra φ e ι) (a b : σ) (n : ℤ) : e a * ww φ e E x b n = -(ww φ e E x b n * e a) := by
  rw [ww, mul_sub, sub_mul, h.e_eta, ← mul_assoc, h.ee, mul_assoc (e b) (φ _), h.ce]; noncomm_ring
theorem IsExteriorTensorAlgebra.c_eta (h : IsExteriorTensorAlgebra φ e ι) {y : A} (hy : ∀ a b, y * E a b = E a b * y) (b : σ) :
    φ y * eta φ e E b = eta φ e E b * φ y := by
  simp only [eta, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← mul_assoc, h.ce, mul_assoc, ← map_mul, hy, map_mul, mul_assoc]
theorem IsExteriorTensorAlgebra.eta_eta (h : IsExteriorTensorAlgebra φ e ι) (hE : SatisfiesGLCommutationRelations E) (b c : σ) : eta φ e E b * eta φ e E c + eta φ e E c * eta φ e E b =
    -(e b * eta φ e E c) - e c * eta φ e E b := by
  have a : ∀ b c, eta φ e E b * eta φ e E c = ∑ a, ∑ d, e a * e d * φ (E a b * E d c) := by
    intro b c
    simp only [eta, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
    rw [mul_assoc, ← mul_assoc (φ _), h.ce, map_mul, mul_assoc, mul_assoc]
  rw [a, a c b, Finset.sum_comm (f := fun a d => e a * e d * φ (E a c * E d b)), ← Finset.sum_add_distrib]
  have : ∀ a d, e a * e d * φ (E a b * E d c) + e d * e a * φ (E d c * E a b) =
      (if b = d then -(e b * (e a * φ (E a c))) else 0) - if c = a then e c * (e d * φ (E d b)) else 0 := by
    intro a d
    rw [h.ee d a, neg_mul, ← sub_eq_add_neg, ← mul_sub, ← map_sub, hE, map_sub, mul_sub]
    congr 1
    · split_ifs with k
      · subst k; rw [h.ee a b, neg_mul, mul_assoc]
      · simp
    · split_ifs with k
      · subst k; rw [mul_assoc]
      · simp
  simp only [← Finset.sum_add_distrib, this, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_comm]
  simp [eta, Finset.mul_sum]
theorem cen_add (hx : ∀ y, x * y = y * x) (n : ℤ) (y : A) : (x + n) * y = y * (x + n) := by
  rw [add_mul, mul_add, hx, Int.cast_comm]
theorem IsExteriorTensorAlgebra.alt_ww_of_glCommutationRelations (h : IsExteriorTensorAlgebra φ e ι) (hE : SatisfiesGLCommutationRelations E) (hx : ∀ y, x * y = y * x) : Alt (ww φ e E x) := by
  intro b c n
  have e1 : φ (x + (n + 1 : ℤ)) = φ (x + n) + 1 := by push_cast; rw [← add_assoc, map_add, map_one]
  have k := fun b => h.c_eta (E := E) (fun a b => cen_add hx n (E a b)) b
  have k' := h.ce (x + n)
  have t := h.eta_eta hE b c
  simp only [ww, e1]
  generalize φ (x + n) = u at *
  have p : ∀ b c, (e b * u - eta φ e E b) * (e c * (u + 1) - eta φ e E c) = e b * e c * (u * (u + 1))
      - e b * eta φ e E c * u + e c * eta φ e E b * (u + 1) + eta φ e E b * eta φ e E c := by
    intro b c
    have k2 : ∀ a z, u * (e a * z) = e a * (u * z) := fun a z => by rw [← mul_assoc, k', mul_assoc]
    rw [h.e_eta c b]
    simp only [mul_sub, sub_mul, mul_add, add_mul, mul_assoc, k2, k, k', mul_one, neg_mul]
    abel
  rw [p, p, h.ee c b, eq_sub_of_add_eq t]; noncomm_ring
theorem IsExteriorTensorAlgebra.th_e (h : IsExteriorTensorAlgebra φ e ι) (y : A) (c d b : σ) :
    (φ y - e d * ι c) * e b - e b * (φ y - e d * ι c) = if b = c then -e d else 0 := by
  rw [sub_mul, mul_sub, h.ce, mul_assoc, h.ie, ← mul_assoc (e b), h.ee b d]
  by_cases k : b = c
  · simp [k, mul_sub, mul_assoc]; abel
  · simp [k, Ne.symm k, mul_assoc]
theorem IsExteriorTensorAlgebra.ww_commutator (h : IsExteriorTensorAlgebra φ e ι) (hE : SatisfiesGLCommutationRelations E) (hx : ∀ y, x * y = y * x) (c d b : σ) (n : ℤ) :
    (φ (E c d) - e d * ι c) * ww φ e E x b n - ww φ e E x b n * (φ (E c d) - e d * ι c) =
      if b = c then -ww φ e E x d n else 0 := by
  have t : ∀ a y, (φ (E c d) - e d * ι c) * (e a * φ y) - e a * φ y * (φ (E c d) - e d * ι c) =
      (if a = c then -(e d * φ y) else 0) + e a * φ (E c d * y - y * E c d) := by
    intro a y
    have : φ y * (φ (E c d) - e d * ι c) = (φ (E c d) - e d * ι c) * φ y - φ (E c d * y - y * E c d) := by
      rw [mul_sub, sub_mul, ← mul_assoc, h.ce y, mul_assoc, h.ci, map_sub, map_mul, map_mul]; noncomm_ring
    rw [mul_assoc (e a), this, mul_sub (e a), ← mul_assoc, ← mul_assoc, ← sub_add, ← sub_mul, h.th_e]
    split_ifs <;> simp
  have u : (φ (E c d) - e d * ι c) * eta φ e E b - eta φ e E b * (φ (E c d) - e d * ι c) =
      if b = c then -eta φ e E d else 0 := by
    simp only [eta, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, t, hE c d]
    simp only [map_sub, mul_sub, apply_ite φ, map_zero, mul_ite, mul_zero, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    split_ifs <;> first | simp | abel
  have v := t b (x + n)
  rw [cen_add hx n, sub_self, map_zero, mul_zero, add_zero] at v
  rw [ww, mul_sub _ _ (eta φ e E b), sub_mul _ (eta φ e E b), sub_sub_sub_comm, u, v]
  split_ifs <;> simp [ww]; abel
theorem IsExteriorTensorAlgebra.ww_mem_exteriorDegreePiece_one (h : IsExteriorTensorAlgebra φ e ι) (b : σ) (n : ℤ) : ww φ e E x b n ∈ Gr φ e 1 :=
  sub_mem (h.g1 _ _) (sum_mem fun a _ => h.g1 _ _)
def IsCapelliElement (φ : A →+* B) (e : σ → B) (E : σ → σ → A) (x : A) (n : ℤ) (C : A) : Prop :=
  ∀ l : List σ, l.Nodup → l.length = Fintype.card σ → pr (ww φ e E x) l n = el e l * φ C
theorem IsExteriorTensorAlgebra.exC (h : IsExteriorTensorAlgebra φ e ι) (hE : SatisfiesGLCommutationRelations E) (hx : ∀ y, x * y = y * x) (n : ℤ) : ∃ C, IsCapelliElement φ e E x n C := by
  have l1 : (Finset.univ : Finset σ).toList.length = Fintype.card σ := by simp
  obtain ⟨C, hC⟩ := h.top (Finset.nodup_toList _) l1 (l1 ▸ h.gpr (h.ww_mem_exteriorDegreePiece_one (E := E) (x := x)) _ n)
  refine ⟨C, fun l hl hN => ?_⟩
  obtain ⟨s, -, k⟩ := exists_sign_pr_of_perm (h.alt_ww_of_glCommutationRelations hE hx) h.alt (perm_full (Finset.nodup_toList _) hl l1 hN)
  rw [(k n).1, el, (k 0).2, hC, el, smul_mul_assoc]
def er (c : σ) : List σ := (Finset.univ.erase c).toList
theorem mem_er_iff_ne {c d : σ} : d ∈ er c ↔ d ≠ c := by simp [er]
theorem nodup_cons_er (c : σ) : (c :: er c).Nodup := List.nodup_cons.2 ⟨by simp [mem_er_iff_ne], Finset.nodup_toList _⟩
theorem length_er_add_one (c : σ) : (er c).length + 1 = Fintype.card σ := by
  rw [er, Finset.length_toList, Finset.card_erase_add_one (Finset.mem_univ c), Finset.card_univ]
theorem nodup_er_append_singleton (c : σ) : (er c ++ [c]).Nodup := (List.perm_append_singleton c _).nodup_iff.2 (nodup_cons_er c)
theorem IsExteriorTensorAlgebra.central (h : IsExteriorTensorAlgebra φ e ι) (hE : SatisfiesGLCommutationRelations E) (hx : ∀ y, x * y = y * x) {n : ℤ} {C : A} (hC : IsCapelliElement φ e E x n C)
    (c d : σ) : E c d * C = C * E c d := by
  have a := pr_theta (h.ww_commutator hE hx c d) (l := er c) (by simp [mem_er_iff_ne]) n
  have b := pr_theta (w := fun b _ => e b) (fun b _ => h.th_e (E c d) c d b) (l := er c) (by simp [mem_er_iff_ne]) 0
  have k : pr (ww φ e E x) (d :: er c) n = el e (d :: er c) * φ C := by
    by_cases hd : d = c
    · subst hd; exact hC _ (nodup_cons_er d) (length_er_add_one d)
    · rw [el, proj_mem₂ (h.alt_ww_of_glCommutationRelations hE hx) (mem_er_iff_ne.2 hd), proj_mem₂ h.alt (mem_er_iff_ne.2 hd), zero_mul]
  rw [hC _ (nodup_cons_er c) (length_er_add_one c), k] at a
  rw [← el, ← el] at b
  rw [← sub_eq_zero]
  refine h.zero (nodup_cons_er c) ?_
  have : φ C * (e d * ι c) = e d * ι c * φ C := by rw [← mul_assoc, h.ce, mul_assoc, h.ci, mul_assoc]
  rw [← neg_mul, ← b, mul_assoc (el e _), mul_sub (φ C), this] at a
  rw [map_sub, map_mul, map_mul, ← sub_eq_zero.2 a]; noncomm_ring
theorem IsExteriorTensorAlgebra.cof (h : IsExteriorTensorAlgebra φ e ι) (hE : SatisfiesGLCommutationRelations E) (hx : ∀ y, x * y = y * x) {n : ℤ} {C C' : A} (hC : IsCapelliElement φ e E x n C)
    (hC' : IsCapelliElement φ e E x (n - 1) C') : ∃ Y : σ → σ → A,
    (∀ j a, pr (ww φ e E x) (er j) n * e a = el e (er j ++ [j]) * φ (Y j a)) ∧
    (∀ j k, Y j k * (x + (n + (er j).length : ℤ)) - ∑ a, Y j a * E a k = if j = k then C else 0) ∧
    ∀ j, (x + (n - 1 : ℤ)) * Y j j - ∑ a, E a j * Y j a = C' := by
  have l1 : ∀ j : σ, (er j ++ [j]).length = Fintype.card σ := fun j => by simp [length_er_add_one]
  have : ∀ j a, ∃ y, pr (ww φ e E x) (er j) n * e a = el e (er j ++ [j]) * φ y := fun j a =>
    h.top (nodup_er_append_singleton j) (l1 j) (length_er_add_one j ▸ h.mul_mem_exteriorDegreePiece_add (h.gpr h.ww_mem_exteriorDegreePiece_one _ n) (by simpa using h.g1 a 1))
  choose Y hY using this
  refine ⟨Y, hY, fun j k => h.eq (nodup_er_append_singleton j) ?_, fun j => h.eq (nodup_er_append_singleton j) ?_⟩
  · have : el e (er j ++ [j]) * φ (if j = k then C else 0) = pr (ww φ e E x) (er j ++ [k]) n := by
      split_ifs with hk
      · subst hk; rw [hC _ (nodup_er_append_singleton j) (l1 j)]
      · rw [pr_eq_zero_of_not_nodup (h.alt_ww_of_glCommutationRelations hE hx), map_zero, mul_zero]
        rw [(List.perm_append_singleton k _).nodup_iff, List.nodup_cons]
        exact fun t => t.1 (mem_er_iff_ne.2 (Ne.symm hk))
    rw [this, pr_append₂]
    simp only [pr, mul_one, ww, eta, mul_sub, Finset.mul_sum, map_sub, map_mul, map_sum, ← mul_assoc, hY]
  · have t := hC' _ (nodup_cons_er j) (length_er_add_one j)
    have a1 := fun a => mul_pr_of_anticommute (w := ww φ e E x) (h.e_mul_ww_anticomm a) (er j) n
    have a2 := mul_pr_of_anticommute (w := fun b _ => e b) (fun b _ => h.ee j b) (er j) 0
    rw [← el] at a2
    rw [pr, sub_add_cancel, el_cons_eq_mul, a2, ww, eta] at t
    simp only [sub_mul, Finset.sum_mul, ← h.ce, mul_assoc, a1, hY, mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum,
      ← smul_sub] at t
    have t2 := congrArg (fun z => (-1 : ℤ) ^ (er j).length • z) t
    simp only [smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul, ← mul_assoc, h.cell₃, h.ce] at t2
    rw [el_append] at t2 ⊢
    simp only [map_sub, map_mul, map_sum, mul_sub, Finset.mul_sum, ← mul_assoc]
    rw [t2]; simp [el, pr, mul_assoc]
end UnitaryBaseChange.ChevalleyEilenbergAlgebra
end
end
