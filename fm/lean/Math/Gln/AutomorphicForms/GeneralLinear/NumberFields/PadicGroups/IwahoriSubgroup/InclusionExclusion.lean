import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.IwahoriSubgroup.MatrixLattices

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical Pointwise

noncomputable section
namespace GeneralLinearForms.JacquetLanglandsSteinberg.SignLemmas
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Steinberg
open GeneralLinearForms.Arcs (Mv ft zl ordAt muAt intAt)
variable {k : Type} [Field k] [NumberField k] {n : ℕ} {v : Pl k}

theorem norm_congr (x : v.adicCompletion k) {s t : ℤ} (h : -n ≤ s ∧ s < n ∧ -n ≤ t ∧ t < n ∧ (s < 0 ↔ t < 0)) (a b : ℕ) :
    ‖x‖ ≤ q v ^ ((s : ℝ) / n + b - a) ↔ ‖x‖ ≤ q v ^ ((t : ℝ) / n + b - a) := by
  rw [norm_le_floor, norm_le_floor _ (_ / n + _ - _), floor_eq s h.1 h.2.1, floor_eq t h.2.2.1 h.2.2.2.1]; simp only [h.2.2.2.2]

theorem lt_one {s : ℝ} (h : -1 ≤ s) (h' : s < 0) (x : v.adicCompletion k) : ‖x‖ ≤ q v ^ s ↔ ‖x‖ < 1 := by
  refine ⟨fun h => h.trans_lt (Real.rpow_lt_one_of_one_lt_of_neg q1 h'), fun h1 => ?_⟩
  by_cases hx : x = 0
  · simpa [hx] using Real.rpow_nonneg q0.le _
  rw [show ‖x‖ = q v ^ (-ordAt x) from Arcs.FinitePlaceFourierBounds.norm_ord hx] at h1 ⊢
  rw [zpow_lt_one_iff_right₀ q1] at h1
  rw [← Real.rpow_intCast]
  exact Real.rpow_le_rpow_of_exponent_le q1.le (le_trans (by exact_mod_cast (by omega)) h)

theorem off_iff (J : Finset (Fin n)) {a b : Fin n} (h : a ≠ b) (x : v.adicCompletion k) :
    ‖x‖ ≤ q v ^ (LatticeEntryBound J a b / n + b.val - a.val) ↔ ‖x‖ ≤ q v ^ (((a.val : ℝ) - b.val) / n + b.val - a.val) := by
  have := norm_congr x (n := n) (s := a.val - b.val - if a ∈ J then 1 else 0) (t := a.val - b.val) (by split_ifs <;> omega) a b
  push_cast at this; exact this

theorem mem_box_latticeEntryBound_iff {J : Finset (Fin n)} {x} : x ∈ box v (LatticeEntryBound J) ↔ x ∈ box v (fun a b => a.val - b.val) ∧ ∀ a ∈ J, ‖x a a‖ < 1 := by
  have dg : ∀ a ∈ J, ‖x a a‖ ≤ q v ^ (LatticeEntryBound J a a / n + a.val - a.val) ↔ ‖x a a‖ < 1 := fun a ha => by
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast a.pos
    simp only [LatticeEntryBound, ite_eq_left ha, sub_self, add_sub_cancel_right, zero_sub]
    exact lt_one (by rw [le_div_iff₀ (by linarith)]; linarith) (div_neg_of_neg_of_pos (by norm_num) (by linarith)) _
  refine ⟨fun h => ⟨fun a b => ?_, fun a ha => (dg a ha).1 (h a a)⟩, fun h a b => ?_⟩ <;> rcases eq_or_ne a b with rfl | e
  · by_cases ha : a ∈ J
    · simpa using ((dg a ha).1 (h a a)).le
    · simpa [LatticeEntryBound, ha] using h a a
  · exact (off_iff J e _).1 (h a b)
  · by_cases ha : a ∈ J
    · exact (dg a ha).2 (h.2 a ha)
    · simpa [LatticeEntryBound, ha] using h.1 a a
  · exact (off_iff J e _).2 (h.1 a b)

theorem term_lt {x : Matrix (Fin n) (Fin n) (v.adicCompletion k)} (σ : Equiv.Perm (Fin n)) (a : Fin n)
    (h : ∀ b, ‖x (σ b) b‖ ≤ q v ^ (LatticeEntryBound {a} (σ b) b / n + b.val - (σ b).val)) : ‖Equiv.Perm.sign σ • ∏ b, x (σ b) b‖ ≤ q v ^ (-1 : ℝ) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast a.pos
  have := term_le (u := fun c => c.val - if c ∈ ({a} : Finset _) then 1 else 0) (y := fun c => c.val) σ fun b => by
    simpa only [LatticeEntryBound, sub_right_comm] using h b
  refine (lt_one le_rfl (by norm_num) _).2 (this.trans_lt (Real.rpow_lt_one_of_one_lt_of_neg q1 (div_neg_of_neg_of_pos ?_ hn)))
  simp [Finset.sum_sub_distrib]

theorem det_one {x} (h : x ∈ box v fun a b : Fin n => a.val - b.val) : ‖x.det‖ = 1 ↔ ∀ a, ¬‖x a a‖ < 1 := by
  have l := lt_one (v := v) le_rfl (show (-1 : ℝ) < 0 by norm_num)
  have p := Real.rpow_nonneg (q0 (v := v)).le (-1)
  rw [det_apply]
  refine ⟨fun h1 a ha => ((l _).1 ?_).ne h1, fun h1 => ?_⟩
  · exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg p fun σ _ => term_lt σ a fun b => mem_box_latticeEntryBound_iff.2 ⟨h, by simpa using ha⟩ _ b
  have e : ‖Equiv.Perm.sign (1 : Equiv.Perm (Fin n)) • ∏ b, x ((1 : Equiv.Perm (Fin n)) b) b‖ = 1 := by
    simpa using Finset.prod_eq_one fun a _ => le_antisymm (by simpa using h a a) (not_lt.1 (h1 a))
  have s : ‖∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)), Equiv.Perm.sign σ • ∏ b, x (σ b) b‖ < 1 := by
    refine (l _).1 (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg p fun σ hσ => ?_)
    obtain ⟨a, ha⟩ : ∃ a, σ a ≠ a := not_forall.1 fun e => Finset.ne_of_mem_erase hσ (Equiv.ext e)
    refine term_lt σ (σ a) fun b => ?_
    rcases eq_or_ne b a with rfl | e
    · exact (off_iff _ ha _).2 (h _ _)
    · simpa [LatticeEntryBound, e] using h (σ b) b
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 1), IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [e]; exact s.ne'), e, max_eq_left s.le]

theorem incl (x : AdicGeneralLinear v n) : (if x ∈ iwahoriSet₅ v n then 1 else 0 : ℂ) = ∑ J : Finset (Fin n), (-1) ^ J.card * one v (LatticeEntryBound J) (of.symm x.val) := by
  simp only [one, Equiv.apply_symm_apply, mem_box_latticeEntryBound_iff, iwahoriSet₅, mem_stab]
  by_cases h : x.val ∈ box v fun a b : Fin n => a.val - b.val
  swap
  · simp [h]
  have := Finset.prod_one_add (f := fun a => (-1 : ℂ) * if ‖x.val a a‖ < 1 then 1 else 0) Finset.univ
  simp only [Finset.powerset_univ, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_boole] at this
  simp only [h, true_and, and_true, det_one h]
  convert this
  rw [Finset.prod_congr rfl (g := fun a => if ¬‖x.val a a‖ < 1 then (1 : ℂ) else 0) fun a _ => by split_ifs <;> simp, Finset.prod_boole]
  simp

theorem nxt (a i : Fin n) : (a.val + 1) % n = i.val ↔ a.val + 1 = i.val ∨ a.val + 1 = n ∧ i.val = 0 := by
  rcases eq_or_ne (a.val + 1) n with e | e
  · rw [e, Nat.mod_self]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem edge {J : Finset (Fin n)} (h0 : J ≠ ∅) (h1 : J ≠ Finset.univ) : ∃ a ∈ J, ∃ i ∉ J, (a.val + 1) % n = i.val := by
  by_contra h
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 h0
  have : ∀ m : ℕ, ∀ i : Fin n, (a.val + m) % n = i.val → i ∈ J := fun m => by
    induction m with
    | zero => intro i e; rwa [show i = a from Fin.ext (by rw [← e, add_zero, Nat.mod_eq_of_lt a.2])]
    | succ m ih => exact fun i e => by_contra fun hi => h ⟨⟨_, Nat.mod_lt _ a.pos⟩, ih _ rfl, i, hi, by rw [← e, Nat.mod_add_mod, add_assoc]⟩
  exact h1 (Finset.eq_univ_of_forall fun i => this (n - a.val + i.val) i (by
    rw [show a.val + (n - a.val + i.val) = n + i.val by omega, Nat.add_mod_left, Nat.mod_eq_of_lt i.2]))

theorem parahoric_eq_stabilizer {a i : Fin n} (h : (a.val + 1) % n = i.val) : para v i = stab v fun b => b.val + if b = a then 1 else 0 := by
  unfold para; congr 1; funext b
  have : (b.val + 1) % n = i.val ↔ b = a := by rw [nxt] at h ⊢; omega
  simp only [this]; split_ifs <;> simp

theorem right {J : Finset (Fin n)} (h0 : J ≠ ∅) (h1 : J ≠ Finset.univ) : ∃ i, ∀ κ ∈ para v i, ∀ x ∈ box v (LatticeEntryBound J), x * κ.val ∈ box v (LatticeEntryBound J) := by
  obtain ⟨c, hc, i, hi, h⟩ := edge h0 h1
  have e : box v (LatticeEntryBound J) = box v fun a b => (a.val - if a ∈ J ∧ a ≠ c then 1 else 0) - (b.val + if b = c then 1 else 0) := box_congr fun a b => by
    refine ⟨a.val - b.val - if a ∈ J then 1 else 0, (a.val - if a ∈ J ∧ a ≠ c then 1 else 0) - (b.val + if b = c then 1 else 0), by simp [LatticeEntryBound], by push_cast; rfl, ?_⟩
    rw [nxt] at h
    by_cases ha : a ∈ J
    · have : a ≠ i := fun e => hi (e ▸ ha)
      simp only [ha, true_and, ite_true]; split_ifs <;> omega
    · have : a ≠ c := fun e => ha (e ▸ hc)
      simp only [ha, false_and, ite_false]; split_ifs <;> omega
  rw [e]
  exact ⟨i, fun κ hκ x hx => box_mul (fun _ _ _ => le_of_eq (by ring)) hx (mem_stab.1 ((parahoric_eq_stabilizer h).subset hκ)).2⟩

theorem left {J : Finset (Fin n)} (h0 : J ≠ ∅) (h1 : J ≠ Finset.univ) : ∃ i, ∀ κ ∈ para v i, ∀ x ∈ box v (LatticeEntryBound J), κ.val * x ∈ box v (LatticeEntryBound J) := by
  obtain ⟨c, hc, i, hi, h⟩ := edge (J := Jᶜ) (by simpa using h1) (by simpa using h0)
  rw [Finset.mem_compl] at hc hi
  have e : box v (LatticeEntryBound J) = box v fun a b => (a.val + if a = c then 1 else 0) - (b.val + if b ∈ J ∨ b = c then 1 else 0) := box_congr fun a b => by
    refine ⟨a.val - b.val - if a ∈ J then 1 else 0, (a.val + if a = c then 1 else 0) - (b.val + if b ∈ J ∨ b = c then 1 else 0), by simp [LatticeEntryBound], by push_cast; rfl, ?_⟩
    rw [nxt] at h
    have h2 : a ∈ J → a ≠ c := fun ha e => hc (e ▸ ha)
    have h3 : b ∉ J → b ≠ i := fun hb e => hi (e ▸ hb)
    have h4 : a = b → (a ∈ J ↔ b ∈ J) := fun e => e ▸ Iff.rfl
    by_cases ha : a ∈ J <;> by_cases hb : b ∈ J <;> simp only [ha, hb, true_or, false_or, ite_true, ite_false, not_true, not_false_iff, true_imp_iff, iff_true, iff_false, imp_false] at h2 h3 h4 ⊢ <;>
      split_ifs <;> omega
  rw [e]
  exact ⟨i, fun κ hκ x hx => box_mul (fun _ _ _ => le_of_eq (by ring)) (mem_stab.1 ((parahoric_eq_stabilizer h).subset hκ)).2 hx⟩

theorem iwahori_subset_para (i : Fin n) : iwahoriSet₅ v n ⊆ para v i := fun g hg => ⟨hg.1, fun a b => by
  rcases eq_or_ne a b with rfl | e
  · simpa using hg.2 a a
  refine ((off_iff Finset.univ e _).2 (hg.2 a b)).trans (Real.rpow_le_rpow_of_exponent_le q1.le ?_)
  gcongr
  simp only [LatticeEntryBound, Finset.mem_univ, ite_true]; split_ifs <;> linarith⟩

end GeneralLinearForms.JacquetLanglandsSteinberg.SignLemmas
