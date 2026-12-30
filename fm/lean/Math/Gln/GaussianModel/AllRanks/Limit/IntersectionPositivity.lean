import Gln.GaussianModel.AllRanks.Limit.TameClasses

namespace Grand.Limit

open Classes ComplexOrder

variable {n : ℕ} {P : Type} [Classes n P] {D D' H : P → ℝ} {x y : Class P}

variable (P) in
def nef : Subsemiring (Class P) := .closure (cls '' {H : P → ℝ | IsConvex H})

theorem IsConvex.mem_nef (h : IsConvex H) : cls H ∈ nef P := Subsemiring.subset_closure ⟨H, h, rfl⟩

theorem nef_induction {Q : Class P → Prop} (prod : ∀ k (H : Fin k → P → ℝ), (∀ i, IsConvex (H i)) → Q (∏ i, cls (H i))) (zero : Q 0)
    (add : ∀ x y, Q x → Q y → Q (x + y)) (h : x ∈ nef P) : Q x := by
  refine AddSubmonoid.closure_induction (fun y hy => ?_) zero (fun x y _ _ => add x y) (Subsemiring.mem_closure_iff.1 h)
  obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure hy
  choose H a b using fun i : Fin l.length => hl l[i.1] (List.getElem_mem _)
  simpa [b] using prod _ H a

theorem star_of_mem_nef (h : x ∈ nef P) : star x = x :=
  nef_induction (Q := fun x => star x = x) (by simp [star_prod]) (by simp) (by simp +contextual) h

theorem ofReal_re_num (h : star x = x) : ((num x).re : ℂ) = num x := Complex.conj_eq_iff_re.1 ((num_star x).symm.trans (congrArg _ h))

theorem re_num_nonneg (h0 : 0 ≤ D) (h : x ∈ nef P) : 0 ≤ (num (cls D * x)).re := by
  by_cases t : Tame D
  · refine nef_induction (Q := fun x => 0 ≤ (num (cls D * x)).re) (fun k H c => ?_) (by simp) (fun x y a b => by simpa [mul_add] using add_nonneg a b) h
    simpa only [t.cls_eq, (c _).tame.cls_eq] using nonneg t h0 c
  · simp [cls_of_not_tame t]

theorem re_num_nonneg_of_nef (h : x ∈ nef P) : 0 ≤ (num x).re :=
  nef_induction (Q := fun x => 0 ≤ (num x).re) (fun k H c => by simpa only [(c _).tame.cls_eq] using nonneg_convex c) (by simp)
    (fun x y a b => by simpa using add_nonneg a b) h

theorem num_nonneg (h0 : 0 ≤ D) (h : x ∈ nef P) : 0 ≤ num (cls D * x) := by
  rw [← ofReal_re_num (by simp [star_of_mem_nef h])]; exact_mod_cast re_num_nonneg h0 h

theorem re_num_mono (t : Tame D) (t' : Tame D') (l : D ≤ D') (h : x ∈ nef P) : (num (cls D * x)).re ≤ (num (cls D' * x)).re := by
  simpa [cls_sub t' t, sub_mul] using re_num_nonneg (D := fun p => D' p - D p) (sub_nonneg.2 l) h

theorem norm_num_le (t' : Tame D') (l : ∀ p, |D p| ≤ D' p) (h : x ∈ nef P) : ‖num (cls D * x)‖ ≤ (num (cls D' * x)).re := by
  by_cases t : Tame D
  · rw [← ofReal_re_num (by simp [star_of_mem_nef h]), Complex.norm_real]
    exact abs_le.2 ⟨by simpa using re_num_mono t'.neg t (fun p => (abs_le.1 (l p)).1) h, re_num_mono t t' (fun p => (abs_le.1 (l p)).2) h⟩
  · simpa [cls_of_not_tame t] using re_num_nonneg (fun p => (abs_nonneg _).trans (l p)) h

end Grand.Limit
