import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.LoopRelations.Part02

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.X
open Polynomial

theorem exists_eq_X_pow_sub_C_mul_X_pow_sub_of_monic {K : Type} [Field K] {d : ℕ} {f : K[X]} (hm : f.Monic) (hn : f.natDegree = d + 1) :
    ∃ (δ : K) (h : K[X]), f = X ^ (d + 1) - C δ * X ^ d - h ∧ h.degree < d := by
  refine ⟨-f.coeff d, X ^ (d + 1) + C (f.coeff d) * X ^ d - f, by rw [C_neg]; ring, ?_⟩
  rw [degree_lt_iff_coeff_zero]
  intro m hm'
  simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow]
  rcases hm'.eq_or_lt with rfl | h
  · simp
  · rcases (Nat.succ_le_of_lt h).eq_or_lt with rfl | h'
    · have : f.coeff (d + 1) = 1 := hn ▸ hm.coeff_natDegree
      simp [this]
    · rw [coeff_eq_zero_of_natDegree_lt (hn.trans_lt h'), if_neg h.ne', if_neg h'.ne']; simp

theorem assembly_isFamilyThenPath : PlaneDataClosing := by
  intro K _ ι d f hd hm _ hn _ S0 G0 P0 hG hP
  classical
  obtain ⟨δ, h, e, hh⟩ := exists_eq_X_pow_sub_C_mul_X_pow_sub_of_monic hm hn
  have hh' : h.natDegree ≤ d := natDegree_le_of_degree_le hh.le
  have h1 : ∀ p : K[X], p.natDegree ≤ d → (p + 1).natDegree ≤ d := fun p a =>
    (natDegree_add_le _ _).trans (max_le a (by simp))
  obtain ⟨Pl, p0, p1, p2, p3, p4, p5, p6⟩ : ∃ Pl : Finset (K × K[X]), P0 ⊆ Pl ∧ (δ, h) ∈ Pl ∧
      (δ, h + 1) ∈ Pl ∧ (0, 0) ∈ Pl ∧ (1, 0) ∈ Pl ∧ (∀ l ∈ Pl, (l.1, 0) ∈ Pl) ∧
      ∀ l ∈ Pl, l.2.natDegree ≤ d := by
    let P1 := P0 ∪ {(δ, h), (δ, h + 1), (0, 0), (1, 0)}
    refine ⟨P1 ∪ P1.image fun l => (l.1, 0), fun l a =>
      Finset.mem_union_left _ (Finset.mem_union_left _ a), by simp only [P1, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, true_or, or_true],
      by simp only [P1, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, true_or, or_true],
      by simp only [P1, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, true_or, or_true],
      by simp only [P1, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, true_or, or_true],
      fun l a => ?_, fun l a => ?_⟩
    · rcases Finset.mem_union.1 a with a | a
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ a)
      · obtain ⟨l', b, rfl⟩ := Finset.mem_image.1 a
        exact Finset.mem_union_right _ a
    · rcases Finset.mem_union.1 a with a | a
      · rcases Finset.mem_union.1 a with a | a
        · exact hP l a
        · simp only [Finset.mem_insert, Finset.mem_singleton] at a
          rcases a with rfl | rfl | rfl | rfl
          exacts [hh', h1 h hh', by simp, by simp]
      · obtain ⟨l', b, rfl⟩ := Finset.mem_image.1 a
        simp
  obtain ⟨Gr, g0, g1, g2, g3, g4, g5, g6, g7⟩ : ∃ Gr : Finset K[X], G0 ⊆ Gr ∧ 0 ∈ Gr ∧ 1 ∈ Gr ∧
      X ^ d ∈ Gr ∧ X ^ d + 1 ∈ Gr ∧ (∀ l ∈ Pl, l.2 /ₘ (X - C l.1) ∈ Gr) ∧
      (∀ l ∈ Pl, ∀ l' ∈ Pl, C (l.1 - l'.1)⁻¹ * (l'.2 - l.2) ∈ Gr) ∧ ∀ g ∈ Gr, g.natDegree ≤ d := by
    refine ⟨(G0 ∪ {0, 1, X ^ d, X ^ d + 1}) ∪ (Pl.image (fun l => l.2 /ₘ (X - C l.1)) ∪
      Finset.image₂ (fun l l' => C (l.1 - l'.1)⁻¹ * (l'.2 - l.2)) Pl Pl), fun l a =>
      Finset.mem_union_left _ (Finset.mem_union_left _ a), by simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, true_or, or_true],
      by simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, true_or, or_true],
      by simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, true_or, or_true],
      by simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, true_or, or_true],
      fun l a => Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ a)), fun l a l' b => Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_image₂_of_mem a b)), fun g a => ?_⟩
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_image₂] at a
    rcases a with (a | rfl | rfl | rfl | rfl) | ⟨l, a, rfl⟩ | ⟨l, a, l', b, rfl⟩
    · exact hG g a
    · simp
    · simp
    · simp
    · exact h1 _ (by simp)
    · exact (natDegree_le_natDegree (degree_divByMonic_le _ _)).trans (p6 l a)
    · exact (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le (p6 _ b) (p6 _ a)))
  let Q := Finset.image₂ (· - ·) Gr Gr ∪ Finset.image₂ (fun l l' => l.2 - l'.2) Pl Pl
  let S := (S0 ∪ Pl.image Prod.fst) ∪ Q.biUnion fun q => q.roots.toFinset
  have hQ : ∀ q ∈ Q, q ≠ 0 → ∀ x, q.IsRoot x → x ∈ S := fun q a n x r => Finset.mem_union_right _
    (Finset.mem_biUnion.2 ⟨q, a, Multiset.mem_toFinset.2 ((mem_roots n).2 r)⟩)
  refine ⟨⟨S, Gr, Pl, ⟨_, p1⟩, ⟨_, p2⟩, ⟨e, hh, rfl⟩, ⟨g7, p6⟩, ⟨g1, g2, g3, g4, p3, p4⟩,
    fun l a => ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ a)), p5 l a,
      fun g b => ?_⟩, fun l a l' b n => ⟨fun _ => g6 l a l' b, fun s => hQ _ (Finset.mem_union_right _
        (Finset.mem_image₂_of_mem a b)) (sub_ne_zero.2 fun k => n (Prod.ext s k))⟩,
    fun g a g' b n => hQ _ (Finset.mem_union_left _ (Finset.mem_image₂_of_mem a b)) (sub_ne_zero.2 n)⟩,
    fun x a => Finset.mem_union_left _ (Finset.mem_union_left _ a), g0, p0⟩
  have := g5 l a
  rwa [b, mul_divByMonic_cancel_left _ (monic_X_sub_C _)] at this

theorem finite_setOf_ne_zero_and_eval_eq_zero {K : Type} [Field K] (q : K[X]) : {t | q ≠ 0 ∧ q.eval t = 0}.Finite := by
  by_cases h : q = 0
  · simp [h]
  · exact (finite_setOfPred_isRoot h).subset fun _ k => k.2

theorem ty_holds₃ : GenericBasePointExists := by
  intro K _ ι d f _ _ _ _ _ D
  refine ⟨_, D.S.finite_toSet.union
    ((Set.finite_iUnion fun l : D.Pl × D.Gr => finite_setOf_ne_zero_and_eval_eq_zero (l.1.1.2 - (X - C l.1.1.1) * l.2.1)).union
      (Set.finite_iUnion fun l : D.Pl × D.Pl =>
        finite_setOf_ne_zero_and_eval_eq_zero (l.1.1.2 * (X - C l.2.1.1) - l.2.1.2 * (X - C l.1.1.1)))), fun t ht => ?_⟩
  have t0 : t ∉ D.S := fun k => ht (Or.inl k)
  refine ((Set.finite_range fun g : D.Gr => g.1.eval t).union
    (Set.finite_range fun l : D.Pl => l.1.2.eval t / (t - l.1.1))).subset fun p hp => ?_
  by_contra hn
  refine hp ⟨?_, fun l a u => ⟨fun g b e => ?_, fun l' b n e => ?_⟩⟩
  · rintro _ ((⟨x, rfl⟩ | ⟨g, rfl⟩) | ⟨l, rfl⟩) e
    · have : t = x.1 := by simpa [fv, ClosedPlaneData.g0, sub_eq_zero] using e
      exact t0 (this ▸ x.2)
    · exact hn (Or.inl ⟨g, by simp [fv, ClosedPlaneData.g1] at e; simp only; linear_combination -e⟩)
    · have : t - l.1.1 ≠ 0 := sub_ne_zero.2 fun k => t0 (k ▸ (D.sl _ l.2).1)
      refine hn (Or.inr ⟨l, (div_eq_iff this).2 ?_⟩)
      simp [fv, ClosedPlaneData.g2] at e; linear_combination -e
  · refine ht (Or.inr (Or.inl (Set.mem_iUnion.2 ⟨(⟨l, a⟩, ⟨g, b⟩), fun z => u ?_, ?_⟩)))
    · have := congrArg (eval l.1) z
      simpa only [IsRoot, eval_sub, eval_mul, eval_X, eval_C, sub_self, zero_mul, sub_zero, eval_zero] using this
    · simp only [eval_sub, eval_mul, eval_X, eval_C]; exact sub_eq_zero.2 e
  · refine ht (Or.inr (Or.inr (Set.mem_iUnion.2 ⟨(⟨l, a⟩, ⟨l', b⟩), fun z => ?_, ?_⟩)))
    · have := congrArg (eval l.1) z
      simp only [eval_sub, eval_mul, eval_X, eval_C, sub_self, mul_zero, sub_zero, eval_zero] at this
      have s : l.1 = l'.1 := sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left u)
      simp only [s, sub_eq_zero] at z
      exact n (Prod.ext s.symm (mul_right_cancel₀ (X_sub_C_ne_zero _) z).symm)
    · simp only [eval_sub, eval_mul, eval_X, eval_C]; exact sub_eq_zero.2 e

end PadicSections.GrothendieckTeichmullerTheory.X
