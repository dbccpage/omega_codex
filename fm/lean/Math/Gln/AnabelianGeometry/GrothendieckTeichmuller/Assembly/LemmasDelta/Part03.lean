import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasDelta.Part11

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.X.D
open Polynomial

def tm {K : Type} [Field K] (x : K) (c : SurfaceForm₂ K) : SurfaceForm₂ K := (c.2.1, -x * c.2.1, (X - C x) * c.2.2)

section
variable {K R : Type} [Field K] [Field R] (ι : K →+* R) (z : R × R)
theorem fv_tm_eq_sub_mul (x : K) {c : SurfaceForm₂ K} (h : c.1 = 0) : fv ι (tm x c) z = (z.1 - ι x) * fv ι c z := by
  simp only [fv, tm, h, map_mul, map_neg, map_zero, eval₂_mul, eval₂_sub, eval₂_X, eval₂_C]; ring

theorem natDegree_tm_le (x : K) {c : SurfaceForm₂ K} {d : ℕ} (h : c.2.2.degree < d) : (tm x c).2.2.natDegree ≤ d := by
  by_cases e : c.2.2 = 0
  · simp [tm, e]
  · have := (natDegree_lt_iff_degree_lt e).2 h
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X_sub_C]; omega

theorem formValue_smul (x : K) (c : SurfaceForm₂ K) : fv ι (x • c) z = ι x * fv ι c z := by
  simp only [fv, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_mul, eval₂_smul]; ring

theorem formValue_add (a c : SurfaceForm₂ K) : fv ι (a + c) z = fv ι a z + fv ι c z := by
  simp only [fv, Prod.fst_add, Prod.snd_add, map_add, eval₂_add]; ring

theorem fv_zero_form : fv ι 0 z = 0 := by simp [fv]
end

theorem familyOfForms_holds : FamilyOfForms := by
  intro al m B K L _ _ _ s I J _ _ S h u hC col hu
  choose lf hlf uq using (al m B K L s).1
  have d0 := s.hd.1
  have ld : ∀ b, (lf b).2.2.natDegree ≤ s.d := fun b => natDegree_le_of_degree_le (hlf b).1.2.le
  have ne : ∀ x, s.α - algebraMap K L x ≠ 0 := fun x t => by
    have := s.hd.2.2
    rw [sub_eq_zero.1 t, minpoly.eq_X_sub_C, natDegree_X_sub_C] at this; omega
  have ex : ∀ j, ∃ (A : K[X]) (β : SurfaceForm₂ K), h j = C (aeval s.α A) * X + C (val s β) ∧
      (A = X ∧ β = 0 ∨ ∃ x b, A = C x ∧ β = tm x (lf b)) := fun j => by
    rcases hC j with e | ⟨x, b, e⟩
    · exact ⟨X, 0, by simp [e, val, fv_zero_form], .inl ⟨rfl, rfl⟩⟩
    · refine ⟨C x, _, ?_, .inr ⟨x, b / (s.α - algebraMap K L x), rfl, rfl⟩⟩
      rw [e, val, fv_tm_eq_sub_mul _ _ _ (hlf _).1.1, ← val, (hlf _).2, mul_div_cancel₀ _ (ne x), aeval_C]
  choose A β hh hA using ex
  have βd : ∀ j, (β j).2.2.natDegree ≤ s.d := fun j => by
    rcases hA j with ⟨-, e⟩ | ⟨x, b, -, e⟩ <;> rw [e]
    exacts [by simp, natDegree_tm_le _ (hlf b).1.2]
  have e1 : ∀ (n : Bool) j, ∃ ν : SurfaceForm₂ K, ν.2.2.natDegree ≤ s.d ∧ ∀ (R : Type) [Field R] (ι : K →+* R) (z : R × R),
      fv ι ν z = (A j).eval₂ ι z.1 * fv ι (lf (u n)) z + fv ι (β j) z := fun n j => by
    rcases hA j with ⟨e, -⟩ | ⟨x, b, e, -⟩
    · exact ⟨tm 0 (lf (u n)) + β j, natDegree_add_le_of_degree_le (natDegree_tm_le _ (hlf _).1.2) (βd j), fun R _ ι z => by
        rw [formValue_add, fv_tm_eq_sub_mul _ _ _ (hlf _).1.1, e]; simp⟩
    · exact ⟨x • lf (u n) + β j, natDegree_add_le_of_degree_le ((natDegree_smul_le _ _).trans (ld _)) (βd j),
        fun R _ ι z => by rw [formValue_add, formValue_smul, e]; simp⟩
  choose ν νd hν using e1
  have rt : ∀ i j, i ≠ j → ∀ r, aeval s.α (A i) * r + val s (β i) = aeval s.α (A j) * r + val s (β j) →
      r ∈ Set.range S := fun i j t r e => (col i j t).2.2 r (by
    rw [IsRoot, hh i, hh j]; simpa [sub_eq_zero] using e)
  have e2 : ∀ p : J × J, ∃ (f : SurfaceForm₂ K) (W : Set (SurfaceForm₂ K)), f ≠ 0 ∧ f.2.2.natDegree ≤ s.d ∧ W.Finite ∧
      (∀ w ∈ W, w.2.2.natDegree ≤ s.d ∧ val s w ∈ Set.range S) ∧ ∀ (R : Type) [Field R] (ι : K →+* R) (z : R × R) r,
        fv ι f z ≠ 0 → (∀ w ∈ W, r ≠ fv ι w z) →
        (A p.1).eval₂ ι z.1 * r + fv ι (β p.1) z = (A p.2).eval₂ ι z.1 * r + fv ι (β p.2) z → p.1 = p.2 := by
    rintro ⟨i, j⟩
    by_cases t : i = j
    · exact ⟨(1, 0, 0), ∅, by simp, by simp, by simp, by simp, fun _ _ _ _ _ _ _ _ => t⟩
    have one : ∀ (f : K[X]) (w : SurfaceForm₂ K), f = A i - A j → f ≠ 0 → f.natDegree ≤ s.d → w.2.2.natDegree ≤ s.d →
        (∀ (R : Type) [Field R] (ι : K →+* R) (z : R × R), fv ι (β j) z - fv ι (β i) z = f.eval₂ ι z.1 * fv ι w z) →
        ∃ (f : SurfaceForm₂ K) (W : Set (SurfaceForm₂ K)), f ≠ 0 ∧ f.2.2.natDegree ≤ s.d ∧ W.Finite ∧
          (∀ w ∈ W, w.2.2.natDegree ≤ s.d ∧ val s w ∈ Set.range S) ∧
          ∀ (R : Type) [Field R] (ι : K →+* R) (z : R × R) r, fv ι f z ≠ 0 → (∀ w ∈ W, r ≠ fv ι w z) →
          (A i).eval₂ ι z.1 * r + fv ι (β i) z = (A j).eval₂ ι z.1 * r + fv ι (β j) z → i = j := by
      rintro _ w rfl f0 fd wd H
      refine ⟨(0, 0, A i - A j), {w}, by simp [f0], fd, by simp, ?_, fun R _ ι z r a b c => ?_⟩
      · rintro _ rfl
        refine ⟨wd, rt i j t _ ?_⟩
        have := H L (algebraMap K L) (s.α, s.α ^ s.d)
        simp only [eval₂_sub, ← aeval_def] at this
        simp only [val]; linear_combination -this
      · have := H R ι z
        have a' : (A i - A j).eval₂ ι z.1 ≠ 0 := by simpa [fv] using a
        refine absurd (mul_left_cancel₀ a' ?_) (b w rfl)
        rw [← this, eval₂_sub]; linear_combination c
    by_cases q : A i = A j
    · refine ⟨β i - β j, ∅, fun e => (col i j t).1 (by rw [hh i, hh j, q, sub_eq_zero.1 e]),
        (natDegree_sub_le_of_le (βd i) (βd j)).trans (max_self _).le, by simp, by simp, fun R _ ι z r a _ c => ?_⟩
      rw [fv_sub_eq_sub] at a
      exact absurd (by dsimp only at c; rw [q] at c; linear_combination c) a
    have q' := sub_ne_zero.2 q
    rcases hA i with ⟨a1, a2⟩ | ⟨x, b, a1, a2⟩ <;> rcases hA j with ⟨b1, b2⟩ | ⟨y, c, b1, b2⟩
    · exact absurd (a1.trans b1.symm) q
    · exact one _ (lf c) rfl q' (by rw [a1, b1, natDegree_X_sub_C]; exact d0) (ld _) fun R _ ι z => by
        rw [a1, a2, b1, b2, fv_tm_eq_sub_mul _ _ _ (hlf _).1.1, fv_zero_form]; simp
    · exact one _ (lf b) rfl q' (by rw [a1, b1, natDegree_sub, natDegree_X_sub_C]; exact d0) (ld _) fun R _ ι z => by
        rw [a1, a2, b1, b2, fv_tm_eq_sub_mul _ _ _ (hlf _).1.1, fv_zero_form, eval₂_sub, eval₂_C, eval₂_X]; ring
    · have xy : x - y ≠ 0 := fun e => q (by rw [a1, b1, sub_eq_zero.1 e])
      exact one _ ((x - y)⁻¹ • (β j - β i)) rfl q' (by rw [a1, b1, ← C_sub, natDegree_C]; omega)
        ((natDegree_smul_le _ _).trans ((natDegree_sub_le_of_le (βd j) (βd i)).trans (max_self _).le))
        fun R _ ι z => by
          rw [a1, b1, ← C_sub, eval₂_C, formValue_smul, ← mul_assoc, ← map_mul, mul_inv_cancel₀ xy, map_one, one_mul, fv_sub_eq_sub]
  choose f W f0 fd Wf hW hf using e2
  let T : Set (SurfaceForm₂ K) := Set.range (fun i => lf (S i)) ∪ ⋃ p, W p
  have Tf : T.Finite := (Set.finite_range _).union (Set.finite_iUnion Wf)
  have hT : ∀ w ∈ T, w.2.2.natDegree ≤ s.d ∧ val s w ∈ Set.range S := by
    rintro _ (⟨i, rfl⟩ | ⟨_, ⟨p, rfl⟩, t⟩)
    exacts [⟨ld _, i, (hlf _).2.symm⟩, hW p _ t]
  let U : Set (SurfaceForm₂ K) := insert 0 (T ∪ Set.range (fun n => lf (u n)) ∪ Set.range (fun p : Bool × J => ν p.1 p.2) ∪
    Set.range f)
  have Uf : U.Finite :=
    (((Tf.union (Set.finite_range _)).union (Set.finite_range _)).union (Set.finite_range _)).insert _
  have Ud : ∀ w ∈ U, w.2.2.natDegree ≤ s.d := by
    rintro _ (rfl | ((t | ⟨n, rfl⟩) | ⟨p, rfl⟩) | ⟨p, rfl⟩)
    exacts [by simp, (hT _ t).1, ld _, νd _ _, fd _]
  have li : ∀ {N : Type} (g : N → SurfaceForm₂ K), (∀ i, g i ∈ U) → Function.Injective g →
      IsFormTuple s.d (Set.image2 (· - ·) U U \ {0}) g := fun g a b =>
    ⟨fun i => Ud _ (a i), fun i j t => ⟨⟨_, a i, _, a j, rfl⟩, sub_ne_zero.2 (b.ne t)⟩⟩
  refine ⟨T, Tf, ⟨fun i => ⟨_, .inl ⟨i, rfl⟩⟩, fun i j e => S.injective ?_⟩, Subtype.val, A, β, fun n => lf (u n), ν,
    Set.image2 (· - ·) U U \ {0}, ⟨(Uf.image2 _ Uf).subset Set.diff_subset, ?_⟩, fun n => ⟨li _ ?_ ?_, li _
      (fun j => .inr (.inl (.inr ⟨(n, j), rfl⟩))) fun i j e => ?_, (hlf _).2⟩, fun i => (hlf _).2,
    fun t => (hT _ t.2).2, hh, fun R _ ι z => ⟨fun n j => hν n j R ι z, fun a r b i j e => ?_⟩⟩
  · exact (hlf _).2.symm.trans ((congrArg (fun t : T => val s t.1) e).trans (hlf _).2)
  · rintro _ ⟨⟨a, ha, b, hb, rfl⟩, t⟩
    exact ⟨t, (natDegree_sub_le_of_le (Ud a ha) (Ud b hb)).trans (max_self _).le⟩
  · rintro (_ | t)
    exacts [.inr (.inl (.inl (.inr ⟨n, rfl⟩))), .inr (.inl (.inl (.inl t.2)))]
  · have k : ∀ t : T, lf (u n) ≠ t.1 := fun t e => hu n ((hlf (u n)).2 ▸ e ▸ (hT _ t.2).2)
    rintro (_ | t) (_ | t') e
    exacts [rfl, absurd e (k t'), absurd e.symm (k t), congrArg some (Subtype.ext e)]
  · by_contra t
    refine hu n (rt i j t _ ?_)
    have := congrArg (val s) e
    rwa [val, val, hν, hν, ← val, ← val, ← val, (hlf _).2] at this
  · exact hf (i, j) R ι z r (a _ ⟨⟨_, .inr (.inr ⟨_, rfl⟩), 0, .inl rfl, sub_zero _⟩, f0 _⟩)
      (fun w t => b ⟨w, .inr (Set.mem_iUnion.2 ⟨_, t⟩)⟩) e

end PadicSections.GrothendieckTeichmullerTheory.X.D
