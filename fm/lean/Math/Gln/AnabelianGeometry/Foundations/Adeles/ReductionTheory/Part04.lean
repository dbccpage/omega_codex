import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspFormsGLn.Part07
import Gln.AnabelianGeometry.Foundations.Adeles.ReductionTheory.TriangularSystem
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {n : ℕ} {ι : Fin 2 → Fin n}

def EmbedTwoByTwoMatrix (ι : Fin 2 → Fin n) (M : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin n) (Fin n) K :=
  1 + (1 : Matrix (Fin n) (Fin n) K).submatrix id ι * ((M - 1) * (1 : Matrix (Fin n) (Fin n) K).submatrix ι id)

theorem embedTwoByTwo_mul_apply (M : Matrix (Fin 2) (Fin 2) K) (b : Matrix (Fin n) (Fin n) K) (a c) :
    (EmbedTwoByTwoMatrix ι M * b) a c = b a c + ∑ s, if a = ι s then (∑ t, M s t * b (ι t) c) - b (ι s) c else 0 := by
  have e : (1 : Matrix (Fin n) (Fin n) K).submatrix ι id * b = b.submatrix ι id := by
    ext s c; simp [Matrix.mul_apply, Matrix.one_apply]
  rw [EmbedTwoByTwoMatrix, add_mul, one_mul, Matrix.mul_assoc, Matrix.mul_assoc, e, Matrix.sub_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply]
  simp only [submatrix_apply, Matrix.one_apply, id, ite_mul, one_mul, zero_mul, Matrix.sub_apply, Matrix.mul_apply]

theorem embedTwoByTwoMatrix_mul_apply_image (hι : Function.Injective ι) (M : Matrix (Fin 2) (Fin 2) K) (b : Matrix (Fin n) (Fin n) K) (s c) :
    (EmbedTwoByTwoMatrix ι M * b) (ι s) c = ∑ t, M s t * b (ι t) c := by
  simp only [embedTwoByTwo_mul_apply, hι.eq_iff, Finset.sum_ite_eq, Finset.mem_univ, if_true, add_sub_cancel]

theorem embedTwoByTwoMatrix_mul_apply_of_not_mem_range (M : Matrix (Fin 2) (Fin 2) K) (b : Matrix (Fin n) (Fin n) K) {a} (h : ¬ ∃ s, ι s = a) (c) :
    (EmbedTwoByTwoMatrix ι M * b) a c = b a c := by
  rw [embedTwoByTwo_mul_apply, Finset.sum_eq_zero fun s _ => if_neg fun e => h ⟨s, e.symm⟩, add_zero]

theorem mul_embedTwoByTwo_apply (M : Matrix (Fin 2) (Fin 2) K) (b : Matrix (Fin n) (Fin n) K) (a c) :
    (b * EmbedTwoByTwoMatrix ι M) a c = (EmbedTwoByTwoMatrix ι Mᵀ * bᵀ) c a := by
  have : EmbedTwoByTwoMatrix ι Mᵀ = (EmbedTwoByTwoMatrix ι M)ᵀ := by simp [EmbedTwoByTwoMatrix, Matrix.mul_assoc]
  rw [this, ← transpose_mul, transpose_apply]

theorem embedTwoByTwoMatrix_mul_eq_one (hι : Function.Injective ι) {M N : Matrix (Fin 2) (Fin 2) K} (h : M * N = 1) :
    EmbedTwoByTwoMatrix ι M * EmbedTwoByTwoMatrix ι N = 1 := by
  rw [← mul_one (EmbedTwoByTwoMatrix ι N)]
  ext a c
  by_cases H : ∃ s, ι s = a
  · obtain ⟨s, rfl⟩ := H
    have e : M * (N * (1 : Matrix (Fin n) (Fin n) K).submatrix ι id) = (1 : Matrix (Fin n) (Fin n) K).submatrix ι id := by
      rw [← Matrix.mul_assoc, h, Matrix.one_mul]
    have := congrFun (congrFun e s) c
    rw [embedTwoByTwoMatrix_mul_apply_image hι]
    simp only [embedTwoByTwoMatrix_mul_apply_image hι]
    exact this
  · rw [embedTwoByTwoMatrix_mul_apply_of_not_mem_range _ _ H, embedTwoByTwoMatrix_mul_apply_of_not_mem_range _ _ H]

def EmbedTwoByTwoGL (hι : Function.Injective ι) (x : GL (Fin 2) K) : GL (Fin n) K :=
  ⟨EmbedTwoByTwoMatrix ι x.val, EmbedTwoByTwoMatrix ι x⁻¹.val, embedTwoByTwoMatrix_mul_eq_one hι x.mul_inv, embedTwoByTwoMatrix_mul_eq_one hι x.inv_mul⟩

theorem one_apply_mem_valuationSubring₂ (V : P ka K) (a c : Fin n) : (1 : Matrix (Fin n) (Fin n) K) a c ∈ V.1 := by
  rw [Matrix.one_apply]; split_ifs
  exacts [one_mem _, zero_mem _]

theorem mem_Kx_of_entries_mem {V : P ka K} {g : GL (Fin n) K} (h : ∀ a b, g.val a b ∈ V.1) (h' : ∀ a b, g⁻¹.val a b ∈ V.1) : g ∈ Kx n V :=
  mem_Kx_of_sub_one_mem (fun a b => sub_mem (h a b) (one_apply_mem_valuationSubring₂ V a b)) fun a b => sub_mem (h' a b) (one_apply_mem_valuationSubring₂ V a b)

theorem embedTwoByTwoGL_mem_maximalCompact (hι : Function.Injective ι) {V : P ka K} {x : GL (Fin 2) K} (h : x ∈ Kx 2 V) : EmbedTwoByTwoGL hι x ∈ Kx n V := by
  have key : ∀ y ∈ Kx 2 V, ∀ a c, EmbedTwoByTwoMatrix ι y.val a c ∈ V.1 := fun y hy a c => by
    rw [← mul_one (EmbedTwoByTwoMatrix ι _)]
    by_cases H : ∃ s, ι s = a
    · obtain ⟨s, rfl⟩ := H
      rw [embedTwoByTwoMatrix_mul_apply_image hι]
      exact sum_mem fun t _ => mul_mem (entry_mem_of_mem_maximalCompact hy _ _) (one_apply_mem_valuationSubring₂ V _ _)
    · rw [embedTwoByTwoMatrix_mul_apply_of_not_mem_range _ _ H]; exact one_apply_mem_valuationSubring₂ V _ _
  exact mem_Kx_of_entries_mem (key x h) (key _ (inv_mem h))

theorem lt_or_gt_of_not_mem_range_consecutive {i : ℕ} (hi : ∀ s, (ι s : ℕ) = i + s) {a} (H : ¬ ∃ s, ι s = a) : (∀ s, a < ι s) ∨ ∀ s, ι s < a := by
  have h0 : (ι 0 : ℕ) ≠ a := fun e => H ⟨0, Fin.ext e⟩
  have h1 : (ι 1 : ℕ) ≠ a := fun e => H ⟨1, Fin.ext e⟩
  simp only [Fin.forall_fin_two, Fin.lt_def, hi] at *
  simp only [Fin.val_zero, Fin.val_one] at *
  omega

theorem submatrix_mul_submatrix_eq_one_of_triangular {i : ℕ} (hi : ∀ s, (ι s : ℕ) = i + s) (hι : Function.Injective ι) {b b' : Matrix (Fin n) (Fin n) K}
    (h : ∀ i j, j < i → b i j = 0) (h' : ∀ i j, j < i → b' i j = 0) (e : b * b' = 1) : b.submatrix ι ι * b'.submatrix ι ι = 1 := by
  rw [← submatrix_one ι hι, ← e]
  ext s t
  simp only [Matrix.mul_apply, submatrix_apply]
  refine Fintype.sum_of_injective ι hι _ _ (fun a H => ?_) fun _ => rfl
  rcases lt_or_gt_of_not_mem_range_consecutive hi H with q | q
  · rw [h _ _ (q s), zero_mul]
  · rw [h' _ _ (q t), mul_zero]

theorem triangular_reduction_block_step {i : ℕ} (hi : ∀ s, (ι s : ℕ) = i + s) (hc : ∀ γ, IsAdelicFamily (cst γ : Fam ka K n)) {g : Fam ka K n} {D} (h : Tri g D) :
    ∃ β : Fam ka K 2, Tri β (D ∘ ι) ∧ ∀ γ F, Tri (cst γ * β) F →
      ∃ γ' D', Tri (cst γ' * g) D' ∧ (∀ s, D' (ι s) = F s) ∧ ∀ a, (¬ ∃ s, ι s = a) → D' a = D a := by
  have hm : ∀ s t, ι s < ι t ↔ s < t := fun s t => by simp only [Fin.lt_def, hi]; omega
  have hι : Function.Injective ι := StrictMono.injective fun s t => (hm s t).2
  obtain ⟨b, b0, b1, b2, b3⟩ := exists_triangular_of_iwasawa_type h
  let β : Fam ka K 2 := fun V => ⟨(b V).val.submatrix ι ι, (b V)⁻¹.val.submatrix ι ι,
    submatrix_mul_submatrix_eq_one_of_triangular hi hι (fun i j q => (b2 V i j q).1) (fun i j q => (b2 V i j q).2) (b V).mul_inv,
    submatrix_mul_submatrix_eq_one_of_triangular hi hι (fun i j q => (b2 V i j q).2) (fun i j q => (b2 V i j q).1) (b V).inv_mul⟩
  refine ⟨β, ⟨Set.Finite.subset b0 fun V hV H => hV (mem_Kx_of_entries_mem (fun s t => entry_mem_of_mem_maximalCompact H _ _) fun s t => entry_mem_of_mem_maximalCompact (inv_mem H) _ _),
    fun V => ⟨β V, by simp, fun s t q => (b2 V _ _ ((hm _ _).2 q)).1, fun s t ht => (b3 _ V t ht).1⟩⟩, fun γ F hF => ?_⟩
  refine ⟨EmbedTwoByTwoGL hι γ, Function.extend ι F D, ⟨adelic_mul (hc _) h.1, fun V => ?_⟩, fun s => hι.extend_apply _ _ _,
    fun a H => Function.extend_apply' _ _ _ H⟩
  obtain ⟨c, c1, c2, c3⟩ := hF.2 V
  set x := (c⁻¹ * (cst γ * β : Fam ka K 2) V)⁻¹ with hx
  have ec : γ.val * ((b V).val.submatrix ι ι * x.val) = c.val := by
    have : γ * (β V * x) = c := by simp [hx, cst, mul_assoc]
    exact congrArg Units.val this
  have ev : (EmbedTwoByTwoGL hι γ * (b V * EmbedTwoByTwoGL hι x)).val = EmbedTwoByTwoMatrix ι γ.val * ((b V).val * EmbedTwoByTwoMatrix ι x.val) := rfl
  have ii : ∀ s t, (EmbedTwoByTwoGL hι γ * (b V * EmbedTwoByTwoGL hι x)).val (ι s) (ι t) = c.val s t := fun s t => by
    rw [ev, embedTwoByTwoMatrix_mul_apply_image hι, ← ec, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [mul_embedTwoByTwo_apply, embedTwoByTwoMatrix_mul_apply_image hι, Matrix.mul_apply]
    simp only [transpose_apply, submatrix_apply, mul_comm]
  refine ⟨EmbedTwoByTwoGL hι γ * (b V * EmbedTwoByTwoGL hι x), ?_, fun a d q => ?_, fun a t ht => ?_⟩
  · have e : ∀ A X : GL (Fin n) K, (A * (b V * X))⁻¹ * (cst A * g : Fam ka K n) V = X⁻¹ * ((b V)⁻¹ * g V) := fun A X => by
      simp [cst, mul_assoc]
    rw [e]
    exact mul_mem (inv_mem (embedTwoByTwoGL_mem_maximalCompact hι (inv_mem c1 : x ∈ _))) (b1 V)
  · by_cases H : ∃ s, ι s = a <;> by_cases H' : ∃ s, ι s = d
    · obtain ⟨s, rfl⟩ := H
      obtain ⟨t, rfl⟩ := H'
      rw [ii, c2 _ _ ((hm _ _).1 q)]
    · obtain ⟨s, rfl⟩ := H
      rw [ev, embedTwoByTwoMatrix_mul_apply_image hι]
      refine Finset.sum_eq_zero fun u _ => ?_
      rw [mul_embedTwoByTwo_apply, embedTwoByTwoMatrix_mul_apply_of_not_mem_range _ _ H', transpose_apply, (b2 V _ _ ((lt_or_gt_of_not_mem_range_consecutive hi H').resolve_right (fun r => (r s).asymm q) u)).1, mul_zero]
    · obtain ⟨t, rfl⟩ := H'
      rw [ev, embedTwoByTwoMatrix_mul_apply_of_not_mem_range _ _ H, mul_embedTwoByTwo_apply, embedTwoByTwoMatrix_mul_apply_image hι]
      refine Finset.sum_eq_zero fun u _ => ?_
      rw [transpose_apply (b V).val, (b2 V _ _ ((lt_or_gt_of_not_mem_range_consecutive hi H).resolve_left (fun r => (r t).asymm q) u)).1, mul_zero]
    · rw [ev, embedTwoByTwoMatrix_mul_apply_of_not_mem_range _ _ H, mul_embedTwoByTwo_apply, embedTwoByTwoMatrix_mul_apply_of_not_mem_range _ _ H', transpose_apply, (b2 V _ _ q).1]
  · by_cases H : ∃ s, ι s = a
    · obtain ⟨s, rfl⟩ := H
      rw [ii, hι.extend_apply, c3 s t ht]
    · rw [ev, embedTwoByTwoMatrix_mul_apply_of_not_mem_range _ _ H, mul_embedTwoByTwo_apply, embedTwoByTwoMatrix_mul_apply_of_not_mem_range _ _ H, transpose_apply, Function.extend_apply' _ _ _ H, (b3 a V t ht).1]

theorem exists_gl_two_first_column_eq {y : Fin 2 → K} (hy : y ≠ 0) : ∃ δ : GL (Fin 2) K, ∀ j, δ.val j 0 = y j := by
  by_cases h : y 0 = 0
  · have h1 : y 1 ≠ 0 := fun e => hy (funext (Fin.forall_fin_two.2 ⟨h, e⟩))
    exact ⟨GeneralLinearGroup.mkOfDetNeZero !![y 0, 1; y 1, 0] (by simpa using h1), Fin.forall_fin_two.2 ⟨rfl, rfl⟩⟩
  · exact ⟨GeneralLinearGroup.mkOfDetNeZero !![y 0, 0; y 1, 1] (by simpa using h), Fin.forall_fin_two.2 ⟨rfl, rfl⟩⟩

theorem triangular_reduction_rank_two (t0 : T0) (rr : RiemannRochForAdelicFamily) {Om : Type} [Field Om] {gen K0 om ψ} (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) {β : Fam ka K 2} {D} (h : Tri β D)
    (E : B.HDiv ka K) (hE : (D 0).deg + (D 1).deg < 2 * (E.deg + 1 - gen)) :
    ∃ γ F, Tri (cst γ * β) F ∧ (F 0).deg ≤ E.deg ∧ (F 0).deg + (F 1).deg = (D 0).deg + (D 1).deg := by
  have := fr.1
  choose u hu using fr.2.2.2.2.1.2.2.1
  have dg : ∀ (g : Fam ka K 2) F, Tri g F → IsDeg g ((F 0).deg + (F 1).deg) := fun g F hF => by
    simpa [hd] using ((t0 ka K Om gen K0 om ψ 2 fr g hF.1).2 F
      (fun V => Units.mk0 (u V) fun e => B.Voc_unif_ne_zero V (hu V) (by rw [e, map_zero])) hu).2 hF
  obtain ⟨r1, r2, -⟩ := rr ka K Om gen K0 om ψ 2 fr β _ E h.1 (dg β D h)
  have r3 : 1 < h0 β E := by
    have q : (1 : ℚ) < Nat.card ka := by exact_mod_cast Finite.one_lt_card
    have r4 : (1 : ℚ) ≤ h0 (dv β) (K0 - E) := by
      refine Nat.one_le_cast.2 (Nat.pos_of_ne_zero fun e => r1 ?_)
      rw [e] at r2; simpa using r2
    refine (Nat.one_lt_cast (α := ℚ)).1 (r2 ▸ one_lt_mul_of_lt_of_le (one_lt_zpow₀ q ?_) r4)
    push_cast; omega
  have : ∃ y, y ≠ 0 ∧ InV E (mv (fun V => (β V)⁻¹.val) (cV y)) := by
    by_contra H
    push Not at H
    refine r3.not_ge (@Finite.card_le_one_iff_subsingleton _ (Nat.finite_of_card_ne_zero r1) |>.2 ⟨fun a b => Subtype.ext ?_⟩)
    rw [not_not.1 fun q => H a.1 q a.2, not_not.1 fun q => H b.1 q b.2]
  obtain ⟨y, y0, hy⟩ := this
  obtain ⟨δ, hδ⟩ := exists_gl_two_first_column_eq y0
  obtain ⟨g1, g2, -⟩ := adelic_group_properties_holds ka K Om gen K0 om ψ 2 fr
  have ad := adelic_mul (g2 δ⁻¹).1 h.1
  obtain ⟨F, hF, -⟩ := (t0 ka K Om gen K0 om ψ 2 fr _ ad).1
  refine ⟨δ⁻¹, F, hF, ?_, ?_⟩
  · obtain ⟨c, -, c1, -, c3⟩ := exists_triangular_of_iwasawa_type hF
    have le : ∀ V, F 0 V ≤ E V := fun V => by
      have e : (c V)⁻¹ = (c V)⁻¹ * (cst δ⁻¹ * β : Fam ka K 2) V * ((β V)⁻¹ * δ) := by simp [cst, mul_assoc]
      rw [← neg_le_neg_iff, ← (strictAnti_valuation_zpow_of_isUnif (hu V)).le_iff_ge, ← (c3 0 V _ (hu V)).2, e, Units.val_mul, Matrix.mul_apply]
      refine Valuation.map_sum_le _ fun l _ => ?_
      rw [map_mul, ← one_mul (V.1.valuation (u V) ^ (-E V))]
      refine mul_le_mul' (valuation_entry_le_one_of_mem_Kx (c1 V) _ _) ?_
      rw [Units.val_mul, Matrix.mul_apply]
      simp only [hδ]
      exact hy l V _ (hu V)
    have e : (E - F 0).deg = E.deg - (F 0).deg := (B.degHom ka K).map_sub _ _
    rw [← sub_nonneg, ← e]
    exact Finset.sum_nonneg fun V _ => mul_nonneg (sub_nonneg.2 (le V)) (Int.natCast_nonneg _)
  · have := (g1 _ _ (g2 δ⁻¹).1 (adelic_inv h.1)).2.2 _ _ (g2 δ⁻¹).2 (isDeg_inv (dg β D h))
    rw [inv_inv, zero_sub, neg_neg] at this
    exact (g1 _ _ ad ad).2.1.unique (dg _ F hF) this

theorem reductionTheory_two_of_riemannRoch (t0 : T0) (t1 : T1) (rr : RiemannRochForAdelicFamily) : T2 := by
  intro ka K Om _ _ _ _ gen K0 om ψ k fr
  have hc := fun γ => ((adelic_group_properties_holds ka K Om gen K0 om ψ (k + 1) fr).2.1 γ).1
  have sb : ∀ A A' : B.HDiv ka K, (A - A').deg = A.deg - A'.deg := (B.degHom ka K).map_sub
  obtain ⟨c, hX⟩ : ∃ c : ℤ, ∀ A A' : B.HDiv ka K, A'.deg + c < A.deg →
      ∃ E : B.HDiv ka K, E.deg < A.deg ∧ A.deg + A'.deg < 2 * (E.deg + 1 - gen) := by
    by_cases H : ∃ X : B.HDiv ka K, 0 < X.deg
    · obtain ⟨X, hX⟩ := H
      exact ⟨2 * X.deg + 2 * gen, fun A A' q => ⟨A - X, by rw [sb]; omega⟩⟩
    · exact ⟨0, fun A A' q => (H ⟨A - A', by rw [sb]; omega⟩).elim⟩
  refine ⟨c, fun g hg => ?_⟩
  obtain ⟨C, hC⟩ := t1 ka K Om gen K0 om ψ (k + 1) fr g hg
  obtain ⟨D₀, h₀, -⟩ := (t0 ka K Om gen K0 om ψ (k + 1) fr _ (adelic_mul (hc 1) hg)).1
  obtain ⟨_, ⟨γ, D, hD, rfl⟩, mn⟩ := Int.exists_least_of_bdd (P := fun z => ∃ γ D, Tri (cst γ * g) D ∧ ∑ j : Fin k, hd D (j + 1) = z)
    ⟨∑ _j : Fin k, -C, fun z ⟨γ, D, hD, e⟩ => e ▸ Finset.sum_le_sum fun j _ => hC γ D _ hD⟩ ⟨_, 1, D₀, h₀, rfl⟩
  refine ⟨γ, D, hD, fun i => not_lt.1 fun q => ?_⟩
  obtain ⟨E, e1, e2⟩ := hX _ _ q
  obtain ⟨β, hβ, st⟩ := triangular_reduction_block_step (ι := ![i.castSucc, i.succ]) (i := i) (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) hc hD
  obtain ⟨δ, F, hF, f1, f2⟩ := triangular_reduction_rank_two t0 rr fr hβ E e2
  obtain ⟨γ', D', hD', d1, d2⟩ := st δ F hF
  have d0 : D' i.castSucc = F 0 := d1 0
  have d1 : D' i.succ = F 1 := d1 1
  have f2 : (F 0).deg + (F 1).deg = (D i.castSucc).deg + (D i.succ).deg := f2
  have key : ∀ j, hd D' j ≤ hd D j ∧ (j = i + 1 → hd D' j < hd D j) := fun j => by
    rw [← sub_nonpos, ← sub_neg, hd, hd, ← Finset.sum_sub_distrib, Fintype.sum_eq_add i.castSucc i.succ i.castSucc_lt_succ.ne fun a ha => by
      rw [d2 a (by simpa [Fin.exists_fin_two, eq_comm] using ha), sub_self], d0, d1, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega
  exact (mn _ ⟨γ' * γ, D', by rw [← mul_assoc] at hD'; exact hD', rfl⟩).not_gt
    (Finset.sum_lt_sum (fun j _ => (key _).1) ⟨i, Finset.mem_univ _, (key _).2 rfl⟩)
end PadicSections.G.FunctionFieldLanglands.B2
