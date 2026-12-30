import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Parts.Part08

open MvPolynomial Finset
noncomputable section
namespace MumfordTateTateForms.AW

def sx (n k : ℕ) : Finset (Fin n → ℕ) := (Fintype.piFinset fun _ => range (k + 1)).filter fun d => ∑ x, d x ≤ k
theorem mem_simplex_iff_sum_le {n k : ℕ} {d : Fin n → ℕ} : d ∈ sx n k ↔ ∑ x, d x ≤ k := by
  rw [sx, mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h => h.2, fun h => ⟨fun x => mem_range.2 (Nat.lt_succ_of_le (le_trans ?_ h)), h⟩⟩
  exact single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (mem_univ x)
def lv (n k : ℕ) : ℕ := (k + n - 1).choose k
theorem simplexCount_succ_succ (n k : ℕ) : lv (n + 1) (k + 1) = lv (n + 1) k + lv n (k + 1) := by
  unfold lv
  rw [show k + 1 + (n + 1) - 1 = k + n + 1 by omega, show k + (n + 1) - 1 = k + n by omega, show k + 1 + n - 1 = k + n by omega,
    Nat.choose_succ_succ']
theorem sum_simplexCount (n k : ℕ) : ∑ a ∈ range (k + 1), lv n (k - a) = lv (n + 1) k := by
  have : ∑ a ∈ range (k + 1), lv n a = lv (n + 1) k := by
    induction k with
    | zero => simp [lv]
    | succ k ih => rw [sum_range_succ, ih, simplexCount_succ_succ]
  rw [← this, ← sum_range_reflect (lv n)]
  rfl
theorem mul_levelCount_le (n k : ℕ) : k * lv n k ≤ n * lv (n + 1) k := by
  rcases k with _ | k
  · simp
  unfold lv
  rw [show k + 1 + (n + 1) - 1 = k + n + 1 by omega, show k + 1 + n - 1 = k + n by omega]
  have := Nat.choose_mul_succ_eq (k + n) (k + 1)
  rw [show k + n + 1 - (k + 1) = n by omega] at this
  nlinarith [Nat.zero_le (n * (k + n).choose (k + 1))]
theorem levelCount_add_le (n k j : ℕ) : lv (n + 2) (k + j) ≤ lv (n + 2) k + j * lv (n + 1) (k + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := simplexCount_succ_succ (n + 1) (k + j)
    have h2 := simplexCount_succ_succ n (k + j)
    rw [← add_assoc]
    nlinarith [Nat.zero_le (j * lv n (k + j + 1))]

theorem card_filter_simplex_tail (n k : ℕ) (P : (Fin n → ℕ) → Prop) [DecidablePred P] :
    #{d ∈ sx (n + 1) k | P (Fin.tail d)} = ∑ a ∈ range (k + 1), #{d ∈ sx n (k - a) | P d} := by
  rw [← card_sigma]
  refine card_nbij' (fun d => ⟨d 0, Fin.tail d⟩) (fun z => Fin.cons z.1 z.2) (fun d hd => ?_) (fun z hz => ?_)
    (fun d _ => Fin.cons_self_tail d) (fun z _ => by simp)
  · simp only [coe_filter, mem_simplex_iff_sum_le, Set.mem_setOf_eq, Fin.sum_univ_succ] at hd
    refine mem_coe.2 (mem_sigma.2 ⟨mem_range.2 (by have := hd.1; dsimp only; omega), mem_filter.2 ⟨mem_simplex_iff_sum_le.2 ?_, hd.2⟩⟩)
    have := hd.1
    change ∑ i : Fin n, d i.succ ≤ k - d 0
    omega
  · obtain ⟨h1, h2⟩ := mem_sigma.1 (mem_coe.1 hz)
    obtain ⟨h2, h3⟩ := mem_filter.1 h2
    rw [mem_simplex_iff_sum_le] at h2
    rw [mem_range] at h1
    refine mem_coe.2 (mem_filter.2 ⟨mem_simplex_iff_sum_le.2 ?_, by simpa using h3⟩)
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    omega
theorem card_simplex_eq_simplexCount (n k : ℕ) : #(sx n k) = lv (n + 1) k := by
  induction n generalizing k with
  | zero =>
    have : sx 0 k = univ := eq_univ_of_forall fun d => mem_simplex_iff_sum_le.2 (by simp)
    simp [this, lv]
  | succ n ih =>
    have := card_filter_simplex_tail n k fun _ => True
    simp only [filter_true, ih] at this
    rw [this, sum_simplexCount]

open Classical in
theorem zero_fin {F : Type} [Field F] (n k : ℕ) (t : Fin n → ℕ → F) (g : MvPolynomial (Fin n) F) (hg : g ≠ 0)
    (ht : ∀ x, ∀ i ≤ k, ∀ j < i, t x i ≠ t x j) : #{d ∈ sx n k | eval (fun x => t x (d x)) g = 0} ≤ g.totalDegree * lv n k := by
  induction n generalizing k with
  | zero =>
    rw [filter_false_of_mem, card_empty]
    · exact Nat.zero_le _
    · intro d _ h
      rw [eq_C_of_isEmpty g, eval_C] at h
      exact hg (by rw [eq_C_of_isEmpty g, h, C_0])
  | succ n ih =>
    obtain ⟨G, hG⟩ : ∃ G, G = finSuccEquiv F n g := ⟨_, rfl⟩
    have hG0 : G ≠ 0 := by rw [hG]; exact (map_ne_zero_iff _ (finSuccEquiv F n).injective).2 hg
    have hl : G.coeff G.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hG0
    have hd : (G.coeff G.natDegree).totalDegree + G.natDegree ≤ g.totalDegree := by
      have := totalDegree_coeff_finSuccEquiv_add_le g G.natDegree (hG ▸ hl)
      rwa [← hG] at this
    let P : (Fin n → ℕ) → Prop := fun d => eval (fun x => t x.succ (d x)) (G.coeff G.natDegree) = 0
    have h1 : #{d ∈ sx (n + 1) k | P (Fin.tail d)} ≤ (G.coeff G.natDegree).totalDegree * lv (n + 1) k := by
      rw [card_filter_simplex_tail n k P, ← sum_simplexCount, mul_sum]
      exact sum_le_sum fun a _ => ih (k - a) (fun x => t x.succ) _ hl fun x i hi => ht _ i (by omega)
    have h2 : #{d ∈ sx (n + 1) k | eval (fun x => t x (d x)) g = 0 ∧ ¬P (Fin.tail d)} ≤ G.natDegree * lv (n + 1) k := by
      rw [← card_simplex_eq_simplexCount]
      refine card_le_mul_card_image_of_maps_to (f := fun d => Fin.tail d) (fun d hd => ?_) _ fun d' _ => ?_
      · have := mem_simplex_iff_sum_le.1 (mem_filter.1 hd).1
        rw [Fin.sum_univ_succ] at this
        exact mem_simplex_iff_sum_le.2 (le_trans (Nat.le_add_left _ _) this)
      by_cases hP : P d'
      · rw [filter_false_of_mem, card_empty]
        · exact Nat.zero_le _
        · intro d hd e
          exact (mem_filter.1 hd).2.2 (by rw [show Fin.tail d = d' from e]; exact hP)
      have h0 : G.map (eval fun x => t x.succ (d' x)) ≠ 0 := fun e => hP (by
        have := congrArg (Polynomial.coeff · G.natDegree) e
        simpa only [Polynomial.coeff_map, Polynomial.coeff_zero] using this)
      refine le_trans (card_le_card_of_injOn (t := (G.map (eval fun x => t x.succ (d' x))).roots.toFinset) (fun d => t 0 (d 0))
        (fun d hd => ?_) fun d hd e he h => ?_)
        ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le))
      · obtain ⟨a1, a2⟩ := mem_filter.1 (mem_coe.1 hd)
        refine mem_coe.2 (Multiset.mem_toFinset.2 ((Polynomial.mem_roots h0).2 ?_))
        rw [Polynomial.IsRoot, hG, ← eval_eq_eval_mv_eval', ← (mem_filter.1 a1).2.1, ← show Fin.tail d = d' from a2]
        congr 2
        funext x
        refine Fin.cases ?_ (fun i => ?_) x <;> simp [Fin.tail]
      · obtain ⟨a1, a2⟩ := mem_filter.1 (mem_coe.1 hd)
        obtain ⟨b1, b2⟩ := mem_filter.1 (mem_coe.1 he)
        have a3 := mem_simplex_iff_sum_le.1 (mem_filter.1 a1).1
        have b3 := mem_simplex_iff_sum_le.1 (mem_filter.1 b1).1
        rw [Fin.sum_univ_succ] at a3 b3
        have : d 0 = e 0 := by
          rcases lt_trichotomy (d 0) (e 0) with c | c | c
          · exact absurd h.symm (ht 0 _ (by omega) _ c)
          · exact c
          · exact absurd h (ht 0 _ (by omega) _ c)
        rw [← Fin.cons_self_tail d, ← Fin.cons_self_tail e, this, show Fin.tail d = d' from a2, show Fin.tail e = d' from b2]
    refine le_trans (card_le_card (t := {d ∈ sx (n + 1) k | P (Fin.tail d)} ∪
      {d ∈ sx (n + 1) k | eval (fun x => t x (d x)) g = 0 ∧ ¬P (Fin.tail d)}) fun d hd => ?_) ((card_union_le _ _).trans ?_)
    · rw [mem_union, mem_filter, mem_filter]
      rw [mem_filter] at hd
      tauto
    · exact (add_le_add h1 h2).trans (by rw [← add_mul]; exact Nat.mul_le_mul_right _ hd)

open Classical in
theorem card_tr {ι : Type} [Fintype ι] {n : ℕ} (e : ι ≃ Fin n) (k : ℕ) (P : (ι → ℕ) → Prop) :
    Nat.card {d : ι → ℕ // ∑ x, d x ≤ k ∧ P d} = #{d ∈ sx n k | P (d ∘ e)} := by
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.arrowCongr e.symm (Equiv.refl ℕ)) fun d => ?_).symm
  rw [mem_filter, mem_simplex_iff_sum_le, ← e.sum_comp d]
  rfl
theorem card_simplex (ι : Type) [Fintype ι] (k : ℕ) : Nat.card {d : ι → ℕ // ∑ x, d x ≤ k} = lv (Fintype.card ι + 1) k := by
  have := card_tr (Fintype.equivFin ι) k fun _ => True
  simp only [and_true, filter_true] at this
  rw [this, card_simplex_eq_simplexCount]

theorem zeroStmt : PartsDef42 := by
  intro ι F _ _ k t g hg ht
  classical
  let e := Fintype.equivFin ι
  have h := zero_fin _ k (fun x => t (e.symm x)) (rename e g) ((map_ne_zero_iff _ (rename_injective _ e.injective)).2 hg) fun x => ht _
  have h' : Nat.card {d : ι → ℕ // ∑ x, d x ≤ k ∧ eval (fun x => t x (d x)) g = 0} ≤ g.totalDegree * lv (Fintype.card ι) k := by
    rw [card_tr e]
    refine le_trans (card_le_card fun d hd => ?_) (h.trans (Nat.mul_le_mul_right _ (totalDegree_rename_le _ _)))
    rw [mem_filter] at hd ⊢
    refine ⟨hd.1, ?_⟩
    rw [eval_rename, ← hd.2]
    congr 2
    funext x
    simp
  rw [card_simplex]
  calc _ ≤ k * (g.totalDegree * lv (Fintype.card ι) k) := Nat.mul_le_mul_left _ h'
    _ = g.totalDegree * (k * lv (Fintype.card ι) k) := by ring
    _ ≤ g.totalDegree * (Fintype.card ι * lv (Fintype.card ι + 1) k) := Nat.mul_le_mul_left _ (mul_levelCount_le _ _)
    _ = _ := by ring
end MumfordTateTateForms.AW
