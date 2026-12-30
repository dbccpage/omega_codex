import Gln.Functoriality.SmallRank.Statements.SatoTate.Defs
section
open Filter
noncomputable section
namespace SchurFunctorLifts

def tl {n : ℕ} (w : W (n + 1)) : W n := fun i => w i.succ

@[simp] theorem weightTail_apply {n : ℕ} (w : W (n + 1)) (i : Fin n) : tl w i = w i.succ := rfl

theorem cons_weightTail {n : ℕ} (w : W (n + 1)) : (Fin.cons (w 0) (tl w) : W (n + 1)) = w := by
  funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp

theorem cons_add {n : ℕ} (j : ℤ) (M' : W n) (w : W (n + 1)) :
    (Fin.cons j M' : W (n + 1)) + w = Fin.cons (j + w 0) (M' + tl w) := by
  funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp

theorem cons_add_unitWeight_zero {n : ℕ} (j : ℤ) (M' : W n) :
    (Fin.cons j M' : W (n + 1)) + er (0 : Fin (n + 1)) = Fin.cons (j + 1) M' := by
  funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp [er]

theorem cons_add_unitWeight_succ {n : ℕ} (j : ℤ) (M' : W n) (r : Fin n) :
    (Fin.cons j M' : W (n + 1)) + er r.succ = Fin.cons j (M' + er r) := by
  funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp [er, Pi.single_apply]

theorem eventually_deep_zero {p : W 0 → Prop} : (∀ᶠ M in deep 0, p M) ↔ ∀ M, p M :=
  eventually_top

theorem mem_deep_succ {n : ℕ} {p : W (n + 1) → Prop} :
    (∀ᶠ M in deep (n + 1), p M) ↔
      ∀ᶠ M' in deep n, ∀ᶠ j : ℤ in atTop, p (Fin.cons j M' : W (n + 1)) := Iff.rfl

instance deep_neBot (n : ℕ) : NeBot (deep n) := by
  induction n with
  | zero => exact (inferInstance : NeBot (⊤ : Filter (W 0)))
  | succ n ih =>
    refine ⟨fun h => ?_⟩
    have h1 : ∀ᶠ M in deep (n + 1), False := by rw [h]; exact eventually_bot
    rw [mem_deep_succ] at h1
    have h2 : ∀ᶠ _M' in deep n, False := h1.mono fun _ h => h.exists.elim fun _ h => h
    exact h2.exists.elim fun _ h => h

theorem deep_shift_ev {n : ℕ} : ∀ (w : W n) {p : W n → Prop},
    (∀ᶠ M in deep n, p M) → ∀ᶠ M in deep n, p (M + w) := by
  induction n with
  | zero => intro w p h; exact eventually_deep_zero.2 fun M => eventually_deep_zero.1 h _
  | succ n ih =>
    intro w p h
    rw [mem_deep_succ] at h ⊢
    refine (ih (tl w) h).mono fun M' hM' => ?_
    have h2 := (tendsto_atTop_add_const_right atTop (w 0) tendsto_id).eventually hM'
    refine h2.mono fun j hj => ?_
    rw [cons_add]; exact hj

theorem deep_shift {n : ℕ} (w : W n) : Tendsto (· + w) (deep n) (deep n) :=
  fun _ hs => deep_shift_ev w hs

theorem deep_cube {n : ℕ} {p : W n → Prop} (h : ∀ᶠ M in deep n, p M) (r : ℕ) :
    ∀ᶠ M in deep n, ∀ w : W n, (∀ i, |w i| ≤ (r : ℤ)) → p (M + w) := by
  have hf : {w : W n | ∀ i, |w i| ≤ (r : ℤ)}.Finite := by
    refine (Set.Finite.pi' (t := fun _ => Set.Icc (-(r : ℤ)) r)
      fun _ => Set.finite_Icc _ _).subset ?_
    intro w hw i; exact abs_le.mp (hw i)
  have := (eventually_all_finite hf (l := deep n) (p := fun w M => p (M + w))).2
    fun w _ => deep_shift_ev w h
  exact this

theorem deep_ge {n : ℕ} (C : ℤ) : ∀ᶠ M in deep n, ∀ i, C ≤ M i := by
  induction n with
  | zero => exact Eventually.of_forall fun M i => i.elim0
  | succ n ih =>
    rw [mem_deep_succ]
    refine ih.mono fun M' hM' => ?_
    filter_upwards [eventually_ge_atTop C] with j hj i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hj
    · simpa using hM' i

theorem deep_gap {n : ℕ} (C : ℤ) : ∀ᶠ M in deep n, ∀ i j, i < j → C ≤ M i - M j := by
  induction n with
  | zero => exact Eventually.of_forall fun M i => i.elim0
  | succ n ih =>
    rw [mem_deep_succ]
    refine ih.mono fun M' hM' => ?_
    have h1 : ∀ᶠ x : ℤ in atTop, ∀ k, C + M' k ≤ x :=
      eventually_all.2 fun k => eventually_ge_atTop _
    refine h1.mono fun x hx i j => ?_
    refine Fin.cases (fun h => absurd h (Fin.not_lt_zero _)) (fun j => ?_) j
    refine Fin.cases (fun _ => ?_) (fun i h => ?_) i
    · have := hx j
      simp only [Fin.cons_zero, Fin.cons_succ]; linarith
    · simpa using hM' i j (by simpa using h)

theorem deep_ray {n : ℕ} {p : W (n + 1) → Prop} (h : ∀ᶠ M in deep (n + 1), p M) :
    ∀ᶠ M in deep (n + 1), ∀ j : ℕ, p (M + j • er (0 : Fin (n + 1))) := by
  rw [mem_deep_succ] at h ⊢
  refine h.mono fun M' hM' => ?_
  obtain ⟨a, ha⟩ := eventually_atTop.1 hM'
  filter_upwards [eventually_ge_atTop a] with x hx j
  have : (Fin.cons x M' : W (n + 1)) + j • er (0 : Fin (n + 1)) = Fin.cons (x + j) M' := by
    funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp [er]
  rw [this]; exact ha _ (by omega)

theorem deep_diff {n : ℕ} {p : W n → Prop} (h : ∀ᶠ M in deep n, p M) (w : W n) :
    ∃ M, p M ∧ p (M + w) := (h.and (deep_shift_ev w h)).exists

theorem thresholds {n : ℕ} : ∀ {p : W n → Prop}, (∀ᶠ M in deep n, p M) ↔
    ∃ K : Fin n → W n → ℤ, (∀ i M M', (∀ j, i < j → M j = M' j) → K i M = K i M') ∧
      ∀ M, (∀ i, K i M ≤ M i) → p M := by
  induction n with
  | zero =>
    intro p
    constructor
    · intro h
      exact ⟨fun _ _ => 0, fun i => i.elim0, fun M _ => eventually_deep_zero.1 h M⟩
    · rintro ⟨K, -, h⟩
      exact eventually_deep_zero.2 fun M => h M fun i => i.elim0
  | succ n ih =>
    intro p
    constructor
    · intro h
      rw [mem_deep_succ] at h
      obtain ⟨K', hK', hp⟩ := ih.1 h
      have h0 : ∀ M' : W n, ∃ a : ℤ, (∀ᶠ j : ℤ in atTop, p (Fin.cons j M' : W (n + 1))) →
          ∀ j, a ≤ j → p (Fin.cons j M' : W (n + 1)) := by
        intro M'
        by_cases hq : ∀ᶠ j : ℤ in atTop, p (Fin.cons j M' : W (n + 1))
        · obtain ⟨a, ha⟩ := eventually_atTop.1 hq
          exact ⟨a, fun _ => ha⟩
        · exact ⟨0, fun h => absurd h hq⟩
      choose k0 hk0 using h0
      refine ⟨fun i M => Fin.cases (k0 (tl M)) (fun i => K' i (tl M)) i, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun i => ?_) i <;> intro M M' hMM
        · have : tl M = tl M' := funext fun k => hMM k.succ (Fin.succ_pos k)
          simp only [Fin.cases_zero]; rw [this]
        · simp only [Fin.cases_succ]
          exact hK' i _ _ fun j hj => hMM j.succ (Fin.succ_lt_succ_iff.2 hj)
      · intro M hM
        have hq := hp (tl M) fun i => by simpa using hM i.succ
        have := hk0 (tl M) hq (M 0) (by simpa using hM 0)
        rwa [cons_weightTail] at this
    · rintro ⟨K, hK, hp⟩
      rw [mem_deep_succ]
      have key : ∀ (M' : W n) (x : ℤ) (i : Fin (n + 1)),
          K i (Fin.cons x M' : W (n + 1)) = K i (Fin.cons 0 M' : W (n + 1)) :=
        fun M' x i => hK i _ _ fun j hj => by
          have hj0 : j ≠ 0 := by rintro rfl; exact Fin.not_lt_zero _ hj
          obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.2 hj0
          simp
      refine ih.2 ⟨fun i M' => K i.succ (Fin.cons 0 M' : W (n + 1)), ?_, ?_⟩
      · intro i M M' hMM
        refine hK i.succ _ _ fun j => ?_
        refine Fin.cases (fun h => absurd h (Fin.not_lt_zero _)) (fun j hj => ?_) j
        simpa using hMM j (Fin.succ_lt_succ_iff.1 hj)
      · intro M' hM'
        filter_upwards [eventually_ge_atTop (K 0 (Fin.cons 0 M' : W (n + 1)))] with x hx
        refine hp _ fun i => ?_
        rw [key M' x i]
        refine Fin.cases ?_ (fun i => ?_) i
        · simpa using hx
        · simpa using hM' i

theorem deep_seq {n : ℕ} {p : ℕ → W n → Prop} (h : ∀ k, ∀ᶠ M in deep n, p k M) :
    ∃ M : ℕ → W n, ∀ k i : ℕ, i ≤ k → ∀ w : W n, (∀ l, |w l| ≤ (k : ℤ)) → p i (M k + w) := by
  have h1 : ∀ k : ℕ, ∃ M : W n, ∀ i ∈ Set.Iic k, ∀ w : W n, (∀ l, |w l| ≤ (k : ℤ)) → p i (M + w) :=
    fun k => ((eventually_all_finite (Set.finite_Iic k) (l := deep n)
      (p := fun (i : ℕ) M => ∀ w : W n, (∀ l, |w l| ≤ (k : ℤ)) → p i (M + w))).2
        fun i _ => deep_cube (h i) k).exists
  choose M hM using h1
  exact ⟨M, fun k i hi => hM k i hi⟩

end SchurFunctorLifts
end
end
section
open Filter
noncomputable section
namespace SchurFunctorLifts

theorem ray_const {a x y : ℤ} {q : ℤ → Prop} (hs : ∀ j, a ≤ j → (q j ↔ q (j + 1)))
    (hx : a ≤ x) (hy : a ≤ y) : q x ↔ q y := by
  have h1 : ∀ j, a ≤ j → (q a ↔ q j) := by
    intro j hj
    induction j, hj using Int.le_induction with
    | base => exact Iff.rfl
    | succ j hj ih => exact ih.trans (hs j hj)
  exact (h1 x hx).symm.trans (h1 y hy)

theorem deep_conn {n : ℕ} : ∀ {p : W n → Prop}, (∀ᶠ M in deep n, p M) →
    ∃ D : Set (W n), D ∈ deep n ∧ (∀ M ∈ D, p M) ∧
      ∀ (q : W n → Prop), ∀ M₀ ∈ D, q M₀ →
        (∀ M ∈ D, ∀ r, M + er r ∈ D → (q M ↔ q (M + er r))) → ∀ M ∈ D, q M := by
  induction n with
  | zero =>
    intro p h
    refine ⟨Set.univ, univ_mem, fun M _ => eventually_deep_zero.1 h M, ?_⟩
    intro q M₀ _ h0 _ M _
    rwa [Subsingleton.elim M M₀]
  | succ n ih =>
    intro p h
    rw [mem_deep_succ] at h
    obtain ⟨D', hD', hp, hc⟩ := ih h
    have h0 : ∀ M' : W n, ∃ a : ℤ, M' ∈ D' → ∀ j, a ≤ j → p (Fin.cons j M' : W (n + 1)) := by
      intro M'
      by_cases hq : M' ∈ D'
      · obtain ⟨a, ha⟩ := eventually_atTop.1 (hp M' hq)
        exact ⟨a, fun _ => ha⟩
      · exact ⟨0, fun h => absurd h hq⟩
    choose k hk using h0
    let D : Set (W (n + 1)) := {M | tl M ∈ D' ∧ k (tl M) ≤ M 0}
    have mem : ∀ (j : ℤ) (M' : W n), (Fin.cons j M' : W (n + 1)) ∈ D ↔ M' ∈ D' ∧ k M' ≤ j := by
      intro j M'
      have : tl (Fin.cons j M' : W (n + 1)) = M' := funext fun i => by simp
      simp [D, this]
    refine ⟨D, ?_, ?_, ?_⟩
    · change ∀ᶠ M in deep (n + 1), M ∈ D
      rw [mem_deep_succ]
      filter_upwards [hD'] with M' hM'
      filter_upwards [eventually_ge_atTop (k M')] with j hj
      exact (mem j M').2 ⟨hM', hj⟩
    · intro M hM
      have := hk (tl M) hM.1 (M 0) hM.2
      rwa [cons_weightTail] at this
    · intro q M₀ hM₀ hq0 hs M hM
      have fib : ∀ (M' : W n), M' ∈ D' → ∀ x y, k M' ≤ x → k M' ≤ y →
          (q (Fin.cons x M' : W (n + 1)) ↔ q (Fin.cons y M' : W (n + 1))) := by
        intro M' hM' x y hx hy
        refine ray_const (q := fun j => q (Fin.cons j M' : W (n + 1))) (a := k M') ?_ hx hy
        intro j hj
        have h1 := hs _ ((mem j M').2 ⟨hM', hj⟩) 0
        rw [cons_add_unitWeight_zero] at h1
        exact h1 ((mem _ M').2 ⟨hM', by omega⟩)
      have hall := hc (fun M' => ∀ j, k M' ≤ j → q (Fin.cons j M' : W (n + 1))) (tl M₀) hM₀.1
        (fun j hj => by
          have := (fib _ hM₀.1 _ _ hM₀.2 hj).1 (by rwa [cons_weightTail])
          exact this)
        (fun M' hM' r hM'r => by
          have hx := le_max_left (k M') (k (M' + er r))
          have hy := le_max_right (k M') (k (M' + er r))
          have h1 := hs _ ((mem _ M').2 ⟨hM', hx⟩) r.succ
          rw [cons_add_unitWeight_succ] at h1
          have h2 := h1 ((mem _ _).2 ⟨hM'r, hy⟩)
          constructor
          · intro h j hj
            exact (fib _ hM'r _ _ hy hj).1 (h2.1 (h _ hx))
          · intro h j hj
            exact (fib _ hM' _ _ hx hj).1 (h2.2 (h _ hy)))
      have := hall (tl M) hM.1 (M 0) hM.2
      rwa [cons_weightTail] at this

end SchurFunctorLifts
end
end
section
open Filter Topology Set
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace DeepHarmonicRigidity
variable {n : ℕ}

theorem all_of (p : W n → Prop) (h0 : p 0) (hadd : ∀ u v, p u → p v → p (u + v))
    (hq : ∀ q, p (er q) ∧ p (-er q)) : ∀ w, p w := by
  have hs : ∀ i (m : ℤ), p (Pi.single i m) := by
    intro i m
    induction m using Int.induction_on with
    | zero => simpa using h0
    | succ j ih => rw [Pi.single_add]; exact hadd _ _ ih (hq i).1
    | pred j ih =>
      rw [sub_eq_add_neg, Pi.single_add]
      refine hadd _ _ ih ?_
      have e : (Pi.single i (-1 : ℤ) : W n) = -er i := by rw [er, Pi.single_neg]
      rw [e]; exact (hq i).2
  intro w
  rw [← Finset.univ_sum_single w]
  exact Finset.sum_induction _ p hadd h0 fun i _ => hs i (w i)

section
variable (F : W n → ℝ) (hn : 0 < n)
  (hF : ∀ᶠ M in deep n, 0 < F M ∧ ∑ r, F (M + er r) = n * F M ∧ ∑ r, F (M - er r) = n * F M)
include hn hF

theorem ub : ∀ w, ∃ C, 0 < C ∧ ∀ᶠ M in deep n, F (M + w) ≤ C * F M := by
  have hp : ∀ w, ∀ᶠ M in deep n, 0 < F (M + w) := fun w => deep_shift_ev w (hF.mono fun M h => h.1)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine all_of _ ⟨1, one_pos, Eventually.of_forall fun M => by simp⟩ ?_ ?_
  · rintro u v ⟨C, hC, h⟩ ⟨C', hC', h'⟩
    refine ⟨C' * C, mul_pos hC' hC, (h.and (deep_shift_ev u h')).mono fun M hM => ?_⟩
    rw [← add_assoc]
    calc F (M + u + v) ≤ C' * F (M + u) := hM.2
      _ ≤ C' * (C * F M) := mul_le_mul_of_nonneg_left hM.1 hC'.le
      _ = C' * C * F M := by ring
  · intro q
    refine ⟨⟨n, hn', (hF.and (eventually_all.2 fun q' => hp (er q'))).mono fun M hM => ?_⟩,
      ⟨n, hn', (hF.and (eventually_all.2 fun q' => hp (-er q'))).mono fun M hM => ?_⟩⟩
    · rw [← hM.1.2.1]
      exact Finset.single_le_sum (f := fun q' => F (M + er q')) (fun i _ => (hM.2 i).le)
        (Finset.mem_univ q)
    · rw [← hM.1.2.2, ← sub_eq_add_neg]
      refine Finset.single_le_sum (f := fun q' => F (M - er q')) (fun i _ => ?_) (Finset.mem_univ q)
      have := hM.2 i
      rw [← sub_eq_add_neg] at this
      exact this.le

theorem bd (w : W n) : ∃ c C, 0 < c ∧ ∀ᶠ M in deep n, F (M + w) / F M ∈ Icc c C := by
  obtain ⟨C, hC, h⟩ := ub F hn hF w
  obtain ⟨C', hC', h'⟩ := ub F hn hF (-w)
  have h'' := deep_shift_ev w h'
  refine ⟨1 / C', C, by positivity, ((h.and h'').and hF).mono fun M hM => ?_⟩
  have hFM := hM.2.1
  have e := hM.1.2
  rw [add_neg_cancel_right] at e
  constructor
  · rw [le_div_iff₀ hFM, div_mul_eq_mul_div, one_mul, div_le_iff₀ hC']; linarith
  · rw [div_le_iff₀ hFM]; exact hM.1.1

end
end DeepHarmonicRigidity
end SchurFunctorLifts
end
end
