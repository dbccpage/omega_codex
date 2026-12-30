import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Parts.Part08

open MvPolynomial Matrix WittVector Fintype
noncomputable section
namespace MumfordTateTateForms.AW
open MumfordTateTateForms.AS (hd)
variable {q : ℕ} [hq : Fact q.Prime] {w : ℕ} {R S : Type} [CommRing R] [CommRing S]

theorem gh_eq (l : ℕ) (x : WittVector q R) :
    ghostComponent l x = ∑ i ∈ Finset.range l, (q : R) ^ i * x.coeff i ^ q ^ (l - i) + (q : R) ^ l * x.coeff l := by
  rw [ghostComponent_apply, aeval_wittPolynomial, Finset.sum_range_succ]; simp
theorem gh_map (f : R →+* S) (l : ℕ) (x : WittVector q R) : ghostComponent l (WittVector.map f x) = f (ghostComponent l x) := by
  simp [gh_eq]
theorem mem_verschiebungIdeal_iff {j : ℕ} {x : WittVector q R} : x ∈ VI q R j ↔ ∀ i < j, x.coeff i = 0 := mem_ker_truncate _ _
theorem sub_mem_verschiebungIdeal_iff {j : ℕ} {x y : WittVector q R} : x - y ∈ VI q R j ↔ ∀ i < j, x.coeff i = y.coeff i := by
  rw [VI, RingHom.sub_mem_ker_iff]
  refine ⟨fun h i hi => ?_, fun h => TruncatedWittVector.ext fun i => h i i.2⟩
  exact congrArg (TruncatedWittVector.coeff ⟨i, hi⟩) h
theorem gh_congr {j l : ℕ} {x y : WittVector q R} (h : x - y ∈ VI q R j) (hl : l < j) : ghostComponent l x = ghostComponent l y := by
  rw [sub_mem_verschiebungIdeal_iff] at h
  rw [gh_eq, gh_eq, h l hl]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by rw [h i ((Finset.mem_range.1 hi).trans hl)]
theorem map_mem_verschiebungIdeal (f : R →+* S) {j : ℕ} {x : WittVector q R} (h : x ∈ VI q R j) : WittVector.map f x ∈ VI q S j :=
  mem_verschiebungIdeal_iff.2 fun i hi => by rw [map_coeff, mem_verschiebungIdeal_iff.1 h i hi, map_zero]
theorem eq_zero_of_pow_mul_of_torsionFree (h : ∀ y : R, q * y = 0 → y = 0) (l : ℕ) (y : R) (hy : (q : R) ^ l * y = 0) : y = 0 := by
  induction l with
  | zero => simpa using hy
  | succ l ih => exact ih (h _ (by rw [← hy]; ring))
theorem mem_verschiebungIdeal_of_ghost_eq_zero (h : ∀ y : R, q * y = 0 → y = 0) (x : WittVector q R) (hx : ∀ l < w, ghostComponent l x = 0) : x ∈ VI q R w := by
  refine mem_verschiebungIdeal_iff.2 fun i => ?_
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    have := hx i hi
    rw [gh_eq, Finset.sum_eq_zero, zero_add] at this
    · exact eq_zero_of_pow_mul_of_torsionFree h _ _ this
    · intro j hj
      have hj := Finset.mem_range.1 hj
      rw [ih j hj (hj.trans hi), zero_pow (pow_ne_zero _ hq.out.ne_zero), mul_zero]
theorem gh_inj (h : ∀ y : R, q * y = 0 → y = 0) {x y : WittVector q R} (hx : ∀ l, ghostComponent l x = ghostComponent l y) : x = y := by
  ext i
  exact sub_mem_verschiebungIdeal_iff.1 (mem_verschiebungIdeal_of_ghost_eq_zero (w := i + 1) h (x - y) fun l _ => by rw [map_sub, hx, sub_self]) i i.lt_succ_self

theorem seq_ex {α : Type} [Inhabited α] (P : ℕ → (ℕ → α) → Prop) (hc : ∀ l y y', (∀ i ≤ l, y i = y' i) → P l y → P l y')
    (hs : ∀ l y, (∀ i < l, P i y) → ∃ z, P l (Function.update y l z)) : ∃ y, ∀ l, P l y := by
  classical
  let st : ℕ → (ℕ → α) → α := fun l y => if h : ∃ z, P l (Function.update y l z) then h.choose else default
  let Y : ℕ → ℕ → α := fun n => n.rec (fun _ => default) fun l y => Function.update y l (st l y)
  have hY : ∀ n, Y (n + 1) = Function.update (Y n) n (st n (Y n)) := fun _ => rfl
  have h1 : ∀ i n, i < n → Y n i = Y (i + 1) i := by
    intro i n h
    induction n, h using Nat.le_induction with
    | base => rfl
    | succ n h ih => rw [hY, Function.update_of_ne (by omega), ih]
  refine ⟨fun i => Y (i + 1) i, fun l => ?_⟩
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    have h := hs l (Y l) fun i hi => hc i _ _ (fun j hj => (h1 j l (by omega)).symm) (ih i hi)
    refine hc l (Y (l + 1)) _ (fun j hj => h1 j (l + 1) (by omega)) ?_
    rw [hY]
    simp only [st, dif_pos h]
    exact h.choose_spec

theorem dvd_term {a b : R} (h : (q : R) ∣ a - b) {i l : ℕ} (hi : i ≤ l) :
    (q : R) ^ (l + 1) ∣ (q : R) ^ i * a ^ q ^ (l - i) - (q : R) ^ i * b ^ q ^ (l - i) := by
  rw [← mul_sub, show l + 1 = i + (l - i + 1) by omega, pow_add]
  exact mul_dvd_mul_left _ (dvd_sub_pow_of_dvd_sub h _)

theorem gh_mk_congr (l : ℕ) (y y' : ℕ → R) (h : ∀ i ≤ l, y i = y' i) :
    ghostComponent l (WittVector.mk q y) = ghostComponent l (WittVector.mk q y') :=
  gh_congr (j := l + 1) (sub_mem_verschiebungIdeal_iff.2 fun i hi => h i (by omega)) l.lt_succ_self
theorem gh_update (l : ℕ) (y : ℕ → R) (z : R) : ghostComponent l (WittVector.mk q (Function.update y l z)) =
    ∑ i ∈ Finset.range l, (q : R) ^ i * y i ^ q ^ (l - i) + (q : R) ^ l * z := by
  rw [gh_eq, coeff_mk, Function.update_self]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.mem_range.1 hi).ne]

theorem gh_lift (x : WittVector q R) (a : ℕ → R) (h : ∀ l < w, (q : R) ^ (l + 1) ∣ a l - ghostComponent l x) :
    ∃ y : WittVector q R, ∀ l < w, ghostComponent l y = a l ∧ (q : R) ∣ y.coeff l - x.coeff l := by
  letI : Inhabited R := ⟨0⟩
  obtain ⟨y, hy⟩ := seq_ex (fun l (y : ℕ → R) => l < w → ghostComponent l (WittVector.mk q y) = a l ∧ (q : R) ∣ y l - x.coeff l)
    (fun l y y' e H hl => by rw [← gh_mk_congr l y y' e, ← e l le_rfl]; exact H hl) (fun l y H => by
      by_cases hl : l < w
      · have h1 : (q : R) ^ (l + 1) ∣ ∑ i ∈ Finset.range l, ((q : R) ^ i * y i ^ q ^ (l - i) - (q : R) ^ i * x.coeff i ^ q ^ (l - i)) :=
          Finset.dvd_sum fun i hi => dvd_term (H i (Finset.mem_range.1 hi) ((Finset.mem_range.1 hi).trans hl)).2 (Finset.mem_range.1 hi).le
        obtain ⟨t, ht⟩ := (h l hl).sub h1
        refine ⟨x.coeff l + q * t, fun _ => ⟨?_, by simp⟩⟩
        rw [gh_eq, Finset.sum_sub_distrib] at ht
        rw [gh_update]
        linear_combination -ht
      · exact ⟨0, fun h => absurd h hl⟩)
  exact ⟨.mk q y, hy⟩

theorem dwork : DworkPartsDef5 q := by
  intro R _ F h hF
  letI : Inhabited R := ⟨0⟩
  have ex : ∀ a : R, ∃ y : WittVector q R, ∀ l, ghostComponent l y = F^[l] a := fun a => by
    obtain ⟨y, hy⟩ := seq_ex (fun l (y : ℕ → R) => ghostComponent l (WittVector.mk q y) = F^[l] a)
      (fun l y y' e H => by rw [← gh_mk_congr l y y' e]; exact H) (fun l y H => by
        rcases l with _ | l
        · exact ⟨a, by rw [gh_update]; simp⟩
        · have h1 : (q : R) ^ (l + 1) ∣ ∑ i ∈ Finset.range (l + 1), ((q : R) ^ i * F (y i) ^ q ^ (l - i) - (q : R) ^ i * (y i ^ q) ^ q ^ (l - i)) :=
            Finset.dvd_sum fun i hi => dvd_term (hF _) (by have := Finset.mem_range.1 hi; omega)
          obtain ⟨t, ht⟩ := h1
          refine ⟨t, ?_⟩
          rw [gh_update, Function.iterate_succ_apply', ← H l l.lt_succ_self, ← ht, Finset.sum_sub_distrib, ghostComponent_apply,
            aeval_wittPolynomial, map_sum, add_sub_left_comm, ← Finset.sum_sub_distrib, Finset.sum_eq_zero (s := Finset.range (l + 1))
            (f := fun i => (q : R) ^ i * y i ^ q ^ (l + 1 - i) - (q : R) ^ i * (y i ^ q) ^ q ^ (l - i))]
          · simp
          · intro i hi
            have := Finset.mem_range.1 hi
            rw [← pow_mul, ← pow_succ', show l - i + 1 = l + 1 - i by omega, sub_self])
    exact ⟨_, hy⟩
  choose s hs using ex
  refine ⟨{ toFun := s
            map_one' := gh_inj h fun l => by simp [hs]
            map_mul' := fun a b => gh_inj h fun l => by simp [hs]
            map_zero' := gh_inj h fun l => by simp [hs]
            map_add' := fun a b => gh_inj h fun l => by simp [hs] }, hs, fun y => sub_mem_verschiebungIdeal_iff.2 fun i hi => ?_, fun y hy => gh_inj h fun l => ?_,
    fun y => gh_inj h fun l => ?_⟩
  · obtain rfl : i = 0 := by omega
    have := hs y 0
    rw [gh_eq] at this
    simpa using this
  · change ghostComponent l (s y) = _
    rw [hs, ghostComponent_teichmuller]
    induction l with
    | zero => simp
    | succ l ih => rw [Function.iterate_succ_apply', ih, map_pow, hy, ← pow_mul, pow_succ']
  · change ghostComponent l (s (F y)) = ghostComponent l (WittVector.map F (s y))
    rw [gh_map, hs, hs, ← Function.iterate_succ_apply, Function.iterate_succ_apply']

theorem subsingleton_or_charP (h : (q : R) = 0) : Subsingleton R ∨ CharP R q := by
  rcases subsingleton_or_nontrivial R with H | H
  · exact .inl H
  · exact .inr ((CharP.charP_iff_prime_eq_zero hq.out).2 h)
theorem verschiebungIdeal_mul_le (h : (q : R) = 0) (i j : ℕ) : VI q R i * VI q R j ≤ VI q R (i + j) := by
  rcases subsingleton_or_charP h with H | H
  · exact fun x _ => mem_verschiebungIdeal_iff.2 fun _ _ => Subsingleton.elim _ _
  refine Ideal.mul_le.2 fun x hx y hy => mem_verschiebungIdeal_iff.2 fun k hk => ?_
  rw [eq_iterate_verschiebung (mem_verschiebungIdeal_iff.1 hx), eq_iterate_verschiebung (mem_verschiebungIdeal_iff.1 hy), iterate_verschiebung_mul]
  exact iterate_verschiebung_coeff_eq_zero _ hk
theorem natCast_mem_verschiebungIdeal_one (h : (q : R) = 0) : (q : WittVector q R) ∈ VI q R 1 := mem_verschiebungIdeal_iff.2 fun i hi => by
  obtain rfl : i = 0 := by omega
  rw [← WittVector.constantCoeff_apply, map_natCast, h]
theorem verschiebungIdeal_zero : VI q R 0 = ⊤ := eq_top_iff.2 fun _ _ => mem_verschiebungIdeal_iff.2 fun _ h => absurd h (Nat.not_lt_zero _)
theorem verschiebungIdeal_antitone {i j : ℕ} (h : i ≤ j) : VI q R j ≤ VI q R i := fun _ hx => mem_verschiebungIdeal_iff.2 fun k hk => mem_verschiebungIdeal_iff.1 hx k (hk.trans_le h)
theorem pow_mem_verschiebungIdeal (h : (q : R) = 0) {x : WittVector q R} (hx : x ∈ VI q R 1) (j : ℕ) : x ^ j ∈ VI q R j := by
  induction j with
  | zero => simp [verschiebungIdeal_zero]
  | succ j ih => rw [pow_succ]; exact verschiebungIdeal_mul_le h _ _ (Ideal.mul_mem_mul ih hx)

theorem exists_lift_ghostComponent_mem_span {ι : Type} (f : R →+* S) (ε : ι → R) (j : ℕ) (hf : Function.Surjective f) (x : WittVector q S)
    (hx : x ∈ VI q S j ⊔ Ideal.span (Set.range fun i => teichmuller q (f (ε i)))) : ∃ y : WittVector q R, WittVector.map f y = x ∧
      ∀ l < j, ghostComponent l y ∈ Ideal.span (Set.range fun i => ε i ^ q ^ l) := by
  let J : Ideal (WittVector q R) := ⨅ l, ⨅ _ : l < j, (Ideal.span (Set.range fun i => ε i ^ q ^ l)).comap (ghostComponent l)
  have hJ : ∀ y, y ∈ J ↔ ∀ l < j, ghostComponent l y ∈ Ideal.span (Set.range fun i => ε i ^ q ^ l) := fun y => by simp [J]
  have : VI q S j ⊔ Ideal.span (Set.range fun i => teichmuller q (f (ε i))) ≤ J.map (WittVector.map f) := by
    refine sup_le (fun x hx => ?_) (Ideal.span_le.2 ?_)
    · have e : x = WittVector.map f (.mk q fun i => if i < j then 0 else (hf (x.coeff i)).choose) := by
        ext i
        rw [map_coeff, coeff_mk]
        split_ifs with h
        · rw [mem_verschiebungIdeal_iff.1 hx i h, map_zero]
        · exact (hf _).choose_spec.symm
      rw [e]
      refine Ideal.mem_map_of_mem _ ((hJ _).2 fun l hl => ?_)
      rw [gh_congr (y := 0) (sub_mem_verschiebungIdeal_iff.2 fun i hi => by simp [hi]) hl, map_zero]
      exact zero_mem _
    · rintro _ ⟨i, rfl⟩
      simp only [← map_teichmuller]
      exact Ideal.mem_map_of_mem _ ((hJ _).2 fun l _ => by rw [ghostComponent_teichmuller]; exact Ideal.subset_span ⟨i, rfl⟩)
  obtain ⟨y, hy, e⟩ := (Ideal.mem_map_iff_of_surjective _ (WittVector.map_surjective f hf)).1 (this hx)
  exact ⟨y, e, (hJ y).1 hy⟩

theorem teich_mul (a : R) (x : WittVector q R) (i : ℕ) : (teichmuller q a * x).coeff i = a ^ q ^ i * x.coeff i := by
  have key : ∀ (a : MvPolynomial R ℤ) (x : WittVector q (MvPolynomial R ℤ)),
      teichmuller q a * x = .mk q fun i => a ^ q ^ i * x.coeff i := fun a x => by
    refine gh_inj (fun y hy => (mul_eq_zero.1 hy).resolve_left (Nat.cast_ne_zero.2 hq.out.ne_zero)) fun l => ?_
    rw [map_mul, ghostComponent_teichmuller, gh_eq, gh_eq, mul_add, Finset.mul_sum, coeff_mk]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [mul_pow, ← pow_mul, ← pow_add, Nat.add_sub_cancel' (Finset.mem_range.1 hj).le]; ring
    · ring
  obtain ⟨a, rfl⟩ := counit_surjective R a
  obtain ⟨x, rfl⟩ := WittVector.map_surjective _ (counit_surjective R) x
  rw [← map_teichmuller, ← map_mul, key]
  simp
end MumfordTateTateForms.AW
