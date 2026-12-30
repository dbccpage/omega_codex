import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.DegreeBounds.CompletedRing

noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.T
section
variable {M M' : Type} {r : ℕ} {d : Fin r → M → M}
theorem mon_mem (P : M → Prop) (h : ∀ s x, P x → P (d s x)) (a) {x} (hx : P x) : P (mon d a x) := by
  unfold mon
  induction List.finRange r with
  | nil => exact hx
  | cons s l ih => exact Function.Iterate.rec P ih (h s) _
theorem fold_map {d' : Fin r → M' → M'} (f : M → M') (h : ∀ s x, f (d s x) = d' s (f x)) (a : Fin r → ℕ) (x) (l : List (Fin r)) :
    f (l.foldr (fun s => (d s)^[a s]) x) = l.foldr (fun s => (d' s)^[a s]) (f x) := by
  induction l with
  | nil => rfl
  | cons s l ih => rw [List.foldr_cons, List.foldr_cons, ← ih]; exact (Function.Semiconj.iterate_right (h s) _) _
theorem mon_map {d' : Fin r → M' → M'} (f : M → M') (h : ∀ s x, f (d s x) = d' s (f x)) (a x) : f (mon d a x) = mon d' a (f x) :=
  fold_map f h a x _
theorem mon_zero (x) : mon d 0 x = x := by
  unfold mon
  induction List.finRange r with
  | nil => rfl
  | cons s l ih => exact ih
theorem mon_succ (h : ∀ s t x, d s (d t x) = d t (d s x)) (a s x) : mon d (a + Pi.single s 1) x = mon d a (d s x) := by
  have : ∀ l : List (Fin r), l.Nodup → l.foldr (fun t => (d t)^[(a + Pi.single s 1 : Fin r → ℕ) t]) x =
      l.foldr (fun t => (d t)^[a t]) (if s ∈ l then d s x else x) := by
    intro l hl
    induction l with
    | nil => rfl
    | cons t l ih =>
      rw [List.nodup_cons] at hl
      rw [List.foldr_cons, List.foldr_cons, ih hl.2]
      by_cases e : s = t
      · subst e
        simp only [Pi.add_apply, Pi.single_eq_same, hl.1, if_false, List.mem_cons_self, if_true, Function.iterate_succ_apply]
        rw [fold_map (d s) (fun t x => h s t x)]
      · simp [e, Pi.single_eq_of_ne' e]
  simpa [mon] using this _ (List.nodup_finRange r)
theorem split {a : Fin r → ℕ} {s} (h : a s ≠ 0) : ∃ a' : Fin r → ℕ, a = a' + Pi.single s 1 := by
  refine ⟨a - Pi.single s 1, funext fun t => ?_⟩
  by_cases e : t = s
  · subst e; simp; omega
  · simp [e]
theorem mon_kill [Zero M] (h : ∀ s t x, d s (d t x) = d t (d s x)) (h0 : ∀ s, d s 0 = 0) {a : Fin r → ℕ} {s x} (ha : a s ≠ 0) (hx : d s x = 0) :
    mon d a x = 0 := by
  obtain ⟨a, rfl⟩ := split ha
  rw [mon_succ h, hx]
  exact mon_mem (· = 0) (fun s x e => by rw [e, h0]) _ rfl
end

theorem Lev.prod {R ι : Type} [NormedCommRing R] [IsUltrametricDist R] {W : Lev R} {E : ℕ} (s : Finset ι) (f : ι → R)
    (h : ∀ i ∈ s, f i ∈ W.S E) : ∏ i ∈ s, f i ∈ W.S (s.card * E) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Lev.one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul, add_comm]
    exact Lev.mul (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

theorem Lev.hs {R ι : Type} [NormedCommRing R] [IsUltrametricDist R] {W : Lev R} {E : ℕ} (h0 : 0 < W.ε) {f : ι → R} {y : R}
    (h : HasSum f y) (T : Finset ι) (hT : ∀ a ∉ T, f a ∈ W.S E) : y - ∑ a ∈ T, f a ∈ W.S E := by
  have h1 : HasSum (fun a : {a // a ∉ T} => f a) (y - ∑ a ∈ T, f a) := (T.hasSum_compl_iff).2 (by simpa using h)
  obtain ⟨s, hs⟩ := (Metric.tendsto_nhds.1 h1 _ h0).exists
  rw [dist_comm, dist_eq_norm] at hs
  exact Lev.near (sum_mem fun (a : {a // a ∉ T}) _ => hT a a.2) hs.le

variable {q n g : ℕ} [Fact q.Prime] {κ : Type} [Fintype κ] {Y : Amb q n g κ}
theorem norm_inv_factorial_mul_pow_le (h : q ≠ 2) {k m : ℕ} (hk : 2 * m ≤ k) : ‖((k.factorial : ℕ) : ℚ_[q])⁻¹‖ * qi q ^ k ≤ qi q ^ m := by
  have h1 := sub_one_mul_padicValNat_factorial (p := q) k
  have h2 := (Fact.out : q.Prime).two_le
  have h3 : 2 * padicValNat q k.factorial ≤ k := (Nat.mul_le_mul_right _ (by omega)).trans (h1.le.trans (Nat.sub_le _ _))
  rw [norm_inv, Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast k.factorial_ne_zero), Padic.valuation_natCast,
    zpow_neg, zpow_natCast, ← inv_pow, inv_mul_le_iff₀ (pow_pos qi0 _), ← pow_add]
  exact inv_prime_pow_antitone (by omega)
theorem norm_inv_factorial_le_one {k : ℕ} (hk : k < q) : ‖((k.factorial : ℕ) : ℚ_[q])⁻¹‖ ≤ 1 := by
  rw [norm_inv, Padic.norm_natCast_eq_one_iff.2 (((Fact.out : q.Prime).coprime_iff_not_dvd).2 fun e =>
    absurd (((Fact.out : q.Prime).dvd_factorial).1 e) (by omega)), inv_one]
omit [Fintype κ] in
theorem dp_eq {r} (t : Fin r → Y.A) (a) : Y.dp t a = ∏ s, (((a s).factorial : ℕ) : ℚ_[q])⁻¹ • t s ^ a s := by
  rw [Finset.prod_smul, Amb.dp, Nat.cast_prod, Finset.prod_inv_distrib]
omit [Fintype κ] in
theorem dp_zero {r} (t : Fin r → Y.A) : Y.dp t 0 = 1 := by simp [Amb.dp]
omit [Fintype κ] in
theorem dp_one {r} (t : Fin r → Y.A) (s) : Y.dp t (Pi.single s 1) = t s := by
  rw [dp_eq, Finset.prod_eq_single s (fun b _ e => by simp [e]) (by simp)]
  simp
theorem dp_small (h : Y.Ok) {r m} {t : Fin r → Y.A} {a : Fin r → ℕ} (ht : ∀ s, a s ≠ 0 → ‖t s‖ ≤ qi q) {s} (hs : 2 * m ≤ a s) :
    ‖Y.dp t a‖ ≤ qi q ^ m := by
  have h1 : ∀ s m, 2 * m ≤ a s → ‖(((a s).factorial : ℕ) : ℚ_[q])⁻¹ • t s ^ a s‖ ≤ qi q ^ m := by
    intro s m hs
    by_cases e : a s = 0
    · obtain rfl : m = 0 := by omega
      simp [e, h.odd.2.1]
    · rw [norm_smul]
      exact (mul_le_mul_of_nonneg_left (npow h.odd.2.1 (ht s e) _) (norm_nonneg _)).trans (norm_inv_factorial_mul_pow_le h.odd.1 hs)
  rw [dp_eq, ← Finset.mul_prod_erase _ _ (Finset.mem_univ s)]
  exact norm_mul_le_of_right_le_one (h1 s m hs) ((ub h.odd.2.1).prod_mem fun s _ => (h1 s 0 (Nat.zero_le _)).trans_eq (pow_zero _))
theorem dp_term (h : Y.Ok) {W : Lev Y.A} {r m E E'} (hq : 2 * m ≤ q) (hW : qi q ^ m ≤ W.ε) {t : Fin r → Y.A} {a : Fin r → ℕ}
    (ht : ∀ s, a s ≠ 0 → ‖t s‖ ≤ qi q) {z} (hz : ‖z‖ ≤ 1) (hb : (∀ s, a s < 2 * m) → ∏ s, t s ^ a s ∈ W.S E ∧ z ∈ W.S E') :
    Y.dp t a * z ∈ W.S (E + E') := by
  by_cases e : ∀ s, a s < 2 * m
  · refine Lev.mul ?_ (hb e).2
    rw [Amb.dp, Algebra.smul_def]
    obtain ⟨k, hk⟩ := exists_int_norm_algebraMap_sub_le h.odd.2.1 (c := ((∏ s, (a s).factorial : ℕ) : ℚ_[q])⁻¹) (by
      rw [Nat.cast_prod, ← Finset.prod_inv_distrib, norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun s _ => norm_inv_factorial_le_one ((e s).trans_le hq)) m
    exact Lev.ml (Lev.near (Lev.int k) (hk.trans hW)) (hb e).1
  · obtain ⟨s, hs⟩ := not_forall.1 e
    exact Lev.small ((norm_mul_le_of_right_le_one (dp_small h ht (not_lt.1 hs)) hz).trans hW)

end MumfordTateTateForms.LG.LevelRing.T
