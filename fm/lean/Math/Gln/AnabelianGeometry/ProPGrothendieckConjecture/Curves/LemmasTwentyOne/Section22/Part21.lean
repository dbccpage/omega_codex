import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part05
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open Filter Finset V
section
variable {R R' : Type} [CommRing R] [CommRing R'] {G : Set R} {G' : Set R'} {a b : R} {q r : ℕ}
theorem wt_gen (h : a ∈ G) : a ∈ SumsOfProducts₂ G 1 := AddSubgroup.subset_closure ⟨fun _ => a, fun _ => h, by simp⟩
theorem wt_one : (1 : R) ∈ SumsOfProducts₂ G 0 := AddSubgroup.subset_closure ⟨Fin.elim0, fun i => i.elim0, by simp⟩
theorem wt_mul (h : a ∈ SumsOfProducts₂ G q) (k : b ∈ SumsOfProducts₂ G r) : a * b ∈ SumsOfProducts₂ G (q + r) := by
  refine (AddSubgroup.closure_le ((SumsOfProducts₂ G (q + r)).comap (AddMonoidHom.mulRight b))).2 ?_ h
  rintro _ ⟨f, u, rfl⟩
  refine (AddSubgroup.closure_le ((SumsOfProducts₂ G (q + r)).comap (AddMonoidHom.mulLeft (∏ i, f i)))).2 ?_ k
  rintro _ ⟨g, v, rfl⟩
  exact AddSubgroup.subset_closure ⟨Fin.append f g, Fin.addCases (by simpa using u) (by simpa using v), by simp [Fin.prod_univ_add]⟩
theorem wt_prod {I : Type} (s : Finset I) {f : I → R} {w : I → ℕ} (h : ∀ i ∈ s, f i ∈ SumsOfProducts₂ G (w i)) : ∏ i ∈ s, f i ∈ SumsOfProducts₂ G (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact wt_one
  | insert i s n k =>
    rw [prod_insert n, sum_insert n]
    exact wt_mul (h i (mem_insert_self _ _)) (k fun j m => h j (mem_insert_of_mem m))
theorem wt_pow (h : a ∈ SumsOfProducts₂ G q) (k : ℕ) : a ^ k ∈ SumsOfProducts₂ G (k * q) := by simpa using wt_prod (range k) (f := fun _ => a) fun _ _ => h
theorem wt_le (o : 1 ∈ G) (h : a ∈ SumsOfProducts₂ G q) (l : q ≤ r) : a ∈ SumsOfProducts₂ G r := by simpa [l] using wt_mul h (wt_pow (wt_gen o) (r - q))
theorem wt_map (f : R →+* R') (u : R') (h : ∀ a ∈ G, u * f a ∈ SumsOfProducts₂ G' r) (k : a ∈ SumsOfProducts₂ G q) : u ^ q * f a ∈ SumsOfProducts₂ G' (q * r) := by
  refine (AddSubgroup.closure_le ((SumsOfProducts₂ G' (q * r)).comap ((AddMonoidHom.mulLeft (u ^ q)).comp f.toAddMonoidHom))).2 ?_ k
  rintro _ ⟨g, v, rfl⟩
  simpa [prod_mul_distrib] using wt_prod univ fun i _ => h _ (v i)
theorem wt_map1 (f : R →+* R') (h : ∀ a ∈ G, f a ∈ SumsOfProducts₂ G' r) (k : a ∈ SumsOfProducts₂ G q) : f a ∈ SumsOfProducts₂ G' (q * r) := by simpa using wt_map f 1 (by simpa using h) k
theorem wt_cl (h : a ∈ Subring.closure {b}) : ∃ m, a ∈ SumsOfProducts₂ {1, b} m := by
  induction h using Subring.closure_induction with
  | mem x m => exact ⟨1, wt_gen (.inr m)⟩
  | zero => exact ⟨0, zero_mem _⟩
  | one => exact ⟨0, wt_one⟩
  | add x y _ _ i j => exact i.elim fun m i => j.elim fun n j => ⟨m + n, add_mem (wt_le (.inl rfl) i (Nat.le_add_right _ _)) (wt_le (.inl rfl) j (Nat.le_add_left _ _))⟩
  | neg x _ i => exact i.imp fun _ => neg_mem
  | mul x y _ _ i j => exact i.elim fun m i => j.elim fun n j => ⟨_, wt_mul i j⟩
theorem exists_int_add_mul_of_mem_closure_singleton (h : a ∈ Subring.closure {b}) : ∃ n : ℤ, ∃ c ∈ Subring.closure {b}, a = n + b * c := by
  induction h using Subring.closure_induction with
  | mem x m => exact ⟨0, 1, one_mem _, by simpa using m⟩
  | zero => exact ⟨0, 0, zero_mem _, by simp⟩
  | one => exact ⟨1, 0, zero_mem _, by simp⟩
  | add x y _ _ i j =>
    obtain ⟨m, c, u, rfl⟩ := i
    obtain ⟨n, d, v, rfl⟩ := j
    exact ⟨m + n, _, add_mem u v, by push_cast; ring⟩
  | neg x _ i =>
    obtain ⟨m, c, u, rfl⟩ := i
    exact ⟨-m, _, neg_mem u, by push_cast; ring⟩
  | mul x y _ o i j =>
    obtain ⟨m, c, u, rfl⟩ := i
    obtain ⟨n, d, v, rfl⟩ := j
    exact ⟨m * n, _, add_mem (mul_mem u o) (mul_mem (intCast_mem _ m) v), by push_cast; ring⟩
theorem wt_sum (f : ℕ → R) (m n : ℕ) : ∑ i ∈ range (m * n), f i = ∑ i ∈ range m, ∑ j ∈ range n, f (i + m * j) := by
  induction n with
  | zero => simp
  | succ n k => rw [Nat.mul_succ, sum_range_add, k]; simp only [sum_range_succ, sum_add_distrib, add_comm (m * n)]
end
theorem exists_sum_smul_products_of_polynomial {K I J : Type} [Field K] {A : Set K} {g : I → J → K} {x : ℝ} {a : J → K} (h : IsPolynomialOfDegreeLE₂ A g x a) :
    ∃ d : ℕ, d ≤ x ∧ ∃ (T : Finset (I →₀ ℕ)) (c : _ → K) (b : _ → J → K), (∀ m, c m ∈ A) ∧ (∀ m ∈ T, b m ∈ SumsOfProducts₂ (insert 1 (Set.range g)) d) ∧ a = ∑ m ∈ T, c m • b m := by
  obtain ⟨G, u, v, e⟩ := h
  refine ⟨_, v, G.support, _, fun m => ∏ i ∈ m.support, g i ^ m i, u, fun m o => wt_le (.inl rfl) (wt_prod _ fun i _ => wt_pow (wt_gen (.inr ⟨i, rfl⟩)) _) ?_, funext fun j => ?_⟩
  · simpa [Finsupp.sum] using MvPolynomial.le_totalDegree o
  · simp [e, MvPolynomial.eval_eq]
theorem wt_bot {K I J : Type} [Field K] {g : I → J → K} {D : ℕ} {a : J → K} (h : IsPolynomialOfDegreeLE₂ (⊥ : Subring K) g D a) : a ∈ SumsOfProducts₂ (insert 1 (Set.range g)) D := by
  obtain ⟨d, l, T, c, b, u, v, rfl⟩ := exists_sum_smul_products_of_polynomial h
  refine sum_mem fun m o => ?_
  obtain ⟨n, e⟩ := Subring.mem_bot.1 (u m)
  rw [← e, Int.cast_smul_eq_zsmul]
  exact zsmul_mem (wt_le (.inl rfl) (v m o) (Nat.cast_le.1 l)) n
section
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
theorem norm_le_pow_of_mem_sumsOfProducts {R : Type} [CommRing R] (f : R →+* K) {G : Set R} {C : ℝ} (c : 0 ≤ C) (h : ∀ a ∈ G, ‖f a‖ ≤ C) {a q} (k : a ∈ SumsOfProducts₂ G q) : ‖f a‖ ≤ C ^ q := by
  induction k using AddSubgroup.closure_induction with
  | mem x m =>
    obtain ⟨g, v, rfl⟩ := m
    rw [map_prod, norm_prod]
    simpa using prod_le_prod₀ (s := univ) (fun i _ => norm_nonneg (f (g i))) fun i _ => h _ (v i)
  | zero => simpa using pow_nonneg c q
  | add x y _ _ i j => rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le i j)
  | neg x _ i => simpa using i
theorem exists_mem_closure_inv_norm_sub_le_one {π : K} (n : π ≠ 0) (l : ‖π‖ ≤ 1) (k : ℕ) : ∀ y ∈ Subring.closure {π}, ∃ u ∈ Subring.closure {π⁻¹}, ‖π⁻¹ ^ k * y - u‖ ≤ 1 := by
  induction k with
  | zero =>
    intro y m
    obtain ⟨m, h⟩ := wt_cl m
    exact ⟨0, zero_mem _, by simpa using norm_le_pow_of_mem_sumsOfProducts (.id K) zero_le_one (by simpa using l) h⟩
  | succ k i =>
    intro y o
    obtain ⟨m, c, h, rfl⟩ := exists_int_add_mul_of_mem_closure_singleton o
    obtain ⟨u, a, b⟩ := i c h
    refine ⟨u + π⁻¹ ^ (k + 1) * m, Subring.add_mem _ a (Subring.mul_mem _ (Subring.pow_mem _ (Subring.subset_closure (Set.mem_singleton _)) _) (intCast_mem _ m)), ?_⟩
    convert b using 2
    linear_combination π⁻¹ ^ k * c * mul_inv_cancel₀ n
variable (p : ℕ) {I : Type} (la : K) (g : I → ℤ → K)
def wtA (μ : K) (η : ℝ) : Prop := ∃ (N d : ℕ) (T : Finset (I →₀ ℕ)) (c : _ → K) (b : _ → ℤ → K), 3 * d ≤ p ^ N ∧ (∀ m, ∃ s, c m ^ p ^ s ∈ Subring.closure {la}) ∧
  (∀ m ∈ T, b m ∈ SumsOfProducts₂ (insert 1 (Set.range g)) d) ∧ ∀ j, ‖μ ^ p ^ N - (∑ m ∈ T, c m • b m) j‖ ≤ η ^ p ^ N
variable {p la g}
omit [IsUltrametricDist K] in
theorem wt_d {ε : ℝ} {d N : ℕ} (h : ε ≤ 3⁻¹) (l : d ≤ ε * p ^ N) : 3 * d ≤ p ^ N := by
  have : (0 : ℝ) ≤ p ^ N := by positivity
  have : (3 : ℝ) * d ≤ p ^ N := by nlinarith
  exact_mod_cast this
omit [IsUltrametricDist K] in
theorem wt_a1 {μ : K} (h : μ ∈ WeightZeroConstants p la g) {η : ℝ} (o : 0 < η) (l : η ≤ 3⁻¹) : wtA p la g μ η := by
  obtain ⟨N, a, u, v⟩ := h η o
  obtain ⟨d, w, T, c, b, x, y, rfl⟩ := exists_sum_smul_products_of_polynomial u
  exact ⟨N, d, T, c, b, wt_d l w, x, y, v⟩
variable [Fact p.Prime] [CharP K p]
theorem wt_a2 [IsAlgClosed K] {π μ : K} (n : π ≠ 0) (l : ‖π‖ < 1) {E} (am : WeightZeroSubfieldCondition p π g E) (m : μ ∈ E) {C : ℝ} (c : ∀ i j, ‖g i j‖ ≤ C) {η : ℝ} (o : 1 < η) : wtA p π⁻¹ g μ η := by
  have π0 := norm_pos_iff.2 n
  obtain ⟨r, hr⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one π0.le l).mul_const ‖μ‖).eventually_lt_const (by simp : 0 * ‖μ‖ < 1)).exists
  obtain ⟨k, k0, hk⟩ := ((eventually_ge_atTop 3).and ((tendsto_pow_atTop_atTop_of_one_lt o).eventually_ge_atTop C)).exists
  have k1 : (3 : ℝ) ≤ k := by exact_mod_cast k0
  obtain ⟨N, a, u, v⟩ := am.2.2 _ (mul_mem (pow_mem am.2.1 r) m) (by simpa using hr) (min (k : ℝ)⁻¹ (‖π‖ ^ r)) (by positivity)
  obtain ⟨d, w, T, c₀, b, x, y, rfl⟩ := exists_sum_smul_products_of_polynomial u
  have : ∀ m, ∃ e : K, (∃ s, e ^ p ^ s ∈ Subring.closure {π⁻¹}) ∧ ‖π⁻¹ ^ (r * p ^ N) * c₀ m - e‖ ≤ 1 := fun m => by
    obtain ⟨s, h⟩ := x m
    obtain ⟨u, a, b⟩ := exists_mem_closure_inv_norm_sub_le_one n l.le (r * p ^ N * p ^ s) _ h
    obtain ⟨e, rfl⟩ := IsAlgClosed.exists_pow_nat_eq u (NeZero.pos (p ^ s))
    rw [pow_mul, ← mul_pow, ← sub_pow_char_pow, norm_pow, pow_le_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne _)] at b
    exact ⟨e, ⟨s, a⟩, b⟩
  choose e e1 e2 using this
  have dk : k * d ≤ p ^ N := by
    have := w.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
    rw [le_inv_mul_iff₀ (by positivity)] at this
    exact_mod_cast this
  refine ⟨N, d, T, e, b, (Nat.mul_le_mul_right _ k0).trans dk, e1, y, fun j => ?_⟩
  have : μ ^ p ^ N - (∑ m ∈ T, e m • b m) j = π⁻¹ ^ (r * p ^ N) * ((π ^ r * μ) ^ p ^ N - (∑ m ∈ T, c₀ m • b m) j) + ∑ m ∈ T, (π⁻¹ ^ (r * p ^ N) * c₀ m - e m) * b m j := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul, sum_sub_distrib, mul_sub, mul_sum, mul_assoc, mul_pow, ← pow_mul, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ n)]
    ring
  rw [this]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (le_trans ?_ (one_le_pow₀ o.le)) (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun m h => ?_))
  · rw [norm_mul, norm_pow, norm_inv, inv_pow, inv_mul_le_one₀ (by positivity), pow_mul]
    exact (v j).trans (pow_le_pow_left₀ (by positivity) (min_le_right _ _) _)
  · rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (e2 m)).trans ((norm_le_pow_of_mem_sumsOfProducts (Pi.evalRingHom _ j) (C := η ^ k) (by positivity) ?_ (y m h)).trans ?_)
    · rintro _ (rfl | ⟨i, rfl⟩)
      exacts [by simpa using one_le_pow₀ o.le, (c i j).trans hk]
    · rw [← pow_mul]
      exact pow_le_pow_right₀ o.le dk
omit [IsUltrametricDist K] in
theorem wt_b (p2 : p ≠ 2) {G : ℕ → Set (ℤ → K)} {D e : ℕ} (h1 : ∀ s, 1 ∈ G s) (hl : ∀ s, (fun _ => la ^ p ^ s : ℤ → K) ^ p ^ e ∈ SumsOfProducts₂ (G s) D) (hg : ∀ s, ∀ a ∈ insert 1 (Set.range g), a ^ p ^ e ∈ SumsOfProducts₂ (G s) (p ^ e))
    {μ : K} {η : ℝ} (h : wtA p la g μ η) : ∀ᶠ s in atTop, ∀ᶠ J in atTop, ∃ A ∈ SumsOfProducts₂ (G s) (p ^ J - 1), ∀ j, ‖A j - μ ^ p ^ J‖ ≤ η ^ p ^ J := by
  obtain ⟨N, d, T, c, b, u, v, w, x⟩ := h
  have p1 := (Fact.out : p.Prime).one_lt
  have p3 : 3 ≤ p := by omega
  have : ∀ m ∈ T, ∀ᶠ s in atTop, ∀ᶠ J in atTop, (fun _ => c m ^ p ^ (J + 1) : ℤ → K) ∈ SumsOfProducts₂ (G s) (p ^ J) := fun m _ => by
    obtain ⟨σ, o⟩ := v m
    obtain ⟨n, o⟩ := wt_cl o
    refine (eventually_ge_atTop (n * D + 1)).mono fun s hs => (eventually_ge_atTop (σ + (s + e))).mono fun J hJ => ?_
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hJ
    have := wt_map1 (G' := G s) (r := p ^ (t + 1) * D) ((Pi.constRingHom ℤ K).comp (iterateFrobenius K p (s + e + (t + 1)))) (by
      rintro _ (rfl | rfl)
      · rw [map_one]
        exact wt_le (h1 s) wt_one (Nat.zero_le _)
      · convert wt_pow (hl s) (p ^ (t + 1)) using 1
        ext
        simp [iterateFrobenius_def, ← pow_mul, ← pow_add]) o
    convert wt_le (h1 s) this ?_ using 1
    · ext
      simp [iterateFrobenius_def, ← pow_mul, ← pow_add, add_assoc]
    · rw [mul_left_comm]
      refine (Nat.mul_le_mul_left _ (Nat.lt_pow_self p1).le).trans ?_
      rw [← pow_add]
      exact Nat.pow_le_pow_right p1.le (by omega)
  refine ((eventually_all_finset T).2 this).mono fun s hs => ?_
  obtain ⟨J₀, hJ⟩ := eventually_atTop.1 ((eventually_all_finset T).2 hs)
  refine (eventually_ge_atTop (N + (e + J₀ + 1))).mono fun J l => ?_
  obtain ⟨t, l', rfl⟩ : ∃ t, J₀ ≤ e + t ∧ J = N + (e + t + 1) := ⟨J - (N + e + 1), by omega, by omega⟩
  refine ⟨(∑ m ∈ T, c m • b m) ^ p ^ (e + t + 1), ?_, fun j => ?_⟩
  · rw [sum_pow_char_pow]
    refine sum_mem fun m o => ?_
    convert wt_le (h1 s) (wt_mul (hJ _ l' m o) (wt_pow (wt_map1 (iterateFrobenius _ p e) (hg s) (w m o)) (p ^ (t + 1)))) ?_ using 1
    · ext
      simp [iterateFrobenius_def, ← pow_mul, ← pow_add, add_assoc, mul_pow]
    · have a1 : 3 * (p ^ (t + 1) * (d * p ^ e)) ≤ p ^ (N + (e + t + 1)) := by
        convert Nat.mul_le_mul_right (p ^ (e + t + 1)) u using 1 <;> ring
      have a2 : 3 * p ^ (e + t) ≤ p ^ (N + (e + t + 1)) := (Nat.mul_le_mul_right _ p3).trans (by rw [← pow_succ']; exact Nat.pow_le_pow_right p1.le (by omega))
      have a3 := NeZero.pos (p ^ (e + t))
      omega
  · rw [norm_sub_rev, pow_add p N, pow_mul, pow_mul, Pi.pow_apply, ← sub_pow_char_pow, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (x j) _
end
theorem wt_of (_ : T1) : WeightLemma := by
  rintro p K _ _ _ _ _ π pp p2 π0 π1 I _ la z γ Γ Γ' E c e k hla am hγ c0 tz ⟨D, hi⟩ e0
  have := Fact.mk pp
  have p1 := pp.one_lt
  obtain ⟨G, hG⟩ : ∃ G : ℕ → Set (ℤ → K), ∀ s, GeneratorPowers p (p ^ e) (Set.range (sh (z s))) Γ Γ' = G s := ⟨_, fun _ => rfl⟩
  have h1 : ∀ s, 1 ∈ G s := fun s => hG s ▸ ⟨1, .inl rfl, .inl (one_pow _).symm⟩
  have F : ∀ s a q, a ∈ SumsOfProducts₂ (insert 1 (Set.range (sh (z s)))) q → a ^ p ^ e ∈ SumsOfProducts₂ (G s) q := fun s a q h =>
    mul_one q ▸ wt_map1 (iterateFrobenius _ p e) (fun a m => wt_gen (hG s ▸ ⟨a, m, .inl rfl⟩)) h
  have O : ∀ s, ∀ o ∈ Γ, ∀ a q, a ∈ SumsOfProducts₂ (insert 1 (Set.range (sh (z s)))) q → (o ^ (p ^ e - 1)) ^ q * a ∈ SumsOfProducts₂ (G s) q := fun s o u a q h => by
    simpa using wt_map (G' := G s) (.id _) (o ^ (p ^ e - 1)) (fun a m => wt_gen (hG s ▸ ⟨a, m, .inr (.inl ⟨o, u, rfl⟩)⟩)) h
  have O' : ∀ s, ∀ o ∈ Γ', o ^ (p ^ e / p) ∈ SumsOfProducts₂ (G s) 1 := fun s o u => wt_gen (hG s ▸ ⟨1, .inl rfl, .inr (.inr ⟨o, u, rfl⟩)⟩)
  have Z : ∀ s, ∀ a ∈ insert 1 (Set.range (sh (z 0))), a ∈ SumsOfProducts₂ (insert 1 (Set.range (sh (z s)))) 1 := by
    rintro s _ (rfl | ⟨l, rfl⟩)
    · exact wt_gen (.inl rfl)
    obtain ⟨a, h⟩ := (hi s).1
    have : sh (z 0) l = ∑ j ∈ range (p ^ s), sh (z s) (l + p ^ 2 * j) - a • 1 := funext fun i => by
      simp only [sh, Pi.sub_apply, Finset.sum_apply, ← add_assoc, (h _).2]
      simp
    rw [this]
    exact sub_mem (sum_mem fun j _ => wt_gen (.inr ⟨_, rfl⟩)) (zsmul_mem (wt_gen (.inl rfl)) _)
  have zs : ∀ s, z s ∈ SumsOfProducts₂ (insert 1 (Set.range (sh (z s)))) 1 := fun s => wt_gen (.inr ⟨0, funext fun i => congrArg (z s) (add_zero i)⟩)
  have ts : ∀ s, ∑ i ∈ range (p ^ (s + 2)), z s i = c := fun s => by
    obtain ⟨a, h⟩ := (hi s).1
    rw [pow_add, mul_comm, wt_sum fun i => z s i, ← tz, tr]
    push_cast
    simp [(h _).2, sum_add_distrib]
  have cp : ∀ j, (c : K) ^ p ^ j = c := fun j => map_natCast (iterateFrobenius K p j) c
  obtain ⟨c', hc⟩ : ∃ c' : ℕ, (c' : K) * c = 1 := ⟨c ^ (p - 2), mul_right_cancel₀ c0 (by
    rw [Nat.cast_pow, ← pow_succ, ← pow_succ, one_mul, show p - 2 + 1 + 1 = p ^ 1 by rw [pow_one]; omega, cp])⟩
  simp only [IsNearTraceOfForm, hG]
  refine ⟨fun o μ σ m u h => (eventually_ge_atTop (m * D)).mono fun s hs => (eventually_ge_atTop (σ + s)).mono fun J hJ => ?_, fun a n q μ β θ θ' hq ha θ0 hβ cs => ?_⟩
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hJ
    refine ⟨_, O s _ u _ _ (nsmul_mem (wt_le (.inl rfl) (wt_mul (wt_pow (wt_bot (hi s).2) (p ^ t * m)) (zs s)) ?_) c'), le_trans (norm_le_zero_iff.2 ?_) (pow_nonneg le_rfl _)⟩
    · rw [mul_assoc]
      refine Nat.succ_le_of_lt ((Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_self p1) (NeZero.pos _)).trans_le ?_)
      rw [← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right p1.le (by omega)
    · have : μ ^ p ^ (σ + s + t) = (la ^ p ^ s) ^ (p ^ t * m) := by rw [add_assoc, pow_add, pow_mul, h]; ring
      simp only [tr, Pi.mul_apply, Pi.pow_apply, nsmul_eq_mul, Pi.natCast_apply, ← mul_sum, ts, mul_pow, this, pow_mul o, pow_mul (o ^ _)]
      rw [mul_left_comm (c' : K), hc, mul_one, mul_comm, sub_self]
  obtain ⟨η, η0, η1, A⟩ : ∃ η, 0 ≤ η ∧ η * max θ' 0 < θ ∧ ∀ t, wtA p la (fun t : Option I × ℤ => sh (t.1.elim (z 0) γ) t.2) (μ t) η := by
    have ct : ∀ x : ℝ, x * max θ' 0 < θ → ∀ y, x < y → ∃ η, x < η ∧ η < y ∧ η * max θ' 0 < θ := fun x h y l =>
      ((eventually_mem_nhdsWithin (s := Set.Ioi x)).and (nhdsWithin_le_nhds ((eventually_lt_nhds l).and (((continuous_mul_const _).tendsto x).eventually_lt_const h)))).exists
    rcases cs with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · obtain ⟨η, u, v, w⟩ := ct 0 (by simpa) 3⁻¹ (by simp)
      exact ⟨η, u.le, w, fun t => wt_a1 (am.2.2 _ (hβ t).1 (h t)) u v.le⟩
    obtain ⟨η, u, -, w⟩ := ct 1 (by simp [h, θ0]) 2 one_lt_two
    obtain ⟨C, hC⟩ := ((Set.finite_univ.prod (Set.finite_Ico 0 ((p : ℤ) ^ 2))).image fun x : Option I × ℤ => ‖x.1.elim (z 0) γ x.2‖).bddAbove
    refine ⟨η, zero_le_one.trans u.le, w, fun t => wt_a2 π0 π1 am (hβ t).1 (C := C) (fun x j => ?_) u⟩
    have : Function.Periodic (x.1.elim (z 0) γ) ((p : ℤ) ^ 2) := by
      rcases x with ⟨_ | l, _⟩
      exacts [(hi 0).1.elim fun _ h i => by simpa using (h i).1, fun i => (hγ l i).1]
    obtain ⟨y, m, o⟩ := this.exists_mem_Ico₀ (by positivity) (j + x.2)
    exact hC ⟨(x.1, y), ⟨trivial, m⟩, congrArg norm o.symm⟩
  have pe : 1 ≤ p ^ e := Nat.one_le_pow _ _ pp.pos
  have B := fun t => wt_b p2 h1 (fun s => F s _ _ (wt_bot (hi s).2)) (fun s => by
    rintro _ (rfl | ⟨⟨_ | l, i⟩, rfl⟩)
    · exact wt_le (h1 s) (F s _ _ (wt_gen (.inl rfl))) pe
    · exact wt_le (h1 s) (F s _ _ (Z s _ (.inr ⟨i, rfl⟩))) pe
    · have := wt_le (h1 s) (wt_pow (O' s _ (hγ l i).2) p) ((mul_one p).trans_le (Nat.le_self_pow e0 p))
      rwa [← pow_mul, Nat.div_mul_cancel (dvd_pow_self p e0)] at this) (A t)
  refine (eventually_all.2 B).mono fun s hs => ?_
  obtain ⟨C, hC⟩ := ((range (p ^ (s + 2))).finite_toSet.image fun i : ℕ => ‖z s i ^ p ^ e‖).bddAbove
  have m0 := mul_nonneg η0 (le_max_right θ' 0)
  have ev := (tendsto_pow_atTop_atTop_of_one_lt p1).eventually (((tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg m0 θ0.le) ((div_lt_one θ0).2 η1)).mul_const C).eventually_lt_const (by simp : 0 * C < 1))
  refine ((eventually_all.2 hs).and ev).mono fun J ⟨hJ, l⟩ => ?_
  choose A u v using hJ
  have b : ∀ t, β t ∈ SumsOfProducts₂ (G s) q := fun t => mul_one q ▸ wt_map1 (.id _) (by
    rw [← hG 0]
    rintro _ ⟨x, m, rfl | ⟨o, w, rfl⟩ | ⟨o, w, rfl⟩⟩
    exacts [F s _ _ (Z s x m), by simpa using O s o w _ _ (Z s x m), O' s o w]) (hβ t).2.1
  refine ⟨_, nsmul_mem (wt_le (h1 s) (wt_mul (sum_mem (t := univ) fun t _ => wt_mul (u t) (wt_pow (b t) (p ^ J))) (F s _ _ (zs s))) ?_) c', ?_⟩
  · have := Nat.mul_le_mul_right (p ^ J) hq
    have := NeZero.pos (p ^ J)
    rw [Nat.succ_mul, mul_comm q] at *
    omega
  have a1 : ∀ i, a ^ p ^ J = ∑ t, μ t ^ p ^ J * β t i ^ p ^ J := fun i => by
    rw [congrFun ha i, Finset.sum_apply, sum_pow_char_pow]
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
  have a2 : a ^ p ^ J = ∑ i ∈ range (p ^ (s + 2)), c' * ((∑ t, μ t ^ p ^ J * β t i ^ p ^ J) * z s i ^ p ^ e) := by
    simp only [← a1, ← mul_sum, ← sum_pow_char_pow, ts, cp]
    rw [mul_left_comm, hc, mul_one]
  rw [a2, tr, ← sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i m => ?_
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.smul_apply, nsmul_eq_mul, Pi.natCast_apply, Finset.sum_apply, ← mul_sub, ← sub_mul, ← sum_sub_distrib]
  rw [div_pow, div_mul_eq_mul_div, div_lt_one (by positivity)] at l
  rw [norm_mul, norm_mul]
  refine (mul_le_of_le_one_left (by positivity) (IsUltrametricDist.norm_natCast_le_one K c')).trans (le_trans (mul_le_mul ?_ (hC ⟨i, m, rfl⟩) (norm_nonneg _) (pow_nonneg m0 _)) l.le)
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg m0 _) fun t _ => ?_
  rw [norm_mul, mul_pow, norm_pow]
  exact mul_le_mul (v t i) (pow_le_pow_left₀ (norm_nonneg _) (((hβ t).2.2 i).trans (le_max_left _ _)) _) (by positivity) (pow_nonneg η0 _)
end ProPGrothendieck.CurveTowers.U
