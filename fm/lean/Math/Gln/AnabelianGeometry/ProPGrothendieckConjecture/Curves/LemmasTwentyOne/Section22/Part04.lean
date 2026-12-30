import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part05
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open Filter Polynomial Finset V
theorem mul_mem_sy_add {R : Type} [CommRing R] {G : Set R} {q q' : ℕ} {a b : R} (h : a ∈ SumsOfProducts₂ G q) (h' : b ∈ SumsOfProducts₂ G q') : a * b ∈ SumsOfProducts₂ G (q + q') := by
  refine (AddSubgroup.closure_le ((SumsOfProducts₂ G (q + q')).comap (AddMonoidHom.mulRight b))).2 ?_ h
  rintro _ ⟨g, u, rfl⟩
  refine (AddSubgroup.closure_le ((SumsOfProducts₂ G (q + q')).comap (AddMonoidHom.mulLeft (∏ i, g i)))).2 ?_ h'
  rintro _ ⟨g', u', rfl⟩
  exact AddSubgroup.subset_closure ⟨Fin.append g g', Fin.addCases (by simpa using u) (by simpa using u'), by simp [Fin.prod_univ_add]⟩
theorem pow_mem_sy {R : Type} [CommRing R] {G : Set R} {a : R} (h : a ∈ G) (q) : a ^ q ∈ SumsOfProducts₂ G q := AddSubgroup.subset_closure ⟨fun _ => a, fun _ => h, by simp⟩
theorem sum_range_shift_of_periodic₃ {K : Type} [Field K] {q : ℕ} {x : ℤ → K} (h : ∀ i, x (i + q) = x i) (j : ℤ) : ∑ i ∈ range q, x (j + i) = ∑ i ∈ range q, x i := by
  have s : ∀ j : ℤ, ∑ i ∈ range q, x (j + 1 + i) = ∑ i ∈ range q, x (j + i) := fun j => by
    have := (sum_range_succ' (fun i : ℕ => x (j + i)) q).symm.trans (sum_range_succ _ q)
    simp only [h, Nat.cast_zero, add_zero, add_left_inj, Nat.cast_succ] at this
    simpa only [add_assoc, add_comm (1 : ℤ)] using this
  induction j with
  | zero => simp
  | succ j i => rw [s, i]
  | pred j i => rw [← s, sub_add_cancel, i]
theorem sum_range_mul_periodic_mul {K : Type} [Field K] {q : ℕ} {γ : ℤ → K} (z : ℤ → K) (h : ∀ i, γ (i + q) = γ i) (m : ℕ) : ∑ i ∈ range (q * m), γ i * z i = ∑ i ∈ range q, γ i * ∑ j ∈ range m, z (i + q * j) := by
  induction m with
  | zero => simp
  | succ m u =>
    rw [Nat.mul_succ, sum_range_add, u]
    simp only [sum_range_succ, mul_add, sum_add_distrib]
    refine congrArg _ (sum_congr rfl fun i _ => ?_)
    rw [Nat.cast_add, Nat.cast_mul, add_comm, ← (Function.Periodic.nat_mul h m) i, mul_comm (m : ℤ)]
variable {K : Type} [NontriviallyNormedField K] (E : Subfield K) (G : Set (ℤ → K))
def cpR (c θ : ℝ) (q : ℕ) : AddSubmonoid (ℤ → K) := .closure {a | ∃ μ ∈ E, ∃ β ∈ SumsOfProducts₂ G q, ‖μ‖ ≤ c ∧ (∀ i, ‖β i‖ ≤ θ) ∧ a = μ • β}
variable {E G} {c c' θ θ' : ℝ} {q q' : ℕ} {a b : ℤ → K}
theorem mul_mem_boundedFiltration (h : a ∈ cpR E G c θ q) (h' : b ∈ cpR E G c' θ' q') : a * b ∈ cpR E G (c * c') (θ * θ') (q + q') := by
  refine (AddSubmonoid.closure_le (S := (cpR E G (c * c') (θ * θ') (q + q')).comap (AddMonoidHom.mulRight b))).2 ?_ h
  rintro _ ⟨μ, m, β, s, u, v, rfl⟩
  refine (AddSubmonoid.closure_le (S := (cpR E G (c * c') (θ * θ') (q + q')).comap (AddMonoidHom.mulLeft (μ • β)))).2 ?_ h'
  rintro _ ⟨μ', m', β', s', u', v', rfl⟩
  exact AddSubmonoid.subset_closure ⟨μ * μ', mul_mem m m', β * β', mul_mem_sy_add s s', norm_mul_le_of_le u u', fun i => norm_mul_le_of_le (v i) (v' i), smul_mul_smul_comm ..⟩
theorem const_mem_cpR {μ : K} (m : μ ∈ E) (h : ‖μ‖ ≤ c) : (fun _ => μ) ∈ cpR E G c 1 0 := AddSubmonoid.subset_closure ⟨μ, m, 1, AddSubgroup.subset_closure ⟨Fin.elim0, by simp, by simp⟩, h, by simp, by ext; simp⟩
theorem mem_cpR_one_of_mem_generators (h : a ∈ G) (u : ∀ i, ‖a i‖ ≤ θ) : a ∈ cpR E G 1 θ 1 := AddSubmonoid.subset_closure ⟨1, one_mem _, a, by simpa using pow_mem_sy h 1, by simp, u, by simp⟩
theorem boundedFiltration_mono (o : 1 ∈ G) (h : a ∈ cpR E G c θ q) (u : c ≤ c') (v : θ ≤ θ') (w : q ≤ q') : a ∈ cpR E G c' θ' q' := AddSubmonoid.closure_mono (by
  rintro _ ⟨μ, m, β, s, x, y, rfl⟩
  exact ⟨μ, m, β, by simpa [Nat.add_sub_cancel' w] using mul_mem_sy_add s (pow_mem_sy o (q' - q)), x.trans u, fun i => (y i).trans v, rfl⟩) h
theorem pow_mem_boundedFiltration (h : a ∈ cpR E G c θ q) (k : ℕ) : a ^ k ∈ cpR E G (c ^ k) (θ ^ k) (q * k) := by
  induction k with
  | zero => simp only [pow_zero, mul_zero]; exact const_mem_cpR (μ := 1) (one_mem E) norm_one.le
  | succ k i => rw [pow_succ, pow_succ, pow_succ, Nat.mul_succ]; exact mul_mem_boundedFiltration i h
theorem exists_sum_smul_of_mem_cpR (h : a ∈ cpR E G c θ q) : ∃ (n : ℕ) (μ : Fin n → K) (β : Fin n → ℤ → K), a = ∑ t, μ t • β t ∧ ∀ t, (μ t ∈ E ∧ β t ∈ SumsOfProducts₂ G q ∧ ∀ i, ‖β t i‖ ≤ θ) ∧ ‖μ t‖ ≤ c := by
  obtain ⟨l, u, rfl⟩ := AddSubmonoid.exists_list_of_mem_closure h
  choose μ m β s x y e using fun t : Fin l.length => u l[t.1] (List.getElem_mem _)
  exact ⟨_, μ, β, by simp [← e], fun t => ⟨⟨m t, s t, y t⟩, x t⟩⟩
theorem comp_sh_mem_cpR_pow (o : 1 ∈ G) (φ : K →+* K) {A : Set K} {z : ℤ → K} {d : ℕ} (h : IsPolynomialOfDegreeLE₂ A (sh z) d a) (u : ∀ μ ∈ A, φ μ ∈ E ∧ ‖φ μ‖ ≤ c) (v : ∀ l, φ ∘ sh z l ∈ cpR E G 1 θ 1) (w : 1 ≤ θ) (i : ℤ) : φ ∘ sh a i ∈ cpR E G c (θ ^ d) d := by
  obtain ⟨P, x, y, e⟩ := h
  have f : ∀ (s : Finset ℤ) (m : ℤ → ℕ), ∏ l ∈ s, (φ ∘ sh z (i + l)) ^ m l ∈ cpR E G 1 (θ ^ ∑ l ∈ s, m l) (∑ l ∈ s, m l) := fun s m => by
    induction s using Finset.cons_induction with
    | empty => simpa using pow_mem_boundedFiltration (v 0) 0
    | cons l s n t => rw [prod_cons, sum_cons, pow_add]; simpa using mul_mem_boundedFiltration (pow_mem_boundedFiltration (v (i + l)) (m l)) t
  rw [show φ ∘ sh a i = ∑ m ∈ P.support, (fun _ => φ (P.coeff m)) * ∏ l ∈ m.support, (φ ∘ sh z (i + l)) ^ m l by ext j; simp [sh, e, MvPolynomial.eval_eq, add_assoc]]
  refine sum_mem fun m s => ?_
  have g : ∑ l ∈ m.support, m l ≤ d := (MvPolynomial.le_totalDegree s).trans (Nat.cast_le.1 y)
  exact boundedFiltration_mono o (mul_mem_boundedFiltration (const_mem_cpR (u _ (x m)).1 (u _ (x m)).2) (f _ m)) (by simp) (by simpa using pow_le_pow_right₀ w g) (by simpa using g)
theorem eval_mul_mem_boundedFiltration (φ : K →+* K) (A : K[X]) (u w : K) (h : ∀ j, φ (A.coeff j) ∈ E ∧ ‖φ (A.coeff j)‖ ≤ c') (v : ∀ j, A.coeff j ≠ 0 → (fun _ => φ (u ^ j * w)) ∈ cpR E G c θ q) : (fun _ => φ (A.eval u * w)) ∈ cpR E G (c' * c) θ q := by
  rw [show (fun _ : ℤ => φ (A.eval u * w)) = ∑ j ∈ A.support, (fun _ => φ (A.coeff j)) * fun _ => φ (u ^ j * w) by ext; simp [eval_eq_sum, Polynomial.sum, sum_mul, mul_assoc]]
  exact sum_mem fun j s => by simpa using mul_mem_boundedFiltration (const_mem_cpR (h j).1 (h j).2) (v j (mem_support_iff.1 s))
theorem pow_eq_pow_or_inv_pow_of_zpow {π μ : K} (π0 : π ≠ 0) (π1 : ‖π‖ < 1) (q0 : q ≠ 0) {b : ℤ} (h : μ ^ q = π ^ b) : (‖μ‖ ≤ 1 ∧ ∃ m : ℕ, μ ^ q = π ^ m) ∨ (1 < ‖μ‖ ∧ ∃ m : ℕ, μ ^ q = π⁻¹ ^ m) := by
  cases b with
  | ofNat m => exact .inl ⟨(pow_le_one_iff_of_nonneg (norm_nonneg _) q0).1 (by rw [← norm_pow, h]; simpa using pow_le_one₀ (norm_nonneg _) π1.le), m, by simpa using h⟩
  | negSucc m =>
    rw [zpow_negSucc, ← inv_pow] at h
    exact .inr ⟨(one_lt_pow_iff_of_nonneg (norm_nonneg _) q0).1 (by rw [← norm_pow, h, norm_pow, norm_inv]; exact one_lt_pow₀ ((one_lt_inv₀ (norm_pos_iff.2 π0)).2 π1) m.succ_ne_zero), _, h⟩
theorem mem_of_pow_prime_pow_mem {p : ℕ} (h : SubfieldClosureCondition p E) {μ : K} (k : ℕ) (m : μ ^ p ^ k ∈ E) : μ ∈ E := by
  induction k with
  | zero => simpa using m
  | succ k i => exact i (h.2 _ (by rwa [← pow_mul, ← pow_succ]))
variable [IsUltrametricDist K]
theorem eventually_norm_div_sq_mul_eq_one_of_on (f : Cubic K) : ∀ᶠ R : ℝ in atTop, ∀ x y, LiesOnCubicCurve f x y → R < ‖x‖ → ‖x / y‖ ^ 2 * ‖x‖ = 1 := by
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ‖f.b‖, eventually_ge_atTop ‖f.c‖, eventually_ge_atTop ‖f.d‖] with R a b c d x y ⟨e, _, g⟩ h
  have s : ∀ u v : K, ‖v‖ ≤ R → 1 ≤ ‖u‖ → ‖u * x + v‖ = ‖u‖ * ‖x‖ := fun u v i j => by
    have : ‖v‖ < ‖u * x‖ := by rw [norm_mul]; nlinarith
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm this.ne', max_eq_left this.le, norm_mul]
  have s1 := s 1 _ b (by simp)
  have s2 := s _ _ c (show 1 ≤ ‖1 * x + f.b‖ by rw [s1, norm_one]; linarith)
  have s3 := s _ _ d (show 1 ≤ ‖(1 * x + f.b) * x + f.c‖ by rw [s2, s1, norm_one]; nlinarith)
  have : ‖y‖ ^ 2 = ‖x‖ ^ 3 := by
    rw [← norm_pow, g, show eval x f.toPoly = ((1 * x + f.b) * x + f.c) * x + f.d by simp [Cubic.toPoly, e]; ring, s3, s2, s1, norm_one]; ring
  have : ‖x‖ ≠ 0 := by linarith
  rw [norm_div, div_pow, ‹‖y‖ ^ 2 = _›]; field_simp
theorem exists_bound_cubic_polynomial_values (g : Fin 3 → K) (m : ∀ l, g l ∈ E) : ∃ c ≥ 1, ∀ μ, (IsPolynomialOfDegreeLE₂ (⊥ : Subring K) (fun l (_ : Unit) => g l) 3 fun _ => μ) → μ ∈ E ∧ ‖μ‖ ≤ c := by
  refine ⟨max 1 ‖g‖ ^ 3, one_le_pow₀ (le_max_left ..), fun μ ⟨P, x, y, e⟩ => ?_⟩
  rw [show μ = _ from e (), MvPolynomial.eval_eq]
  choose t u using fun m => Subring.mem_bot.1 (x m)
  refine ⟨sum_mem fun s _ => mul_mem (u s ▸ intCast_mem _ _) (prod_mem fun l _ => pow_mem (m l) _), IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun s o => ?_⟩
  refine (norm_mul_le_of_le (u s ▸ IsUltrametricDist.norm_intCast_le_one K _) ((norm_prod _ _).trans_le (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun l _ =>
    (norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) (le_max_of_le_right (norm_le_pi_norm g l) : _ ≤ max 1 ‖g‖) _)))).trans ?_
  rw [one_mul, prod_pow_eq_pow_sum]
  exact pow_le_pow_right₀ (le_max_left ..) ((MvPolynomial.le_totalDegree o).trans (by exact_mod_cast y))
variable {p n : ℕ} {z : ℕ → ℤ → K} {Γ Γ' : Set (ℤ → K)}
omit [IsUltrametricDist K] in
theorem fo_of_norm_le {a : K} (h : ‖a‖ ≤ θ) : IsNearTraceOfForm p z n Γ Γ' q a θ := .of_forall fun _ => .of_forall fun _ => ⟨0, zero_mem _, by simpa [tr] using pow_le_pow_left₀ (norm_nonneg _) h _⟩
theorem fo_add₂ [Fact p.Prime] [CharP K p] {a b : K} (h : IsNearTraceOfForm p z n Γ Γ' q a θ) (h' : IsNearTraceOfForm p z n Γ Γ' q b θ) : IsNearTraceOfForm p z n Γ Γ' q (a + b) θ := (h.and h').mono fun _ u => (u.1.and u.2).mono fun _ ⟨⟨s, x, y⟩, t, v, w⟩ =>
  ⟨s + t, add_mem x v, .trans (le_of_eq (congrArg _ (by simp only [tr, Pi.add_apply, sum_add_distrib, add_pow_char_pow]; ring))) ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le y w))⟩
end ProPGrothendieck.CurveTowers.U
