import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section22.Part04

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open Filter Polynomial Finset V
section
variable {K : Type} [NontriviallyNormedField K] {E : Subfield K} {G : Set (ℤ → K)} {p : ℕ} [Fact p.Prime] [CharP K p]
omit [Fact p.Prime] [CharP K p] in
theorem charPLead_tc (φ : K →+* K) {x : ℤ → K} (h : ∀ i, x (i + p ^ 2) = x i) : (fun _ => φ (tr p 2 x)) = ∑ i ∈ range (p ^ 2), φ ∘ sh x i := funext fun j => by
  rw [tr, ← sum_range_shift_of_periodic₃ (by exact_mod_cast h) j]; simp [sh]
variable {e t w Q : ℕ} {c τ : ℝ} (o : 1 ∈ G) (ht : p ^ (e + 1) = t + 1) (hQ : Q + 1 = w * (t + 1) ^ 3) (c1 : 1 ≤ c) (τ1 : 1 ≤ τ)
include o ht hQ c1 τ1
theorem iterateFrobenius_tr_pow_mul_tr_pow_mem_cpR {A : Set K} {x y z : ℤ → K} (hx : ∀ i, x (i + p ^ 2) = x i) (hy : ∀ i, y (i + p ^ 2) = y i) (px : IsPolynomialOfDegreeLE₂ A (sh z) 2 x) (py : IsPolynomialOfDegreeLE₂ A (sh z) 3 y) (u : ∀ μ ∈ A, μ ∈ E ∧ ‖μ‖ ≤ c) (v : ∀ l, sh z l ^ (t + 1) ∈ G) (b : ∀ i, ‖z i‖ ≤ τ)
    {i j : ℕ} (h : 2 * i + 3 * j ≤ t * w) : (fun _ => iterateFrobenius K p ((e + 1) * 3) (tr p 2 x ^ i * tr p 2 y ^ j)) ∈ cpR E G (c ^ (t * w * (t + 1) ^ 3)) (τ ^ (t * w * (t + 1) ^ 3)) Q := by
  have f : ∀ (d : ℕ) (x : ℤ → K), (∀ i, x (i + p ^ 2) = x i) → IsPolynomialOfDegreeLE₂ A (sh z) d x → (fun _ => iterateFrobenius K p (e + 1) (tr p 2 x)) ∈ cpR E G (c ^ (t + 1)) ((τ ^ (t + 1)) ^ d) d := fun d x hx px => by
    rw [charPLead_tc _ hx]
    refine sum_mem fun i _ => comp_sh_mem_cpR_pow o _ px (fun μ m => ?_) (fun l => mem_cpR_one_of_mem_generators (by convert v l using 1; ext; simp [iterateFrobenius_def, ht]) fun i => ?_) (one_le_pow₀ τ1) _
    · rw [iterateFrobenius_def, ht, norm_pow]; exact ⟨pow_mem (u μ m).1 _, pow_le_pow_left₀ (norm_nonneg _) (u μ m).2 _⟩
    · rw [Function.comp, iterateFrobenius_def, ht, norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (b _) _
  have g := pow_mem_boundedFiltration (mul_mem_boundedFiltration (pow_mem_boundedFiltration (f 2 x hx (by exact_mod_cast px)) i) (pow_mem_boundedFiltration (f 3 y hy (by exact_mod_cast py)) j)) ((t + 1) ^ 2)
  have w0 : 0 < w := Nat.pos_of_mul_pos_right (show 0 < w * (t + 1) ^ 3 by omega)
  have k := Nat.mul_le_mul_right ((t + 1) ^ 2) h
  have k' := Nat.mul_le_mul_right ((t + 1) ^ 3) h
  convert boundedFiltration_mono o g ?_ ?_ ?_ using 1
  · ext; simp only [iterateFrobenius_def, pow_mul, ht, Pi.pow_apply, Pi.mul_apply]; ring
  · simp only [← pow_mul, ← pow_add]; exact pow_le_pow_right₀ c1 (le_trans (by nlinarith [Nat.zero_le (i * (t + 1) ^ 3), Nat.zero_le (j * (t + 1) ^ 3)]) k')
  · simp only [← pow_mul, ← pow_add]; exact pow_le_pow_right₀ τ1 (le_trans (le_of_eq (by ring)) k')
  · exact Nat.le_of_lt_succ (k.trans_lt (by rw [Nat.succ_eq_add_one, hQ]; nlinarith [Nat.mul_pos w0 (pow_pos t.succ_pos 2)]))
theorem iterateFrobenius_tr_pow_mem_cpR [IsUltrametricDist K] {γ : ℤ → K} (hx : ∀ i, γ (i + p ^ 2) = γ i) (u : (fun _ => tr p 2 γ) ^ t ∈ G) (v : ∀ l, sh γ l ^ p ^ e ∈ G) (b : ∀ i, ‖γ i‖ ≤ τ)
    {j : ℕ} (h : j < t * w) : (fun _ => iterateFrobenius K p ((e + 1) * 3) (tr p 2 γ ^ j * 1)) ∈ cpR E G (c ^ (t * w * (t + 1) ^ 3)) (τ ^ (t * w * (t + 1) ^ 3)) Q := by
  have f : (fun _ => iterateFrobenius K p e (tr p 2 γ)) ∈ cpR E G 1 (τ ^ p ^ e) 1 := by
    rw [charPLead_tc _ hx]
    exact sum_mem fun i _ => mem_cpR_one_of_mem_generators (v i) fun i => (norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) (b _) _)
  have s : ‖tr p 2 γ‖ ≤ τ := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by linarith) fun _ _ => b _
  have t0 : 0 < t := Nat.pos_of_mul_pos_right (j.zero_le.trans_lt h)
  have d := Nat.div_add_mod (j * (p * (t + 1) ^ 2)) t
  have m := Nat.mod_lt (j * (p * (t + 1) ^ 2)) t0
  generalize j * (p * (t + 1) ^ 2) / t = A, j * (p * (t + 1) ^ 2) % t = B at d m
  have d' : t * (p ^ e * A) + p ^ e * B = j * (t + 1) ^ 3 := by rw [mul_left_comm, ← mul_add, d, pow_succ' (t + 1) 2]; nth_rw 2 [← ht]; ring
  have k := Nat.mul_le_mul_right ((t + 1) ^ 3) h
  convert boundedFiltration_mono o (mul_mem_boundedFiltration (pow_mem_boundedFiltration (mem_cpR_one_of_mem_generators (E := E) u fun i => (norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) s t)) (p ^ e * A)) (pow_mem_boundedFiltration f B)) ?_ ?_ ?_ using 1
  · ext; simp only [iterateFrobenius_def, pow_mul p, ht, Pi.pow_apply, Pi.mul_apply, ← pow_mul, ← pow_add, d', mul_one]
  · simpa using one_le_pow₀ c1
  · simp only [← pow_mul, ← pow_add, d']; exact pow_le_pow_right₀ τ1 (Nat.mul_le_mul_right _ h.le)
  · refine Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (a := t) ?_)
    rw [Nat.succ_eq_add_one, hQ]
    nlinarith [Nat.zero_le (p ^ e * B), Nat.mul_le_mul_left t m.le, Nat.zero_le (t ^ 3), Nat.zero_le (t ^ 2)]
end
theorem frequently_pow_modEq_one {p M : ℕ} (h : p.Prime) (m : ¬ p ∣ M) : ∃ᶠ e in atTop, e ≠ 0 ∧ p ^ e ≡ 1 [MOD M] := frequently_atTop.2 fun a =>
  have t := Nat.totient_pos.2 (Nat.pos_of_ne_zero (n := M) (by rintro rfl; simp at m))
  ⟨M.totient * (a + 1), by nlinarith, by positivity, by simpa [pow_mul] using (Nat.ModEq.pow_totient (h.coprime_iff_not_dvd.2 m)).pow (a + 1)⟩
theorem norm_mul_pow_sub_one_add_pow_lt_one {K : Type} [NormedField K] [IsUltrametricDist K] {p : ℕ} [Fact p.Prime] [CharP K p] {a b T u g μ : K} {θ : ℝ} {k J j : ℕ} (h1 : ‖a * T - 1‖ < 1) (h2 : ‖b - μ ^ p ^ J‖ ≤ θ ^ p ^ J) (θ0 : 0 ≤ θ) (h3 : θ * ‖T‖ ^ p ^ k < 1)
    (h4 : ‖u‖ = 1) (h5 : ‖g - 1‖ < 1) (h6 : μ * T ^ p ^ k = u ^ p ^ k * g ^ p ^ j) : ‖(a ^ p ^ (k + J) + b) * T ^ p ^ (k + J) - (1 + u) ^ p ^ (k + J)‖ < 1 := by
  have n : ∀ i, p ^ i ≠ 0 := fun i => pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have : (a ^ p ^ (k + J) + b) * T ^ p ^ (k + J) - (1 + u) ^ p ^ (k + J) = (a * T - 1) ^ p ^ (k + J) + ((b - μ ^ p ^ J) * (T ^ p ^ k) ^ p ^ J + (u ^ p ^ k * (g - 1) ^ p ^ j) ^ p ^ J) := by
    rw [sub_pow_char_pow g, mul_sub (u ^ p ^ k), ← h6, sub_pow_char_pow, sub_pow_char_pow, add_pow_char_pow]
    simp only [mul_pow, one_pow, mul_one, pow_add p, pow_mul]; ring
  rw [this]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)))
  · rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) h1 (n _)
  · refine (norm_mul_le_of_le h2 (norm_pow _ _).le).trans_lt ?_
    rw [← mul_pow, norm_pow]; exact pow_lt_one₀ (by positivity) h3 (n _)
  · rw [norm_pow, norm_mul, norm_pow, norm_pow, h4, one_pow, one_mul]; exact pow_lt_one₀ (by positivity) (pow_lt_one₀ (norm_nonneg _) h5 (n _)) (n _)
theorem fo_sum_eval_tr_pow (r0 : R0) (wt : WeightLemma) : ForAllNormedFields fun p K _ π => ∀ r (d : CubicLevelConstants K r) la x y (z : ℕ → ℤ → K) Γ Γ' (e k i t : ℕ) (b : ℤ) (a : Fin r → ℤ) (A : Fin r → K[X]) (B B' : K[X]) (κ : K) (C c τ θ : ℝ), d.IsPointFamily p x y (z 0) → HigherLevelCondition p z la →
    WeightZeroSubfieldCondition p π (fun t : Option (Fin r) × ℤ => sh (t.1.elim (z 0) (d.ga x y)) t.2) (d.E p π) → (∀ l, (fun _ => tr p 2 (d.ga x y l)) ∈ Γ ∧ ∀ i, sh (d.ga x y l) i ∈ Γ' ∧ ‖d.ga x y l i‖ ≤ τ) → (∀ i, ‖z 0 i‖ ≤ τ) → p ^ (e + 1) = t + 1 → 1 ≤ c → 1 ≤ τ → 0 < θ →
    (∀ μ, (IsPolynomialOfDegreeLE₂ (⊥ : Subring K) (fun l (_ : Unit) => ![d.ξ 1, d.η 1, d.ζ 1] l) 3 fun _ => μ) → μ ∈ d.E p π ∧ ‖μ‖ ≤ c) → 2 * B.natDegree ≤ t * p ^ k → 2 * B'.natDegree + 3 ≤ t * p ^ k →
    (∀ l, (A l).natDegree ≤ t * p ^ k ∧ (A l).coeff (t * p ^ k) = π ^ a l) → (∀ P ∈ Set.range A ∪ {B, B'}, ∀ j, P.coeff j ∈ d.E p π ∧ ‖P.coeff j‖ ≤ C ^ (t * p ^ k)) → κ ^ p ^ i = π ^ b →
    (la = π ∧ ‖κ‖ * (|C| * c) ^ t < 1) ∨ (la = π⁻¹ ∧ (τ ^ t) ^ p ^ (k + (e + 1) * 3) < θ) → IsNearTraceOfForm p z (p ^ (e + 1)) Γ Γ' (p ^ (k + (e + 1) * 3))
      (κ ^ p ^ (k + (e + 1) * 3) * (∑ l, (A l).eval (tr p 2 (d.ga x y l)) + B.eval (tr p 2 x) + B'.eval (tr p 2 x) * tr p 2 y) ^ p ^ ((e + 1) * 3)) θ := by
  intro p K _ _ _ _ _ π pp p2 π0 π1 r d la x y z Γ Γ' e k i t b a A B B' κ C c τ θ ⟨cy, _⟩ hi am hΓ hz ht c1 τ1 θ0 hA dB dB' dA co hκ H
  have := Fact.mk pp
  have hx := fun i => (cy.2.2.2.2.2 i).1
  have hy := fun i => (cy.2.2.2.2.2 i).2.1
  have hg : ∀ l i, d.ga x y l (i + p ^ 2) = d.ga x y l i := fun l i => by simp only [CubicLevelConstants.ga, hx, hy]
  obtain ⟨px, py⟩ := (r0 p K _ _ _ _ _ _ _ _ pp p2 cy).2 _ rfl
  obtain ⟨w1, w2⟩ := wt p K π pp p2 π0 π1 (Fin r) la z (d.ga x y) Γ Γ' _ d.c (e + 1) (k + (e + 1) * 3) (H.imp (·.1) (·.1)) am (fun l i => ⟨hg l i, ((hΓ l).2 i).1⟩) cy.1 cy.2.2.2.2.1 hi e.succ_ne_zero
  set G := GeneratorPowers p (p ^ (e + 1)) (Set.range (sh (z 0))) Γ Γ'
  set φ := iterateFrobenius K p ((e + 1) * 3)
  have P3 : p ^ ((e + 1) * 3) = (t + 1) ^ 3 := by rw [pow_mul, ht]
  have Pk : p ^ (k + (e + 1) * 3) = p ^ k * (t + 1) ^ 3 := by rw [pow_add, P3]
  have φd : ∀ u, φ u = u ^ (t + 1) ^ 3 := fun u => by rw [← P3]; rfl
  obtain ⟨Q, hQ⟩ := Nat.exists_eq_add_one_of_ne_zero (pow_ne_zero (k + (e + 1) * 3) pp.ne_zero)
  have hQ' := hQ.symm.trans Pk
  have o : 1 ∈ G := ⟨1, .inl rfl, .inl (by simp)⟩
  have cf : ∀ P ∈ Set.range A ∪ {B, B'}, ∀ j, φ (P.coeff j) ∈ d.E p π ∧ ‖φ (P.coeff j)‖ ≤ |C| ^ (t * p ^ k * (t + 1) ^ 3) := fun P m j => by
    rw [φd, norm_pow, pow_mul]; exact ⟨pow_mem (co P m j).1 _, pow_le_pow_left₀ (norm_nonneg _) ((co P m j).2.trans ((le_abs_self _).trans_eq (abs_pow ..))) _⟩
  have xy := fun i j => iterateFrobenius_tr_pow_mul_tr_pow_mem_cpR (E := d.E p π) o ht hQ' c1 τ1 hx hy px py hA (fun l => ⟨_, .inr ⟨l, rfl⟩, .inl (by rw [ht])⟩) hz (i := i) (j := j)
  set μ := κ ^ p ^ (k + (e + 1) * 3) with hμ
  have nμ : ‖μ‖ * (|C| ^ (t * p ^ k * (t + 1) ^ 3) * c ^ (t * p ^ k * (t + 1) ^ 3)) = (‖κ‖ * (|C| * c) ^ t) ^ (Q + 1) := by rw [hμ, norm_pow, Pk, hQ', ← mul_pow, mul_pow ‖κ‖, ← pow_mul, mul_assoc t]
  have L := mul_mem_boundedFiltration (const_mem_cpR (G := G) (pow_mem (mem_of_pow_prime_pow_mem am.1 i (hκ ▸ zpow_mem am.2.1 b)) _ : μ ∈ _) le_rfl) (add_mem (add_mem (sum_mem (t := univ) fun l _ => eval_mul_mem_boundedFiltration φ ((A l).erase (t * p ^ k)) (tr p 2 (d.ga x y l)) 1
    (fun j => by rw [coeff_erase]; split_ifs; exacts [by simp, cf _ (.inl ⟨l, rfl⟩) j]) fun j m => iterateFrobenius_tr_pow_mem_cpR o ht hQ' c1 τ1 (hg l) ⟨1, .inl rfl, .inr (.inl ⟨_, (hΓ l).1, by simp [ht]⟩)⟩
      (fun i => ⟨1, .inl rfl, .inr (.inr ⟨_, ((hΓ l).2 i).1, by rw [pow_succ, Nat.mul_div_cancel _ pp.pos]⟩)⟩) (fun i => ((hΓ l).2 i).2) (by
        rw [coeff_erase] at m; split_ifs at m with u; exacts [absurd rfl m, ((le_natDegree_of_ne_zero m).trans (dA l).1).lt_of_ne u]))
    (eval_mul_mem_boundedFiltration φ B _ _ (cf _ (.inr (.inl rfl))) fun j m => xy j 0 (by have := le_natDegree_of_ne_zero m; omega))) (eval_mul_mem_boundedFiltration φ B' _ _ (cf _ (.inr (.inr rfl))) fun j m => xy j 1 (by have := le_natDegree_of_ne_zero m; omega)))
  obtain ⟨n, ν, β, s, u⟩ := exists_sum_smul_of_mem_cpR L
  have τe : 1 * τ ^ (t * p ^ k * (t + 1) ^ 3) = (τ ^ t) ^ p ^ (k + (e + 1) * 3) := by rw [one_mul, ← pow_mul, Pk, mul_assoc]
  have lt : ‖κ‖ * (|C| * c) ^ t < 1 → (‖κ‖ * (|C| * c) ^ t) ^ (Q + 1) < 1 := fun v => pow_lt_one₀ (by positivity) v Q.succ_ne_zero
  have F := w2 (μ * φ (∑ l, ((A l).erase (t * p ^ k)).eval (tr p 2 (d.ga x y l)) + B.eval (tr p 2 x) + B'.eval (tr p 2 x) * tr p 2 y)) n _ ν β θ _ (by omega) (.trans (by ext; simp [hμ]) s) θ0 (fun t => (u t).1)
    (H.imp (And.imp_right fun v t => (u t).2.trans_lt (nμ ▸ lt v)) (And.imp_right fun v => τe ▸ v))
  have F' : ∀ l, IsNearTraceOfForm p z (p ^ (e + 1)) Γ Γ' (p ^ (k + (e + 1) * 3)) (μ * φ (π ^ a l) * tr p 2 (d.ga x y l) ^ ((p ^ (e + 1) - 1) * p ^ (k + (e + 1) * 3))) θ := fun l => by
    have v : (μ * φ (π ^ a l)) ^ p ^ i = π ^ (b * (p ^ (k + (e + 1) * 3) : ℕ) + a l * ((t + 1) ^ 3 * p ^ i : ℕ)) := by
      rw [φd, mul_pow, hμ, pow_right_comm κ, hκ, ← pow_mul, zpow_add₀ π0, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
    have z0 : ∀ m, (μ * φ (π ^ a l)) ^ p ^ i = la ^ m → IsNearTraceOfForm p z (p ^ (e + 1)) Γ Γ' (p ^ (k + (e + 1) * 3)) (μ * φ (π ^ a l) * tr p 2 (d.ga x y l) ^ ((p ^ (e + 1) - 1) * p ^ (k + (e + 1) * 3))) θ :=
      fun m v => (w1 _ _ i m (hΓ l).1 v).mono fun _ v => v.mono fun J ⟨Ψ, f, g⟩ => ⟨Ψ, f, g.trans (pow_le_pow_left₀ le_rfl θ0.le _)⟩
    rcases H with ⟨rfl, H⟩ | ⟨rfl, H⟩ <;> rcases pow_eq_pow_or_inv_pow_of_zpow π0 π1 (pow_ne_zero i pp.ne_zero) v with ⟨f, m, g⟩ | ⟨f, m, g⟩
    · exact z0 m g
    · refine absurd (f.trans_le ?_) (lt H).not_gt
      rw [← nμ, ← (dA l).2]
      exact norm_mul_le_of_le le_rfl ((cf _ (.inl ⟨l, rfl⟩) _).2.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ c1)))
    · refine fo_of_norm_le ((norm_mul_le_of_le f ((norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by linarith) fun _ _ => ((hΓ l).2 _).2) _))).trans ?_)
      rw [one_mul, ht, Nat.add_sub_cancel, pow_mul]; exact H.le
    · exact z0 m g
  convert fo_add₂ F (sum_induction (s := univ) _ (IsNearTraceOfForm p z _ Γ Γ' _ · θ) (fun _ _ => fo_add₂) (fo_of_norm_le (by simpa using θ0.le)) fun l _ => F' l) using 1
  rw [P3, ← φd, ht, Nat.add_sub_cancel, Pk]
  simp only [← mul_assoc t, pow_mul _ (t * p ^ k), ← φd, mul_assoc μ, ← mul_sum, ← mul_add, ← map_mul, ← map_sum, ← map_add]
  congr 2
  rw [add_right_comm _ _ (∑ _, _), add_right_comm _ (B.eval _) (∑ _, _), ← sum_add_distrib]
  congr 2
  exact sum_congr rfl fun l _ => by conv_lhs => rw [← monomial_add_erase (A l) (t * p ^ k), eval_add, eval_monomial, (dA l).2, add_comm]
set_option maxHeartbeats 800000 in
theorem markedExtensions_of_orbifoldSurfaceGroup (r0 : R0) (ae : SmallConstantsWeightZero) (hs : ShapeLemma) (pr : TranslateNearOrigin) (ar : ArithmeticLemma) (wt : WeightLemma) : LeadInCharP := by
  intro p K _ _ _ _ _ π pp p2 π0 π1 r d la α δ C₁ hla ok ⟨x₀, y₀, z₀, pt₀, ne₀⟩ nπ dt hU ρ₀ m pm
  classical
  have := Fact.mk pp
  have p1 : (1 : ℝ) < p := by exact_mod_cast pp.one_lt
  have p0 : (0 : ℝ) < p := by linarith
  obtain ⟨cl, am₀⟩ := ae p K π pp p2 π0 π1 r d _ _ _ ok pt₀ ne₀
  obtain ⟨R₀, hs⟩ := hs p K π pp p2 π0 π1 _ d.f₀ r d.u₀ d.w₀ d.b₀ am₀.1 am₀.2.1 cl ok.2.1 fun l => (ok.2.2 l).2.2.2.2
  have mem : ∀ {A : Set K} {a}, a ∈ A → a ∈ AuxiliarySubfieldHull p A := fun h => Subfield.mem_sInf.2 fun _ e => e.1 h
  obtain ⟨c, c1, hA⟩ := exists_bound_cubic_polynomial_values (E := d.E p π) ![d.ξ 1, d.η 1, d.ζ 1] fun l => by
    fin_cases l
    exacts [neg_mem_iff.1 (show -d.ξ 1 ∈ _ from pt₀.1.2.1 ▸ mem (by simp)), mem (by simp), mem (by simp)]
  obtain ⟨u₁, hu⟩ := Infinite.exists_notMem_finset ((range (p ^ 2)).image d.ξ)
  obtain ⟨R, ⟨q1, q2⟩, q3, q4⟩ := (((eventually_all.2 fun l => pr p K π pp p2 π0 π1 d.f d.ξ d.η d.ζ d.c (d.u l) (d.w l) (d.b l) C₁ (ok.2.2 l).2.2.2.1).and
    (pr p K π pp p2 π0 π1 d.f d.ξ d.η d.ζ d.c u₁ 0 0 C₁ fun j _ h e => hu (mem_image.2 ⟨j, mem_range.2 h, e.symm⟩))).and (((eventually_norm_div_sq_mul_eq_one_of_on d.f).and (eventually_norm_div_sq_mul_eq_one_of_on d.f₀)).and (eventually_ge_atTop R₀))).exists
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((tendsto_rpow_atTop_of_base_gt_one _ p1).eventually_gt_atTop R)
  obtain ⟨ρ₁, h₁⟩ := exists_rat_gt (max T (max ρ₀ 0))
  simp only [max_lt_iff, Rat.cast_lt, Rat.cast_pos] at h₁
  have big : ∀ ρ : ℚ, ρ₁ < ρ → R < (p : ℝ) ^ (2 * ρ : ℝ) := fun ρ h => hT _ (by have : (ρ₁ : ℝ) < ρ := Rat.cast_lt.2 h; have : (0 : ℝ) < ρ₁ := Rat.cast_pos.2 h₁.2.2; linarith)
  have nS : ∀ (x y : K) (ρ : ℝ), ‖x / y‖ ^ 2 * ‖x‖ = 1 → ‖x‖ = (p : ℝ) ^ (2 * ρ) → ‖x / y‖ = (p : ℝ) ^ (-ρ) := fun x y ρ h e => (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (by
    rw [eq_inv_of_mul_eq_one_left h, e, ← Real.rpow_neg p0.le, ← Real.rpow_mul_natCast p0.le]; congr 1; push_cast; ring)
  have α0 : α ≠ 0 := by rintro rfl; simp [nπ] at π1
  choose C₀ m₀ hm hs using hs
  obtain ⟨γ, hγ⟩ := pow_unbounded_of_one_lt (|C₀ (p ^ (2 * (ρ₁ + 1 : ℚ) : ℝ))| * c) p1
  filter_upwards [dt.eventually_gt_atTop ((r + 3) * (ρ₁ + 1) + γ)] with s sb
  have r0' : (0 : ℚ) ≤ r := r.cast_nonneg
  have γ0 : (0 : ℚ) ≤ γ := γ.cast_nonneg
  obtain ⟨hi, i1, i2⟩ : ∃ hi ≤ δ s, (la = π ∧ hi = ρ₁ + 1) ∨ (la = π⁻¹ ∧ hi = δ s) := hla.elim (fun h => ⟨_, by nlinarith, .inl ⟨h, rfl⟩⟩) fun h => ⟨_, le_rfl, .inr ⟨h, rfl⟩⟩
  have g0 : α.num.natAbs * α.den * (δ s).den ≠ 0 := by simp [α0]
  refine (frequently_pow_modEq_one (M := m * (m₀ (p ^ (2 * hi : ℝ)) * ordCompl[p] (α.num.natAbs * α.den * (δ s).den))) pp (by simp only [pp.dvd_mul, not_or]; exact ⟨pm, hm _, Nat.not_dvd_ordCompl pp g0⟩)).mono ?_
  rintro e ⟨e0, em⟩ _ N rfl hN
  obtain ⟨k, D, a, A, B, B', hD, dB, dB', dA, co, sh'⟩ := hs _ e e0 ((em.of_mul_left _).of_mul_right _)
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_one_of_ne_zero (pow_ne_zero e pp.ne_zero)
  have t0 : t ≠ 0 := by have := Nat.one_lt_pow e0 pp.one_lt; omega
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero e0
  have h2 : 2 * p ^ (e + 1) - 1 = 2 * t + 1 := by omega
  have h1 : p ^ (e + 1) - 1 = t := by omega
  rw [h1] at hD hN
  rw [ht] at hN
  subst hD
  have Nm : ∀ M, M ∣ t → N ≡ 1 [MOD M] := fun M h => ((Nat.modEq_iff_dvd' (by omega)).2 (by rw [show N - 1 = t * (r + 2) by rw [hN, mul_add, mul_add]; omega]; exact h.mul_right _)).symm
  have dv := h1 ▸ (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ pp.pos)).1 em.symm
  have t1 : (1 : ℚ) ≤ t := by exact_mod_cast Nat.pos_of_ne_zero t0
  have Nq : (N : ℚ) = t + 1 + t * (r + 1) := by exact_mod_cast hN
  obtain ⟨lo, l1, l2, l3⟩ : ∃ lo < hi, ρ₁ ≤ lo ∧ (hi = δ s → t * δ s ≤ (t + 1) * lo) := by
    by_cases h : hi = δ s
    · exact ⟨t * δ s / (t + 1), by rw [div_lt_iff₀ (by linarith)]; nlinarith, by rw [le_div_iff₀ (by linarith)]; nlinarith [mul_nonneg r0' h₁.2.2.le], fun _ => by rw [mul_div_cancel₀ _ (by linarith)]⟩
    · exact ⟨ρ₁, by have := (i2.resolve_right fun o => h o.2).2; linarith, le_rfl, fun o => absurd o h⟩
  obtain ⟨b, i, ρ, b1, b2, b3, -, b4⟩ := ar p N α (t * δ s) lo hi pp l1 (by omega) (fun l lp ln lN h => lp.not_dvd_one (((Nm l (((Nat.dvd_ordCompl_of_dvd_not_dvd
    (h.trans (Nat.mul_dvd_mul_left _ (by simpa using Rat.mul_den_dvd t (δ s)))) fun o => ln ((Nat.prime_dvd_prime_iff_eq pp lp).1 o).symm).mul_left _ |>.mul_left _).trans dv)).dvd_iff dvd_rfl).1 lN)) α0
  refine ⟨ρ, by linarith, by linarith, Nm m ((dvd_mul_right _ _).trans dv), b4, fun x y z pt hi' nX => ?_⟩
  have RX : R < ‖tr p 2 x‖ := nX ▸ big ρ (by linarith)
  have lt : ∀ {u v : ℚ}, u < v → (p : ℝ) ^ (2 * u : ℝ) < p ^ (2 * v : ℝ) := fun h => Real.rpow_lt_rpow_of_exponent_lt p1 (by have := (Rat.cast_lt (K := ℝ)).2 h; linarith)
  have sq : ∀ v : K, ‖v‖ ^ 2 ≤ ‖tr p 2 x‖ → ‖v‖ ≤ (p : ℝ) ^ (ρ : ℝ) := fun v h => (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (by
    rwa [← Real.rpow_mul_natCast p0.le, mul_comm, Nat.cast_ofNat, ← nX])
  obtain ⟨κ, hκ⟩ := IsAlgClosed.exists_pow_nat_eq (π ^ b) (pow_pos pp.pos i)
  have n1 := nS _ _ _ (q3.2 _ _ pt.2.1 RX) nX
  have n2 : ‖-d.W s / d.U s‖ = (p : ℝ) ^ (δ s : ℝ) := by
    rw [neg_div, norm_neg, ← inv_div, norm_inv, nS _ _ _ (q3.1 _ _ (hU s).1 ((hU s).2.1 ▸ big _ (by linarith))) (hU s).2.1, Real.rpow_neg p0.le, inv_inv]
  have b3' : (N : ℝ) * ρ = t * δ s - b * α / p ^ i := by exact_mod_cast b3
  have n3 : ‖κ‖ = (p : ℝ) ^ ((N : ℝ) * ρ - t * δ s) := (pow_left_inj₀ (norm_nonneg _) (by positivity) (pow_ne_zero i pp.ne_zero)).1 (by
    rw [← norm_pow, hκ, norm_zpow, nπ, ← Real.rpow_mul_intCast p0.le, ← Real.rpow_mul_natCast p0.le, b3']; congr 1; push_cast; field_simp; ring)
  have S0 : tr p 2 x / tr p 2 y ≠ 0 := norm_pos_iff.1 (by rw [n1]; positivity)
  set S := tr p 2 x / tr p 2 y with hS
  set V := -d.W s / d.U s
  have n4 : ‖V ^ t * S ^ (2 * t + 1)‖ = (p : ℝ) ^ ((δ s : ℝ) * t + -ρ * (2 * t + 1 : ℕ)) := by rw [norm_mul, norm_pow, norm_pow, n1, n2, Real.rpow_add p0, Real.rpow_mul_natCast p0.le, Real.rpow_mul_natCast p0.le]
  have n5 : ‖κ * V ^ t * S ^ N‖ = 1 := by
    rw [norm_mul, norm_mul, norm_pow, norm_pow, n1, n2, n3, ← Real.rpow_mul_natCast p0.le, ← Real.rpow_mul_natCast p0.le, ← Real.rpow_add p0, ← Real.rpow_add p0, ← Real.rpow_zero p]; congr 1; ring
  have ex : ∀ v : ℝ, v * ‖V ^ t * S ^ (2 * t + 1)‖ ^ p ^ (k + (e + 1) * 3) < 1 → ∃ θ > v, θ * ‖V ^ t * S ^ (2 * t + 1)‖ ^ p ^ (k + (e + 1) * 3) < 1 := fun v h =>
    ((((continuous_mul_const _).tendsto v).eventually_lt_const h).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi v)) |>.and self_mem_nhdsWithin).exists.imp fun _ => And.symm
  obtain ⟨θ, θ0, θ1, H⟩ : ∃ θ > 0, θ * ‖V ^ t * S ^ (2 * t + 1)‖ ^ p ^ (k + (e + 1) * 3) < 1 ∧ ((la = π ∧ ‖κ‖ * (|C₀ (p ^ (2 * hi : ℝ))| * c) ^ t < 1) ∨ (la = π⁻¹ ∧ (((p : ℝ) ^ (ρ : ℝ)) ^ t) ^ p ^ (k + (e + 1) * 3) < θ)) := by
    rcases i2 with ⟨h, rfl⟩ | ⟨h, h'⟩
    · obtain ⟨θ, u, v⟩ := ex 0 (by simp)
      refine ⟨θ, u, v, .inl ⟨h, (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hγ.le t) (norm_nonneg _)).trans_lt ?_⟩⟩
      rw [n3, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_add p0]
      refine Real.rpow_lt_one_of_one_lt_of_neg p1 ?_
      have : (N : ℚ) * ρ - t * δ s + γ * t < 0 := by
        rw [Nq]; nlinarith [mul_lt_mul_of_pos_left sb (show (0 : ℚ) < t by linarith), mul_lt_mul_of_pos_left b2 (show (0 : ℚ) < t * (r + 3) by positivity), mul_nonneg (sub_nonneg.2 t1) (show 0 ≤ ρ by linarith)]
      exact_mod_cast this
    · obtain ⟨θ, u, v⟩ := ex ((((p : ℝ) ^ (ρ : ℝ)) ^ t) ^ p ^ (k + (e + 1) * 3)) (by
        rw [← mul_pow, n4, ← Real.rpow_mul_natCast p0.le, ← Real.rpow_add p0]
        refine pow_lt_one₀ (by positivity) (Real.rpow_lt_one_of_one_lt_of_neg p1 ?_) (pow_ne_zero _ pp.ne_zero)
        have : ρ * t + (δ s * t + -ρ * (2 * t + 1)) < 0 := by nlinarith [l3 h']
        exact_mod_cast this)
      exact ⟨θ, lt_trans (by positivity) u, v, .inr ⟨h, u⟩⟩
  obtain ⟨j, F⟩ := (fo_sum_eval_tr_pow r0 wt p K π pp p2 π0 π1 r d la x y z (insert (fun i => ph (x i) (y i) (d.U s) (d.W s) + d.B s) (Set.range fun l _ => tr p 2 (d.ga x y l))) (Set.range fun t : Fin r × ℤ => sh (d.ga x y t.1) t.2)
    e k i t b a A B B' κ _ c _ θ pt hi' (ae p K π pp p2 π0 π1 r d _ _ _ ok pt fun l i => ((q1 l _ _ _ pt.1 RX).1 i).1).2 (fun l => ⟨.inr ⟨l, rfl⟩, fun i => ⟨⟨(l, i), rfl⟩, sq _ ((q1 l _ _ _ pt.1 RX).1 i).2.2⟩⟩)
    (fun i => sq _ ((q2 _ _ _ pt.1 RX).1 i).2.1) ht c1 (Real.one_le_rpow p1.le (Rat.cast_nonneg.2 (by linarith))) θ0 hA dB dB' dA co hκ H).exists
  obtain ⟨J, Ψ, f, g⟩ := F.exists
  obtain ⟨_, w⟩ := hi'
  obtain ⟨⟨a', w⟩, -⟩ := w j
  set Γ := fun i => ph (x i) (y i) (d.U s) (d.W s) + d.B s
  refine ⟨j, k + (e + 1) * 3 + J, κ * V ^ t, Subfield.mem_sInf.2 fun E h => mul_mem (mem_of_pow_prime_pow_mem h.2 i (hκ ▸ zpow_mem (h.1 (by simp)) b)) (pow_mem (by
    rw [show V = -(d.U s / d.W s)⁻¹ by rw [inv_div, ← neg_div]]; exact neg_mem (inv_mem (h.1 (by simp)))) _), (Γ ^ t * z j) ^ p ^ (k + (e + 1) * 3 + J) + Ψ,
    add_mem (pow_mem_sy (by exact ⟨z j, .inr ⟨0, by ext; simp [sh]⟩, .inr (.inl ⟨Γ, .inl rfl, by rw [h1]⟩)⟩) _) (by rwa [pow_add p _ J]), ?_⟩
  rintro _ rfl
  have e1 : tr p (j + 2) ((Γ ^ t * z j) ^ p ^ (k + (e + 1) * 3 + J) + Ψ) = tr p 2 (fun i => Γ i ^ t * (z 0 i + a')) ^ p ^ (k + (e + 1) * 3 + J) + tr p (j + 2) Ψ := by
    have := sum_range_mul_periodic_mul (q := p ^ 2) (γ := Γ ^ t) (z j) (fun i => by simp [Γ, (pt.1.2.2.2.2.2 i).1, (pt.1.2.2.2.2.2 i).2.1]) (p ^ j)
    simp only [Nat.cast_pow, (w _).2, Pi.pow_apply, ← pow_add, add_comm 2] at this
    simp only [tr, Pi.add_apply, sum_add_distrib, Pi.pow_apply, Pi.mul_apply, ← sum_pow_char_pow, this]
  rw [h1, h2, e1]
  refine ⟨n5, norm_mul_pow_sub_one_add_pow_lt_one (j := (e + 1) * 3) (by rw [← mul_assoc]; exact (q2 _ _ _ pt.1 RX).2 _ _ _ a' t (hU s).1 (by rw [nX, (hU s).2.1]; exact lt (by linarith)) (hU s).2.2 t0) g θ0.le θ1 n5
    (sh' _ _ pt.2.1 (q4.trans_lt RX) (nX ▸ lt b2)) ?_⟩
  simp only [← pt.2.2]
  rw [← inv_div (tr p 2 x), ← hS, show N = 2 * t + 1 + t * r by rw [hN]; ring, pow_add S _ (t * r), pow_add p k]
  generalize p ^ k = u, p ^ ((e + 1) * 3) = v, S ^ (2 * t + 1) = Z
  simp only [mul_pow, inv_pow, ← pow_mul, show t * u * r * v = t * r * (u * v) by ring]
  field_simp
end ProPGrothendieck.CurveTowers.U
