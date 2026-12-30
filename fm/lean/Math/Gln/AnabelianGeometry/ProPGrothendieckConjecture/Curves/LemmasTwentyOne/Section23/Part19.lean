import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part06

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open Polynomial IntermediateField Finset
variable {k F : Type} [Field k] [Field F] [Algebra k F] {V : ValuationSubring F}
def hasValueAtPlace₃ (V : ValuationSubring F) (a : F) (c : k) : Prop := V.valuation (a - algebraMap k F c) < 1
section
variable (h : ∀ c, algebraMap k F c ∈ V) {a b x y : F} {c c' : k}
include h
theorem w3_one (c0 : c ≠ 0) : V.valuation (algebraMap k F c) = 1 := le_antisymm ((V.valuation_le_one_iff _).2 (h c)) (not_lt.1 fun l =>
  (V.mem_nonunits_iff_or.1 (V.mem_nonunits_iff.2 l)).elim ((_root_.map_ne_zero _).2 c0) (· (map_inv₀ (algebraMap k F) c ▸ h _)))
theorem w3_mem (r : hasValueAtPlace₃ V a c) : a ∈ V := by simpa using add_mem ((V.valuation_le_one_iff _).1 r.le) (h c)
theorem hasValueAtPlace_unique (r : hasValueAtPlace₃ V a c) (s : hasValueAtPlace₃ V a c') : c = c' := by_contra fun n => by
  have := V.valuation.map_sub_lt s r
  rw [sub_sub_sub_cancel_left, ← map_sub, w3_one h (sub_ne_zero.2 n)] at this
  exact this.false
omit h in
theorem w3_lt (m : a ∈ V) (l : V.valuation b < 1) : V.valuation (a * b) < 1 := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 m)) l
omit h in
theorem w3_c (c : k) : hasValueAtPlace₃ V (algebraMap k F c) c := by simp [hasValueAtPlace₃]
omit h in
theorem w3_add (r : hasValueAtPlace₃ V a c) (s : hasValueAtPlace₃ V b c') : hasValueAtPlace₃ V (a + b) (c + c') := by
  rw [hasValueAtPlace₃, map_add, add_sub_add_comm]
  exact V.valuation.map_add_lt r s
theorem w3_mul (r : hasValueAtPlace₃ V a c) (s : hasValueAtPlace₃ V b c') : hasValueAtPlace₃ V (a * b) (c * c') := by
  rw [hasValueAtPlace₃, map_mul, show a * b - algebraMap k F c * algebraMap k F c' = a * (b - algebraMap k F c') + algebraMap k F c' * (a - algebraMap k F c) by ring]
  exact V.valuation.map_add_lt (w3_lt (w3_mem h r) s) (w3_lt (h _) r)
theorem w3_prod {I : Type} (s : Finset I) {z : I → F} {t : I → k} (r : ∀ i ∈ s, hasValueAtPlace₃ V (z i) (t i)) : hasValueAtPlace₃ V (∏ i ∈ s, z i) (∏ i ∈ s, t i) := by
  induction s using cons_induction with
  | empty => simp [hasValueAtPlace₃]
  | cons i s n ih =>
    rw [prod_cons, prod_cons]
    exact w3_mul h (r i (mem_cons_self ..)) (ih fun j m => r j (mem_cons_of_mem m))
theorem w3_ev (r : hasValueAtPlace₃ V x c) (A : k[X]) : hasValueAtPlace₃ V (aeval x A) (A.eval c) := by
  induction A using Polynomial.induction_on with
  | C a => simpa using w3_c a
  | add A B a b => simpa using w3_add a b
  | monomial n a b => simpa [pow_succ, mul_assoc] using w3_mul h b r
omit h in
theorem w3_lead (n : x ∉ V) (m : x * a - algebraMap k F c * x ∈ V) : hasValueAtPlace₃ V a c := by
  have x0 : x ≠ 0 := fun o => n (o ▸ zero_mem V)
  rw [hasValueAtPlace₃, show a - algebraMap k F c = (x * a - algebraMap k F c * x) * x⁻¹ by field_simp]
  exact w3_lt m (V.mem_nonunits_iff.1 (V.mem_nonunits_iff_or.2 (.inr (by rwa [inv_inv]))))
variable (n : 1 < V.valuation x)
include n
theorem w3_deg {A : k[X]} (A0 : A ≠ 0) : V.valuation (aeval x A) = V.valuation x ^ A.natDegree := by
  have e : V.valuation (A.coeff A.natDegree • x ^ A.natDegree) = V.valuation x ^ A.natDegree := by rw [Algebra.smul_def, map_mul, w3_one h (c := A.coeff A.natDegree) (leadingCoeff_ne_zero.2 A0), one_mul, map_pow]
  rw [aeval_eq_sum_range, sum_range_succ, V.valuation.map_add_eq_of_lt_right, e]
  rw [e]
  refine V.valuation.map_sum_lt (pow_ne_zero _ (zero_lt_one.trans n).ne') fun i m => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (h _))) (pow_lt_pow_right₀ n (mem_range.1 m))
theorem w3_ne {A : k[X]} (A0 : A ≠ 0) : aeval x A ≠ 0 := V.valuation.ne_zero_iff.1 (w3_deg h n A0 ▸ pow_ne_zero _ (zero_lt_one.trans n).ne')
theorem w3_der (A : k[X]) : V.valuation (aeval x (derivative A)) * V.valuation x ≤ V.valuation (aeval x A) := by
  by_cases o : derivative A = 0
  · simp [o]
  have d : A.natDegree ≠ 0 := fun z => o (by rw [eq_C_of_natDegree_eq_zero z, derivative_C])
  rw [w3_deg h n o, w3_deg h n (A := A) fun z => o (by simp [z]), ← pow_succ]
  exact pow_le_pow_right₀ n.le (natDegree_derivative_lt d)
variable {f : k[X]} (f3 : f.natDegree = 3) (e : y ^ 2 = aeval x f)
include f3 e
theorem w3_y : V.valuation y ^ 2 = V.valuation x ^ 3 := by rw [← map_pow, e, w3_deg h n (fun z => by simp [z] at f3), f3]
theorem w3_max (A B : k[X]) : V.valuation (aeval x A) ≤ V.valuation (aeval x A + aeval x B * y) ∧ V.valuation (aeval x B * y) ≤ V.valuation (aeval x A + aeval x B * y) := by
  by_cases a : A = 0
  · simp [a]
  by_cases b : B = 0
  · simp [b]
  rw [V.valuation.map_add_of_distinct_val fun o => ?_]
  · exact ⟨le_max_left .., le_max_right ..⟩
  have := congrArg (· ^ 2) o
  simp only [map_mul, mul_pow, w3_deg h n a, w3_deg h n b, w3_y h n f3 e, ← pow_mul, ← pow_add] at this
  have := (pow_right_strictMono₀ n).injective this
  omega
theorem w3_fr (m : a ∈ adjoin k {x, y}) : ∃ g A B : k[X], g ≠ 0 ∧ aeval x g * a = aeval x A + aeval x B * y := by
  induction m using adjoin_induction with
  | mem z o =>
    rcases o with rfl | rfl
    exacts [⟨1, X, 0, one_ne_zero, by simp⟩, ⟨1, 0, 1, one_ne_zero, by simp⟩]
  | algebraMap c => exact ⟨1, C c, 0, one_ne_zero, by simp⟩
  | add a b _ _ r s =>
    obtain ⟨g, A, B, g0, r⟩ := r
    obtain ⟨g', A', B', g1, s⟩ := s
    exact ⟨g * g', g' * A + g * A', g' * B + g * B', mul_ne_zero g0 g1, by simp only [map_mul, map_add]; linear_combination aeval x g' * r + aeval x g * s⟩
  | mul a b _ _ r s =>
    obtain ⟨g, A, B, g0, r⟩ := r
    obtain ⟨g', A', B', g1, s⟩ := s
    exact ⟨g * g', A * A' + B * B' * f, A * B' + B * A', mul_ne_zero g0 g1, by simp only [map_mul, map_add, ← e]; linear_combination (aeval x g' * b) * r + (aeval x A + aeval x B * y) * s⟩
  | inv a _ r =>
    obtain ⟨g, A, B, g0, r⟩ := r
    by_cases a0 : a = 0
    · exact ⟨1, 0, 0, one_ne_zero, by simp [a0]⟩
    have q : aeval x (A * A - B * B * f) = aeval x g * a * (aeval x A + aeval x (-B) * y) := by simp only [map_mul, map_sub, map_neg, ← e, r]; ring
    refine ⟨A * A - B * B * f, g * A, g * -B, fun z => ?_, by rw [q, map_mul, map_mul]; field_simp⟩
    have r0 := mul_ne_zero (w3_ne h n g0) a0
    have := w3_max h n f3 e A (-B)
    rw [(mul_eq_zero.1 (q.symm.trans (by rw [z, map_zero]))).resolve_left r0, map_zero, le_zero_iff, le_zero_iff, V.valuation.zero_iff, V.valuation.zero_iff, map_neg, neg_mul, neg_eq_zero] at this
    exact r0 (by rw [r, this.1, this.2, add_zero])
variable [IsAlgClosed k] [CharZero k] (sep : ∀ u, f.eval u = 0 → (derivative f).eval u ≠ 0) (m : a ∈ adjoin k {x, y})
  (P : ∀ u w, w ^ 2 = f.eval u → ∃ W : ValuationSubring F, (∀ c, algebraMap k F c ∈ W) ∧ a ∈ W ∧ hasValueAtPlace₃ W x u ∧ hasValueAtPlace₃ W y w)
include sep m P
theorem w3_pol : ∃ A B : k[X], a = aeval x A + aeval x B * y := by
  obtain ⟨g, A, B, g0, r⟩ := w3_fr h n f3 e m
  induction hd : g.natDegree generalizing g A B with
  | zero =>
    rw [eq_C_of_natDegree_eq_zero hd] at g0 r
    have := w3_ne h n g0
    rw [aeval_C] at this r
    exact ⟨C (g.coeff 0)⁻¹ * A, C (g.coeff 0)⁻¹ * B, by rw [map_mul, map_mul, aeval_C, map_inv₀, mul_assoc, ← mul_add, ← r, inv_mul_cancel_left₀ this]⟩
  | succ d ih =>
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_root g (natDegree_pos_iff_degree_pos.1 (by omega)).ne'
    obtain ⟨g, rfl⟩ := dvd_iff_isRoot.2 hu
    have x0 := w3_ne h n (X_sub_C_ne_zero u)
    have z : ∀ {W : ValuationSubring F} {s}, s ∈ W → hasValueAtPlace₃ W x u → hasValueAtPlace₃ W (aeval x (X - C u) * s) (0 : k) := fun o q => by simpa [hasValueAtPlace₃, mul_comm] using w3_lt o q
    have k1 : ∀ w, w ^ 2 = f.eval u → A.eval u + B.eval u * w = 0 := fun w o =>
      let ⟨W, c, s, p, q⟩ := P u w o
      hasValueAtPlace_unique c (w3_add (w3_ev c p A) (w3_mul c (w3_ev c p B) q)) (by rw [← r, map_mul, mul_assoc]; exact z (mul_mem (w3_mem c (w3_ev c p g)) s) p)
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (f.eval u) two_pos
    have a1 := k1 w hw
    have a2 := k1 (-w) (by rwa [neg_sq])
    obtain ⟨A, rfl⟩ := dvd_iff_isRoot.2 (show A.eval u = 0 by linear_combination (a1 + a2) / 2)
    obtain ⟨B, rfl⟩ := dvd_iff_isRoot.2 (show B.eval u = 0 from by_contra fun b => by
      obtain rfl : w = 0 := by simpa [b] using a1
      have f0 : f.eval u = 0 := by simpa using hw.symm
      obtain ⟨W, c, s, p, -⟩ := P u 0 hw
      obtain ⟨l, rfl⟩ := dvd_iff_isRoot.2 f0
      have : aeval x (B * B * l) = aeval x (X - C u) * (aeval x g * a - aeval x A) ^ 2 := mul_left_cancel₀ x0 (by
        simp only [map_mul] at r e ⊢
        linear_combination -(aeval x B) ^ 2 * e - (aeval x B * y + aeval x (X - C u) * (aeval x g * a - aeval x A)) * r)
      have := hasValueAtPlace_unique c (w3_ev c p _) (this ▸ z (pow_mem (sub_mem (mul_mem (w3_mem c (w3_ev c p g)) s) (w3_mem c (w3_ev c p A))) 2) p)
      exact sep u f0 (by simpa [b] using this))
    have g1 := right_ne_zero_of_mul g0
    refine ih g A B g1 (mul_left_cancel₀ x0 (by simp only [map_mul] at r; linear_combination r)) ?_
    rw [natDegree_mul (X_sub_C_ne_zero u) g1, natDegree_X_sub_C] at hd
    omega
theorem w3_lin (D : Derivation k F F) (dx : D x = 2 * y) (l : V.valuation a ≤ V.valuation x ∨ V.valuation a ^ 3 ≤ V.valuation (D a) ^ 2) : ∃ α β : k, a = algebraMap k F α + algebraMap k F β * x := by
  obtain ⟨A, B, rfl⟩ := w3_pol h n f3 e sep m P
  obtain ⟨m1, m2⟩ := w3_max h n f3 e A B
  have vy := w3_y h n f3 e
  have x0 := zero_lt_one.trans n
  have v2 : V.valuation 2 = 1 := by simpa only [map_ofNat] using w3_one h (c := 2) two_ne_zero
  have y0 : 2 * y ≠ 0 := V.valuation.ne_zero_iff.1 (by rw [map_mul, v2, one_mul]; exact fun o => pow_ne_zero 3 x0.ne' (by rw [← vy, o, zero_pow two_ne_zero]))
  have dy : D y = aeval x (derivative f) := mul_left_cancel₀ y0 (by
    have := congrArg D e
    rw [D.map_aeval, dx, sq, D.leibniz] at this
    simp only [smul_eq_mul] at this
    linear_combination this)
  replace l := l.elim id fun l => by
    have : V.valuation (D (aeval x A + aeval x B * y) * x) ≤ V.valuation (aeval x A + aeval x B * y) * V.valuation y := by
      rw [map_add D, D.leibniz, D.map_aeval, D.map_aeval, dx, dy, add_mul, add_mul]
      refine V.valuation.map_add_le ?_ (V.valuation.map_add_le ?_ ?_) <;> simp only [smul_eq_mul, map_mul, v2, one_mul] at m2 ⊢
      · rw [mul_right_comm]
        exact mul_le_mul_left ((w3_der h n A).trans m1) _
      · refine le_trans ?_ (mul_le_mul_left m2 _)
        rw [mul_assoc, mul_assoc, ← sq, ← map_pow, e]
        exact mul_le_mul_right (w3_der h n f) _
      · refine le_trans ?_ (mul_le_mul_left m2 _)
        rw [mul_assoc, mul_comm, mul_right_comm _ _ (V.valuation x)]
        exact mul_le_mul_left (mul_le_mul_left (w3_der h n B) _) _
    have := pow_le_pow_left' this 2
    rw [map_mul, mul_pow, mul_pow, vy] at this
    replace this := (mul_le_mul_left l _).trans this
    refine not_lt.1 fun o => this.not_gt ?_
    rw [pow_succ _ 2, pow_succ _ 2, mul_right_comm, mul_assoc]
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left o (pow_pos x0 2)) (pow_pos (x0.trans o) 2)
  obtain rfl : B = 0 := by_contra fun b => by
    have := pow_le_pow_left' (m2.trans l) 2
    rw [map_mul, mul_pow, w3_deg h n b, vy, ← pow_mul, ← pow_add, pow_le_pow_iff_right₀ n] at this
    omega
  have : A.natDegree ≤ 1 := by
    by_cases a : A = 0
    · simp [a]
    rw [← pow_le_pow_iff_right₀ n, pow_one, ← w3_deg h n a]
    exact m1.trans l
  exact ⟨A.coeff 0, A.coeff 1, by rw [eq_X_add_C_of_natDegree_le_one this]; simp [add_comm]⟩
end
theorem w3_inv {Q M : Type} [Group Q] [CommMonoid M] {U : Subgroup Q} (N : U.Normal) {d : Q} {n : ℕ} (n0 : n ≠ 0) (dn : d ^ n ∈ U) (ψ : Q → M) (h : ∀ g, ∀ u ∈ U, ψ (g * u) = ψ g) :
    ∀ g ∈ U ⊔ Subgroup.zpowers d, ∏ i ∈ range n, ψ (g * d ^ i) = ∏ i ∈ range n, ψ (d ^ i) := by
  let H : Subgroup Q := { carrier := {s | ∀ g, ∏ i ∈ range n, ψ (g * s * d ^ i) = ∏ i ∈ range n, ψ (g * d ^ i)}, one_mem' := fun g => by rw [mul_one]
                          mul_mem' := fun a b g => by rw [← mul_assoc, b, a], inv_mem' := fun a g => by rw [← a, inv_mul_cancel_right] }
  intro g m
  simpa using (sup_le (fun u o g => prod_congr rfl fun i _ => by rw [← h (g * d ^ i) _ (N.conj_mem' u o (d ^ i))]; congr 1; group) (Subgroup.zpowers_le.2 fun g => by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero n0
    simp only [mul_assoc, ← pow_succ']
    rw [prod_range_succ, prod_range_succ', h g _ dn, pow_zero, mul_one]) : _ ≤ H) m 1
theorem w3_sum {Q M : Type} [Group Q] [AddCommMonoid M] {U : Subgroup Q} (N : U.Normal) {d : Q} {n : ℕ} (n0 : n ≠ 0) (dn : d ^ n ∈ U) (ψ : Q → M) (h : ∀ g, ∀ u ∈ U, ψ (g * u) = ψ g) :
    ∀ g ∈ U ⊔ Subgroup.zpowers d, ∑ i ∈ range n, ψ (g * d ^ i) = ∑ i ∈ range n, ψ (d ^ i) := w3_inv (M := Multiplicative M) N n0 dn ψ h
theorem w3_log (D : Derivation k F F) {I : Type} (s : Finset I) {z : I → F} (z0 : ∀ i, z i ≠ 0) : D (∏ i ∈ s, z i) = (∏ i ∈ s, z i) * ∑ i ∈ s, D (z i) / z i := by
  induction s using cons_induction with
  | empty => simp
  | cons i s n ih =>
    rw [prod_cons, sum_cons, D.leibniz, ih, smul_eq_mul, smul_eq_mul]
    have := z0 i
    field_simp
    ring
end ProPGrothendieck.CurveTowers.U
