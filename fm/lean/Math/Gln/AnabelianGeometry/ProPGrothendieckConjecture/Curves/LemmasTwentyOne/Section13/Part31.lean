import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open Finset ProPGrothendieck.CurveTowers.U.V
variable {F : Type} [Field F]
def mlC (w : AbsoluteValue F ℝ) (r c : ℝ) (q : ℕ) (a b : F) : Prop := w b ≤ r ^ q ∧ w (a - b) ≤ c * r ^ q
section
variable {w : AbsoluteValue F ℝ} (na : IsNonarchimedean w) {r c : ℝ} {q q' : ℕ} {a b a' b' : F}
include na
theorem absValue_add_le_of_le {s : ℝ} (h : w a ≤ s) (h' : w b ≤ s) : w (a + b) ≤ s := (na a b).trans (max_le h h')
theorem absValue_add_lt_of_lt {s : ℝ} (h : w a < s) (h' : w b < s) : w (a + b) < s := (na a b).trans_lt (max_lt h h')
theorem absoluteValue_sum_le_of_forall_le {I : Type} (S : Finset I) {f : I → F} {s : ℝ} (s0 : 0 ≤ s) (h : ∀ i ∈ S, w (f i) ≤ s) : w (∑ i ∈ S, f i) ≤ s :=
  sum_induction f (fun a => w a ≤ s) (fun _ _ => absValue_add_le_of_le na) (by simpa using s0) h
theorem absValue_intCast_le_one (n : ℤ) : w n ≤ 1 := by
  have h : ∀ m : ℕ, w m ≤ 1 := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.cast_succ]; exact absValue_add_le_of_le na ih (by simp)
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg <;> simpa using h m
theorem mlC.add (h : mlC w r c q a b) (h' : mlC w r c q a' b') : mlC w r c q (a + a') (b + b') :=
  ⟨absValue_add_le_of_le na h.1 h'.1, by rw [add_sub_add_comm]; exact absValue_add_le_of_le na h.2 h'.2⟩
theorem mlC.trans (h : w (a - b) ≤ c * r ^ q) (h' : mlC w r c q b a') : mlC w r c q a a' :=
  ⟨h'.1, by rw [← sub_add_sub_cancel a b]; exact absValue_add_le_of_le na h h'.2⟩
theorem mlC.left (c1 : c ≤ 1) (h : mlC w r c q a b) : w a ≤ r ^ q := by
  rw [← sub_add_cancel a b]
  exact absValue_add_le_of_le na (h.2.trans (mul_le_of_le_one_left ((w.nonneg _).trans h.1) c1)) h.1
theorem mlC.mul (c1 : c ≤ 1) (h : mlC w r c q a b) (h' : mlC w r c q' a' b') : mlC w r c (q + q') (a * a') (b * b') := by
  have r0 := (w.nonneg _).trans h.1
  refine ⟨by rw [map_mul, pow_add]; exact mul_le_mul h.1 h'.1 (w.nonneg _) r0, ?_⟩
  rw [show a * a' - b * b' = a * (a' - b') + (a - b) * b' by ring, pow_add]
  refine absValue_add_le_of_le na ?_ ?_ <;> rw [map_mul]
  · exact (mul_le_mul (h.left na c1) h'.2 (w.nonneg _) r0).trans_eq (by ring)
  · exact (mul_le_mul h.2 h'.1 (w.nonneg _) ((w.nonneg _).trans h.2)).trans_eq (by ring)
theorem mlC.pow (c0 : 0 ≤ c) (c1 : c ≤ 1) (h : mlC w r c q a b) (n : ℕ) : mlC w r c (q * n) (a ^ n) (b ^ n) := by
  induction n with
  | zero => exact ⟨by simp, by simpa using c0⟩
  | succ n ih => rw [pow_succ, pow_succ, Nat.mul_succ]; exact ih.mul na c1 h
omit na in
theorem mlC.rfl (c0 : 0 ≤ c) (h : w a ≤ r ^ q) : mlC w r c q a a := ⟨h, by rw [sub_self, map_zero]; exact mul_nonneg c0 ((w.nonneg _).trans h)⟩
theorem absValue_sum_dvd_coeff_mul_pow_le {p : ℕ} (n : ℕ) (ha : w a ≤ r) (hb : w b ≤ r) (z : ℕ → ℤ) (hz : ∀ i ≤ n, (p : ℤ) ∣ z i) :
    w (∑ i ∈ range (n + 1), z i * (a ^ i * b ^ (n - i))) ≤ w p * r ^ n := by
  have r0 := (w.nonneg _).trans ha
  refine absoluteValue_sum_le_of_forall_le na _ (mul_nonneg (w.nonneg _) (pow_nonneg r0 _)) fun i hi => ?_
  have hi := Nat.lt_succ_iff.1 (mem_range.1 hi)
  obtain ⟨u, hu⟩ := hz i hi
  rw [hu, Int.cast_mul, Int.cast_natCast, map_mul, map_mul, map_mul, map_pow, map_pow]
  refine mul_le_mul (mul_le_of_le_one_right (w.nonneg _) (absValue_intCast_le_one na u)) ?_ (by positivity) (w.nonneg _)
  conv_rhs => rw [← Nat.add_sub_cancel' hi, pow_add]
  gcongr
theorem frobenius_absValue_add_pow_prime_pow_sub_le {p : ℕ} (hp : p.Prime) (m : ℕ) (ha : w a ≤ r) (hb : w b ≤ r) : w ((a + b) ^ p ^ m - (a ^ p ^ m + b ^ p ^ m)) ≤ w p * r ^ p ^ m := by
  have p0 : p ^ m ≠ 0 := pow_ne_zero _ hp.ne_zero
  convert absValue_sum_dvd_coeff_mul_pow_le na (p := p) (p ^ m) ha hb (fun i => (p ^ m).choose i - (if i = p ^ m then 1 else 0) - if i = 0 then 1 else 0) (fun i hi => ?_) using 2
  · rw [add_pow]
    simp only [Int.cast_sub, sub_mul, sum_sub_distrib]
    simp [mul_comm, sub_sub]
  · by_cases h0 : i = 0
    · simp [h0, p0.symm]
    by_cases h1 : i = p ^ m
    · simp [h1, hp.ne_zero]
    simp only [h0, h1, if_false, sub_zero]
    exact_mod_cast hp.dvd_choose_pow h0 h1
theorem absValue_sum_pow_prime_pow_sub_le {p : ℕ} (hp : p.Prime) (m : ℕ) {I : Type} (S : Finset I) {f : I → F} (r0 : 0 ≤ r) (h : ∀ i, w (f i) ≤ r) :
    w ((∑ i ∈ S, f i) ^ p ^ m - ∑ i ∈ S, f i ^ p ^ m) ≤ w p * r ^ p ^ m := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa [hp.ne_zero] using mul_nonneg (w.nonneg p) (pow_nonneg r0 (p ^ m))
  | insert i S hi ih =>
    rw [sum_insert hi, sum_insert hi]
    convert absValue_add_le_of_le na (frobenius_absValue_add_pow_prime_pow_sub_le na hp m (h i) (absoluteValue_sum_le_of_forall_le na S r0 fun j _ => h j)) ih using 2
    ring
theorem absValue_polarization_sum_sub_le {p : ℕ} [hp : Fact p.Prime] (p2 : p ≠ 2) (ha : w a ≤ r) (hb : w b ≤ r) :
    w (∑ l : (ZMod p)ˣ, (l.1.val ^ (p - 2) : ℤ) * (l.1.val * b + a) ^ (p - 1) - a ^ (p - 2) * b) ≤ w p * r ^ (p - 1) := by
  have p3 : 3 ≤ p := by have := hp.1.two_le; omega
  convert absValue_sum_dvd_coeff_mul_pow_le na (p := p) (p - 1) hb ha (fun i => (p - 1).choose i * ∑ l : (ZMod p)ˣ, (l.1.val : ℤ) ^ (p - 2 + i) - if i = 1 then 1 else 0) (fun i hi => ?_) using 2
  · simp only [add_pow, Int.cast_sub, sub_mul, sum_sub_distrib, mul_sum]
    rw [sum_comm]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      push_cast
      rw [sum_mul]
      exact sum_congr rfl fun l _ => by ring
    · rw [sum_eq_single 1 (fun i _ h => by simp [h]) fun h => (h (mem_range.2 (by omega))).elim]
      simp [mul_comm, Nat.sub_sub]
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp only [ZMod.natCast_zmod_val]
    rw [FiniteField.sum_pow_units, ZMod.card]
    by_cases h : i = 1
    · rw [if_pos h, if_pos ⟨1, by omega⟩, h, Nat.choose_one_right, Nat.cast_pred hp.1.pos]
      simp
    · rw [if_neg h, if_neg fun o => h (by have := Nat.eq_of_dvd_of_lt_two_mul (by omega) o (by omega); omega)]
      simp
theorem absValue_pow_mul_pow_sub_pow_lt_one {p : ℕ} (hp : p.Prime) (p2 : p ≠ 2) {I : Type} (S : Finset I) {f g : I → F} {A B X ε : F} {m n u J k : ℕ} (r0 : 0 ≤ r) (hf : ∀ i, w (f i) ≤ r)
    (hg : ∀ i, w (f i ^ p ^ m - A ^ p ^ m * g i) ≤ c * r ^ p ^ m) (pc : w p ≤ c) (p1 : w p < 1) (hB : c * (w B * r) ^ p ^ m < 1) (hX : w X = 1)
    (h : w ((A * B) ^ p ^ m * (∑ i ∈ S, g i) * X ^ k - (X ^ (n * p ^ u) - 1) ^ p ^ J) < 1) (hε : w (ε - 1) < 1) :
    w ((B * (∑ i ∈ S, f i) / ε) ^ p ^ m * X ^ k - (X ^ n - 1) ^ p ^ (u + J)) < 1 := by
  have h1 := absValue_add_le_of_le na ((absValue_sum_pow_prime_pow_sub_le na hp m S r0 hf).trans (mul_le_mul_of_nonneg_right pc (pow_nonneg r0 _)))
    (absoluteValue_sum_le_of_forall_le na S (mul_nonneg ((w.nonneg _).trans pc) (pow_nonneg r0 _)) fun i _ => hg i)
  rw [sum_sub_distrib, sub_add_sub_cancel, ← mul_sum] at h1
  have h2 : w ((B * ∑ i ∈ S, f i) ^ p ^ m * X ^ k - (A * B) ^ p ^ m * (∑ i ∈ S, g i) * X ^ k) < 1 := by
    rw [show _ - _ = B ^ p ^ m * ((∑ i ∈ S, f i) ^ p ^ m - A ^ p ^ m * ∑ i ∈ S, g i) * X ^ k by ring, map_mul, map_mul, map_pow, map_pow, hX, one_pow, mul_one]
    exact ((mul_le_mul_of_nonneg_left h1 (pow_nonneg (w.nonneg _) _)).trans_eq (by ring)).trans_lt hB
  have x1 : w (X ^ n) ≤ 1 := by simp [hX]
  have x2 : w (-1) ≤ 1 := by simp
  have h3 : mlC w 1 (w p) 0 (X ^ (n * p ^ u) - 1) ((X ^ n - 1) ^ p ^ u) := ⟨by
    rw [map_pow, sub_eq_add_neg]; simpa using pow_le_one₀ (w.nonneg _) (absValue_add_le_of_le na x1 x2), by
    have := frobenius_absValue_add_pow_prime_pow_sub_le na hp u x1 x2
    rw [((hp.odd_of_ne_two p2).pow).neg_one_pow, ← pow_mul, one_pow, ← sub_eq_add_neg, ← sub_eq_add_neg] at this
    rwa [w.map_sub, pow_zero]⟩
  have h4 := h3.pow na (w.nonneg _) p1.le (p ^ J)
  simp only [mlC, one_pow, mul_one, ← pow_mul, ← pow_add] at h4
  have h5 := absValue_add_lt_of_lt na (absValue_add_lt_of_lt na h2 h) (h4.2.trans_lt p1)
  rw [sub_add_sub_cancel, sub_add_sub_cancel] at h5
  have h6 := absValue_add_le_of_le na h5.le h4.1
  rw [sub_add_cancel] at h6
  have e1 : 1 ≤ w ε := by
    by_contra o
    have := absValue_add_lt_of_lt na (not_le.1 o) (w.map_sub _ _ ▸ hε)
    simp at this
  have e0 : ε ≠ 0 := w.pos_iff.1 (one_pos.trans_le e1)
  have h7 : mlC w 1 (w (ε - 1)) 0 ε⁻¹ 1 := ⟨by simp, by
    rw [show ε⁻¹ - 1 = (1 - ε) * ε⁻¹ by field_simp, map_mul, w.map_sub, map_inv₀, pow_zero]
    exact mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ e1) (w.nonneg _)⟩
  have h8 := (h7.pow na (w.nonneg _) hε.le (p ^ m)).2
  rw [one_pow, one_pow, mul_one] at h8
  have := absValue_add_lt_of_lt na ((map_mul w _ _).trans_lt ((mul_le_of_le_one_left (w.nonneg _) h6).trans_lt (h8.trans_lt hε))) h5
  convert this using 2
  rw [div_eq_mul_inv]
  ring
end
def isNearFormOfDegree {J : Type} (w : J → AbsoluteValue F ℝ) (r c : ℝ) (M : Submodule ℤ F) (q : ℕ) (a : F) : Prop := ∃ s ∈ M ^ q, ∀ j, mlC (w j) r c q a s
theorem exists_sum_prod_of_mem_submodule_pow (M : Submodule ℤ F) (q : ℕ) : ∀ s ∈ M ^ (q + 1), ∃ (n : ℕ) (ξ : Fin n → Fin (q + 1) → F), (∀ i k, ξ i k ∈ M) ∧ s = ∑ i, ∏ k, ξ i k := by
  induction q with
  | zero => exact fun s hs => ⟨1, fun _ _ => s, fun _ _ => by simpa using hs, by simp⟩
  | succ q ih =>
    intro s hs
    rw [pow_succ'] at hs
    refine Submodule.mul_induction_on hs (fun m hm t ht => ?_) ?_
    · obtain ⟨n, ξ, h, rfl⟩ := ih t ht
      exact ⟨n, fun i => Fin.cons m (ξ i), fun i k => Fin.cases hm (h i) k, by simp only [Fin.prod_cons, mul_sum]⟩
    · rintro _ _ ⟨n, ξ, h, rfl⟩ ⟨n', ξ', h', rfl⟩
      exact ⟨n + n', Fin.append ξ ξ', fun i => Fin.addCases (fun i => by simpa using h i) (fun i => by simpa using h' i) i, by simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]⟩
variable {J : Type} {w : J → AbsoluteValue F ℝ} (na : ∀ j, IsNonarchimedean (w j)) {r c : ℝ} (r0 : 0 ≤ r) (c0 : 0 ≤ c) (c1 : c ≤ 1) {M : Submodule ℤ F} {q q' : ℕ} {a b : F}
include na
theorem isNearFormOfDegree.add (h : isNearFormOfDegree w r c M q a) (h' : isNearFormOfDegree w r c M q b) : isNearFormOfDegree w r c M q (a + b) :=
  h.elim fun s o => h'.elim fun s' o' => ⟨s + s', add_mem o.1 o'.1, fun j => (o.2 j).add (na j) (o'.2 j)⟩
theorem isNearFormOfDegree.cg (h : isNearFormOfDegree w r c M q b) (h' : ∀ j, w j (a - b) ≤ c * r ^ q) : isNearFormOfDegree w r c M q a := h.imp fun _ o => ⟨o.1, fun j => .trans (na j) (h' j) (o.2 j)⟩
include c1
theorem isNearFormOfDegree.mul (h : isNearFormOfDegree w r c M q a) (h' : isNearFormOfDegree w r c M q' b) : isNearFormOfDegree w r c M (q + q') (a * b) :=
  h.elim fun s o => h'.elim fun s' o' => ⟨s * s', pow_add M q q' ▸ Submodule.mul_mem_mul o.1 o'.1, fun j => (o.2 j).mul (na j) c1 (o'.2 j)⟩
include c0
theorem isNearFormOfDegree.int (h : isNearFormOfDegree w r c M q a) (n : ℤ) : isNearFormOfDegree w r c M q (n * a) := by
  simpa using isNearFormOfDegree.mul na c1 (q := 0) ⟨n, by rw [pow_zero]; exact Submodule.mem_one.2 ⟨n, rfl⟩, fun j => .rfl c0 (by simpa using absValue_intCast_le_one (na j) n)⟩ h
theorem isNearFormOfDegree_prod {n : ℕ} {f : Fin n → F} (h : ∀ i, isNearFormOfDegree w r c M q (f i)) : isNearFormOfDegree w r c M (q * n) (∏ i, f i) := by
  induction n with
  | zero => exact ⟨1, by simpa using ⟨1, Int.cast_one⟩, fun j => by simpa using mlC.rfl (q := 0) c0 (by simp)⟩
  | succ n ih => rw [Fin.prod_univ_castSucc, Nat.mul_succ]; exact (ih fun i => h _).mul na c1 (h _)
include r0
theorem isNearFormOfDegree_pow_mul₂ {p : ℕ} [hp : Fact p.Prime] (p2 : p ≠ 2) (pc : ∀ j, w j p ≤ c) {x : ℕ} (x0 : x ≠ 0) {A : F} {Mu Γ : Set F} (hM : ∀ ξ ∈ M, ∀ j, w j ξ ≤ r)
    (h1 : ∀ μ ∈ insert 1 Mu, A * μ ∈ M ∧ ∀ γ ∈ Γ, isNearFormOfDegree w r c M (p ^ x) ((A * γ) ^ (p ^ x - 1) * (A * μ)))
    (h2 : ∀ γ ∈ Γ, (∀ j, w j (A * γ) ≤ r) ∧ ∀ l : ℕ, isNearFormOfDegree w r c M p ((l * (A * γ) + A) ^ (p - 1) * A)) (n : ℕ) :
    ∀ Ψ ∈ SumsOfProducts₂ (GeneratorPowers p (p ^ x) Mu Γ Γ) n, isNearFormOfDegree w r c M (p ^ x * n) (A ^ (p ^ x * n) * Ψ) := by
  have p3 : 3 ≤ p := by have := hp.1.two_le; omega
  have z : ∀ q, isNearFormOfDegree w r c M q 0 := fun q => ⟨0, zero_mem _, fun j => .rfl c0 (by simpa using pow_nonneg r0 q)⟩
  have g : ∀ a ∈ GeneratorPowers p (p ^ x) Mu Γ Γ, isNearFormOfDegree w r c M (p ^ x) (A ^ p ^ x * a) := by
    rintro _ ⟨μ, hμ, rfl | ⟨γ, hγ, rfl⟩ | ⟨γ, hγ, rfl⟩⟩
    · rw [← mul_pow]
      exact ⟨_, Submodule.pow_mem_pow _ (h1 μ hμ).1 _, fun j => .rfl c0 (by rw [map_pow]; exact pow_le_pow_left₀ ((w j).nonneg _) (hM _ (h1 μ hμ).1 j) _)⟩
    · convert (h1 μ hμ).2 γ hγ using 1
      rw [← pow_sub_one_mul (pow_ne_zero x hp.1.ne_zero) A]
      ring
    · have hA : ∀ j, w j A ≤ r := by simpa using hM _ (h1 1 (.inl rfl)).1
      have o : isNearFormOfDegree w r c M p (A ^ p * γ) := (sum_induction (fun l : (ZMod p)ˣ => (l.1.val ^ (p - 2) : ℤ) * ((l.1.val * (A * γ) + A) ^ (p - 1) * A)) (isNearFormOfDegree w r c M p)
        (fun _ _ => isNearFormOfDegree.add na) (z p) fun l (_ : l ∈ univ) => ((h2 γ hγ).2 _).int na c0 c1 _).cg na fun j => by
          have := mul_le_mul ((absValue_polarization_sum_sub_le (na j) p2 (hA j) ((h2 γ hγ).1 j)).trans (mul_le_mul_of_nonneg_right (pc j) (pow_nonneg r0 _))) (hA j) ((w j).nonneg _) (by positivity)
          rw [← map_mul, mul_assoc, pow_sub_one_mul hp.1.ne_zero, sub_mul, sum_mul] at this
          have e : A ^ p * γ = A ^ (p - 2) * (A * γ) * A := by rw [← pow_sub_mul_pow A (by omega : 2 ≤ p)]; ring
          rw [(w j).map_sub, e]
          simpa only [mul_assoc] using this
      obtain ⟨y, rfl⟩ := Nat.exists_eq_succ_of_ne_zero x0
      have := isNearFormOfDegree_prod na c0 c1 (n := p ^ y) fun _ => o
      rw [prod_const, card_univ, Fintype.card_fin, mul_pow, ← pow_mul, ← pow_succ'] at this
      rwa [pow_succ p y, Nat.mul_div_cancel _ hp.1.pos]
  intro Ψ h
  induction h using AddSubgroup.closure_induction with
  | mem _ h =>
    obtain ⟨f, hf, rfl⟩ := h
    have := isNearFormOfDegree_prod na c0 c1 fun i => g _ (hf i)
    rwa [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← pow_mul] at this
  | zero => simpa using z _
  | add _ _ _ _ h h' => rw [mul_add]; exact h.add na h'
  | neg _ _ h => simpa using h.int na c0 c1 (-1)
end ProPGrothendieck.CurveTowers.U
