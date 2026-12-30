import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.Descent
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.AuxiliaryPrimeChoice
section
open scoped Classical Matrix Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
noncomputable section
namespace Crystallinity.InterpolationAveraging
theorem exists_polynomial_eval_inverse {R ι : Type} [CommRing R] [Fintype ι] (u : ι → R) (h : ∀ s, IsUnit (u s)) :
    ∃ Q : R[X], ∀ s, u s * Q.eval (u s) = 1 := by
  obtain ⟨v, hv⟩ : IsUnit ((∏ s, (C (u s) - X)).coeff 0) := by
    rw [coeff_zero_eq_eval_zero, eval_prod]
    exact IsUnit.prod_univ_iff.2 (by simpa using h)
  refine ⟨C (-(v⁻¹).val) * (∏ s, (C (u s) - X)).divX, fun s => ?_⟩
  have a := congrArg (eval (u s)) (X_mul_divX_add (∏ s, (C (u s) - X)))
  rw [eval_prod, Finset.prod_eq_zero (f := fun j => eval (u s) (C (u j) - X)) (Finset.mem_univ s) (by simp), ← hv, eval_add, eval_mul, eval_X, eval_C] at a
  rw [eval_mul, eval_C]
  linear_combination (-(v⁻¹).val) * a + v.inv_mul
theorem interp {R ι : Type} [CommRing R] [Fintype ι] (a : ι → R) (T : ι → Prop)
    (h : ∀ s t, T s → ¬ T t → IsUnit (a s - a t)) : ∃ L : R[X], ∀ s, L.eval (a s) = if T s then 1 else 0 := by
  let P : R[X] := ∏ t : {t // ¬ T t}, (X - C (a t))
  obtain ⟨Q, hQ⟩ := exists_polynomial_eval_inverse (fun s : {s // T s} => P.eval (a s)) fun s => by
    rw [eval_prod]
    exact IsUnit.prod_univ_iff.2 fun t => by simpa using h s t s.2 t.2
  refine ⟨P * Q.comp P, fun s => ?_⟩
  rw [eval_mul, eval_comp]
  split_ifs with c
  · exact hQ ⟨s, c⟩
  · rw [eval_prod, Finset.prod_eq_zero (Finset.mem_univ ⟨s, c⟩) (by simp), zero_mul]
variable {l : ℕ} [Fact l.Prime]
theorem ll : ‖(l : Ql l)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[l] (Ql l)), PadicAlgCl.norm_extends]; exact Padic.norm_p_lt_one
theorem unit_of {x : Ol l} (h : ‖(x : Ql l)‖ = 1) : IsUnit x := by
  have h0 : (x : Ql l) ≠ 0 := fun e => by simp [e] at h
  exact IsUnit.of_mul_eq_one ⟨(x : Ql l)⁻¹, mem_padicClosureIntegers_iff_norm_le_one₂.2 (by simp [h])⟩ (Subtype.ext (mul_inv_cancel₀ h0))
theorem near {x y : Ql l} (hy : ‖y‖ = 1) (h : ‖x - y‖ < 1) : ‖x‖ = 1 := by
  rw [← sub_add_cancel x y, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (hy ▸ h.ne), hy, max_eq_right h.le]
theorem enl {x y : Ql l} (h : ‖x * y‖ < 1) : ∃ x' ≠ 0, ‖x‖ ≤ ‖x'‖ ∧ ‖x' * y‖ < 1 := by
  by_cases a : x = 0
  · by_cases b : y = 0
    · exact ⟨1, one_ne_zero, by simp [a], by simp [b]⟩
    · exact ⟨l * y⁻¹, mul_ne_zero (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero) (inv_ne_zero b), by rw [a, norm_zero]; exact norm_nonneg _,
        by rw [inv_mul_cancel_right₀ b]; exact ll⟩
  · exact ⟨x, a, le_rfl, h⟩
theorem scale {B C : Set (Ql l)} (hB : IsCompact B) (hC : IsCompact C) (nB : B.Nonempty) (nC : C.Nonempty)
    (h : ∀ b ∈ B, ∀ c ∈ C, ‖b * c‖ < 1) :
    ∃ t ≠ 0, ∃ κ < 1, (∀ b ∈ B, ‖b * t⁻¹‖ ≤ κ) ∧ ∀ c ∈ C, ‖t * c‖ ≤ κ := by
  obtain ⟨b₀, b1, b2⟩ := hB.exists_isMaxOn nB continuous_norm.continuousOn
  obtain ⟨c₀, c1, c2⟩ := hC.exists_isMaxOn nC continuous_norm.continuousOn
  obtain ⟨b', b3, b4, b5⟩ := enl (h _ b1 _ c1)
  obtain ⟨c', c3, c4, c5⟩ := enl (mul_comm b' c₀ ▸ b5)
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_eq_mul_self (b' / c')
  have t0 : t ≠ 0 := fun e => by simp [e, b3, c3] at ht
  have e : b' = t * t * c' := by rw [← ht, div_mul_cancel₀ _ c3]
  refine ⟨t, t0, ‖t * c'‖, ?_, fun b hb => ?_, fun c hc => ?_⟩
  · rw [e, show c' * (t * t * c') = (t * c') ^ 2 by ring, norm_pow] at c5
    exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 c5
  · rw [show t * c' = b' * t⁻¹ by rw [e]; field_simp, norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (le_trans (b2 hb) b4) (norm_nonneg _)
  · rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (le_trans (c2 hc) c4) (norm_nonneg _)
theorem norm_apply_le_pow_of_mem_pow {Pt : Type} {B : Set (Pt → Ql l)} {p : Pt} {κ : ℝ} (h : ∀ f ∈ B, ‖f p‖ ≤ κ) (k0 : 0 ≤ κ) (i : ℕ) :
    ∀ f ∈ B ^ i, ‖f p‖ ≤ κ ^ i := by
  induction i with
  | zero => rintro f rfl; simp
  | succ i ih =>
    rw [pow_succ]
    rintro _ ⟨f, hf, g, hg, rfl⟩
    rw [pow_succ]
    refine (norm_mul (f p) (g p)).trans_le ?_
    exact mul_le_mul (ih f hf) (h g hg) (norm_nonneg _) (by positivity)
theorem set_pow_subset_subring {A : Type} [CommRing A] {S : Subring A} {B : Set A} (h : B ⊆ S) (i : ℕ) : B ^ i ⊆ S := by
  induction i with
  | zero => rintro f rfl; exact one_mem S
  | succ i ih =>
    rw [pow_succ]
    rintro _ ⟨f, hf, g, hg, rfl⟩
    exact mul_mem (ih hf) (h hg)
def Mon {Pt : Type} (S : Subring (Pt → Ql l)) (B C : Set (Pt → Ql l)) (M : ℕ) (ω : Ql l) :
    Submonoid (Pt × Fin M → Ql l) where
  carrier := {F | ∃ i j : ℕ, ∃ f ∈ (S : Set (Pt → Ql l)) * (B ^ i * C ^ j),
    ∀ x, F x = (ω⁻¹ ^ i * ω ^ j) ^ x.2.val * f x.1}
  one_mem' := ⟨0, 0, 1, by simp, by simp⟩
  mul_mem' := by
    rintro F G ⟨i, j, _, ⟨s, hs, f, hf, rfl⟩, h⟩ ⟨i', j', _, ⟨s', hs', f', hf', rfl⟩, h'⟩
    refine ⟨i + i', j + j', _, ⟨s * s', mul_mem hs hs', f * f', ?_, rfl⟩, fun x => ?_⟩
    · rw [pow_add, pow_add, mul_mul_mul_comm]; exact Set.mul_mem_mul hf hf'
    · simp only [Pi.mul_apply, h, h']; ring
theorem avg {Pt : Type} {S : Subring (Pt → Ql l)} {B C : Set (Pt → Ql l)} {M : ℕ} {ω : Ql l} {p₀ : Pt} {κ : ℝ}
    (x₀ : Fin M) (hω : IsPrimitiveRoot ω M) (k0 : 0 ≤ κ) (k1 : κ ≤ 1) (hS : ∀ f ∈ S, ∀ p, ‖f p‖ ≤ 1)
    (hBC : B * C ⊆ S) (hB : ∀ f ∈ B, f p₀ = 0 ∧ ∀ p, ‖f p‖ ≤ κ) (hC : ∀ f ∈ C, f p₀ = 0 ∧ ∀ p, ‖f p‖ ≤ κ)
    {F} (hF : F ∈ Subring.closure (Mon S B C M ω : Set (Pt × Fin M → Ql l))) :
    ∃ t ∈ S, t p₀ = F (p₀, x₀) ∧ ∀ p, ‖∑ s, F (p, s) - M * t p‖ ≤ κ ^ M := by
  have M0 : M ≠ 0 := x₀.pos.ne'
  have w0 : ω ≠ 0 := hω.ne_zero M0
  have w1 : ‖ω‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) M0).1 (by
    rw [← norm_pow, hω.pow_eq_one, norm_one])
  rw [Subring.mem_closure_iff, Submonoid.closure_eq] at hF
  induction hF using AddSubgroup.closure_induction with
  | zero => exact ⟨0, zero_mem _, rfl, fun p => by simp; positivity⟩
  | add F G _ _ a b =>
    obtain ⟨t, t1, t2, t3⟩ := a
    obtain ⟨u, u1, u2, u3⟩ := b
    refine ⟨t + u, add_mem t1 u1, by simp [t2, u2], fun p => ?_⟩
    simp only [Pi.add_apply, Finset.sum_add_distrib, mul_add, add_sub_add_comm]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (t3 p) (u3 p))
  | neg F _ a =>
    obtain ⟨t, t1, t2, t3⟩ := a
    refine ⟨-t, neg_mem t1, by simp [t2], fun p => ?_⟩
    simp only [Pi.neg_apply, Finset.sum_neg_distrib, mul_neg, neg_sub_neg]
    rw [norm_sub_rev]; exact t3 p
  | mem F h =>
    obtain ⟨i, j, _, ⟨s, hs, f, hf, rfl⟩, h⟩ := h
    by_cases e : i = j
    · subst e
      rw [← mul_pow] at hf
      simp only [← mul_pow, inv_mul_cancel₀ w0, one_pow, one_mul] at h
      exact ⟨s * f, mul_mem hs (set_pow_subset_subring hBC _ hf), (h (p₀, x₀)).symm, fun p => by simp [h]; positivity⟩
    obtain ⟨f, hf, g, hg, rfl⟩ := hf
    have nm : ∀ p κ', 0 ≤ κ' → (∀ f ∈ B, ‖f p‖ ≤ κ') → (∀ f ∈ C, ‖f p‖ ≤ κ') → ‖(s * (f * g)) p‖ ≤ κ' ^ (i + j) :=
      fun p κ' a b c => by
      rw [Pi.mul_apply, Pi.mul_apply, norm_mul, norm_mul, pow_add]
      exact (mul_le_of_le_one_left (by positivity) (hS s hs p)).trans
        (mul_le_mul (norm_apply_le_pow_of_mem_pow b a i f hf) (norm_apply_le_pow_of_mem_pow c a j g hg) (norm_nonneg _) (by positivity))
    refine ⟨0, zero_mem _, ?_, fun p => ?_⟩
    · have := nm p₀ 0 le_rfl (fun f a => by simp [(hB f a).1]) (fun f a => by simp [(hC f a).1])
      rw [zero_pow (by omega), norm_le_zero_iff] at this
      rw [h]; exact (mul_eq_zero_of_right _ this).symm
    simp only [h, Pi.zero_apply, mul_zero, sub_zero]
    by_cases c : M ≤ i + j
    · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun x _ => ?_
      rw [norm_mul, norm_pow, norm_mul, norm_pow, norm_pow, norm_inv, w1]
      simp only [inv_one, one_pow, one_mul]
      exact (nm p κ k0 (fun f a => (hB f a).2 p) fun f a => (hC f a).2 p).trans (pow_le_pow_of_le_one k0 k1 c)
    · have u1 : ω⁻¹ ^ i * ω ^ j ≠ 1 := fun a => e (hω.pow_inj (by omega) (by omega) (by
        rwa [inv_pow, inv_mul_eq_one₀ (pow_ne_zero _ w0)] at a))
      have u2 : (ω⁻¹ ^ i * ω ^ j) ^ M = 1 := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm i, mul_comm j, pow_mul, pow_mul, inv_pow, hω.pow_eq_one]; simp
      rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun n => (ω⁻¹ ^ i * ω ^ j) ^ n), geom_sum_eq u1, u2]
      simp; positivity
theorem root (κ ε : ℝ) (k0 : 0 ≤ κ) (k1 : κ < 1) (e0 : 0 < ε) :
    ∃ (M : ℕ) (ω : Ql l), IsPrimitiveRoot ω (M + 1) ∧ ‖((M + 1 : ℕ) : Ql l)‖ = 1 ∧ κ ^ (M + 1) < ε := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one e0 k1
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Ql l) (l * n + 1)
  refine ⟨l * n, ω, hω, near norm_one ?_, (pow_le_pow_of_le_one k0 k1.le ?_).trans_lt hn⟩
  · push_cast
    rw [add_sub_cancel_right, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)).trans_lt ll
  · nlinarith [(Fact.out : l.Prime).pos]
end Crystallinity.InterpolationAveraging
end
end
section
open scoped Classical Matrix Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement Crystallinity.InterpolationAveraging
noncomputable section
namespace Crystallinity.LimitNormalForm
variable {l : ℕ} [Fact l.Prime] {Pt Q : Type} [Fintype Q]
theorem tor (n : ℕ) : ∃ (T : Type) (_ : Fintype T) (o : T) (v : T → Q → Ql l) (χ : (Q → ℤ) → T → Ql l),
    ‖(Fintype.card T : Ql l)‖ = 1 ∧ (∀ s a, ‖v s a‖ = 1) ∧ (∀ a, v o a = 1) ∧ (∀ α, χ α o = 1) ∧ (∀ α s, ‖χ α s‖ = 1) ∧
    (∀ α β s, χ (α + β) s = χ α s * χ β s) ∧ (∀ s, χ 0 s = 1) ∧
    (∀ a b s, χ (Pi.single a 1 - Pi.single b 1) s = v s a * (v s b)⁻¹) ∧
    ∀ α : Q → ℤ, α ≠ 0 → (∀ a, |α a| ≤ n) → ∑ s, χ α s = 0 := by
  obtain ⟨M, ω, hω, M1, kM⟩ := root (l := l) (1 / 2) ((1 / 2) ^ n) (by norm_num) (by norm_num) (by positivity)
  have nM : n < M + 1 := (pow_lt_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)).1 kM
  let R := rootsOfUnity (M + 1) (Ql l)
  have : Fintype R := Fintype.ofFinite _
  have v1 : ∀ x : R, ‖((x : (Ql l)ˣ) : Ql l)‖ = 1 := fun x =>
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) M.succ_ne_zero).1 (by
      rw [← norm_pow, (mem_rootsOfUnity' _ _).1 x.2, norm_one])
  have v0 : ∀ x : R, ((x : (Ql l)ˣ) : Ql l) ≠ 0 := fun x => Units.ne_zero _
  have ad : ∀ (α β : Q → ℤ) (s : Q → R), ∏ a, ((s a : (Ql l)ˣ) : Ql l) ^ (α + β) a =
      (∏ a, ((s a : (Ql l)ˣ) : Ql l) ^ α a) * ∏ a, ((s a : (Ql l)ˣ) : Ql l) ^ β a := fun α β s => by
    simp [zpow_add₀ (v0 _), Finset.prod_mul_distrib]
  have sg : ∀ (b : Q) (s : Q → R), ∏ a, ((s a : (Ql l)ˣ) : Ql l) ^ (Pi.single b 1 : Q → ℤ) a = (s b : (Ql l)ˣ) := fun b s => by
    rw [Finset.prod_eq_single b (fun c _ h => by simp [h]) (by simp)]; simp
  refine ⟨Q → R, inferInstance, 1, fun s a => (s a : (Ql l)ˣ), fun α s => ∏ a, ((s a : (Ql l)ˣ) : Ql l) ^ α a, ?_,
    fun s a => v1 _, by simp, by simp, fun α s => by simp [norm_prod, norm_zpow, v1], ad, by simp, fun a b s => ?_,
    fun α h0 h => ?_⟩
  · rw [Fintype.card_fun, ← Nat.card_eq_fintype_card, hω.card_rootsOfUnity, Nat.cast_pow, norm_pow, M1, one_pow]
  · rw [eq_mul_inv_iff_mul_eq₀ (v0 _), ← sg b s, ← ad, sub_add_cancel, sg]
  · let f : (Q → R) →* Ql l := ⟨⟨fun s => ∏ a, ((s a : (Ql l)ˣ) : Ql l) ^ α a, by simp⟩, fun s t => by
      simp [mul_zpow, Finset.prod_mul_distrib]⟩
    refine sum_hom_units_eq_zero f fun e => h0 (funext fun b => ?_)
    have := DFunLike.congr_fun e (Pi.mulSingle b (rootsOfUnity.mkOfPowEq ω hω.pow_eq_one))
    change ∏ a, _ = 1 at this
    rw [Finset.prod_eq_single b (fun c _ h => by simp [h]) (by simp)] at this
    simp only [Pi.mulSingle_eq_same, rootsOfUnity.coe_mkOfPowEq, hω.zpow_eq_one_iff_dvd] at this
    exact Int.eq_zero_of_abs_lt_dvd this ((h b).trans_lt (by exact_mod_cast nM))
def wt (L : Multiset (Q × Q × (Pt → Ql l))) : Q → ℤ := (L.map fun e => Pi.single e.1 1 - Pi.single e.2.1 1).sum
def pr (L : Multiset (Q × Q × (Pt → Ql l))) : Pt → Ql l := (L.map fun e => e.2.2).prod
def IsValidTripleFamily (E : Q → Q → Set (Pt → Ql l)) (L : Multiset (Q × Q × (Pt → Ql l))) : Prop := ∀ e ∈ L, e.2.2 ∈ E e.1 e.2.1
omit [Fintype Q]
theorem wt_add (L L' : Multiset (Q × Q × (Pt → Ql l))) : wt (L + L') = wt L + wt L' := by simp [wt]
theorem tripleProd_add (L L' : Multiset (Q × Q × (Pt → Ql l))) : pr (L + L') = pr L * pr L' := by simp [pr]
theorem isValidTripleFamily_add {E : Q → Q → Set (Pt → Ql l)} {L L'} (h : IsValidTripleFamily E L) (h' : IsValidTripleFamily E L') : IsValidTripleFamily E (L + L') :=
  fun e he => (Multiset.mem_add.1 he).elim (h e) (h' e)
theorem wt_le (L : Multiset (Q × Q × (Pt → Ql l))) (a) : |wt L a| ≤ L.card := by
  induction L using Multiset.induction_on with
  | empty => simp [wt]
  | cons e L ih =>
    simp only [wt, Multiset.map_cons, Multiset.sum_cons, Pi.add_apply, Pi.sub_apply, Pi.single_apply, Multiset.card_cons] at ih ⊢
    rw [abs_le] at ih ⊢
    push_cast
    split_ifs <;> omega
theorem wt_pos (L : Multiset (Q × Q × (Pt → Ql l))) (a) (h : ∀ e ∈ L, e.1 ≠ a) : wt L a ≤ 0 := by
  induction L using Multiset.induction_on with
  | empty => simp [wt]
  | cons e L ih =>
    have h1 := ih fun e he => h e (Multiset.mem_cons_of_mem he)
    have h2 := (h e (Multiset.mem_cons_self _ _)).symm
    simp only [wt, Multiset.map_cons, Multiset.sum_cons, Pi.add_apply, Pi.sub_apply, Pi.single_apply, if_neg h2] at h1 ⊢
    split_ifs <;> omega
theorem norm_tripleProd_le {E : Q → Q → Set (Pt → Ql l)} {p} {κ : ℝ} (k0 : 0 ≤ κ) (h : ∀ a b, ∀ f ∈ E a b, ‖f p‖ ≤ κ) {L} (hL : IsValidTripleFamily E L) :
    ‖pr L p‖ ≤ κ ^ L.card := by
  induction L using Multiset.induction_on with
  | empty => simp [pr]
  | cons e L ih =>
    have := ih fun e he => hL e (Multiset.mem_cons_of_mem he)
    simp only [pr, Multiset.map_cons, Multiset.prod_cons, Pi.mul_apply, Multiset.card_cons, norm_mul, pow_succ'] at *
    exact mul_le_mul (h _ _ _ (hL e (Multiset.mem_cons_self _ _))) this (norm_nonneg _) k0
theorem cyc {S : Subring (Pt → Ql l)} {E : Q → Q → Set (Pt → Ql l)} (h1 : ∀ a, E a a ⊆ S)
    (h2 : ∀ a b c, ∀ f ∈ E a b, ∀ g ∈ E b c, f * g ∈ E a c) (n : ℕ) :
    ∀ L : Multiset (Q × Q × (Pt → Ql l)), L.card = n → IsValidTripleFamily E L → wt L = 0 → pr L ∈ S := by
  induction n with
  | zero => intro L h _ _; rw [Multiset.card_eq_zero.1 h]; exact one_mem S
  | succ n ih =>
    intro L h hv hw
    obtain ⟨⟨a, b, f⟩, he⟩ := Multiset.card_pos_iff_exists_mem.1 (h ▸ n.succ_pos : 0 < L.card)
    obtain ⟨L, rfl⟩ := Multiset.exists_cons_of_mem he
    have v1 : IsValidTripleFamily E L := fun e he => hv e (Multiset.mem_cons_of_mem he)
    have v2 : f ∈ E a b := hv _ he
    rw [Multiset.card_cons, add_left_inj] at h
    by_cases c : a = b
    · subst c
      have := mul_mem (h1 a v2) (ih L h v1 (by simpa [wt] using hw))
      simpa [pr] using this
    obtain ⟨⟨b', d, g⟩, hg, rfl⟩ : ∃ e ∈ L, e.1 = b := by
      by_contra c'
      push Not at c'
      have := wt_pos L b c'
      have := congrFun hw b
      simp only [wt, Multiset.map_cons, Multiset.sum_cons, Pi.add_apply, Pi.sub_apply, Pi.single_apply, Ne.symm c,
        Pi.zero_apply] at *
      simp at *
      omega
    obtain ⟨L, rfl⟩ := Multiset.exists_cons_of_mem hg
    have := ih ((a, d, f * g) ::ₘ L) (by simpa using h) (fun e he => by
      rcases Multiset.mem_cons.1 he with rfl | he
      exacts [h2 _ _ _ _ v2 _ (v1 _ hg), v1 e (Multiset.mem_cons_of_mem he)]) (by
      simpa [wt, ← add_assoc] using hw)
    simpa [pr, mul_assoc] using this
theorem rev {B : Q → Q → Set (Pt → Ql l)} {p} {η : ℝ} (e0 : 0 ≤ η)
    (h : ∀ a b, ∀ f ∈ B a b, f p ≠ 0 → ∃ g ∈ B b a, η ≤ ‖g p‖) {L} (hL : IsValidTripleFamily B L) (h0 : pr L p ≠ 0) :
    ∃ L', IsValidTripleFamily B L' ∧ wt L + wt L' = 0 ∧ η ^ L.card ≤ ‖pr L' p‖ := by
  induction L using Multiset.induction_on with
  | empty => exact ⟨0, hL, by simp [wt], by simp [pr]⟩
  | cons e L ih =>
    simp only [pr, Multiset.map_cons, Multiset.prod_cons, Pi.mul_apply, mul_ne_zero_iff] at h0
    obtain ⟨L', a, b, c⟩ := ih (fun e he => hL e (Multiset.mem_cons_of_mem he)) h0.2
    obtain ⟨g, g1, g2⟩ := h _ _ _ (hL e (Multiset.mem_cons_self _ _)) h0.1
    refine ⟨(e.2.1, e.1, g) ::ₘ L', fun x hx => ?_, ?_, ?_⟩
    · rcases Multiset.mem_cons.1 hx with rfl | hx
      exacts [g1, a x hx]
    · simp only [wt, Multiset.map_cons, Multiset.sum_cons] at b ⊢
      linear_combination b
    · simp only [pr, Multiset.map_cons, Multiset.prod_cons, Pi.mul_apply, Multiset.card_cons, norm_mul, pow_succ'] at *
      exact mul_le_mul g2 c (by positivity) (norm_nonneg _)
end Crystallinity.LimitNormalForm
end
end
section
open scoped Classical Matrix Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement Crystallinity.InterpolationAveraging
noncomputable section
namespace Crystallinity.LimitNormalForm
variable {l : ℕ} [Fact l.Prime] {Pt Q : Type} {S : Subring (Pt → Ql l)} {B E : Q → Q → Set (Pt → Ql l)}
def W (S : Subring (Pt → Ql l)) (B : Q → Q → Set (Pt → Ql l)) (α : Q → ℤ) : AddSubgroup (Pt → Ql l) :=
  AddSubgroup.closure {f | ∃ s ∈ S, ∃ L, IsValidTripleFamily B L ∧ wt L = α ∧ f = s * pr L}
theorem W_le (hS : ∀ f ∈ S, ∀ p, ‖f p‖ ≤ 1) {α p} {c : ℝ} (c0 : 0 ≤ c) (h : ∀ L, IsValidTripleFamily B L → wt L = α → ‖pr L p‖ ≤ c)
    {f} (hf : f ∈ W S B α) : ‖f p‖ ≤ c := by
  induction hf using AddSubgroup.closure_induction with
  | zero => simpa using c0
  | add f g _ _ a b => exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
  | neg f _ a => simpa using a
  | mem f a =>
    obtain ⟨s, hs, L, a, b, rfl⟩ := a
    rw [Pi.mul_apply, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hS s hs p)).trans (h L a b)
theorem W_mul (hc : ∀ L, IsValidTripleFamily B L → wt L = 0 → pr L ∈ S) {α L'} (h1 : IsValidTripleFamily B L') (h2 : α + wt L' = 0)
    {f} (hf : f ∈ W S B α) : f * pr L' ∈ S := by
  induction hf using AddSubgroup.closure_induction with
  | zero => simp
  | add f g _ _ a b => rw [add_mul]; exact add_mem a b
  | neg f _ a => rw [neg_mul]; exact neg_mem a
  | mem f a =>
    obtain ⟨s, hs, L, a, rfl, rfl⟩ := a
    rw [mul_assoc, ← tripleProd_add]
    exact mul_mem hs (hc _ (isValidTripleFamily_add a h1) ((wt_add _ _).trans h2))
def WeightedMonomials (S : Subring (Pt → Ql l)) (B : Q → Q → Set (Pt → Ql l)) {T : Type} (χ : (Q → ℤ) → T → Ql l)
    (h : ∀ α β s, χ (α + β) s = χ α s * χ β s) (h0 : ∀ s, χ 0 s = 1) : Submonoid (Pt × T → Ql l) where
  carrier := {F | ∃ s ∈ S, ∃ L, IsValidTripleFamily B L ∧ ∀ x, F x = χ (wt L) x.2 * (s * pr L) x.1}
  one_mem' := ⟨1, one_mem _, 0, by simp [IsValidTripleFamily], by simp [wt, pr, h0]⟩
  mul_mem' := by
    rintro F G ⟨s, hs, L, a, b⟩ ⟨s', hs', L', a', b'⟩
    refine ⟨s * s', mul_mem hs hs', L + L', isValidTripleFamily_add a a', fun x => ?_⟩
    simp only [Pi.mul_apply, b, b', wt_add, tripleProd_add, h]; ring
theorem mem_closure_Mo_of_eq_mul {T : Type} {χ : (Q → ℤ) → T → Ql l} {h h0} {F} (s) (hs : s ∈ S) (L) (a : IsValidTripleFamily B L)
    (b : ∀ x : Pt × T, F x = χ (wt L) x.2 * (s * pr L) x.1) :
    F ∈ Subring.closure (WeightedMonomials S B χ h h0 : Set (Pt × T → Ql l)) := Subring.subset_closure ⟨s, hs, L, a, b⟩
theorem dec {T : Type} {χ : (Q → ℤ) → T → Ql l} {h h0} {F} (hF : F ∈ Subring.closure (WeightedMonomials S B χ h h0 : Set (Pt × T → Ql l))) :
    ∃ a : (Q → ℤ) →₀ (Pt → Ql l), (∀ α, a α ∈ W S B α) ∧ ∀ x, F x = a.sum fun α f => χ α x.2 * f x.1 := by
  rw [Subring.mem_closure_iff, Submonoid.closure_eq] at hF
  induction hF using AddSubgroup.closure_induction with
  | zero => exact ⟨0, fun _ => zero_mem _, by simp⟩
  | add F G _ _ a b =>
    obtain ⟨a, a1, a2⟩ := a
    obtain ⟨b, b1, b2⟩ := b
    exact ⟨a + b, fun α => add_mem (a1 α) (b1 α), fun x => by
      rw [Finsupp.sum_add_index' (by simp) (by simp [mul_add]), Pi.add_apply, a2, b2]⟩
  | neg F _ a =>
    obtain ⟨a, a1, a2⟩ := a
    exact ⟨-a, fun α => neg_mem (a1 α), fun x => by
      rw [Finsupp.sum_neg_index (by simp), Pi.neg_apply, a2]; simp [Finsupp.sum]⟩
  | mem F a =>
    obtain ⟨s, hs, L, a, b⟩ := a
    refine ⟨Finsupp.single (wt L) (s * pr L), fun α => ?_, fun x => by rw [Finsupp.sum_single_index (by simp), b]⟩
    rw [Finsupp.single_apply]
    split_ifs with c
    exacts [AddSubgroup.subset_closure ⟨s, hs, L, a, c, rfl⟩, zero_mem _]
theorem av {T : Type} [Fintype T] {χ : (Q → ℤ) → T → Ql l} {κ δ : ℝ} {ν n : ℕ} {p : Pt} {α : Q → ℤ}
    {a : (Q → ℤ) →₀ (Pt → Ql l)} {F : T → Ql l} (hS : ∀ f ∈ S, ∀ p, ‖f p‖ ≤ 1) (t1 : ‖(Fintype.card T : Ql l)‖ = 1)
    (t5 : ∀ α s, ‖χ α s‖ = 1) (t6 : ∀ α β s, χ (α + β) s = χ α s * χ β s) (t7 : ∀ s, χ 0 s = 1)
    (t9 : ∀ α : Q → ℤ, α ≠ 0 → (∀ a, |α a| ≤ (ν + n : ℕ)) → ∑ s, χ α s = 0) (k0 : 0 ≤ κ) (k1 : κ ≤ 1)
    (hκ : ∀ a b, ∀ f ∈ B a b, ‖f p‖ ≤ κ) (hn : κ ^ n ≤ δ) (a1 : ∀ α, a α ∈ W S B α)
    (a2 : ∀ s, F s = a.sum fun α f => χ α s * f p) (hα : ∀ b, |α b| ≤ ν) (hs : ∀ s, ‖F s‖ ≤ δ) : ‖a α p‖ ≤ δ := by
  have d0 : 0 ≤ δ := (pow_nonneg k0 _).trans hn
  have s1 : ∑ s, χ (-α) s * F s = ∑ β ∈ a.support, (∑ s, χ (β - α) s) * a β p := by
    simp only [a2, Finsupp.sum, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun s _ => ?_
    rw [sub_eq_neg_add, t6, mul_assoc]
  by_cases m : α ∈ a.support
  swap
  · rw [Finsupp.notMem_support_iff.1 m]; simpa using d0
  rw [← Finset.add_sum_erase _ _ m, sub_self, ← sub_eq_iff_eq_add] at s1
  simp only [t7, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at s1
  rw [← one_mul ‖a _ p‖, ← t1, ← norm_mul, ← s1, sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg d0 fun s _ => ?_
    rw [norm_mul, t5, one_mul]
    exact hs s
  rw [norm_neg]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg d0 fun β hβ => ?_
  by_cases d : ∀ b, |(β - α) b| ≤ (ν + n : ℕ)
  · rw [t9 _ (sub_ne_zero.2 (Finset.ne_of_mem_erase hβ)) d]; simpa using d0
  push Not at d
  obtain ⟨b, d⟩ := d
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
    fun s _ => (t5 _ s).le)).trans (W_le hS d0 (fun L₂ u w => ?_) (a1 β))
  refine (norm_tripleProd_le k0 hκ u).trans ((pow_le_pow_of_le_one k0 k1 ?_).trans hn)
  have x := hα b
  have y := wt_le L₂ b
  rw [w] at y
  rw [Pi.sub_apply, lt_abs] at d
  rw [abs_le] at x y
  omega
theorem est [Fintype Q] {p₀ : Pt} {κ κ₀ η ε c : ℝ} {ν : ℕ} (hS : ∀ f ∈ S, ∀ p, ‖f p‖ ≤ 1) (h1 : ∀ a, E a a ⊆ S)
    (h2 : ∀ a b c, ∀ f ∈ E a b, ∀ g ∈ E b c, f * g ∈ E a c) (hB : ∀ a b, B a b ⊆ E a b)
    (k0 : 0 ≤ κ) (k1 : κ < 1) (hκ : ∀ p a b, ∀ f ∈ B a b, ‖f p‖ ≤ κ)
    (q0 : 0 ≤ κ₀) (q1 : κ₀ ≤ 1) (hq : ∀ a b, ∀ f ∈ B a b, ‖f p₀‖ ≤ κ₀) (η0 : 0 < η) (η1 : η ≤ 1)
    (hη : ∀ a b, ∀ f ∈ B a b, f p₀ ≠ 0 → ∃ g ∈ B b a, η ≤ ‖g p₀‖) (e0 : 0 < ε) (hc : κ₀ ^ ν ≤ c)
    (he : ∀ f ∈ S, (∀ p ≠ p₀, ‖f p‖ < ε) → ‖f p₀‖ ≤ c * η ^ ν) :
    ∃ (T : Type) (_ : Fintype T) (o : T) (v : T → Q → Ql l) (U : Subring (Pt × T → Ql l)), (∀ s a, ‖v s a‖ = 1) ∧
      (∀ a, v o a = 1) ∧ (∀ f ∈ S, (fun x => f x.1) ∈ U) ∧
      (∀ a b, ∀ f ∈ B a b, (fun x => v x.2 a * f x.1 * (v x.2 b)⁻¹) ∈ U) ∧
      ∀ F ∈ U, (∀ x : Pt × T, x.1 ≠ p₀ → ‖F x‖ < ε / 2) → ‖F (p₀, o)‖ ≤ c := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos e0) k1
  obtain ⟨T, _, o, v, χ, t1, t2, t3, t4, t5, t6, t7, t8, t9⟩ := tor (l := l) (Q := Q) (ν + n)
  have c0 : 0 ≤ c := (pow_nonneg q0 _).trans hc
  refine ⟨T, inferInstance, o, v, Subring.closure (WeightedMonomials S B χ t6 t7 : Set _), t2, t3,
    fun f hf => ?_, fun a b f hf => ?_, fun F hF hs => ?_⟩
  · refine mem_closure_Mo_of_eq_mul (S := S) (B := B) f hf 0 (fun _ h => (Multiset.notMem_zero _ h).elim) fun x => ?_
    simp only [wt, pr, Multiset.map_zero, Multiset.sum_zero, Multiset.prod_zero, t7, mul_one, one_mul]
  · refine mem_closure_Mo_of_eq_mul (S := S) (B := B) 1 (one_mem _) {(a, b, f)} (fun e h => ?_) fun x => ?_
    · rw [Multiset.mem_singleton.1 h]; exact hf
    simp only [wt, pr, Multiset.map_singleton, Multiset.sum_singleton, Multiset.prod_singleton, t8, one_mul]
    ring
  obtain ⟨a, a1, a2⟩ := dec hF
  rw [a2]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg c0 fun α _ => ?_
  dsimp only
  rw [t4, one_mul]
  by_cases z : ∀ L, IsValidTripleFamily B L → wt L = α → ‖pr L p₀‖ ≤ c
  · exact W_le hS c0 z (a1 α)
  push Not at z
  obtain ⟨L, l1, rfl, l2⟩ := z
  have l3 : L.card ≤ ν := by
    by_contra d
    exact l2.not_ge ((norm_tripleProd_le q0 hq l1).trans ((pow_le_pow_of_le_one q0 q1 (not_le.1 d).le).trans hc))
  obtain ⟨L', m1, m2, m3⟩ := rev η0.le hη l1 (norm_pos_iff.1 (c0.trans_lt l2))
  have hc' : ∀ L, IsValidTripleFamily B L → wt L = 0 → pr L ∈ S := fun L a b => cyc h1 h2 _ L rfl (fun e he => hB _ _ (a e he)) b
  have := he (a (wt L) * pr L') (W_mul hc' m1 m2 (a1 _)) fun p hp => by
    rw [Pi.mul_apply, norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) ((norm_tripleProd_le k0 (hκ p) m1).trans (pow_le_one₀ k0 k1.le))).trans_lt
      (lt_of_le_of_lt ?_ (half_lt_self e0))
    exact av hS t1 t5 t6 t7 t9 k0 k1.le (hκ p) hn.le a1 (fun s => a2 (p, s))
      (fun b => (wt_le L b).trans (Int.ofNat_le.2 l3)) fun s => (hs (p, s) hp).le
  rw [Pi.mul_apply, norm_mul] at this
  exact le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one η0.le η1 l3).trans m3)
    (norm_nonneg _)).trans this) (pow_pos η0 ν)
end Crystallinity.LimitNormalForm
end
end
