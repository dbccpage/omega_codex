import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SmallOperators.NonzeroParameterStatements

set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.sm2_L3
open ArtinGalois.SmallHeckeOperators
open scoped Classical

variable {d : ℕ}

def mon (e : Fin d → ℤ) (z : Fin d → ℂ) : ℂ := ∏ i, z i ^ e i
def dg (e : Fin d → ℤ) : ℤ := ∑ i, |e i|
def n1 (p : MvLaurentPolynomial₂ d) : ℝ := p.sum fun _ c => ‖c‖
def Bd (p : MvLaurentPolynomial₂ d) (L : ℕ) : Prop := (∀ e ∈ p.support, dg e ≤ (L : ℤ)) ∧ n1 p ≤ Real.exp L
def Rep (f : (Fin d → ℂ) → ℂ) (L : ℕ) : Prop :=
  ∃ p : MvLaurentPolynomial₂ d, Bd p L ∧ ∀ z : Fin d → ℂ, (∀ i, z i ≠ 0) → p.ev z = f z

theorem ev_eq (p : MvLaurentPolynomial₂ d) (z : Fin d → ℂ) : p.ev z = ∑ e ∈ p.support, p e * mon e z := rfl
theorem n1_eq (p : MvLaurentPolynomial₂ d) : n1 p = ∑ e ∈ p.support, ‖p e‖ := rfl

theorem bd_ex (p : MvLaurentPolynomial₂ d) : ∃ L : ℕ, 1 ≤ L ∧ Bd p L := by
  refine ⟨p.support.sup (fun e => (dg e).toNat) + ⌈n1 p⌉₊ + 1, by omega, fun e he => ?_, ?_⟩
  · have := Finset.le_sup (f := fun e => (dg e).toNat) he
    push_cast; omega
  · refine le_trans ?_ (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _))
    have := Nat.le_ceil (n1 p); push_cast
    linarith [Nat.cast_nonneg (α := ℝ) (p.support.sup (fun e => (dg e).toNat))]

theorem cost_one_le_bound_and_bd_laurent (p : MvLaurentPolynomial₂ d) : 1 ≤ p.cost ∧ Bd p p.cost := by
  have h : {L : ℕ | 1 ≤ L ∧ Bd p L}.Nonempty := bd_ex p
  exact Nat.sInf_mem h

theorem cost_laurentPolynomial_size_le_of_bounded {p : MvLaurentPolynomial₂ d} {L : ℕ} (h1 : 1 ≤ L) (h : Bd p L) : p.cost ≤ L := Nat.sInf_le ⟨h1, h⟩

theorem n1_add (p q : MvLaurentPolynomial₂ d) : n1 (p + q) ≤ n1 p + n1 q := by
  have hp : ∀ u : MvLaurentPolynomial₂ d, u.support ⊆ p.support ∪ q.support → n1 u = ∑ e ∈ p.support ∪ q.support, ‖u e‖ :=
    fun u hu => Finsupp.sum_of_support_subset u hu _ (fun e _ => norm_zero)
  rw [hp _ Finsupp.support_add, hp p Finset.subset_union_left, hp q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun e _ => norm_add_le _ _

theorem mk {ι : Type*} (s : Finset ι) (E : ι → Fin d → ℤ) (c : ι → ℂ) (L : ℕ)
    (hd : ∀ i ∈ s, dg (E i) ≤ (L : ℤ)) (hc : ∑ i ∈ s, ‖c i‖ ≤ Real.exp L) :
    ∃ p : MvLaurentPolynomial₂ d, Bd p L ∧ ∀ z, p.ev z = ∑ i ∈ s, c i * mon (E i) z := by
  suffices h : ∀ t ⊆ s, ∃ p : MvLaurentPolynomial₂ d, (∀ e ∈ p.support, dg e ≤ (L : ℤ)) ∧ n1 p ≤ ∑ i ∈ t, ‖c i‖ ∧
      ∀ z, p.ev z = ∑ i ∈ t, c i * mon (E i) z by
    obtain ⟨p, a, b, e⟩ := h s (Finset.Subset.refl _)
    exact ⟨p, ⟨a, b.trans hc⟩, e⟩
  intro t
  induction t using Finset.induction with
  | empty => exact fun _ => ⟨0, by simp, by simp [n1], by simp [MvLaurentPolynomial₂.ev]⟩
  | @insert a t ha ih =>
    intro ht
    obtain ⟨p, h1, h2, h3⟩ := ih (fun i hi => ht (Finset.mem_insert_of_mem hi))
    refine ⟨Finsupp.single (E a) (c a) + p, fun e he => ?_, ?_, fun z => ?_⟩
    · rcases Finset.mem_union.1 (Finsupp.support_add he) with h | h
      · have := Finsupp.support_single_subset h
        rw [Finset.mem_singleton] at this
        rw [this]; exact hd a (ht (Finset.mem_insert_self _ _))
      · exact h1 e h
    · rw [Finset.sum_insert ha]
      refine (n1_add _ _).trans (add_le_add (le_of_eq ?_) h2)
      exact Finsupp.sum_single_index (h := fun _ c => ‖c‖) norm_zero
    · rw [Finset.sum_insert ha, ← h3 z]
      unfold MvLaurentPolynomial₂.ev
      rw [Finsupp.sum_add_index' (fun e => zero_mul _) (fun e a b => add_mul a b _),
        Finsupp.sum_single_index (zero_mul _)]
      rfl

theorem rep_mono {f : (Fin d → ℂ) → ℂ} {a b : ℕ} (h : Rep f a) (hab : a ≤ b) : Rep f b := by
  obtain ⟨p, ⟨h1, h2⟩, h3⟩ := h
  exact ⟨p, ⟨fun e he => (h1 e he).trans (by exact_mod_cast hab),
    h2.trans (Real.exp_le_exp.2 (by exact_mod_cast hab))⟩, h3⟩

theorem rep_const {c : ℂ} (hc : ‖c‖ ≤ 1) : Rep (fun _ : Fin d → ℂ => c) 0 := by
  obtain ⟨p, h1, h2⟩ := mk (d := d) (Finset.univ : Finset Unit) (fun _ _ => 0) (fun _ => c) 0
    (by simp [dg]) (by simpa using hc)
  exact ⟨p, h1, fun z _ => by simp [h2, mon]⟩

theorem rep_mul {f g : (Fin d → ℂ) → ℂ} {a b : ℕ} (hf : Rep f a) (hg : Rep g b) : Rep (fun z => f z * g z) (a + b) := by
  obtain ⟨p, ⟨p1, p2⟩, p3⟩ := hf
  obtain ⟨q, ⟨q1, q2⟩, q3⟩ := hg
  obtain ⟨r, r1, r2⟩ := mk (p.support ×ˢ q.support) (fun i => i.1 + i.2) (fun i => p i.1 * q i.2) (a + b)
    (fun i hi => by
      rw [Finset.mem_product] at hi
      have h1 := p1 _ hi.1; have h2 := q1 _ hi.2
      have : dg (i.1 + i.2) ≤ dg i.1 + dg i.2 := by
        unfold dg; rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun j _ => abs_add_le _ _
      push_cast; omega)
    (by
      rw [Finset.sum_product]
      simp only [norm_mul]
      rw [← Finset.sum_mul_sum]
      push_cast; rw [Real.exp_add]
      exact mul_le_mul p2 q2 (Finset.sum_nonneg fun _ _ => norm_nonneg _) (Real.exp_pos _).le)
  refine ⟨r, r1, fun z hz => ?_⟩
  show r.ev z = f z * g z
  rw [r2, ← p3 z hz, ← q3 z hz, ev_eq, ev_eq, Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => ?_
  have : mon (e + e') z = mon e z * mon e' z := by
    unfold mon; rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => zpow_add₀ (hz i) _ _
  simp only [this]; ring

theorem rep_sub {f g : (Fin d → ℂ) → ℂ} {a b : ℕ} (hf : Rep f a) (hg : Rep g b) : Rep (fun z => f z - g z) (a + b + 1) := by
  obtain ⟨p, ⟨p1, p2⟩, p3⟩ := hf
  obtain ⟨q, ⟨q1, q2⟩, q3⟩ := hg
  obtain ⟨r, r1, r2⟩ := mk (p.support.disjSum q.support) (Sum.elim id id) (Sum.elim p (fun e => -q e)) (a + b + 1)
    (fun i hi => by
      cases i with
      | inl e => have := p1 e (by simpa using hi); simp only [Sum.elim_inl, id_eq]; push_cast; omega
      | inr e => have := q1 e (by simpa using hi); simp only [Sum.elim_inr, id_eq]; push_cast; omega)
    (by
      rw [Finset.sum_disjSum]
      simp only [Sum.elim_inl, Sum.elim_inr, norm_neg]
      rw [← n1_eq, ← n1_eq]; push_cast
      have ha : Real.exp a ≤ Real.exp (a + b) := Real.exp_le_exp.2 (by simp)
      have hb : Real.exp b ≤ Real.exp (a + b) := Real.exp_le_exp.2 (by simp)
      rw [Real.exp_add (a + b : ℝ) 1]
      have := Real.add_one_le_exp (1 : ℝ)
      nlinarith [Real.exp_pos (a + b : ℝ)])
  refine ⟨r, r1, fun z hz => ?_⟩
  show r.ev z = f z - g z
  rw [r2, ← p3 z hz, ← q3 z hz, ev_eq, ev_eq, Finset.sum_disjSum]
  simp [neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]

theorem rep_comp_perm {f : (Fin d → ℂ) → ℂ} {L : ℕ} (π : Equiv.Perm (Fin d)) (hf : Rep f L) :
    Rep (fun z => f (z ∘ π)) L := by
  obtain ⟨p, ⟨p1, p2⟩, p3⟩ := hf
  obtain ⟨r, r1, r2⟩ := mk p.support (fun e j => e (π.symm j)) p L
    (fun e he => le_of_eq_of_le (Equiv.sum_comp π.symm fun j => |e j|) (p1 e he)) p2
  refine ⟨r, r1, fun z hz => ?_⟩
  show r.ev z = f (z ∘ π)
  rw [r2, ← p3 (z ∘ π) (fun i => hz (π i)), ev_eq]
  refine Finset.sum_congr rfl fun e _ => congrArg (p e * ·) ?_
  unfold mon
  rw [← Equiv.prod_comp π fun j => z j ^ e (π.symm j)]
  simp

theorem sym {G : Type*} [Group G] [Fintype G] (P : G → Equiv.Perm (Fin d)) (hP : ∀ σ τ, P (σ * τ) = P σ * P τ)
    {f : (Fin d → ℂ) → ℂ} {L : ℕ} (hf : Rep f L) (hinv : ∀ σ z, f (z ∘ P σ) = f z) :
    ∃ p : MvLaurentPolynomial₂ d, Bd p L ∧ (∀ z, (∀ i, z i ≠ 0) → p.ev z = f z) ∧ ∀ σ z, p.ev (z ∘ P σ) = p.ev z := by
  obtain ⟨p, ⟨p1, p2⟩, p3⟩ := hf
  have hM : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  obtain ⟨r, r1, r2⟩ := mk ((Finset.univ : Finset G) ×ˢ p.support) (fun i j => i.2 ((P i.1).symm j))
    (fun i => p i.2 / (Fintype.card G : ℂ)) L
    (fun i hi => le_of_eq_of_le (Equiv.sum_comp (P i.1).symm fun j => |i.2 j|) (p1 _ (Finset.mem_product.1 hi).2))
    (by
      rw [Finset.sum_product]
      simp only [norm_div, Complex.norm_natCast, ← Finset.sum_div, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [mul_div_cancel_left₀ _ hM.ne']
      exact p2)
  have key : ∀ z, r.ev z = (∑ σ : G, p.ev (z ∘ P σ)) / (Fintype.card G : ℂ) := by
    intro z
    rw [r2, Finset.sum_product, Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [ev_eq, Finset.sum_div]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [div_mul_eq_mul_div]
    congr 2
    unfold mon
    rw [← Equiv.prod_comp (P σ) fun j => z j ^ e ((P σ).symm j)]
    simp
  refine ⟨r, r1, fun z hz => ?_, fun τ z => ?_⟩
  · rw [key, Finset.sum_congr rfl fun σ _ => (p3 (z ∘ P σ) fun i => hz (P σ i)).trans (hinv σ z),
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀]
    exact_mod_cast Fintype.card_ne_zero
  · rw [key, key]
    refine congrArg (· / _) ?_
    rw [← Equiv.sum_comp (Equiv.mulLeft τ) fun σ => p.ev (z ∘ P σ)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Equiv.coe_mulLeft, hP]
    rfl

theorem mon_comp {m : ℕ} (f : Fin m → Fin d) (e : Fin m → ℤ) (z : Fin d → ℂ) (hz : ∀ i, z i ≠ 0) :
    mon (fun j => ∑ k ∈ Finset.univ.filter (fun k => f k = j), e k) z = ∏ k, z (f k) ^ e k := by
  unfold mon
  rw [← Finset.prod_fiberwise (g := f) (f := fun k => z (f k) ^ e k)]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Finset.prod_congr rfl (fun k hk => by rw [(Finset.mem_filter.1 hk).2] :
    ∀ k ∈ Finset.univ.filter (fun k => f k = j), z (f k) ^ e k = z j ^ e k)]
  show z j ^ (∑ k ∈ Finset.univ.filter (fun k => f k = j), e k) = _
  generalize Finset.univ.filter (fun k => f k = j) = u
  induction u using Finset.induction with
  | empty => simp
  | @insert a t ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ (hz j), ih]

theorem pull {m : ℕ} (f : Fin m → Fin d) (c : Fin m → ℂ) (hc : ∀ k, c k ≠ 0) :
    ∃ C : ℕ, ∀ p : MvLaurentPolynomial₂ m, ∃ r : MvLaurentPolynomial₂ d, r.cost ≤ C * p.cost ∧
      ∀ z, (∀ i, z i ≠ 0) → r.ev z = p.ev (fun k => c k * z (f k)) := by
  set a : ℝ := ∑ k, |Real.log ‖c k‖| with ha
  refine ⟨1 + ⌈a⌉₊, fun p => ?_⟩
  obtain ⟨h1, h2, h3⟩ := cost_one_le_bound_and_bd_laurent p
  set L := p.cost
  obtain ⟨r, r1, r2⟩ := mk p.support (fun e j => ∑ k ∈ Finset.univ.filter (fun k => f k = j), e k)
    (fun e => p e * mon e c) ((1 + ⌈a⌉₊) * L)
    (fun e he => by
      have h := h2 e he
      have : dg (fun j => ∑ k ∈ Finset.univ.filter (fun k => f k = j), e k) ≤ dg e := by
        unfold dg; rw [← Finset.sum_fiberwise (g := f) (f := fun k => |e k|)]
        exact Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
      refine this.trans (h.trans ?_)
      exact_mod_cast Nat.le_mul_of_pos_left L (by omega))
    (by
      have hb : ∀ e ∈ p.support, ‖p e * mon e c‖ ≤ ‖p e‖ * Real.exp ((⌈a⌉₊ : ℝ) * L) := by
        intro e he
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have : ‖mon e c‖ = Real.exp (∑ k, (e k : ℝ) * Real.log ‖c k‖) := by
          unfold mon; rw [norm_prod, Real.exp_sum]
          refine Finset.prod_congr rfl fun k _ => ?_
          rw [norm_zpow, ← Real.log_zpow, Real.exp_log (zpow_pos (norm_pos_iff.2 (hc k)) _)]
        rw [this]; refine Real.exp_le_exp.2 (le_trans (Finset.sum_le_sum fun k _ => ?_)
          (le_trans (le_of_eq (Finset.sum_mul Finset.univ (fun k => |Real.log ‖c k‖|) (L : ℝ)).symm)
            (mul_le_mul_of_nonneg_right (Nat.le_ceil a) (Nat.cast_nonneg L))))
        refine (le_abs_self _).trans (le_of_eq_of_le (abs_mul _ _) ?_)
        rw [mul_comm |Real.log ‖c k‖|]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have hk : |e k| ≤ dg e := Finset.single_le_sum (f := fun k => |e k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
        exact_mod_cast hk.trans (h2 e he)
      refine (Finset.sum_le_sum hb).trans ?_
      rw [← Finset.sum_mul]
      push_cast; rw [add_mul, one_mul, Real.exp_add]
      exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le)
  refine ⟨r, cost_laurentPolynomial_size_le_of_bounded (Nat.mul_pos (by omega) h1) r1, fun z hz => ?_⟩
  rw [r2, ev_eq]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [mon_comp f e z hz, mul_assoc]
  refine congrArg (p e * ·) ?_
  unfold mon
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ => (mul_zpow _ _ _).symm

theorem prod_small {ι : Type*} (s : Finset ι) (u : ι → ℂ) {ε : ℝ} (hε : ε ≤ 1) (h0 : 0 ≤ ε)
    (hu : ∀ i ∈ s, ‖u i‖ ≤ ε) :
    ‖1 - ∏ i ∈ s, (1 - u i)‖ ≤ ((2 : ℝ) ^ s.card - 1) * ε ∧ ‖∏ i ∈ s, (1 - u i)‖ ≤ (2 : ℝ) ^ s.card := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
    obtain ⟨i1, i2⟩ := ih fun i hi => hu i (Finset.mem_insert_of_mem hi)
    have hua := hu a (Finset.mem_insert_self _ _)
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
    constructor
    · rw [show 1 - (1 - u a) * ∏ i ∈ t, (1 - u i) = (1 - ∏ i ∈ t, (1 - u i)) + u a * ∏ i ∈ t, (1 - u i) by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      have := mul_le_mul hua i2 (norm_nonneg _) h0
      linarith
    · rw [norm_mul, mul_comm ((2 : ℝ) ^ t.card) 2]
      refine mul_le_mul ((norm_sub_le _ _).trans ?_) i2 (norm_nonneg _) zero_le_two
      rw [norm_one]; linarith

theorem rep_one_sub_prod {ι : Type*} (s : Finset ι) (f : ι → (Fin d → ℂ) → ℂ) {L : ℕ} (hf : ∀ i ∈ s, Rep (f i) L) :
    Rep (fun z => 1 - ∏ i ∈ s, (1 - f i z)) (s.card * (L + 1) + 1) := by
  have h1 : Rep (fun _ : Fin d → ℂ => (1 : ℂ)) 0 := rep_const (by simp)
  have h : Rep (fun z => ∏ i ∈ s, (1 - f i z)) (s.card * (L + 1)) := by
    induction s using Finset.induction with
    | empty => simpa using h1
    | @insert a t ha ih =>
      have := rep_mul (rep_sub h1 (hf a (Finset.mem_insert_self _ _))) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
      simp only [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      exact rep_mono this (by rw [Nat.succ_mul]; omega)
  exact rep_mono (rep_sub h1 h) (by omega)

end ArtinGaloisProofs.sm2_L3
