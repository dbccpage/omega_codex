import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Family.Tangent
open MvPolynomial

variable {σ τ k : Type} [Field k]

theorem exists_eq_pow [IsAlgClosed k] {f : MvPolynomial σ k} {n : ℕ} (hf : f.IsHomogeneous n)
    (hn : n ≠ 0) (h0 : f ≠ 0) (h : ∀ i, pderiv i f = 0) :
    ∃ m < n, ∃ p ≠ 0, ∃ r : MvPolynomial σ k, r.IsHomogeneous m ∧ f = r ^ p := by
  classical
  obtain ⟨p, _⟩ := CharP.exists k
  have hdvd : ∀ d ∈ f.support, ∀ i, p ∣ d i := by
    intro d hd i
    by_cases hi : d i = 0
    · simp [hi]
    obtain ⟨e, rfl⟩ : ∃ e, d = e + Finsupp.single i 1 :=
      ⟨_, (Finsupp.sub_add_single_one_cancel hi).symm⟩
    have := coeff_pderiv (i := i) f e
    rw [← CharP.cast_eq_zero_iff k]
    simpa [h, mem_support_iff.1 hd] using this
  have hroot : ∀ d ∈ f.support, ∃ e : σ →₀ ℕ, p • e = d := fun d hd =>
    ⟨d.mapRange (· / p) (by simp), by ext i; simpa using Nat.mul_div_cancel' (hdvd d hd i)⟩
  choose! e he using hroot
  have hdeg : ∀ d ∈ f.support, p * (e d).degree = n := fun d hd => by
    rw [← smul_eq_mul, ← map_nsmul, he d hd, Finsupp.degree_eq_weight_one]
    exact hf (mem_support_iff.1 hd)
  obtain ⟨d, hd⟩ := support_nonempty.2 h0
  have hp : p.Prime := CharP.char_prime_of_ne_zero k (left_ne_zero_of_mul (hdeg d hd ▸ hn))
  have := Fact.mk hp
  choose c hc using fun x : k => IsAlgClosed.exists_pow_nat_eq x hp.pos
  refine ⟨n / p, Nat.div_lt_self (by omega) hp.one_lt, p, hp.ne_zero,
    ∑ d ∈ f.support, monomial (e d) (c (f.coeff d)), .sum _ _ _ fun d hd => ?_, ?_⟩
  · exact isHomogeneous_monomial _ (by rw [← hdeg d hd, Nat.mul_div_cancel_left _ hp.pos])
  · rw [sum_pow_char]
    exact f.as_sum.trans (Finset.sum_congr rfl fun d hd => by rw [monomial_pow, he d hd, hc])

theorem exists_nonsingular_relation [IsAlgClosed k] {S : Set (σ → k)} (hS : S.Nonempty)
    {f : MvPolynomial σ k} {n : ℕ} (hf : f.IsHomogeneous n) (h0 : f ≠ 0)
    (h : ∀ x ∈ S, eval x f = 0) : ∃ (r : MvPolynomial σ k) (m : ℕ), r.IsHomogeneous m ∧
      (∀ x ∈ S, eval x r = 0) ∧ ∃ i, ∃ x ∈ S, eval x (pderiv i r) ≠ 0 := by
  induction n using Nat.strong_induction_on generalizing f with | _ n ih
  have hn : n ≠ 0 := by
    rintro rfl
    obtain ⟨c, rfl⟩ : ∃ c, f = C c := ⟨_, totalDegree_eq_zero_iff_eq_C.1 (hf.totalDegree h0)⟩
    exact h0 (by simpa using h _ hS.some_mem)
  by_cases! hd : ∀ i, pderiv i f = 0
  · obtain ⟨m, hm, p, hp, r, hr, rfl⟩ := exists_eq_pow hf hn h0 hd
    exact ih m hm hr (ne_zero_pow hp h0) fun x hx => by simpa [hp] using h x hx
  obtain ⟨i, hi⟩ := hd
  by_cases! hv : ∀ x ∈ S, eval x (pderiv i f) = 0
  · exact ih (n - 1) (by omega) hf.pderiv hi hv
  · exact ⟨f, n, hf, h, i, hv⟩

def HilbertLE (D : Set (σ → k)) (m N : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (f : ι → MvPolynomial σ k), (∀ i, (f i).IsHomogeneous m) →
    N < Fintype.card ι → ∃ c : ι → k, c ≠ 0 ∧ ∀ x ∈ D, ∑ i, c i * eval x (f i) = 0

theorem exists_relation {D : Set (σ → k)} {g n : ℕ} (h : ∀ j, HilbertLE D (2 ^ j) ((2 ^ j * n) ^ g))
    (I : Fin (g + 2) → σ) : ∃ (f : MvPolynomial (Fin (g + 2)) k) (m : ℕ), f.IsHomogeneous m ∧
      f ≠ 0 ∧ ∀ x ∈ D, eval (x ∘ I) f = 0 := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, (2 ^ g * n) ^ g < 2 ^ j := ⟨_, Nat.lt_two_pow_self⟩
  let d (e : Fin (g + 1) → Fin (2 ^ j)) : Fin (g + 2) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (Fin.cons (2 ^ (j + g) - ∑ i, (e i).val) fun i => e i)
  have hd : Function.Injective d := fun e e' he => by
    ext i
    simpa [d] using DFunLike.congr_fun he i.succ
  have hdeg (e) : (d e).degree = 2 ^ (j + g) := by
    have : ∑ i, (e i).val ≤ 2 ^ (j + g) := by
      refine (Finset.sum_le_sum fun i _ => (e i).2.le).trans ?_
      simpa [pow_add, mul_comm] using g.lt_two_pow_self
    rw [Finsupp.degree_eq_sum]
    simp [d, this]
  obtain ⟨c, hc, hD⟩ := h (j + g) _ (fun e => rename I (monomial (d e) 1))
    (fun e => (isHomogeneous_monomial _ (hdeg e)).rename_isHomogeneous) (by
      simp only [Fintype.card_fun, Fintype.card_fin]
      rw [pow_add, mul_assoc, mul_pow, pow_succ]
      gcongr)
  refine ⟨∑ e, monomial (d e) (c e), _, .sum _ _ _ fun e _ => isHomogeneous_monomial _ (hdeg e),
    fun h0 => hc (_root_.funext fun e => ?_), fun x hx => ?_⟩
  · simpa [coeff_sum, hd.eq_iff] using congr(($h0).coeff (d e))
  · simpa only [map_sum, eval_rename, eval_monomial, one_mul] using hD x hx

variable [Fintype σ] [Fintype τ]

def differential (x v : σ → k) (f : MvPolynomial σ k) : k := ∑ i, eval x (pderiv i f) * v i

section
variable (x v : σ → k) (f f' : MvPolynomial σ k) (c : k)

@[simp] theorem differential_C : differential x v (C c) = 0 := by simp [differential]

@[simp] theorem differential_zero : differential x v 0 = 0 := by simp [differential]

@[simp] theorem differential_X (i : σ) : differential x v (X i) = v i := by
  classical
  simp [differential, Pi.single_apply]

@[simp] theorem differential_add :
    differential x v (f + f') = differential x v f + differential x v f' := by
  simp [differential, add_mul, Finset.sum_add_distrib]

@[simp] theorem differential_mul : differential x v (f * f') =
    eval x f * differential x v f' + eval x f' * differential x v f := by
  simp [differential, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

@[simp] theorem differential_sum {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ k) :
    differential x v (∑ i ∈ s, f i) = ∑ i ∈ s, differential x v (f i) :=
  map_sum (AddMonoidHom.mk' _ (differential_add x v)) _ _

theorem differential_rename (I : τ → σ) (f : MvPolynomial τ k) :
    differential x v (rename I f) = differential (x ∘ I) (v ∘ I) f := by
  induction f using MvPolynomial.induction_on <;> simp [*, eval_rename]

end

theorem finrank_le_of_dependent {T : Submodule k (σ → k)} {r : ℕ} (h : ∀ I : Fin (r + 1) → σ,
    ∃ c : Fin (r + 1) → k, c ≠ 0 ∧ ∀ v ∈ T, ∑ i, c i * v (I i) = 0) : Module.finrank k T ≤ r := by
  let φ (a : σ) : Module.Dual k T := LinearMap.proj a ∘ₗ T.subtype
  have hφ : Submodule.span k (Set.range φ) = ⊤ := Submodule.span_eq_top_of_ne_zero fun v hv => by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 (mt Submodule.coe_eq_zero.1 hv)
    exact ⟨φ a, ⟨a, rfl⟩, ha⟩
  by_contra! hr
  rw [← Subspace.dual_finrank_eq, ← finrank_top, ← hφ] at hr
  obtain ⟨f, hf, -, hind⟩ := Submodule.exists_fun_fin_finrank_span_eq k (Set.range φ)
  choose I hI using hf
  obtain ⟨c, hc, hT⟩ := h (I ∘ Fin.castLE hr)
  refine hc (_root_.funext
    (Fintype.linearIndependent_iff.1 (hind.comp _ (Fin.castLE_injective hr)) c ?_))
  ext v
  simpa [← hI, φ] using hT v v.2

theorem exists_finrank_le [IsAlgClosed k] {D : Set (σ → k)} (hD : D.Nonempty) {g n : ℕ}
    (hH : ∀ j, HilbertLE D (2 ^ j) ((2 ^ j * n) ^ g)) (T : (σ → k) → Submodule k (σ → k))
    (hT : ∀ (f : MvPolynomial σ k) (m : ℕ), f.IsHomogeneous m → (∀ x ∈ D, eval x f = 0) →
      ∀ x ∈ D, ∀ v ∈ T x, differential x v f = 0) : ∃ x ∈ D, Module.finrank k (T x) ≤ g + 1 := by
  classical
  have key (s : Finset (Fin (g + 2) → σ)) : ∃ (h : MvPolynomial σ k) (m : ℕ), h.IsHomogeneous m ∧
      (∃ x ∈ D, eval x h ≠ 0) ∧ ∀ x ∈ D, eval x h ≠ 0 → ∀ I ∈ s,
        ∃ c : Fin (g + 2) → k, c ≠ 0 ∧ ∀ v ∈ T x, ∑ i, c i * v (I i) = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, 0, isHomogeneous_one _ _, ⟨_, hD.some_mem, by simp⟩, by simp⟩
    | insert I s _ ih =>
      obtain ⟨h, m, hh, hne, hs⟩ := ih
      obtain ⟨f, _, hf, hf0, hfD⟩ := exists_relation hH I
      obtain ⟨r, _, hr, hrD, i, _, ⟨y, hy, rfl⟩, hi⟩ := exists_nonsingular_relation
        (S := (· ∘ I) '' {x ∈ D | eval x h ≠ 0}) (.image _ hne) hf hf0
        (Set.forall_mem_image.2 fun x hx => hfD x hx.1)
      refine ⟨h * rename I (pderiv i r), _, hh.mul hr.pderiv.rename_isHomogeneous,
        ⟨y, hy.1, ?_⟩, fun x hx hx0 => ?_⟩
      · rw [map_mul, eval_rename]
        exact mul_ne_zero hy.2 hi
      rw [map_mul, eval_rename, mul_ne_zero_iff] at hx0
      refine (Finset.forall_mem_insert ..).2 ⟨⟨fun i => eval (x ∘ I) (pderiv i r),
        Function.ne_iff.2 ⟨i, hx0.2⟩, fun v hv => ?_⟩, hs x hx hx0.1⟩
      have := hT (h * rename I r) _ (hh.mul hr.rename_isHomogeneous) (fun z hz => by
        rw [map_mul, eval_rename, mul_eq_zero, or_iff_not_imp_left]
        exact fun hz0 => hrD _ ⟨z, ⟨hz, hz0⟩, rfl⟩) x hx v hv
      rw [differential_mul, eval_rename, hrD _ ⟨x, ⟨hx, hx0.1⟩, rfl⟩, zero_mul, add_zero,
        differential_rename] at this
      exact (mul_eq_zero.1 this).resolve_left hx0.1
  obtain ⟨h, -, -, ⟨x, hx, hx0⟩, hs⟩ := key Finset.univ
  exact ⟨x, hx, finrank_le_of_dependent fun I => hs x hx hx0 I (Finset.mem_univ I)⟩

end MainClauses.AnabelianReciprocity.ProP.Family.Tangent
