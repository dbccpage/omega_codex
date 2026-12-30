import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquet.Steps

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays GeneralLinearForms.GodementJacquet GeneralLinearForms.LocalZetaFunction GeneralLinearForms.Main.Top
open GeneralLinearForms.EpsilonFactors₂ (eul')
open GeneralLinearForms.EpsilonFactors₂.Loc (q1 q0 residueCpow_eq_exp residueCpow_ne_zero residueCpow_conj eul'_eq eq_of_eq_on_residueCpow)
open GeneralLinearForms.Proofs₂.PoleOrdersEulerFactor (eul_eval residueCardExp_add residueCardCpow_pow_eq)
open GeneralLinearForms.Proofs₂.PoleOrderIdentity (eulerPolynomial_cons₂ eulerPolynomial_ne_zero₃ natDegree_eulerPolynomial_le)

namespace Laurent
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {F F' : ℂ → ℂ}

theorem zp (j : ℤ) : (fun s => qs v s ^ j) ∈ laurent v := Submodule.subset_span ⟨j, rfl⟩
theorem const_mul_zpow_mem_laurent (a : ℂ) (j : ℤ) : (fun s => a * qs v s ^ j) ∈ laurent v := (laurent v).smul_mem a (zp j)
theorem const (a : ℂ) : (fun _ => a) ∈ laurent v := by simpa using const_mul_zpow_mem_laurent (v := v) a 0

theorem mul (h : F ∈ laurent v) (h' : F' ∈ laurent v) : F * F' ∈ laurent v := by
  induction h using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨j, rfl⟩ := hx
    induction h' using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨l, rfl⟩ := hy
      have := zp (v := v) (j + l)
      simp only [zpow_add₀ (residueCpow_ne_zero _)] at this
      exact this
    | zero => rw [mul_zero]; exact zero_mem _
    | add _ _ _ _ a b => rw [mul_add]; exact add_mem a b
    | smul c _ _ a => rw [mul_smul_comm]; exact (laurent v).smul_mem c a
  | zero => rw [zero_mul]; exact zero_mem _
  | add _ _ _ _ a b => rw [add_mul]; exact add_mem a b
  | smul c _ _ a => rw [smul_mul_assoc]; exact (laurent v).smul_mem c a

theorem poly (h : F ∈ laurent v) (P : ℂ[X]) : (fun s => P.eval (F s)) ∈ laurent v := by
  induction P using Polynomial.induction_on with
  | C a => simpa using const a
  | add P Q a b => simp only [eval_add]; exact add_mem a b
  | monomial i a b =>
    have := mul b h
    simp only [pow_succ, ← mul_assoc, eval_mul, eval_X] at this ⊢
    exact this

theorem self : qs v ∈ laurent v := by simpa using zp (v := v) 1

theorem mem : F ∈ laurent v ↔ ∃ (N : ℕ) (P : ℂ[X]), ∀ s, qs v s ^ N * F s = P.eval (qs v s) := by
  refine ⟨fun h => ?_, fun ⟨N, P, h⟩ => ?_⟩
  · induction h using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨j, rfl⟩ := hx
      refine ⟨(-j).toNat, X ^ j.toNat, fun s => ?_⟩
      rw [eval_pow, eval_X, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (residueCpow_ne_zero s)]
      congr 1; omega
    | zero => exact ⟨0, 0, by simp⟩
    | add _ _ _ _ a b =>
      obtain ⟨N, P, a⟩ := a
      obtain ⟨N', P', b⟩ := b
      exact ⟨N + N', X ^ N' * P + X ^ N * P', fun s => by simp only [eval_add, eval_mul, eval_pow, eval_X, ← a, ← b, Pi.add_apply]; ring⟩
    | smul c _ _ a =>
      obtain ⟨N, P, a⟩ := a
      exact ⟨N, C c * P, fun s => by simp only [eval_mul, eval_C, ← a, Pi.smul_apply, smul_eq_mul]; ring⟩
  · have : F = (fun s => qs v s ^ (-(N : ℤ))) * fun s => P.eval (qs v s) := funext fun s => by
      rw [Pi.mul_apply, ← h, _root_.zpow_neg, zpow_natCast, inv_mul_cancel_left₀ (pow_ne_zero _ (residueCpow_ne_zero s))]
    exact this ▸ mul (zp _) (poly self P)

theorem qs_one_sub (s : ℂ) : qs v (1 - s) = (q v : ℂ)⁻¹ * (qs v s)⁻¹ := by
  rw [qs, qs, show -(1 - s) = -1 + - -s by ring, cpow_add _ _ (q0 v), cpow_neg_one, cpow_neg]

theorem bar (h : F ∈ laurent v) : (fun s => conj (F (conj s))) ∈ laurent v ∧ (fun s => F (1 - s)) ∈ laurent v := by
  induction h using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨j, rfl⟩ := hx
    refine ⟨by simpa [residueCpow_conj] using zp j, ?_⟩
    simpa [qs_one_sub, mul_zpow] using const_mul_zpow_mem_laurent (v := v) ((q v : ℂ) ^ j)⁻¹ (-j)
  | zero => exact ⟨by simpa using const 0, const 0⟩
  | add _ _ _ _ a b => exact ⟨by simp only [Pi.add_apply, map_add]; exact add_mem a.1 b.1, add_mem a.2 b.2⟩
  | smul c _ _ a => exact ⟨by simp only [Pi.smul_apply, smul_eq_mul, map_mul]; exact (laurent v).smul_mem (conj c) a.1, (laurent v).smul_mem c a.2⟩

theorem euler (β : Multiset ℂ) : (fun s => eulerFactorPolynomial β (qs v s)) ∈ laurent v ∧ (fun s => eul' v β (qs v s)) ∈ laurent v := by
  simp only [eul'_eq, eul_eval]
  exact ⟨poly self _, poly (by simpa using const_mul_zpow_mem_laurent (v := v) (q v : ℂ)⁻¹ (-1)) _⟩

theorem peq {P Q : ℂ[X]} {σ : ℝ} (h : ∀ s : ℂ, σ < s.re → P.eval (qs v s) = Q.eval (qs v s)) : P = Q :=
  eq_of_infinite_eval_eq _ _ ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono
    (eq_of_eq_on_residueCpow (A := P.eval) (B := Q.eval) (fun _ _ => P.differentiableAt) (fun _ _ => Q.differentiableAt) h))

theorem same (σ : ℝ) (h : F ∈ laurent v) (h' : F' ∈ laurent v) (e : ∀ s : ℂ, σ < s.re → F s = F' s) : F = F' := by
  obtain ⟨N, P, a⟩ := mem.1 (sub_mem h h')
  obtain rfl : P = 0 := peq (v := v) (σ := σ) fun s hs => by simp [← a, e s hs]
  exact funext fun s => by simpa [residueCpow_ne_zero, sub_eq_zero] using a s

theorem bezout (β : Multiset ℂ) (hβ : SmallRoots v β) : ∃ A ∈ laurent v, ∃ B ∈ laurent v, ∀ s, A s * eulerFactorPolynomial β (qs v s) + B s * eul' v β (qs v s) = 1 := by
  have hq := one_pos.trans (q1 v)
  obtain ⟨a, b, h⟩ : IsCoprime (eulerPolynomial₃ β) (β.map fun z : ℂ => X - C (conj z / q v)).prod := by
    refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).2 fun x => by_contra fun hx => ?_
    simp only [not_or, not_not, coe_aeval_eq_eval, ← eul_eval, eulerFactorPolynomial, eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map, Multiset.map_map,
      Function.comp, eval_sub, eval_X, eval_C, ne_eq] at hx
    obtain ⟨⟨z, hz, e⟩, w, hw, e'⟩ := hx
    have : (q v : ℂ) = z * conj w := by
      rw [sub_eq_zero] at e e'
      rw [e', ← mul_div_assoc, eq_div_iff (q0 v), one_mul] at e
      exact e
    have := congrArg norm this
    rw [norm_mul, RCLike.norm_conj, norm_real, Real.norm_of_nonneg hq.le] at this
    nlinarith [(hβ z hz).2, (hβ w hw).2, sq_nonneg (‖z‖ - ‖w‖)]
  refine ⟨_, poly self a, _, poly self (b * X ^ β.card), fun s => ?_⟩
  have e : ∀ β : Multiset ℂ, (β.map fun z : ℂ => X - C (conj z / q v)).prod.eval (qs v s) = qs v s ^ β.card * eul' v β (qs v s) := fun β => by
    rw [eul'_eq]
    induction β using Multiset.induction_on with
    | empty => simp [eulerFactorPolynomial]
    | cons z β ih =>
      have := residueCpow_ne_zero (v := v) s
      have := q0 v
      simp only [Multiset.map_cons, Multiset.prod_cons, eval_mul, ih, eulerFactorPolynomial, eval_sub, eval_X, eval_C, Multiset.card_cons]
      generalize (Multiset.prod _ : ℂ) = u
      field_simp
      ring
  have := congrArg (eval (qs v s)) h
  simp only [eval_add, eval_mul, e, ← eul_eval, eval_one, eval_pow, eval_X] at this ⊢
  linear_combination this

theorem le_of_eulerPoly_dvd (N : ℕ) (P : ℂ[X]) (β β' : Multiset ℂ) (h0 : (0 : ℂ) ∉ β) (h : X ^ N * eulerPolynomial₃ β' = P * eulerPolynomial₃ β) : β ≤ β' := by
  induction β using Multiset.induction_on generalizing β' with
  | empty => exact zero_le
  | cons z β ih =>
    have hz : z ≠ 0 := fun e => h0 (e ▸ Multiset.mem_cons_self _ _)
    have m : z ∈ β' := by
      have := congrArg (eval z⁻¹) h
      simp only [eulerPolynomial_cons₂, eval_mul, eval_sub, eval_one, eval_C, eval_X, mul_inv_cancel₀ hz, sub_self, zero_mul, mul_zero, eval_pow, ← eul_eval] at this
      obtain ⟨w, hw, e⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 ((mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (inv_ne_zero hz))))
      rwa [(mul_inv_eq_one₀ hz).1 (sub_eq_zero.1 e).symm] at hw
    obtain ⟨β'', rfl⟩ := Multiset.exists_cons_of_mem m
    refine Multiset.cons_le_cons _ (ih _ (fun e => h0 (Multiset.mem_cons_of_mem e)) (mul_left_cancel₀ (a := 1 - C z * X) (fun e => ?_) ?_))
    · simpa using congrArg (eval 0) e
    · rw [eulerPolynomial_cons₂, eulerPolynomial_cons₂] at h; linear_combination h

theorem dvd (β β' : Multiset ℂ) (h0 : (0 : ℂ) ∉ β) (h : F ∈ laurent v) (e : ∀ s, eulerFactorPolynomial β' (qs v s) = F s * eulerFactorPolynomial β (qs v s)) : β ≤ β' := by
  obtain ⟨N, P, a⟩ := mem.1 h
  exact le_of_eulerPoly_dvd N P β β' h0 (peq (v := v) (σ := 0) fun s _ => by simp only [eval_mul, eval_pow, eval_X, ← eul_eval, ← a, e]; ring)

end Laurent

theorem s_laurent (K : Type) [Field K] [NumberField K] [AdeleTopologyProperties K] : St_laurent K := fun _ =>
  ⟨fun _ => Laurent.mem, fun _ h _ h' => Laurent.mul h h', fun _ => Laurent.bar, Laurent.euler, fun σ _ h _ h' => Laurent.same σ h h', Laurent.bezout,
    fun β β' h0 _ => Laurent.dvd β β' h0⟩

end GeneralLinearForms.GodementJacquetLocalFactors
