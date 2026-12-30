import Gln.AutomorphicForms.GeneralLinear.BridgeRamanujan.Basic
import Gln.AutomorphicForms.GeneralLinear.BridgeTransfers.Statement

open Filter Topology Polynomial

noncomputable section
namespace GeneralLinearForms.AdelicTransferComparison
open GeneralLinearForms.RamanujanBridge

theorem prod_eq {R : Type} [CommRing R] {n : ℕ} (f : Fin n → R) : prod f = ∏ i, f i := by
  rw [← List.prod_ofFn, prod]
  induction List.ofFn f with
  | nil => rfl
  | cons x l h => exact congrArg (x * ·) h

theorem nonneg_map {C C' : Type} [CommRing C] [CommRing C'] [TopologicalSpace C] [TopologicalSpace C'] (Ψ : C ≃+* C') (h : Continuous Ψ) {x : C}
    (k : Nonneg x) : Nonneg (Ψ x) :=
  map_mem_closure h k fun x ⟨M, m, h⟩ => ⟨M, m, by simpa using congrArg Ψ h⟩

theorem nonneg_iff (z : ℂ) : Nonneg z ↔ ∃ r : ℝ, 0 ≤ r ∧ z = r := by
  constructor
  · intro h
    have c : IsClosed {z : ℂ | 0 ≤ z.re ∧ z.im = 0} :=
      (isClosed_le continuous_const Complex.continuous_re).inter (isClosed_eq Complex.continuous_im continuous_const)
    have := c.closure_subset_iff.2 (fun x (hx : ∃ M m, nat (M + 1) * x = nat m) => by
      obtain ⟨M, m, k⟩ := hx
      rw [nat_eq, nat_eq] at k
      have e : x = ((m / (M + 1 : ℕ) : ℝ) : ℂ) := by
        rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast, eq_div_iff (Nat.cast_ne_zero.2 M.succ_ne_zero), mul_comm]; exact k
      rw [e]
      exact ⟨by rw [Complex.ofReal_re]; positivity, Complex.ofReal_im _⟩) h
    exact ⟨z.re, this.1, Complex.ext rfl this.2⟩
  · rintro ⟨r, h, rfl⟩
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨p, h1, h2⟩ := exists_rat_btwn (lt_add_of_pos_right r hε)
    have p0 : 0 ≤ p := by exact_mod_cast h.trans h1.le
    refine ⟨((p : ℝ) : ℂ), ⟨p.den - 1, p.num.natAbs, ?_⟩, ?_⟩
    · rw [nat_eq, nat_eq, Nat.sub_add_cancel p.den_pos, Nat.cast_natAbs, abs_of_nonneg (Rat.num_nonneg.2 p0)]
      exact_mod_cast Rat.den_mul_eq_num p
    · rw [Complex.dist_of_im_eq (by simp), Complex.ofReal_re, Complex.ofReal_re, Real.dist_eq, abs_lt]
      constructor <;> linarith

theorem pos_iff (z : ℂ) : Pos z ↔ ∃ r : ℝ, 0 < r ∧ z = r :=
  ⟨fun ⟨h, k⟩ => let ⟨r, a, b⟩ := (nonneg_iff z).1 k; ⟨r, a.lt_of_ne' fun e => h (by rw [b, e]; rfl), b⟩,
    fun ⟨r, a, b⟩ => ⟨b ▸ Complex.ofReal_ne_zero.2 a.ne', (nonneg_iff z).2 ⟨r, a.le, b⟩⟩⟩

theorem isPower_rpow (x : ℝ) : IsPower fun z : ℂ => ((z.re ^ (-x) : ℝ) : ℂ) where
  cont := Complex.continuous_ofReal.comp_continuousOn (Complex.continuous_re.continuousOn.rpow_const fun z h => by
    obtain ⟨r, a, rfl⟩ := (pos_iff z).1 h
    exact .inl a.ne')
  pos := fun z h => by
    obtain ⟨r, a, rfl⟩ := (pos_iff z).1 h
    exact (pos_iff _).2 ⟨_, Real.rpow_pos_of_pos a _, rfl⟩
  mul := fun z w h k => by
    obtain ⟨r, a, rfl⟩ := (pos_iff z).1 h
    obtain ⟨s, b, rfl⟩ := (pos_iff w).1 k
    show ((((r : ℂ) * s).re ^ (-x) : ℝ) : ℂ) = (r ^ (-x) : ℝ) * (s ^ (-x) : ℝ)
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re, Real.mul_rpow a.le b.le]

theorem IsPower.rpow {χ : ℂ → ℂ} (h : IsPower χ) : ∃ x : ℝ, ∀ t : ℝ, 0 < t → χ t = (t ^ (-x) : ℝ) := by
  have p (u : ℝ) : Pos ((Real.exp u : ℝ) : ℂ) := (pos_iff _).2 ⟨_, Real.exp_pos u, rfl⟩
  choose r r0 hr using fun u => (pos_iff _).1 (h.pos _ (p u))
  have rc : Continuous r := by
    have : r = fun u => (χ (Real.exp u : ℝ)).re := funext fun u => by rw [hr]; rfl
    rw [this]
    exact Complex.continuous_re.comp (h.cont.comp_continuous (Complex.continuous_ofReal.comp Real.continuous_exp) p)
  let L : ℝ →+ ℝ := .mk' (fun u => Real.log (r u)) fun u w => by
    rw [← Real.log_mul (r0 u).ne' (r0 w).ne']
    refine congrArg _ (Complex.ofReal_injective ?_)
    rw [Complex.ofReal_mul, ← hr, ← hr, ← hr, Real.exp_add, Complex.ofReal_mul]
    exact h.mul _ _ (p u) (p w)
  have Lc : Continuous L := rc.log fun u => (r0 u).ne'
  refine ⟨-L 1, fun t ht => ?_⟩
  have e := map_real_smul L Lc (Real.log t) 1
  rw [smul_eq_mul, smul_eq_mul, mul_one] at e
  rw [neg_neg, Real.rpow_def_of_pos ht, ← e]
  show _ = ((Real.exp (Real.log (r _)) : ℝ) : ℂ)
  rw [Real.exp_log (r0 _), ← hr, Real.exp_log ht]

theorem IsPower.map {C C' : Type} [CommRing C] [CommRing C'] [TopologicalSpace C] [TopologicalSpace C'] (Ψ : C ≃+* C') (h : Continuous Ψ) (k : Continuous Ψ.symm)
    {χ : C → C} (p : IsPower χ) : IsPower fun z => Ψ (χ (Ψ.symm z)) :=
  have a {x : C'} (q : Pos x) : Pos (Ψ.symm x) := ⟨Ψ.symm.map_ne_zero_iff.2 q.1, nonneg_map _ k q.2⟩
  { cont := h.comp_continuousOn (p.cont.comp k.continuousOn fun _ => a)
    pos := fun _ q => ⟨Ψ.map_ne_zero_iff.2 (p.pos _ (a q)).1, nonneg_map _ h (p.pos _ (a q)).2⟩
    mul := fun t u q r => (congrArg Ψ ((congrArg χ (map_mul Ψ.symm t u)).trans (p.mul _ _ (a q) (a r)))).trans (map_mul Ψ _ _) }

def ch (a : Multiset ℂ) (x : ℂ) : ℂ := (a.map (x - ·)).prod

theorem eq_of_ch_eq {a b : Multiset ℂ} (h : ∀ x, ch a x = ch b x) : a = b := by
  rw [← roots_multiset_prod_X_sub_C a, ← roots_multiset_prod_X_sub_C b]
  refine congrArg _ (Polynomial.funext fun x => ?_)
  simpa [ch, eval_multiset_prod] using h x
theorem charPolyValue_sum {ι : Type} (s : Finset ι) (a : ι → Multiset ℂ) (x : ℂ) : ch (∑ i ∈ s, a i) x = ∏ i ∈ s, ch (a i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s h k => rw [Finset.sum_insert h, Finset.prod_insert h, ← k, ch, Multiset.map_add, Multiset.prod_add]; rfl
theorem charPolyValue_map {n : ℕ} (α : Fin n → ℂ) (f : ℂ → ℂ) (x : ℂ) : ch ((Finset.univ.val.map α).map f) x = ∏ i, (x - f (α i)) := by
  rw [ch, Multiset.map_map, Multiset.map_map]; rfl
theorem ch_bind_eq_prod {n : ℕ} (α : Fin n → ℂ) (f : ℂ → Multiset ℂ) (x : ℂ) : ch ((Finset.univ.val.map α).bind f) x = ∏ i, ch (f (α i)) x := by
  rw [ch, Multiset.map_bind, Multiset.prod_bind, Multiset.map_map]; rfl
theorem ch_nthRoots_eq_pow_sub {m : ℕ} (h : 0 < m) (z x : ℂ) : ch (nthRoots m z) x = x ^ m - z := by
  have := congrArg (eval x) (prod_multiset_X_sub_C_of_monic_of_roots_card_eq (monic_X_pow_sub_C z h.ne') IsAlgClosed.card_roots_eq_natDegree)
  simpa [ch, eval_multiset_prod, nthRoots] using this
theorem exists_fn {n : ℕ} {a : Multiset ℂ} (h : a.card = n) : ∃ α : Fin n → ℂ, a = Finset.univ.val.map α := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep a
  have hl : l.length = n := h
  refine ⟨fun i => l.get (i.cast hl.symm), ?_⟩
  rw [Fin.univ_val_map, ← List.ofFn_congr hl, List.ofFn_get]
  rfl

end GeneralLinearForms.AdelicTransferComparison
