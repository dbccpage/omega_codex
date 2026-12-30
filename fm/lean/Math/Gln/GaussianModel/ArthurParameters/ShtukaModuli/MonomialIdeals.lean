import Mathlib

noncomputable section
namespace ArthurParameters.Carrier.Monomials
open MvPowerSeries
variable {σ A k : Type} [Fintype σ] [DecidableEq σ] [CommRing A] {f : MvPowerSeries σ A} {N : ℕ}

theorem mem_of_monomials {I : Ideal (MvPowerSeries σ A)} (h : ∀ α, coeff α f ≠ 0 → monomial α 1 ∈ I) : f ∈ I := by
  obtain ⟨s, m, c⟩ : ∃ s : Finset (σ →₀ ℕ), (∀ β ∈ s, monomial β 1 ∈ I) ∧ ∀ α, coeff α f ≠ 0 → ∃ β ∈ s, β ≤ α :=
    ⟨(WellQuasiOrderedLE.finite_of_isAntichain (setOfPred_minimal_antichain fun α => coeff α f ≠ 0)).toFinset, fun β m => h β ((Set.Finite.mem_toFinset _).1 m).1,
      fun α ne => (exists_minimal_le_of_wellFoundedLT (coeff · f ≠ 0) α ne).imp fun _ p => ⟨by simpa using p.2, p.1⟩⟩
  clear h
  induction s using Finset.induction generalizing f with
  | empty => exact Set.mem_of_eq_of_mem (ext (by simpa using c)) I.zero_mem
  | insert β s _ ih =>
    obtain ⟨g, e⟩ : ∃ g : MvPowerSeries σ A, ∀ α, coeff α g = coeff (α + β) f := ⟨fun α => coeff (α + β) f, fun _ => rfl⟩
    refine (I.sub_mem_iff_left (I.mul_mem_right g (m β (by simp)))).1 (ih (by simp_all) fun α ne => ?_)
    by_cases l : β ≤ α <;> simp [coeff_monomial_mul, l, e, tsub_add_cancel_of_le] at ne
    simpa [l] using c α ne

theorem monomial_eq_prod (α : σ →₀ ℕ) : monomial α (1 : A) = ∏ i, X i ^ α i := by simp [X_pow_eq, prod_monomial]

omit [Fintype σ] in
theorem coeff_mem_pow {I : Ideal A} (h : f ∈ I.comap constantCoeff ^ N) (α) : coeff α f ∈ I ^ (N - α.degree) := by
  induction N generalizing f α with
  | zero => simp
  | succ N ih =>
    rw [pow_succ] at h
    refine Submodule.mul_induction_on h (fun a p b q => ?_) fun _ _ p q => by rw [map_add]; exact add_mem p q
    rw [coeff_mul]
    refine sum_mem fun ⟨β, γ⟩ m => ?_
    obtain rfl : β + γ = α := by simpa using m
    obtain rfl | ne := eq_or_ne γ 0
    · exact Ideal.pow_le_pow_right (n := N - β.degree + 1) (by simp; omega) (pow_succ I _ ▸ Ideal.mul_mem_mul (ih p β) q)
    · exact Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right (by have := mt (Finsupp.degree_eq_zero_iff γ).1 ne; rw [map_add]; omega) (ih p β))

theorem mem_pow_iff : f ∈ RingHom.ker constantCoeff ^ N ↔ N ≤ f.order :=
  ⟨fun h => nat_le_order fun α l => Ideal.pow_le_self (I := ⊥) (by omega) (coeff_mem_pow (I := ⊥) h α), fun h => mem_of_monomials fun α ne =>
    Ideal.pow_le_pow_right (Nat.cast_le.1 (h.trans (order_le ne))) (by
      rw [monomial_eq_prod, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
      exact Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (constantCoeff_X i) _)⟩

omit [Fintype σ] in
theorem prime_X [IsDomain A] (i : σ) : Prime (X i : MvPowerSeries σ A) := by
  have this (f : MvPowerSeries σ A) : X i ∣ f ↔ f.weightedOrder (Pi.single i 1) ≠ 0 := by
    rw [X_dvd_iff, ← Order.one_le_iff_ne_zero]
    exact ⟨fun h => nat_le_weightedOrder _ (n := 1) (by simpa [Finsupp.weight_single_one_apply]),
      fun h α z => coeff_eq_zero_of_lt_weightedOrder _ (h.trans_lt' (by simp [Finsupp.weight_single_one_apply, z]))⟩
  exact ⟨fun e => by simpa using congr(coeff (.single i 1) $e), by simp [isUnit_iff_constantCoeff], by simp [this, weightedOrder_mul]; tauto⟩

omit [Fintype σ] in
theorem associated_X [IsDomain A] {i : σ} (pos : 0 < N) (h : Associated (X i ^ N) (f ^ N)) : Associated (X i) f := by
  obtain ⟨g, rfl⟩ := (prime_X i).dvd_of_dvd_pow ((dvd_pow_self _ pos.ne').trans h.dvd)
  obtain ⟨u, e⟩ := h
  rw [mul_pow, mul_right_inj' (pow_ne_zero _ (prime_X i).1)] at e
  exact associated_mul_unit_right _ _ ((isUnit_pow_iff pos.ne').1 (e ▸ u.isUnit))

variable (A) in
def thick (j : σ) (β : σ →₀ ℕ) : Ideal (MvPowerSeries σ A) where
  carrier := {f | ∀ α : σ →₀ ℕ, (∀ i ≠ j, α i ≤ β i) → coeff α f = 0}
  zero_mem' := by simp
  add_mem' := by simp +contextual
  smul_mem' c f h α l := (coeff_mul ..).trans <| Finset.sum_eq_zero fun p m =>
    mul_eq_zero_of_right _ (h _ fun i ne => le_trans (by simp at m; simp [← m]) (l i ne))

def Leads (j : σ) (β : σ →₀ ℕ) (f : MvPowerSeries σ A) : Prop := ∀ α, coeff α f ≠ 0 → (∀ i ≠ j, α i ≤ β i) → β ≤ α

omit [Fintype σ] in
theorem Leads.exists {j β} (h : Leads j β f) : ∃ g, constantCoeff g = coeff β f ∧ f - monomial β 1 * g ∈ thick A j β := by
  obtain ⟨g, e⟩ : ∃ g : MvPowerSeries σ A, ∀ α, coeff α g = coeff (α + β) f := ⟨fun α => coeff (α + β) f, fun _ => rfl⟩
  refine ⟨g, by simpa using e 0, fun α low => ?_⟩
  by_cases l : β ≤ α <;> simp [coeff_monomial_mul, l, e, tsub_add_cancel_of_le]
  exact by_contra fun ne => l (h α ne low)

theorem thick_le {j β} {I : Ideal (MvPowerSeries σ A)} (h : ∀ i ≠ j, X i ^ ((β : σ →₀ ℕ) i + 1) ∈ I) : thick A j β ≤ I := fun f m => mem_of_monomials fun α ne => by
  obtain ⟨i, p, l⟩ : ∃ i ≠ j, β i < α i := by contrapose! ne; exact m α ne
  exact I.mem_of_dvd ((pow_dvd_pow _ l).trans (monomial_eq_prod (A := A) α ▸ Finset.dvd_prod_of_mem (fun i => X i ^ α i) (Finset.mem_univ i))) (h i p)

variable [Field k] [IsAlgClosed k]

theorem degree_le {P Q : Polynomial k} {D : ℤ} (ne : P ≠ 0) (h : ∀ᶠ c in .cofinite, Q.eval (-c⁻¹) = c ^ D * P.eval c) : P.natDegree + D ≤ 0 := by
  by_contra! pos
  obtain ⟨m, e⟩ := Int.eq_succ_of_zero_lt pos
  have : P.reverse = .X ^ (m + 1) * Q.comp (-.X) := Polynomial.eq_of_infinite_eval_eq _ _ <| ((Filter.frequently_cofinite_iff_infinite.1
      (h.and (Filter.eventually_cofinite_ne 0)).frequently).image inv_injective.injOn).mono <| by
    rintro _ ⟨c, ⟨h, z⟩, rfl⟩
    have := invertibleOfNonzero z
    have r := Polynomial.eval₂_reverse_mul_pow (.id k) c P
    simp only [Polynomial.eval₂_id, invOf_eq_inv] at r
    have s : c ^ (m + 1) = c ^ P.natDegree * c ^ D := by rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ z, e]; rfl
    simp [h, ← r, s]; field_simp
  exact ne (by simpa using congr(($this).coeff 0))

variable [Algebra k A] [Algebra.FiniteType k A]

variable (k) in
theorem exists_point (M : Ideal A) [M.IsMaximal] : ∃ a : A →ₐ[k] k, RingHom.ker a = M := by
  let := Ideal.Quotient.field M
  have := finite_of_finite_type_of_isJacobsonRing k (A ⧸ M)
  exact ⟨(IsAlgClosed.lift : A ⧸ M →ₐ[k] k).comp (Ideal.Quotient.mkₐ k M), Ideal.ext fun _ => (_root_.map_eq_zero IsAlgClosed.lift).trans Ideal.Quotient.eq_zero_iff_mem⟩

theorem eq_zero_of_points [IsReduced A] {c : A} (h : ∀ a : A →ₐ[k] k, a c = 0) : c = 0 :=
  ((isJacobsonRing_of_finiteType (A := k) (B := A)).out Ideal.isRadical_bot).le (Ideal.mem_sInf.2 fun M ⟨_, _⟩ => (exists_point k M).elim fun a e => e.le (h a))

end ArthurParameters.Carrier.Monomials
