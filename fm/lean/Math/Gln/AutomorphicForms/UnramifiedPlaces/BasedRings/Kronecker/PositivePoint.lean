import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.Chamber.Basis
set_option autoImplicit false
open Classical
noncomputable section
namespace UnramifiedPlaces.BasedRingRigidity.K
open ChamberAlternants
variable {n : ℕ}
theorem monomial_pow_eq (a : WeightLattice n) (k : ℕ) : tm a ^ k = tm (k • a) := by simp [tm, AddMonoidAlgebra.single_pow]
theorem isUnit_monomial (a : WeightLattice n) : IsUnit (tm a) := .of_mul_eq_one (tm (-a)) (by rw [← monomial_add_weight, add_neg_cancel, monomial_zero_weight])
theorem monomial_injective_laurent : Function.Injective (tm : WeightLattice n → WeightLaurentPolynomials n) := fun a b h => by
  by_contra c
  have := congrArg (fun f : WeightLaurentPolynomials n => f.coeff a) h
  simp [tm, Ne.symm c] at this
theorem single_eq (a : WeightLattice n) (r : ℤ) : (AddMonoidAlgebra.single a r : WeightLaurentPolynomials n) = (r : WeightLaurentPolynomials n) * tm a := by
  rw [← zsmul_eq_mul]; simp [tm]
theorem eq_sum (f : WeightLaurentPolynomials n) : f = ∑ a ∈ f.coeff.support, (f.coeff a : WeightLaurentPolynomials n) * tm a := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single f]
  exact Finset.sum_congr rfl fun a _ => single_eq a _
theorem map_term_addMonoidHom (s : WeightLattice n →+ WeightLattice n) (a : WeightLattice n) : mp s (tm a) = tm (s a) := by simp [mp, tm]
def cs (n : ℕ) : (Fin n →₀ ℕ) →+ WeightLattice n where
  toFun a i := a i
  map_zero' := by ext; simp
  map_add' a b := by ext; simp
def po (n : ℕ) : MvPolynomial (Fin n) ℤ →+* WeightLaurentPolynomials n := AddMonoidAlgebra.mapDomainRingHom ℤ (cs n)
theorem polynomialToLaurent_injective : Function.Injective (po n) := AddMonoidAlgebra.mapDomain_injective fun a b h => by
  ext i; have := congrFun h i; simpa [cs] using this
theorem polynomialToLaurent_monomial (a : Fin n →₀ ℕ) : po n (MvPolynomial.monomial a 1) = tm (cs n a) := AddMonoidAlgebra.mapDomain_single
theorem monomial_mem_range_polynomialToLaurent (a : WeightLattice n) (h : 0 ≤ a) : tm a ∈ (po n).range :=
  ⟨MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i => (a i).toNat) 1, by
    rw [polynomialToLaurent_monomial]; congr 1; ext i; simpa [cs] using h i⟩
theorem clr (f : WeightLaurentPolynomials n) : ∃ k : ℕ, f * tm 1 ^ k ∈ (po n).range := by
  have o : tm (1 : WeightLattice n) ∈ (po n).range := monomial_mem_range_polynomialToLaurent 1 zero_le_one
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add f g p q =>
    obtain ⟨k, p⟩ := p; obtain ⟨l, q⟩ := q
    refine ⟨k + l, ?_⟩
    have : (f + g) * tm 1 ^ (k + l) = f * tm 1 ^ k * tm 1 ^ l + g * tm 1 ^ l * tm 1 ^ k := by ring
    rw [this]; exact add_mem (mul_mem p (pow_mem o _)) (mul_mem q (pow_mem o _))
  | single a r =>
    refine ⟨∑ i, (a i).natAbs, ?_⟩
    rw [single_eq, mul_assoc, monomial_pow_eq, ← monomial_add_weight]
    refine mul_mem (intCast_mem _ _) (monomial_mem_range_polynomialToLaurent _ fun i => ?_)
    have := Finset.single_le_sum (f := fun i => (a i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    simp only [Pi.add_apply, Pi.natCast_apply, Pi.zero_apply, nsmul_eq_mul, mul_one]
    omega
instance ufd : UniqueFactorizationMonoid (WeightLaurentPolynomials n) := by
  let := (po n).toAlgebra
  obtain ⟨r, hr⟩ := monomial_mem_range_polynomialToLaurent (1 : WeightLattice n) zero_le_one
  have e : algebraMap (MvPolynomial (Fin n) ℤ) (WeightLaurentPolynomials n) = po n := rfl
  have : IsLocalization.Away r (WeightLaurentPolynomials n) := .mk r (by rw [e, hr]; exact isUnit_monomial _)
    (fun s => by obtain ⟨k, a, h⟩ := clr s; exact ⟨k, a, by rw [e, hr, h]⟩) fun a b h => ⟨0, by rw [polynomialToLaurent_injective h]⟩
  exact .of_isLocalization (Submonoid.powers r) _
instance icl : IsIntegrallyClosed (WeightLaurentPolynomials n) := inferInstance
instance noe : IsNoetherianRing (WeightLaurentPolynomials n) := Algebra.FiniteType.isNoetherianRing ℤ _
theorem ex_ind {L : Type*} [Field L] [CharZero L] {S : Set L} (hS : ¬ S.Countable) (ι : Type) [Finite ι] : ∃ z : ι → L, AlgebraicIndependent ℤ z ∧ ∀ i, z i ∈ S := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e h => obtain ⟨z, a, b⟩ := h; exact ⟨z ∘ e.symm, a.comp _ e.symm.injective, fun i => b _⟩
  | h_empty => exact ⟨fun _ => 1, algebraicIndependent_empty_type_iff.2 (RingHom.injective_int _), fun i => i.elim⟩
  | @h_option α _ h =>
    obtain ⟨z, a, b⟩ := h
    have : Countable (MvPolynomial α ℤ) := AddMonoidAlgebra.coeff_injective.countable
    have : Countable (Algebra.adjoin ℤ (Set.range z)) := a.aevalEquiv.symm.injective.countable
    obtain ⟨t, s, ht⟩ : ∃ t ∈ S, ¬ IsAlgebraic (Algebra.adjoin ℤ (Set.range z)) t := by
      by_contra! k
      exact hS ((Algebraic.countable (Algebra.adjoin ℤ (Set.range z)) L).mono k)
    refine ⟨fun o => o.elim t z, (a.option_iff_transcendental _).2 ht, ?_⟩
    rintro (_ | i)
    · exact s
    · exact b i
theorem ev_ind {L : Type*} [Field L] {z : Fin n → L} (a : AlgebraicIndependent ℤ z) : ∃ e : WeightLaurentPolynomials n →+* L, Function.Injective e ∧ ∀ a, e (tm a) = ∏ i, z i ^ a i := by
  have z0 : ∀ i, z i ≠ 0 := a.ne_zero
  let c : Multiplicative (WeightLattice n) →* L := ⟨⟨fun a => ∏ i, z i ^ a.toAdd i, by simp⟩, fun x y => by
    simp [zpow_add₀ (z0 _), Finset.prod_mul_distrib]⟩
  let e : WeightLaurentPolynomials n →+* L := (AddMonoidAlgebra.lift ℤ L (WeightLattice n) c).toRingHom
  have t : ∀ a, e (tm a) = ∏ i, z i ^ a i := fun a => by simp [e, c, tm]
  have p : e.comp (po n) = (MvPolynomial.aeval z).toRingHom := by
    refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => ?_
    show e (po n (MvPolynomial.monomial _ 1)) = _
    rw [polynomialToLaurent_monomial, t, Finset.prod_eq_single i] <;> simp +contextual [cs, eq_comm]
  refine ⟨e, (injective_iff_map_eq_zero e).2 fun f h => ?_, t⟩
  obtain ⟨k, g, hg⟩ := clr f
  have : g = 0 := a.eq_zero_of_aeval_eq_zero g (by
    have := RingHom.congr_fun p g
    simp only [RingHom.comp_apply, hg, map_mul, h, zero_mul] at this
    exact this.symm)
  rw [this, map_zero] at hg
  exact ((isUnit_monomial 1).pow k).mul_left_eq_zero.1 hg.symm
theorem ex_ev : ∃ e : WeightLaurentPolynomials n →+* ℂ, Function.Injective e ∧ ∀ a, ‖e (tm a)‖ = 1 := by
  obtain ⟨z, a, b⟩ := ex_ind (S := {z : ℂ | ‖z‖ = 1}) (fun c => Set.not_countable_univ ((c.preimage_circleMap 0 one_ne_zero).mono fun t _ => by simp)) (Fin n)
  obtain ⟨e, i, t⟩ := ev_ind a
  exact ⟨e, i, fun a => by simp [t, show ∀ i, ‖z i‖ = 1 from b]⟩
theorem ex_pos (i : Fin n) : ∃ e : WeightLaurentPolynomials n →+* ℝ, Function.Injective e ∧ (∀ a, 0 < e (tm a)) ∧ ∀ j, e (tm (Pi.single j 1)) ≤ e (tm (Pi.single i 1)) := by
  obtain ⟨z, a, b⟩ := ex_ind (S := Set.Ioi (0 : ℝ)) (fun c => Set.not_countable_univ ((c.preimage Real.exp_injective).mono fun t _ => Real.exp_pos t)) (Fin n)
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ z ⟨i, Finset.mem_univ i⟩
  obtain ⟨e, j, t⟩ := ev_ind (a.comp _ (Equiv.swap i k).injective)
  have s : ∀ j, e (tm (Pi.single j 1)) = z (Equiv.swap i k j) := fun j => by
    rw [t, Finset.prod_eq_single j] <;> simp +contextual
  exact ⟨e, j, fun a => t a ▸ Finset.prod_pos fun i _ => zpow_pos (b _) _, fun j => by rw [s, s, Equiv.swap_apply_left]; exact hk _ (Finset.mem_univ _)⟩
instance auxChoiceValue : CharZero (WeightLaurentPolynomials n) := by
  obtain ⟨e, -, -⟩ := ex_ev (n := n); exact e.charZero
end UnramifiedPlaces.BasedRingRigidity.K
