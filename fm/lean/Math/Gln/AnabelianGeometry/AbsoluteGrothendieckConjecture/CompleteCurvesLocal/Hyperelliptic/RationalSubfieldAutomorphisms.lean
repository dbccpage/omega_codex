import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.HyperellipticInvolution
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.Divisors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PrincipalDivisors

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.HyperellipticCase
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Polynomial
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M] [Algebra (RatFunc k) M]
  [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]

theorem exists_ord_aeval_eq_mul_at_poles (t : M) (r : k[X]) (hr : r ≠ 0) : ∃ n : ℕ, ∀ Q : Place k M, ord Q t < 0 →
    aeval t r ≠ 0 ∧ ord Q (aeval t r) = n * ord Q t := by
  induction h : r.natDegree using Nat.strong_induction_on generalizing r with
  | _ m ih =>
  by_cases h0 : r.divX = 0
  · refine ⟨0, fun Q _ => ?_⟩
    have e := divX_eq_zero_iff.mp h0
    have hc : r.coeff 0 ≠ 0 := fun c => hr (by rw [e, c, C_0])
    rw [e, aeval_C, ord_const]
    exact ⟨by simpa using hc, by simp⟩
  obtain ⟨n, hn⟩ := ih _ (h ▸ natDegree_lt_natDegree h0 (degree_divX_lt hr)) r.divX h0 rfl
  refine ⟨n + 1, fun Q hQ => ?_⟩
  obtain ⟨h1, h2⟩ := hn Q hQ
  have ht : t ≠ 0 := by rintro rfl; simp [ord_zero] at hQ
  have e : aeval t r = aeval t r.divX * t + algebraMap k M (r.coeff 0) := by
    conv_lhs => rw [← divX_mul_X_add r]
    simp
  have h3 : ord Q (aeval t r.divX * t) = (n + 1 : ℕ) * ord Q t := by
    rw [ord_mul Q h1 ht, h2]; push_cast; ring
  have h4 : ord Q (aeval t r.divX * t) < ord Q (algebraMap k M (r.coeff 0)) := by
    rw [h3, ord_const]
    exact mul_neg_of_pos_of_neg (by positivity) hQ
  obtain ⟨h5, h6⟩ := ord_add_of_lt Q (mul_ne_zero h1 ht) (Or.inr h4)
  rw [e]
  exact ⟨h5, h6.trans h3⟩

theorem mem_place_of_poles_of_mem_adjoin {t z : M} (hz : z ∈ k⟮t⟯) {P Q : Place k M} (hP : t ∉ P.1) (hQ : t ∉ Q.1) (h : z ∈ Q.1) :
    z ∈ P.1 := by
  rw [mem_iff_ord, not_le] at hP hQ
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff k z).mp hz
  by_cases hr : r = 0
  · simp [hr]
  by_cases hs : s = 0
  · simp [hs]
  obtain ⟨n, hn⟩ := exists_ord_aeval_eq_mul_at_poles t r hr
  obtain ⟨m, hm⟩ := exists_ord_aeval_eq_mul_at_poles t s hs
  rw [mem_iff_ord, ord_div _ (hn _ hQ).1 (hm _ hQ).1, (hn _ hQ).2, (hm _ hQ).2] at h
  rw [mem_iff_ord, ord_div _ (hn _ hP).1 (hm _ hP).1, (hn _ hP).2, (hm _ hP).2]
  have h1 : (n : ℤ) ≤ m := by nlinarith
  nlinarith

def placePreimage (σ : M ≃ₐ[k] M) (P : Place k M) : Place k M :=
  ⟨P.1.comap (σ : M →+* M), fun c => by
    show σ (algebraMap k M c) ∈ P.1
    rw [σ.commutes]; exact P.2.1 c, fun h => P.2.2 (by
      rw [eq_top_iff]
      intro z _
      have h1 : σ.symm z ∈ P.1.comap (σ : M →+* M) := by rw [h]; trivial
      have h2 : σ (σ.symm z) ∈ P.1 := h1
      rwa [σ.apply_symm_apply] at h2)⟩

theorem mem_placePreimage (σ : M ≃ₐ[k] M) (P : Place k M) (z : M) : z ∈ (placePreimage σ P).1 ↔ σ z ∈ P.1 := Iff.rfl

theorem at_most_two_poles_of_finrank_two {t : M} (h2 : Module.finrank k⟮t⟯ M = 2) {P Q R : Place k M} (hP : t ∉ P.1) (hQ : t ∉ Q.1)
    (hR : t ∉ R.1) : P = Q ∨ P = R ∨ Q = R := by
  classical
  by_contra hc
  simp only [not_or] at hc
  have ht : Transcendental k t := fun ha => by
    obtain ⟨c, rfl⟩ := const_of_algebraic ha
    exact hP (P.2.1 c)
  have h3 := (poleDivisorDegree_holds₂ t ht).2
  rw [mem_iff_ord, not_le] at hP hQ hR
  have hf : (Function.support fun V : Place k M => max 0 (-ord V t)).Finite :=
    (ord_finite t).subset fun V hV h => hV (by simp [show ord V t = 0 from h])
  rw [h2, finsum_eq_sum _ hf] at h3
  have h4 : ∑ V ∈ ({P, Q, R} : Finset (Place k M)), max 0 (-ord V t) ≤ ∑ V ∈ hf.toFinset, max 0 (-ord V t) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun V hV => hf.mem_toFinset.mpr ?_) fun V _ _ => le_max_left _ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hV
    show max 0 (-ord V t) ≠ 0
    rcases hV with rfl | rfl | rfl <;> omega
  rw [Finset.sum_insert (by simp [hc.1, hc.2.1]), Finset.sum_pair hc.2.2] at h4
  have h5 : ((2 : ℕ) : ℤ) = ∑ V ∈ hf.toFinset, max 0 (-ord V t) := h3
  omega

theorem key_exists_fixed_place_of_finrank_eq_two (σ : M ≃ₐ[k] M) (ho : Odd (orderOf σ)) {t : M} (h2 : Module.finrank k⟮t⟯ M = 2)
    (hσ : σ t ∈ k⟮t⟯) {P : Place k M} (hP : t ∉ P.1) (hP' : σ t ∉ P.1) :
    ∃ V : Place k M, ∀ z : M, z ∈ V.1 ↔ σ z ∈ V.1 := by
  have st : ∀ Q : Place k M, t ∉ Q.1 → t ∉ (placePreimage σ Q).1 := fun Q hQ h => hP' (mem_place_of_poles_of_mem_adjoin hσ hP hQ h)
  rcases at_most_two_poles_of_finrank_two h2 hP (st _ hP) (st _ (st _ hP)) with h | h | h
  · exact ⟨P, fun z => by rw [← mem_placePreimage, ← h]⟩
  · have h1 : ∀ z, z ∈ P.1 ↔ σ (σ z) ∈ P.1 := fun z => by rw [← mem_placePreimage, ← mem_placePreimage, ← h]
    have h3 : ∀ (m : ℕ) z, z ∈ P.1 ↔ (σ ^ (2 * m)) z ∈ P.1 := fun m z => by
      induction m with
      | zero => simp
      | succ m ih => rw [ih, h1, show 2 * (m + 1) = 2 * m + 1 + 1 by ring, pow_succ', pow_succ']; rfl
    obtain ⟨m, hm⟩ := ho
    refine ⟨P, fun z => ?_⟩
    rw [h3 (m + 1), show 2 * (m + 1) = 2 * m + 1 + 1 by ring, pow_succ', ← hm, pow_orderOf_eq_one, mul_one]
  · exact ⟨placePreimage σ P, fun z => by rw [← mem_placePreimage σ (placePreimage σ P), ← h]⟩

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.HyperellipticCase
