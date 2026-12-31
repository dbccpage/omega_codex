import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.TraitExistence
open IsLocalRing

open Polynomial in
theorem exists_splitting (A : Type) [CommRing A] [IsNoetherianRing A] {Q : Polynomial A} (m : Q.Monic) :
    ∃ (A' : Type) (_ : CommRing A') (_ : IsNoetherianRing A') (φ : A →+* A'),
      Function.Injective φ ∧ φ.IsIntegral ∧ (Q.map φ).Splits := by
  classical
  suffices H : ∀ (n : ℕ) (A : Type) [CommRing A] [IsNoetherianRing A] (Q : A[X]), Q.Monic → Q.natDegree = n →
      ∃ (A' : Type) (_ : CommRing A') (_ : IsNoetherianRing A') (φ : A →+* A'),
        Function.Injective φ ∧ φ.IsIntegral ∧ (Q.map φ).Splits from H _ A Q m rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A _ _ Q m hn
  by_cases h0 : n = 0
  · have hQ : Q = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero (hn.trans h0)]
      have : Q.coeff 0 = 1 := by
        have := m.leadingCoeff; rwa [Polynomial.leadingCoeff, hn, h0] at this
      rw [this, map_one]
    refine ⟨A, inferInstance, inferInstance, RingHom.id A, Function.injective_id,
      fun x => (RingHom.id A).isIntegralElem_map (x := x), ?_⟩
    rw [hQ, Polynomial.map_one]; exact Splits.one
  · have hnt : Nontrivial A := by
      by_contra h
      rw [not_nontrivial_iff_subsingleton] at h
      exact h0 (hn.symm.trans (by rw [Subsingleton.elim Q 0, natDegree_zero]))
    let A1 := AdjoinRoot Q
    let φ1 : A →+* A1 := AdjoinRoot.of Q
    have pb := AdjoinRoot.powerBasis' m
    have : Module.Finite A A1 := pb.finite
    have φ1i : Function.Injective φ1 := by
      rw [injective_iff_map_eq_zero]
      intro a ha
      obtain ⟨r, hr⟩ := AdjoinRoot.mk_eq_zero.1 ha
      by_contra a0
      have r0 : r ≠ 0 := by rintro rfl; rw [mul_zero, C_eq_zero] at hr; exact a0 hr
      have := congrArg natDegree hr
      rw [natDegree_C, natDegree_mul' (by rw [m.leadingCoeff, one_mul]; exact leadingCoeff_ne_zero.2 r0)] at this
      omega
    have φ1int : φ1.IsIntegral := (Algebra.IsIntegral.of_finite A A1).isIntegral
    have : Nontrivial A1 := φ1i.nontrivial
    let a := AdjoinRoot.root Q
    let Q1 := (Q.map φ1) /ₘ (X - C a)
    have hfac : (X - C a) * Q1 = Q.map φ1 := mul_divByMonic_eq_iff_isRoot.2 (AdjoinRoot.isRoot_root Q)
    have m1 : Q1.Monic := (monic_X_sub_C a).of_mul_monic_left (hfac ▸ m.map φ1)
    have d1 : Q1.natDegree < n := by
      have := congrArg natDegree hfac
      rw [(monic_X_sub_C a).natDegree_mul m1, natDegree_X_sub_C, m.natDegree_map φ1, hn] at this
      omega
    obtain ⟨A', _, _, φ2, φ2i, φ2int, hs⟩ := ih _ d1 A1 Q1 m1 rfl
    refine ⟨A', inferInstance, inferInstance, φ2.comp φ1, φ2i.comp φ1i, RingHom.IsIntegral.trans φ1 φ2 φ1int φ2int, ?_⟩
    rw [← Polynomial.map_map, ← hfac, Polynomial.map_mul, Polynomial.map_sub, map_X, map_C]
    exact (Splits.X_sub_C _).mul hs

end ArtinAllFieldsProofs.TraitExistence
