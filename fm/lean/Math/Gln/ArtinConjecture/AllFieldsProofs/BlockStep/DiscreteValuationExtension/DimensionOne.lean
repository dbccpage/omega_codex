import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.TraitExistence
open IsLocalRing
open scoped LaurentPolynomial

theorem exists_dimOne_carrier (B : Type) [CommRing B] [IsDomain B] [IsNoetherianRing B] [IsLocalRing B] :
    ∃ (S : Subalgebra B B[T;T⁻¹]) (t : S), S.FG ∧ t ≠ 0 ∧ ¬ IsUnit t ∧
      ∀ x ∈ maximalIdeal B, t ∣ algebraMap B S x := by
  classical
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (maximalIdeal B)
  let gens : Finset B[T;T⁻¹] :=
    insert (LaurentPolynomial.T 1) (s.image fun x => algebraMap B B[T;T⁻¹] x * LaurentPolynomial.T (-1))
  let S : Subalgebra B B[T;T⁻¹] := Algebra.adjoin B (gens : Set B[T;T⁻¹])
  have hT : LaurentPolynomial.T 1 ∈ S := Algebra.subset_adjoin (by simp [gens])
  have hm : ∀ x ∈ maximalIdeal B, algebraMap B B[T;T⁻¹] x * LaurentPolynomial.T (-1) ∈ S := by
    intro x hx
    rw [← hs] at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      refine Algebra.subset_adjoin ?_
      simp only [gens, Finset.coe_insert, Finset.coe_image]
      exact Or.inr ⟨y, hy, rfl⟩
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, add_mul]; exact S.add_mem ha hb
    | smul c a _ ha =>
      rw [smul_eq_mul, map_mul, mul_assoc]
      exact S.mul_mem (S.algebraMap_mem c) ha
  refine ⟨S, ⟨_, hT⟩, ⟨gens, rfl⟩, ?_, ?_, ?_⟩
  · intro h0
    exact (LaurentPolynomial.isUnit_T (R := B) 1).ne_zero (congrArg Subtype.val h0)
  · intro hu
    obtain ⟨u, hu⟩ := hu
    let φ : B[T;T⁻¹] →+* (ResidueField B)[T;T⁻¹] :=
      LaurentPolynomial.eval₂ (LaurentPolynomial.C.comp (residue B))
        (LaurentPolynomial.isUnit_T (R := ResidueField B) 1).unit
    have hφC : ∀ b : B, φ (algebraMap B B[T;T⁻¹] b) = LaurentPolynomial.C (residue B b) := by
      intro b
      simp [φ, LaurentPolynomial.algebraMap_apply]
    have hφT : φ (LaurentPolynomial.T 1) = LaurentPolynomial.T 1 := by
      simp [φ]
    let P : Subring (ResidueField B)[T;T⁻¹] :=
      (Polynomial.toLaurent (R := ResidueField B)).range
    have hP : ∀ f ∈ S, φ f ∈ P := by
      intro f hf
      induction hf using Algebra.adjoin_induction with
      | mem y hy =>
        simp only [gens, Finset.coe_insert, Finset.coe_image] at hy
        rcases hy with rfl | ⟨x, hx, rfl⟩
        · rw [hφT]; exact ⟨Polynomial.X, Polynomial.toLaurent_X⟩
        · have hxm : x ∈ maximalIdeal B := hs ▸ Submodule.subset_span hx
          rw [map_mul, hφC, (residue_eq_zero_iff x).2 hxm, map_zero, zero_mul]
          exact P.zero_mem
      | algebraMap b => rw [hφC]; exact ⟨Polynomial.C _, Polynomial.toLaurent_C _⟩
      | add a b _ _ ha hb => rw [map_add]; exact P.add_mem ha hb
      | mul a b _ _ ha hb => rw [map_mul]; exact P.mul_mem ha hb
    obtain ⟨p, hp⟩ := hP _ (u⁻¹.val : S).2
    have hone : φ ((u⁻¹.val : S) : B[T;T⁻¹]) * LaurentPolynomial.T 1 = 1 := by
      rw [← hφT, ← map_mul]
      have h1 : ((u⁻¹.val : S) * (⟨_, hT⟩ : S)) = 1 := by rw [← hu]; exact u.inv_mul
      have h2 := congrArg Subtype.val h1
      rw [MulMemClass.coe_mul, OneMemClass.coe_one] at h2
      rw [h2, map_one]
    rw [← hp, ← Polynomial.toLaurent_X, ← map_mul, ← map_one Polynomial.toLaurent] at hone
    exact Polynomial.not_isUnit_X
      (IsUnit.of_mul_eq_one_right _ (Polynomial.toLaurent_injective hone))
  · intro x hx
    refine ⟨⟨_, hm x hx⟩, Subtype.ext ?_⟩
    change algebraMap B B[T;T⁻¹] x
      = LaurentPolynomial.T 1 * (algebraMap B B[T;T⁻¹] x * LaurentPolynomial.T (-1))
    rw [mul_left_comm, ← LaurentPolynomial.T_add]
    simp

theorem exists_dimOne (B : Type) [CommRing B] [IsDomain B] [IsNoetherianRing B] [IsLocalRing B] (h : ¬ IsField B) :
    ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D) (_ : IsNoetherianRing D) (_ : IsLocalRing D) (_ : Ring.DimensionLEOne D)
      (g : B →+* D), ¬ IsField D ∧ Function.Injective g ∧ IsLocalHom g := by
  obtain ⟨S, t, hfg, ht0, htu, htm⟩ := exists_dimOne_carrier B
  have : IsNoetherianRing S := isNoetherianRing_of_fg hfg
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (Ideal.span {t}) (by rwa [Ne, Ideal.span_singleton_eq_top])
  have := hm.isPrime
  obtain ⟨p, hp, -⟩ := Ideal.exists_minimalPrimes_le hle
  have hpp : p.IsPrime := hp.1.1
  have htp : t ∈ p := hp.1.2 (Ideal.mem_span_singleton_self t)
  have hht : p.height ≤ 1 :=
    Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {t}) p hp
  let D := Localization.AtPrime p
  have : IsDomain D := IsLocalization.isDomain_localization p.primeCompl_le_nonZeroDivisors
  have : IsNoetherianRing D := IsLocalization.isNoetherianRing p.primeCompl D inferInstance
  have hinj : Function.Injective (algebraMap S D) :=
    IsLocalization.injective D p.primeCompl_le_nonZeroDivisors
  have hdim : Ring.DimensionLEOne D := ⟨fun {Q} hQ0 hQ => by
    have hQle : Q ≤ maximalIdeal D := IsLocalRing.le_maximalIdeal hQ.ne_top
    have hcle : Ideal.comap (algebraMap S D) Q ≤ p :=
      (Ideal.comap_mono hQle).trans_eq (IsLocalization.AtPrime.under_maximalIdeal D p)
    have hmap : Ideal.map (algebraMap S D) (Ideal.comap (algebraMap S D) Q) = Q :=
      IsLocalization.map_under p.primeCompl D Q
    have hc0 : Ideal.comap (algebraMap S D) Q ≠ ⊥ := by
      intro he
      exact hQ0 (by rw [← hmap, he, Ideal.map_bot])
    rcases hcle.eq_or_lt with he | hlt
    · rw [← hmap, he, Localization.AtPrime.map_eq_maximalIdeal]
      exact IsLocalRing.maximalIdeal.isMaximal D
    · exfalso
      have hlt' := Ideal.height_strict_mono_of_isPrime hlt
      have h0 : (Ideal.comap (algebraMap S D) Q).height = 0 :=
        Order.lt_one_iff.mp (lt_of_lt_of_le hlt' hht)
      exact hc0 (Ideal.height_eq_zero_iff_eq_bot.mp h0)⟩
  refine ⟨D, inferInstance, inferInstance, inferInstance, inferInstance, hdim,
    (algebraMap S D).comp (algebraMap B S), ?_, ?_, ?_⟩
  · intro hf
    have hne : algebraMap S D t ≠ 0 := fun he => ht0 (hinj (he.trans (map_zero _).symm))
    obtain ⟨c, hc⟩ := hf.mul_inv_cancel hne
    exact (IsLocalization.AtPrime.isUnit_to_map_iff D p t).1 (IsUnit.of_mul_eq_one _ hc) htp
  · refine hinj.comp fun a b hab => ?_
    have h1 : LaurentPolynomial.C a = LaurentPolynomial.C b := by
      simpa [LaurentPolynomial.algebraMap_apply] using congrArg Subtype.val hab
    exact AddMonoidAlgebra.single_right_inj.mp h1
  · refine ⟨fun b hb => ?_⟩
    by_contra hnu
    have hbm : b ∈ maximalIdeal B := hnu
    exact (IsLocalization.AtPrime.isUnit_to_map_iff D p _).1 hb (p.mem_of_dvd (htm b hbm) htp)

end ArtinAllFieldsProofs.TraitExistence
