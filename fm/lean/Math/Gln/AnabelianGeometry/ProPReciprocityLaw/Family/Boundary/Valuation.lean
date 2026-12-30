import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Family.Boundary
open MvPolynomial IsLocalRing

theorem exists_isAlgClosed {A : Type} [CommRing A] (Q : Ideal A) [Q.IsPrime] :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (φ : A →+* K), ∀ x, φ x = 0 ↔ x ∈ Q :=
  ⟨AlgebraicClosure Q.ResidueField, inferInstance, inferInstance,
    (algebraMap Q.ResidueField _).comp (algebraMap A _), fun x => by
      rw [RingHom.comp_apply, map_eq_zero, Ideal.algebraMap_residueField_eq_zero]⟩

theorem exists_valuationSubring {A : Type} [CommRing A] {Q P : Ideal A} [Q.IsPrime] [P.IsPrime]
    (h : Q ≤ P) : ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (O : ValuationSubring K)
      (f : A →+* O), (∀ x, f x = 0 ↔ x ∈ Q) ∧ ∀ x, residue O (f x) = 0 ↔ x ∈ P := by
  obtain ⟨K, _, _, φ, hφ⟩ := exists_isAlgClosed Q
  have hu (y : P.primeCompl) : IsUnit (φ y) := Ne.isUnit fun hy => y.2 (h ((hφ _).1 hy))
  let ψ : Localization.AtPrime P →+* K := IsLocalization.lift hu
  obtain ⟨O, hO, hloc⟩ := exists_factor_valuationRing ψ
  let f : Localization.AtPrime P →+* O := ψ.codRestrict O.toSubring hO
  have : IsLocalHom f := hloc
  refine ⟨K, inferInstance, inferInstance, O, f.comp (algebraMap A _), fun x => ?_, fun x => ?_⟩
  · rw [← hφ, ← IsLocalization.lift_eq (S := Localization.AtPrime P) hu]
    exact Subtype.ext_iff
  · rw [← not_iff_not, ← Ne, residue_ne_zero_iff_isUnit, RingHom.comp_apply, isUnit_map_iff]
    exact IsLocalization.AtPrime.isUnit_to_map_iff _ P x

theorem map_aeval_int {ι R S : Type} [CommRing R] [CommRing S] [Algebra ℤ R] (f : R →+* S)
    (x : ι → R) (P : MvPolynomial ι ℤ) : f (aeval x P) = aeval (f ∘ x) P := by
  induction P using MvPolynomial.induction_on <;> simp_all

theorem aeval_map_int {ι R : Type} (F : Type) [CommRing F] [CommRing R] [Algebra F R] (x : ι → R)
    (P : MvPolynomial ι ℤ) : aeval x (map (Int.castRingHom F) P) = aeval x P :=
  aeval_map_algebraMap F x P

section
variable {ι K : Type} [Field K] {O : ValuationSubring K} {p : ℕ} [Fact p.Prime]
  [Algebra (ZMod p) (ResidueField O)]

theorem exists_gaussNorm (hp : (p : O) ≠ 0) {f : MvPolynomial ι ℤ} (hf : f ≠ 0) :
    ∃ γ ≠ 0, ∀ x : ι → O, AlgebraicIndependent (ZMod p) (residue O ∘ x) →
      O.valuation (aeval x f : O) = γ := by
  obtain ⟨e, f, hprim, rfl⟩ := WfDvdMonoid.max_power_factor' hf (x := C (p : ℤ)) fun h => by
    simpa using (C_dvd_iff_zmod p 1).1 h.dvd
  refine ⟨O.valuation (p : O) ^ e, pow_ne_zero _ ((map_ne_zero _).2 fun h => hp (Subtype.ext h)),
    fun x hx => ?_⟩
  have hunit : IsUnit (aeval x f) := by
    rw [← residue_ne_zero_iff_isUnit, map_aeval_int, ← aeval_map_int (ZMod p)]
    exact fun h => hprim ((C_dvd_iff_zmod p f).2 (hx.eq_zero_of_aeval_eq_zero _ h))
  simp [(O.valuation_eq_one_iff _).1 hunit]

theorem finite_valuation_roots (hp : (p : O) ≠ 0) {P : Polynomial (MvPolynomial ι ℤ)} (hP : P ≠ 0) :
    ∃ V : Set O.ValueGroup, V.Finite ∧ ∀ (x : ι → O) (h : O),
      AlgebraicIndependent (ZMod p) (residue O ∘ x) → P.eval₂ (aeval x).toRingHom h = 0 →
        O.valuation h ∈ V := by
  choose! γ hγ0 hγ using fun i (hi : i ∈ P.support) =>
    exists_gaussNorm hp (Polynomial.mem_support_iff.1 hi)
  refine ⟨insert 0 (⋃ i ∈ P.support, ⋃ j ∈ P.support, {δ | i < j ∧ δ ^ (j - i) = γ i / γ j}),
    .insert _ (P.support.finite_toSet.biUnion fun i _ => P.support.finite_toSet.biUnion fun j _ =>
      Set.Subsingleton.finite fun δ hδ ε hε => (pow_left_inj₀ zero_le zero_le
        (Nat.sub_ne_zero_of_lt hδ.1)).1 (hδ.2.trans hε.2.symm)), fun x h hx hroot => ?_⟩
  refine or_iff_not_imp_left.2 fun h0 => ?_
  let w := O.valuation.comap O.subtype
  have hw (i) (hi : i ∈ P.support) : w (aeval x (P.coeff i) * h ^ i) = γ i * w h ^ i := by
    rw [map_mul, map_pow, ← hγ i hi x hx]
    rfl
  obtain ⟨i, hi, j, hj, hij, he⟩ :
      ∃ i ∈ P.support, ∃ j ∈ P.support, i < j ∧ γ i * w h ^ i = γ j * w h ^ j := by
    by_contra! hne
    obtain ⟨j, hj, hmax⟩ := P.support.exists_max_image (fun i => γ i * w h ^ i) (by simpa)
    have hsum := w.map_sum_eq_of_lt (f := fun i => aeval x (P.coeff i) * h ^ i) hj fun i hi => by
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
      rw [hw i hi.1, hw j hj]
      exact (hmax i hi.1).lt_of_ne ((lt_or_gt_of_ne hi.2).elim (hne i hi.1 j hj)
        fun h => (hne j hj i hi.1 h).symm)
    rw [Polynomial.eval₂_eq_sum] at hroot
    exact mul_ne_zero (hγ0 j hj) (pow_ne_zero j h0)
      ((hsum.trans (hw j hj)).symm.trans ((congrArg w hroot).trans w.map_zero))
  refine Set.mem_biUnion hi (Set.mem_biUnion hj ⟨hij, ?_⟩)
  rw [pow_sub₀ _ h0 hij.le, ← div_eq_mul_inv, div_eq_div_iff (pow_ne_zero i h0) (hγ0 j hj), mul_comm]
  exact he.symm

theorem span_eq_bot_of_finite {S : Set O} (hfin : ((fun x : O => O.valuation x) '' S).Finite)
    (hres : ∀ x ∈ S, residue O x = 0) (hS : ∀ x ∈ S, x ∈ Ideal.span S * Ideal.span S) :
    Ideal.span S = ⊥ := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact Ideal.span_empty
  obtain ⟨_, ⟨h, hh, rfl⟩, hmax⟩ := Set.exists_max_image _ id hfin (hne.image _)
  have hspan : Ideal.span {h} = Ideal.span S := by
    refine le_antisymm (Ideal.span_mono (by simpa)) (Ideal.span_le.2 fun x hx => ?_)
    obtain ⟨a, ha⟩ := (O.valuation_le_iff x h).1 (hmax _ ⟨x, hx, rfl⟩)
    exact Ideal.mem_span_singleton'.2 ⟨a, Subtype.ext ha⟩
  exact Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (Ideal.span S) _
    (hspan ▸ Submodule.fg_span_singleton h) (Ideal.span_le.2 hS)
    (Ideal.span_le.2 fun x hx => maximalIdeal_le_jacobson _ ((residue_eq_zero_iff x).1 (hres x hx)))

end

theorem exists_algebraicIndependent {F k σ : Type} [Field F] [Field k] [Algebra F k] {r : ℕ}
    {x : Fin r → k} (hx : AlgebraicIndependent F x) {y : σ → k}
    (h : ∀ i, IsIntegral (Algebra.adjoin F (Set.range y)) (x i)) :
    ∃ I : Fin r → σ, AlgebraicIndependent F (y ∘ I) := by
  let M := AlgebraicIndependent.matroid F k
  obtain ⟨B, hB⟩ := M.exists_isBasis' (Set.range y)
  have hind : M.Indep (Set.range x) := hx.to_subtype_range
  have hle := hind.encard_le_eRk_of_subset (X := M.closure (Set.range y)) <| by
    rw [AlgebraicIndependent.matroid_closure_eq]
    exact Set.range_subset_iff.2 fun i => (h i).isAlgebraic
  rw [M.eRk_closure_eq, hB.eRk_eq_encard] at hle
  obtain ⟨j⟩ : Nonempty (Fin r ↪ B) := by
    rw [← Cardinal.le_def, Cardinal.mk_fin, ← Cardinal.natCast_le_toENat]
    exact le_trans (by simp [hx.injective.encard_range]) hle
  choose I hI using fun i => hB.subset (j i).2
  refine ⟨I, ?_⟩
  rw [show y ∘ I = Subtype.val ∘ j from _root_.funext hI]
  exact AlgebraicIndependent.comp hB.indep j j.injective

end MainClauses.AnabelianReciprocity.ProP.Family.Boundary
