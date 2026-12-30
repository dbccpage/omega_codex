import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Curves.Embeddings

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym.Embeddings
open Function Polynomial

variable {R K : Type} [CommRing R] [Field K]

theorem countable_of_isAlgebraic (R K : Type) [CommRing R] [IsDomain R] [Field K] [Algebra R K] [FaithfulSMul R K]
    [Countable R] [Algebra.IsAlgebraic R K] : Countable K :=
  Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max R K).trans (max_le Cardinal.mk_le_aleph0 le_rfl))

theorem countable_qbar : Countable (AlgebraicClosure ℚ) :=
  have := AlgebraicClosure.isAlgebraic ℚ
  @countable_of_isAlgebraic ℚ _ _ _ _ (AlgebraicClosure.instAlgebra ℚ) inferInstance _ this

theorem countable_of_fg [Algebra (AlgebraicClosure ℚ) K] {X : IntermediateField (AlgebraicClosure ℚ) K} (hX : X.FG)
    [Algebra.IsAlgebraic X K] : Countable K := by
  have := countable_qbar
  have : Countable X := by
    obtain ⟨t, rfl⟩ := hX
    exact Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le _ _).trans
      (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  exact countable_of_isAlgebraic X K

theorem nonempty_embedding (K : Type) [Field K] [CharZero K] [Countable K] : Nonempty (K →+* ℂ) :=
  (HyperbolicCurveLGroup.Curves.exists_embedding (Rat.castHom K) (Rat.castHom ℂ)).nonempty

theorem exists_isAlgClosure [Countable R] (η : R →+* ℂ) (hη : Injective η) :
    ∃ (S : Type) (_ : CommRing S) (_ : IsDomain S) (_ : Algebra S ℂ) (_ : FaithfulSMul S ℂ)
      (e : MvPolynomial ℂ R ≃+* S), IsAlgClosure S ℂ ∧ ∀ x, algebraMap S ℂ (e (.C x)) = η x := by
  let _ := η.toAlgebra
  have : FaithfulSMul R ℂ := (faithfulSMul_iff_algebraMap_injective ..).2 hη
  have := η.domain_nontrivial
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis R ℂ
  obtain ⟨e⟩ := Cardinal.eq.1 (IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht
    Cardinal.mk_le_aleph0 (Cardinal.aleph0_lt_continuum.trans_eq Cardinal.mk_complex.symm))
  let f := (MvPolynomial.renameEquiv R e).trans ht.1.aevalEquiv
  exact ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, f.toRingEquiv,
    IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht, fun x => congrArg Subtype.val (f.commutes x)⟩

theorem exists_conj [Countable R] (η η' : R →+* ℂ) (hη : Injective η) (hη' : Injective η') :
    ∃ σ : ℂ ≃+* ℂ, ∀ x, σ (η x) = η' x := by
  obtain ⟨S, _, _, _, _, e, _, he⟩ := exists_isAlgClosure η hη
  obtain ⟨S', _, _, _, _, e', _, he'⟩ := exists_isAlgClosure η' hη'
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ (e.symm.trans e'), fun x => ?_⟩
  rw [← he, ← he', IsAlgClosure.equivOfEquiv_algebraMap]
  simp

theorem exists_eq_of_isOfFinOrder [IsAlgClosed K] (η : K →+* ℂ) {z : ℂ} (h : IsOfFinOrder z) : ∃ x, η x = z := by
  let _ := η.toAlgebra
  obtain ⟨m, hm, h⟩ := h.exists_pow_eq_one
  exact minpoly.mem_range_of_degree_eq_one K z (IsAlgClosed.degree_eq_one_of_irreducible K
    (minpoly.irreducible (.of_pow hm (h ▸ isIntegral_one))))

theorem exists_eq_of_fixed [Countable K] [IsAlgClosed K] (η : K →+* ℂ) {z : ℂ}
    (h : ∀ σ : ℂ ≃+* ℂ, (∀ x, σ (η x) = η x) → σ z = z) : ∃ x, η x = z := by
  let _ := η.toAlgebra
  by_contra hz
  have inj {w : ℂ} (hw : ¬ ∃ x, η x = w) : Injective (aeval (R := K) w) :=
    transcendental_iff_injective.1 fun ha => hw (minpoly.mem_range_of_degree_eq_one K w
      (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible ha.isIntegral)))
  have : Countable K[X] := Cardinal.mk_le_aleph0_iff.1
    (Polynomial.cardinalMk_le_max.trans (max_le Cardinal.mk_le_aleph0 le_rfl))
  obtain ⟨σ, hσ⟩ := exists_conj (aeval (R := K) z).toRingHom (aeval (R := K) (z + 1)).toRingHom (inj hz)
    (inj fun ⟨x, hx⟩ => hz ⟨x - 1, by simp [hx]⟩)
  have h₁ := h σ fun x => show σ (algebraMap K ℂ x) = algebraMap K ℂ x by simpa using hσ (C x)
  simpa [h₁] using hσ X

theorem exists_place [Countable K] (j : R →+* K) (hj : Injective j) (x : R →+* ℂ) :
    ∃ (O : ValuationSubring K) (x' : O →+* ℂ), IsLocalHom x' ∧ ∀ r, ∃ h : j r ∈ O, x' ⟨_, h⟩ = x r := by
  have := RingHom.ker_isPrime x
  let L := Localization.AtPrime (RingHom.ker x)
  have hu (y : (RingHom.ker x).primeCompl) : IsUnit (j y) :=
    ((map_ne_zero_iff j hj).2 fun h => y.2 (by simp [h])).isUnit
  obtain ⟨O, hO, hl⟩ := IsLocalRing.exists_factor_valuationRing (IsLocalization.lift (S := L) hu)
  let f : L →+* O := (IsLocalization.lift (S := L) hu).codRestrict O.toSubring hO
  have : IsLocalHom f := hl
  have : Countable (IsLocalRing.ResidueField O) := IsLocalRing.residue_surjective.countable
  obtain ⟨y, hy⟩ := HyperbolicCurveLGroup.Curves.exists_embedding (IsLocalRing.ResidueField.map f)
    (Ideal.ResidueField.lift (RingHom.ker x) x le_rfl fun r hr => Ne.isUnit hr)
  refine ⟨O, y.comp (IsLocalRing.residue O), inferInstance, fun r => ?_⟩
  have hr : (f (algebraMap R L r) : K) = j r := IsLocalization.lift_eq hu r
  refine ⟨hr ▸ (f _).2, ?_⟩
  rw [← (hy (algebraMap R _ r)).trans (Ideal.ResidueField.lift_algebraMap ..)]
  exact congrArg (fun a => y (IsLocalRing.residue O a)) (Subtype.ext hr).symm

end MainClauses.AnabelianReciprocity.Forms.Prym.Embeddings
