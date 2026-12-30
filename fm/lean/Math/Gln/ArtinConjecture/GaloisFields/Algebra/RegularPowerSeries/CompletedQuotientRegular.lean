import Gln.ArtinConjecture.GaloisFields.Algebra.RegularPowerSeries.DiagonalDerivation
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
open MvPowerSeries IsLocalRing ArtinGalois.FA
namespace ArtinGaloisProofs.F8A_setup

section Gen2
variable {A B : Type} [CommRing A] [CommRing B]

def derConj (e : A ≃+* B) (D : Derivation ℤ A A) : Derivation ℤ B B :=
  Derivation.mk' (AddMonoidHom.toIntLinearMap
    { toFun := fun b => e (D (e.symm b))
      map_zero' := by simp
      map_add' := fun x y => by simp })
    (fun a b => by
      change e (D (e.symm (a * b))) = a • e (D (e.symm b)) + b • e (D (e.symm a))
      simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, RingEquiv.apply_symm_apply])

lemma derConj_apply (e : A ≃+* B) (D : Derivation ℤ A A) (b : B) : derConj e D b = e (D (e.symm b)) := rfl

lemma der_loc_ext {R S : Type} [CommRing R] [CommRing S] (M : Submonoid R) [Algebra R S]
    [IsLocalization M S] (φ : S →+* A) (D1 D2 : Derivation ℤ A A)
    (h : ∀ x : R, D1 (φ (algebraMap R S x)) = D2 (φ (algebraMap R S x))) (a : S) :
    D1 (φ a) = D2 (φ a) := by
  obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective M a
  have hu : IsUnit (φ (algebraMap R S s)) := (IsLocalization.map_units S s).map φ
  have key : φ (IsLocalization.mk' S x s) * φ (algebraMap R S s) = φ (algebraMap R S x) := by
    rw [← map_mul, IsLocalization.mk'_spec]
  have e1 := congrArg D1 key
  have e2 := congrArg D2 key
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at e1 e2
  have : φ (algebraMap R S s) * (D1 (φ (IsLocalization.mk' S x s)) - D2 (φ (IsLocalization.mk' S x s))) = 0 := by
    have hs := h s
    have hx := h x
    linear_combination e1 - e2 + hx - (φ (IsLocalization.mk' S x s)) * hs
  rw [hu.mul_right_eq_zero, sub_eq_zero] at this
  exact this

lemma der_map_mem {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (D : Derivation ℤ S S)
    (J : Ideal R) (h : ∀ j ∈ J, D (φ j) ∈ J.map φ) (y : S) (hy : y ∈ J.map φ) : D y ∈ J.map φ := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    exact h j hj
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Ideal.add_mem _ hx hy
  | smul a x hx ih =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ ih) (Ideal.mul_mem_right _ _ hx)
end Gen2

section Final
variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (m f : ℕ) [NeZero f]
  (q : Ideal (B0 O m f)) [q.IsPrime] [hI : Fact (RingHom.ker (diag O m f) ≤ q)]

instance b0_noeth : IsNoetherianRing (B0 O m f) := MvPowerSeries.isNoetherianRing_of_finite

instance loc_noeth : IsNoetherianRing (Localization.AtPrime q) :=
  IsLocalization.isNoetherianRing q.primeCompl _ inferInstance

instance FactDiagonalIdealLeMaximal : Fact (LocalizedDiagonalIdeal O m f q ≤ maximalIdeal (Localization.AtPrime q)) := ⟨by
  rw [LocalizedDiagonalIdeal, ← Localization.AtPrime.map_eq_maximalIdeal]
  exact Ideal.map_mono hI.out⟩

lemma completedDiagonalIdeal_eq_map : LocalizedDiagonalIdeal₂ O m f q = (LocalizedDiagonalIdeal O m f q).map (algebraMap (Localization.AtPrime q) (BB O m f q)) := by
  rw [LocalizedDiagonalIdeal₂, LocalizedDiagonalIdeal, Ideal.map_map]
  rfl

def eB : CompletionQuotientRing (Localization.AtPrime q) (LocalizedDiagonalIdeal O m f q) ≃+* LocalizedBaseQuotient O m f q :=
  Ideal.quotEquivOfEq (completedDiagonalIdeal_eq_map O m f q).symm

lemma eB_mk_eq_mk (y : BB O m f q) : eB O m f q (Ideal.Quotient.mk _ y) = Ideal.Quotient.mk _ y := rfl

theorem isRegularLocalRing_BB (hs : SpQ O m f q) : IsRegularLocalRing (BB O m f q) := by
  haveI := A_regular O m f q hs
  exact compl_regular (Localization.AtPrime q)

theorem localizedBaseQuotient_regular (hs : SpQ O m f q) : IsRegularLocalRing (LocalizedBaseQuotient O m f q) := by
  haveI := isRegularLocalRing_quotient_IA O m f q hs
  haveI := sq_regular (Localization.AtPrime q) (LocalizedDiagonalIdeal O m f q)
  exact IsRegularLocalRing.of_ringEquiv (eB O m f q)

theorem localizedBaseQuotient_charZero [CharZero O] : CharZero (LocalizedBaseQuotient O m f q) := by
  haveI := charZero_quotient_IA O m f q
  haveI := sq_charZero (Localization.AtPrime q) (LocalizedDiagonalIdeal O m f q)
  refine ⟨fun a b h => Nat.cast_injective (R := CompletionQuotientRing (Localization.AtPrime q) (LocalizedDiagonalIdeal O m f q)) ?_⟩
  have := congrArg (eB O m f q).symm h
  simpa using this
end Final
end ArtinGaloisProofs.F8A_setup
