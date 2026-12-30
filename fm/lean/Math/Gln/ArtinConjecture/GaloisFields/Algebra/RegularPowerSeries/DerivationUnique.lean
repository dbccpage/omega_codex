import Gln.ArtinConjecture.GaloisFields.Algebra.RegularPowerSeries.CompletedQuotientRegular
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
open MvPowerSeries IsLocalRing ArtinGalois.FA
namespace ArtinGaloisProofs.F8A_setup

section Gam
variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (m f : ℕ) [NeZero f]
  (q : Ideal (B0 O m f)) [q.IsPrime] [hI : Fact (RingHom.ker (diag O m f) ≤ q)]

lemma diag_cyclicShift (x : B0 O m f) : diag O m f (cyclicVariableShift O m f x) = diag O m f x := by
  show rename _ (rename _ x) = rename _ x
  rw [rename_rename]
  rfl

lemma diag_cyclicShift_symm (x : B0 O m f) : diag O m f ((cyclicVariableShift O m f).symm x) = diag O m f x := by
  conv_rhs => rw [← (cyclicVariableShift O m f).apply_symm_apply x]
  rw [diag_cyclicShift]

lemma mem_of_diag_eq (x y : B0 O m f) (h : diag O m f x = diag O m f y) : x ∈ q ↔ y ∈ q := by
  have hk : x - y ∈ q := hI.out (by rw [RingHom.mem_ker, map_sub, h, sub_self])
  constructor
  · intro hx
    have := q.sub_mem hx hk
    simpa using this
  · intro hy
    have := q.add_mem hy hk
    simpa using this

lemma eq_comap_cyclicShift : q = q.comap (cyclicVariableShift O m f).toRingEquiv.toRingHom := by
  ext x
  rw [Ideal.mem_comap]
  exact (mem_of_diag_eq O m f q _ _ (diag_cyclicShift O m f x).symm)

lemma eq_comap_cyclicShift_symm : q = q.comap (cyclicVariableShift O m f).symm.toRingEquiv.toRingHom := by
  ext x
  rw [Ideal.mem_comap]
  exact (mem_of_diag_eq O m f q _ _ (diag_cyclicShift_symm O m f x).symm)

abbrev gA : Localization.AtPrime q →+* Localization.AtPrime q :=
  Localization.localRingHom q q _ (eq_comap_cyclicShift O m f q)
abbrev gA' : Localization.AtPrime q →+* Localization.AtPrime q :=
  Localization.localRingHom q q _ (eq_comap_cyclicShift_symm O m f q)

lemma gA_mem_maximalIdeal (x : Localization.AtPrime q) (hx : x ∈ maximalIdeal (Localization.AtPrime q)) :
    gA O m f q x ∈ maximalIdeal (Localization.AtPrime q) := map_nonunit _ x hx
lemma gA'_max (x : Localization.AtPrime q) (hx : x ∈ maximalIdeal (Localization.AtPrime q)) :
    gA' O m f q x ∈ maximalIdeal (Localization.AtPrime q) := map_nonunit _ x hx

def gB := gExt (Localization.AtPrime q) (gA O m f q) (gA_mem_maximalIdeal O m f q)
def gB' := gExt (Localization.AtPrime q) (gA' O m f q) (gA'_max O m f q)

lemma gA_comp_rightInverse_eq_id : (gA O m f q).comp (gA' O m f q) = RingHom.id _ :=
  IsLocalization.ringHom_ext q.primeCompl (RingHom.ext fun x => by
    simp [gA, gA', Localization.localRingHom_to_map])

lemma localizedShiftInv_comp_localizedShift : (gA' O m f q).comp (gA O m f q) = RingHom.id _ :=
  IsLocalization.ringHom_ext q.primeCompl (RingHom.ext fun x => by
    simp [gA, gA', Localization.localRingHom_to_map])

lemma id_max (y : MaximalAdicCompletion₂ (Localization.AtPrime q)) (hy : y ∈ maximalIdeal (MaximalAdicCompletion₂ (Localization.AtPrime q))) :
    RingHom.id _ y ∈ maximalIdeal (MaximalAdicCompletion₂ (Localization.AtPrime q)) := hy

def completedShift : BB O m f q ≃+* BB O m f q :=
  RingEquiv.ofRingHom (gB O m f q) (gB' O m f q)
    (hom_ext' _ _ _ (fun y hy => gExt_max _ (gA O m f q) (gA_mem_maximalIdeal O m f q) _
        (gExt_max _ (gA' O m f q) (gA'_max O m f q) _ hy)) (id_max O m f q) (fun a => by
      simp only [RingHom.comp_apply, gB, gB', gExt_alg, RingHom.id_apply]
      rw [← RingHom.comp_apply (gA O m f q), gA_comp_rightInverse_eq_id, RingHom.id_apply]))
    (hom_ext' _ _ _ (fun y hy => gExt_max _ (gA' O m f q) (gA'_max O m f q) _
        (gExt_max _ (gA O m f q) (gA_mem_maximalIdeal O m f q) _ hy)) (id_max O m f q) (fun a => by
      simp only [RingHom.comp_apply, gB, gB', gExt_alg, RingHom.id_apply]
      rw [← RingHom.comp_apply (gA' O m f q), localizedShiftInv_comp_localizedShift, RingHom.id_apply]))

lemma toB_apply (x : B0 O m f) : toB O m f q x =
    algebraMap (Localization.AtPrime q) (BB O m f q) (algebraMap _ (Localization.AtPrime q) x) := rfl

lemma completedShift_spec (x : B0 O m f) : completedShift O m f q (toB O m f q x) = toB O m f q (cyclicVariableShift O m f x) := by
  rw [toB_apply, toB_apply]
  have e : ∀ y, completedShift O m f q y = gB O m f q y := fun y => rfl
  rw [e, gB, gExt_alg]
  congr 1
  exact Localization.localRingHom_to_map _ _ _ _ x

lemma equiv_max (γ : BB O m f q ≃+* BB O m f q) (y : BB O m f q) (hy : y ∈ maximalIdeal (BB O m f q)) :
    γ y ∈ maximalIdeal (BB O m f q) := by
  rw [mem_maximalIdeal, mem_nonunits_iff] at hy ⊢
  intro hu
  apply hy
  simpa using hu.map γ.symm

lemma completedShift_unique (γ : BB O m f q ≃+* BB O m f q)
    (hγ : ∀ x, γ (toB O m f q x) = toB O m f q (cyclicVariableShift O m f x)) : γ = completedShift O m f q := by
  have h : γ.toRingHom = (completedShift O m f q).toRingHom := by
    apply hom_ext' _ _ _ (equiv_max O m f q γ) (equiv_max O m f q _)
    intro a
    have := IsLocalization.ringHom_ext (S := Localization.AtPrime q) q.primeCompl
      (j := γ.toRingHom.comp (algebraMap _ (BB O m f q)))
      (k := (completedShift O m f q).toRingHom.comp (algebraMap _ (BB O m f q))) (RingHom.ext fun x => by
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
        rw [← toB_apply, hγ, completedShift_spec])
    exact congrArg (fun g => g a) this
  exact RingEquiv.ext fun y => congrArg (fun g => g y) h
end Gam

section DerFinal
variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (m f : ℕ) [NeZero f]
  (q : Ideal (B0 O m f)) [q.IsPrime] [hI : Fact (RingHom.ker (diag O m f) ≤ q)]

def dLoc (i : Fin m) := locDer q.primeCompl (Localization.AtPrime q) (derivationCastIntAlgebra _ (delta O m f i))

lemma dLoc_alg (i : Fin m) (x : B0 O m f) :
    dLoc O m f q i (algebraMap _ _ x) = algebraMap _ (Localization.AtPrime q) (delta O m f i x) := by
  unfold dLoc
  rw [locDer_apply, derivationCastIntAlgebra_apply]

lemma delta_ker (i : Fin m) (x : B0 O m f) (hx : x ∈ RingHom.ker (diag O m f)) :
    delta O m f i x ∈ RingHom.ker (diag O m f) := by
  rw [RingHom.mem_ker] at hx ⊢
  rw [diag_delta, hx, map_zero]

lemma localizedDeriv_mem_localizedDiagonalIdeal (i : Fin m) : ∀ j ∈ LocalizedDiagonalIdeal O m f q, dLoc O m f q i j ∈ LocalizedDiagonalIdeal O m f q :=
  fun y hy => der_map_mem (algebraMap (B0 O m f) (Localization.AtPrime q)) (dLoc O m f q i) _
    (fun j hj => by
      rw [dLoc_alg]
      exact Ideal.mem_map_of_mem _ (delta_ker O m f i j hj)) y hy

def QuotientPartialDerivation (i : Fin m) := qDer (Localization.AtPrime q) (dLoc O m f q i) (LocalizedDiagonalIdeal O m f q) (localizedDeriv_mem_localizedDiagonalIdeal O m f q i)

def LocalizedQuotientDerivation (i : Fin m) : Derivation ℤ (LocalizedBaseQuotient O m f q) (LocalizedBaseQuotient O m f q) :=
  derivationCastIntAlgebra _ (derConj (eB O m f q) (derivationCastIntAlgebra _ (QuotientPartialDerivation O m f q i)))

lemma DB_eq_eB_Dq_symm (i : Fin m) (z : LocalizedBaseQuotient O m f q) :
    LocalizedQuotientDerivation O m f q i z = eB O m f q (QuotientPartialDerivation O m f q i ((eB O m f q).symm z)) := by
  rw [LocalizedQuotientDerivation, derivationCastIntAlgebra_apply, derConj_apply, derivationCastIntAlgebra_apply]

lemma eB_symm_mk_eq_mk (y : BB O m f q) :
    (eB O m f q).symm (Ideal.Quotient.mk _ y) = Ideal.Quotient.mk _ y := rfl

lemma DB_mk_toB_eq_mk_toB_delta (i : Fin m) (x : B0 O m f) :
    LocalizedQuotientDerivation O m f q i (Ideal.Quotient.mk _ (toB O m f q x)) =
      Ideal.Quotient.mk _ (toB O m f q (delta O m f i x)) := by
  rw [DB_eq_eB_Dq_symm, eB_symm_mk_eq_mk, QuotientPartialDerivation, qDer_mk, toB_apply, cDer_alg, dLoc_alg]
  rfl

lemma DB_mk_toB_of_diag_eq_pderiv (i : Fin m) (x x' : B0 O m f)
    (h : diag O m f x' = CompatibilityTheory.MvPowerSeries.pderiv O i (diag O m f x)) :
    LocalizedQuotientDerivation O m f q i (Ideal.Quotient.mk _ (toB O m f q x)) = Ideal.Quotient.mk _ (toB O m f q x') := by
  rw [DB_mk_toB_eq_mk_toB_delta, Ideal.Quotient.eq, ← map_sub]
  refine Ideal.mem_map_of_mem _ ?_
  rw [RingHom.mem_ker, map_sub, diag_delta, h, sub_self]

lemma eq_DB_of_compatible_pderiv (i : Fin m) (D : Derivation ℤ (LocalizedBaseQuotient O m f q) (LocalizedBaseQuotient O m f q))
    (hD : ∀ (x x' : B0 O m f), diag O m f x' = CompatibilityTheory.MvPowerSeries.pderiv O i (diag O m f x) →
      D (Ideal.Quotient.mk _ (toB O m f q x)) = Ideal.Quotient.mk _ (toB O m f q x')) :
    D = LocalizedQuotientDerivation O m f q i := by
  have h := der_ext (Localization.AtPrime q) (LocalizedDiagonalIdeal O m f q)
    (derivationCastIntAlgebra _ (derConj (eB O m f q).symm (derivationCastIntAlgebra _ D)))
    (derivationCastIntAlgebra _ (derConj (eB O m f q).symm (derivationCastIntAlgebra _ (LocalizedQuotientDerivation O m f q i)))) (fun a => by
      rw [derivationCastIntAlgebra_apply, derivationCastIntAlgebra_apply]
      have := der_loc_ext q.primeCompl
        ((Ideal.Quotient.mk ((LocalizedDiagonalIdeal O m f q).map (algebraMap (Localization.AtPrime q) (BB O m f q)))).comp
          (algebraMap (Localization.AtPrime q) (BB O m f q)))
        (derConj (eB O m f q).symm (derivationCastIntAlgebra _ D)) (derConj (eB O m f q).symm (derivationCastIntAlgebra _ (LocalizedQuotientDerivation O m f q i)))
        (fun x => by
          simp only [RingHom.comp_apply, derConj_apply, RingEquiv.symm_symm, derivationCastIntAlgebra_apply]
          rw [← toB_apply]
          have e : (eB O m f q) (Ideal.Quotient.mk _ (toB O m f q x)) =
              Ideal.Quotient.mk (LocalizedDiagonalIdeal₂ O m f q) (toB O m f q x) := rfl
          rw [e, hD x (delta O m f i x) (diag_delta O m f i x), DB_mk_toB_eq_mk_toB_delta]) a
      simpa using this)
  refine Derivation.ext fun z => ?_
  have := congrArg (fun D' => eB O m f q (D' ((eB O m f q).symm z))) h
  simpa [derConj_apply, derivationCastIntAlgebra_apply] using this
end DerFinal
end ArtinGaloisProofs.F8A_setup
