import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.BaseChangeFamilies
import Gln.ArtinConjecture.GaloisFields.Families.BaseFamily.FiniteOrderNorms
import Gln.ArtinConjecture.GaloisFields.LocalFields.CoefficientRings.Main
set_option autoImplicit false
noncomputable section
open Filter Topology ArtinSoluble
open ArtinGalois.Fam (Datum Coef Loci FamilyThroughAnchor F0 Axis FiniteOrderDiamondBase Slice CanP PadicComplexUltrapower Oof Obr)
open ArtinGaloisProofs.F8R_O (Good IsTeichmuellerElement exists_good Obr_good good_WW_of_good_Obr ball_teich)
namespace ArtinGaloisProofs.SliceBaseFamily
variable {B : ArtinGalois.Fam.Base}

theorem exists_good_element_coefficientRings (c : Coef B) : ∃ π : ℂ_[B.p], Good (Obr (Oof B c.Ep)) π ∧
    Good (ArtinGalois.Fam.WW (Oof B c.Ep)) (algebraMap ℂ_[B.p] (PadicComplexUltrapower B.p) π) := by
  have := B.fp
  have := c.fin
  obtain ⟨π, h⟩ := exists_good c.Ep
  exact ⟨_, Obr_good h, good_WW_of_good_Obr (Obr_good h)⟩

theorem norm_p_lt : ‖(B.p : PadicComplexUltrapower B.p)‖ < 1 := by
  have := B.fp
  rw [← map_natCast (algebraMap ℂ_[B.p] (PadicComplexUltrapower B.p)), ArtinSoluble.Ultra.norm_const,
    ← map_natCast (algebraMap (PadicAlgCl B.p) ℂ_[B.p]), ArtinGaloisProofs.F8R_O.norm_aC]
  exact ArtinGaloisProofs.F8R_O.p_lt_one

theorem wittRing_le_unramifiedIntegers (c : Coef B) : ArtinSoluble.Z.WittSubring B.p ≤ Obr (Oof B c.Ep) := by
  have := B.fp
  refine Subring.topologicalClosure_mono (Subring.closure_mono ?_)
  rintro z ⟨n, hn, hz⟩
  exact .inr ⟨n, ((Nat.Prime.coprime_iff_not_dvd B.fp.out).2 hn).symm, hz⟩

theorem isT_mem {t : ℂ_[B.p]} (ht : IsTeichmuellerElement B.p t) : t ∈ ArtinSoluble.Z.WittSubring B.p := by
  rcases ht with rfl | ⟨m, hm, h⟩
  · exact zero_mem _
  · exact Subring.le_topologicalClosure _ (Subring.subset_closure
      ⟨m, (Nat.Prime.coprime_iff_not_dvd B.fp.out).1 hm.symm, h⟩)

theorem exists_const (c : Coef B) (a : ℕ → ArtinSoluble.Z.WittSubring B.p) :
    ∃ z : c.WW, ArtinSoluble.Ultra.HasLim (fun m => (a m : ℂ_[B.p])) z.1 := by
  obtain ⟨π, h, -⟩ := exists_good_element_coefficientRings c
  obtain ⟨z, hz⟩ := ArtinSoluble.Ultra.exists_hasLim (a := fun m => (a m : ℂ_[B.p])) (C := 1)
    (.of_forall fun m => h.le_one _ (wittRing_le_unramifiedIntegers c (a m).2))
  exact ⟨⟨z, _, fun m => wittRing_le_unramifiedIntegers c (a m).2, hz⟩, hz⟩

theorem exists_residue (c : Coef B) (o : c.WW) :
    ∃ (a : ℕ → ArtinSoluble.Z.WittSubring B.p) (z : c.WW), ArtinSoluble.Ultra.HasLim (fun m => (a m : ℂ_[B.p])) z.1 ∧ ‖o.1 - z.1‖ < 1 := by
  obtain ⟨π, h, -⟩ := exists_good_element_coefficientRings c
  obtain ⟨v, hv, hl⟩ := o.2
  choose t ht ht' using fun m => ball_teich (h.le_one _ (hv m))
  obtain ⟨z, hz⟩ := exists_const c fun m => ⟨t m, isT_mem (ht m)⟩
  refine ⟨fun m => ⟨t m, isT_mem (ht m)⟩, z, hz, ?_⟩
  exact ((hl.sub hz).norm_le (.of_forall fun m =>
    h.le_pi (sub_mem (hv m) (wittRing_le_unramifiedIntegers c (isT_mem (ht m)))) (ht' m))).trans_lt h.lt_one

theorem norm_gen {p d : ℕ} [Fact p.Prime] {L Λ : Type} [NormedField L] [IsUltrametricDist L]
    (W : Subring L) (π : L) (h : Good W π) (hp' : ‖(p : L)‖ < 1)
    [CommRing Λ] [IsLocalRing Λ] [Algebra (ArtinSoluble.Iwasawa W (Multiplicative (Fin d → ℤ_[p]))) Λ]
    [Module.Finite (ArtinSoluble.Iwasawa W (Multiplicative (Fin d → ℤ_[p]))) Λ] (x : Λ →+* L)
    (hx : ∀ o : W, x (algebraMap (ArtinSoluble.Iwasawa W (Multiplicative (Fin d → ℤ_[p]))) Λ (algebraMap W _ o)) = o.1)
    (hf : ∀ g, IsOfFinOrder (x (algebraMap (ArtinSoluble.Iwasawa W (Multiplicative (Fin d → ℤ_[p]))) Λ (Iwasawa.of _ g)))) :
    (∀ y, ‖x y‖ ≤ 1) ∧ ∀ y, ¬IsUnit y → ‖x y‖ < 1 := by
  have : IsLocalRing W := (h.isDiscreteValuationRing_of_good).toIsLocalRing
  have : Algebra.IsIntegral (ArtinSoluble.Iwasawa W (Multiplicative (Fin d → ℤ_[p]))) Λ := Algebra.IsIntegral.of_finite _ _
  have hp : (p : W) ∈ IsLocalRing.maximalIdeal W := fun hu => by
    have h1 := (h.isUnit_iff _).1 hu
    exact absurd (show ‖(p : L)‖ = 1 by simpa using h1) hp'.ne
  have : IsAdicComplete (IsLocalRing.maximalIdeal W) W := by rw [h.maximalIdeal_eq]; exact h.adic
  have : PComplete p W := PComplete.of_mem (IsLocalRing.maximalIdeal W) hp
  let e : Multiplicative (Fin d → ℤ_[p]) ≃ₜ* Multiplicative (Fin d → ℤ_[p]) := .refl _
  have : IsLocalRing (ArtinSoluble.Iwasawa W (Multiplicative (Fin d → ℤ_[p]))) :=
    (Iwasawa.coords W e).symm.toRingEquiv.isLocalRing
  let f := x.comp (algebraMap (ArtinSoluble.Iwasawa W (Multiplicative (Fin d → ℤ_[p]))) Λ)
  have hA : ∀ o, ‖f (algebraMap W _ o)‖ ≤ 1 := fun o => by
    rw [show f (algebraMap W _ o) = o.1 from hx o]; exact h.le_one _ o.2
  have hA' : ∀ o, ¬IsUnit o → ‖f (algebraMap W _ o)‖ < 1 := fun o ho => by
    rw [show f (algebraMap W _ o) = o.1 from hx o]
    exact lt_of_le_of_ne (h.le_one _ o.2) fun e => ho ((h.isUnit_iff o).2 e)
  exact ⟨le_one_of_integral x (le_one e f hA hf), fun y hy =>
    lt_one_of_local x (le_one e f hA hf) (fun u hu => lt_one e f hA hf hp' hA' hu) hy⟩

variable [CanP] {D : Datum B} {c : Coef B} {A : F0 D} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ}
  {𝓕 : FamilyThroughAnchor 𝔊 φ0} {a : Axis A 𝓕} {b : FiniteOrderDiamondBase D c}

theorem norm_point (Sl : Slice a b) [IsLocalRing Sl.Λ] (x : Sl.Λ →+* PadicComplexUltrapower B.p) (hx : Sl.IsFiniteOrderSlicePoint x) :
    (∀ y, ‖x y‖ ≤ 1) ∧ ∀ y, ¬IsUnit y → ‖x y‖ < 1 := by
  have := B.fp
  obtain ⟨π, -, h⟩ := exists_good_element_coefficientRings b.c'
  have := Sl.fin
  exact norm_gen (p := B.p) (d := A.dW) (ArtinGalois.Fam.WW (Oof B b.c'.Ep)) _ h norm_p_lt x hx.1 hx.2

end ArtinGaloisProofs.SliceBaseFamily
