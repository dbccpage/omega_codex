import Gln.ArtinConjecture.GaloisFields.Families.FamilyModel.Statement
import Gln.ArtinConjecture.GaloisFields.Families.Polarisation.GaloisActionOnPlaces
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.rk_fam
open ArtinGalois.ReciprocityTheoremAssembly
open ArtinGalois.Fam (Base Datum Coef F0 Loci FamilyThroughAnchor Axis Lies DatumLiesOver Off CanP WeightGroup Dg)

theorem conj_gal {B : Base} {D : Datum B} (hgal : D.IsGal) {h0 g0 : DworkFamily.St.AbsGaloisRat} (hh : h0 ∈ DworkFamily.St.Gal D.F)
    (hg : g0 ∈ DworkFamily.St.Gal D.K) : h0 * g0 * h0⁻¹ ∈ DworkFamily.St.Gal D.K := by
  unfold DworkFamily.St.Gal at hg ⊢
  rw [IntermediateField.mem_fixingSubgroup_iff] at hg ⊢
  intro x hx
  have hx' : h0⁻¹ x ∈ D.K := hgal _ (inv_mem hh) x hx
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hg _ hx']
  exact AlgEquiv.apply_symm_apply h0 x

theorem ofAbsGaloisRat_smul {B : Base} (h0 : GQ) (v : ℕ → QPlace) :
    ofAbsGaloisRat B.p h0 • Place.ofSeq B.p v = Place.ofSeq B.p fun n => h0 • v n :=
  Place.ofSeq_smul (fun _ => h0) v

theorem gMove : FixedPlaceTranslation := by
  intro B D h v w₀ hgal hh hl
  let w₀' : RamanujanSelberg.Pl D.K := ⟨(toAbsoluteGalois B.p h • v).ideal.under (NumberField.RingOfIntegers D.K),
    (CharactersWithLocalConditions.under_max D.K _).isPrime, CharactersWithLocalConditions.under_ne_bot D.K _⟩
  refine ⟨h * (ofAbsGaloisRat B.p (toAbsoluteGalois B.p h))⁻¹, toAbsoluteGalois B.p h • v, w₀', ?_, ?_, ⟨inferInstance, rfl⟩, ?_⟩
  · rw [map_mul, map_inv, toAbsGaloisRat_ofAbsGaloisRat, mul_inv_cancel]; exact one_mem _
  · have := ofAbsGaloisRat_smul (B := B) (toAbsoluteGalois B.p h) (fun _ => v)
    show h • Place.ofSeq B.p (fun _ => v) = (h * (ofAbsGaloisRat B.p (toAbsoluteGalois B.p h))⁻¹) • Place.ofSeq B.p (fun _ => toAbsoluteGalois B.p h • v)
    rw [← this, mul_smul, inv_smul_smul]
  · refine ⟨(toAbsoluteGalois B.p h • v).ideal, inferInstance, rfl, ?_⟩
    rw [QPlace.smul_ideal, inv_smul_smul]; exact hl.2

theorem gSR : BadPlacesGaloisStable := by
  intro B D h hgal hh x hx
  obtain ⟨g, v, hg, rfl, hv⟩ := hx
  refine ⟨h * g * (ofAbsGaloisRat B.p (toAbsoluteGalois B.p h))⁻¹, fun n => toAbsoluteGalois B.p h • v n, ?_, ?_, ?_⟩
  · show toAbsoluteGalois B.p (h * g * (ofAbsGaloisRat B.p (toAbsoluteGalois B.p h))⁻¹) ∈ DworkFamily.St.Gal D.K
    rw [map_mul, map_mul, map_inv, toAbsGaloisRat_ofAbsGaloisRat]
    exact conj_gal hgal hh hg
  · rw [← ofAbsGaloisRat_smul, smul_smul, smul_smul, inv_mul_cancel_right]
  · rcases hv with ⟨s, hs, hl⟩ | ⟨i, hl⟩
    · exact Or.inl ⟨s, hs, fun n => ⟨inferInstance, (ArtinGaloisProofs.F8_pol.under_smul_fix hh _).trans (hl n).2⟩⟩
    · exact Or.inr ⟨i, hl.mono fun n hn => ⟨inferInstance, (ArtinGaloisProofs.F8_pol.under_smul_fix hh _).trans hn.2⟩⟩
def cPl {A : DworkFamily.St.Fld} [NumberField A] (s : RamanujanSelberg.Pl A) : ℕ := ringChar (NumberField.RingOfIntegers A ⧸ s.asIdeal)

theorem char_lies {A : DworkFamily.St.Fld} [NumberField A] {v : QPlace} {s : RamanujanSelberg.Pl A} (h : Lies v.ideal s) :
    v.char = cPl s := by
  unfold QPlace.char cPl
  rw [← h.2]
  have hinj := Ideal.quotientMap_injective (I := v.ideal) (f := algebraMap (NumberField.RingOfIntegers A) AlgebraicIntegers₃)
  have := charP_of_injective_ringHom hinj (ringChar (NumberField.RingOfIntegers A ⧸ v.ideal.under _))
  exact ringChar.eq _ _

theorem gFin : BadPlaceCharsFinite := by
  intro B D
  refine ((D.S0.finite_toSet.image fun s => ((fun _ => cPl s : ℕ → ℕ) : Germ (ArtinSoluble.NatHyperfilter : Filter ℕ) ℕ)).union
    (Set.finite_range fun i : Fin D.r => ((fun n => cPl (D.q i n) : ℕ → ℕ) : Germ (ArtinSoluble.NatHyperfilter : Filter ℕ) ℕ))).subset ?_
  rintro _ ⟨x, ⟨g, v, -, rfl, hv⟩, rfl⟩
  rw [Place.Aux.char_eq]
  rcases hv with ⟨s, hs, hl⟩ | ⟨i, hl⟩
  · exact Or.inl ⟨s, hs, congrArg _ (funext fun m => (char_lies (hl m)).symm)⟩
  · exact Or.inr ⟨i, Germ.coe_eq.2 (hl.mono fun m hm => (char_lies hm).symm)⟩
theorem gLies : PlacesBelowEventuallyEq := by
  intro B D g v v' w w' hg hv hv' he
  rw [← one_smul (𝔾 B.p) (Place.ofSeq B.p v'), Place.Aux.eq_iff] at he
  obtain ⟨s, hs, hx⟩ := he
  obtain ⟨t, ht, hK⟩ := exists_ofSeq_of_mem_limSub (inv_mem hx) (LimitField.ofField B.p D.K)
  have h1 : toAbsoluteGalois B.p (ofSeq B.p (s * t)) ∈ DworkFamily.St.Gal D.K := by
    have hK' : toAbsoluteGalois B.p ((g⁻¹ * 1 * ofSeq B.p s)⁻¹⁻¹ * ofSeq B.p t) ∈ DworkFamily.St.Gal D.K := hK
    have := mul_mem hg hK'
    rw [← map_mul] at this
    convert this using 2
    simp [map_mul, mul_assoc]
  rw [toAbsGaloisRat_ofSeq] at h1
  have hev : ∀ᶠ m in (ArtinSoluble.NatHyperfilter : Filter ℕ), (s * t) m ∈ DworkFamily.St.Gal D.K :=
    (tendsto_ultralimit (s * t)).eventually ((IntermediateField.fixingSubgroup_isOpen D.K).mem_nhds h1)
  filter_upwards [hs, hev] with m hm hm'
  have hst : (s m * t m) • v m = v' m := by
    rw [mul_smul, show t m • v m = v m from ht m, hm]
  apply IsDedekindDomain.HeightOneSpectrum.ext
  rw [← (hv m).2, ← (hv' m).2, ← hst, QPlace.smul_ideal, ArtinGaloisProofs.F8_pol.under_smul_fix (k := s m * t m) hm']
end ArtinGaloisProofs.rk_fam
