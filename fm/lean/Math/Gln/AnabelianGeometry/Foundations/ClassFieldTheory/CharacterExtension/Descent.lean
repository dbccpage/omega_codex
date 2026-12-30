import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.CharacterExtension.GaloisGroupExtension
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.CharacterExtension.TwistToDegree
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TameDescent.DegreeCharacter
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.FrobeniusElements.CharacterInjectivity
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.Reciprocity.PrincipalDivisorDegree
import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeRationality.TwistedZetaSeries
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerZetaSums.PointwiseRecurrence

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem isHecke_inv_of_isHecke {R : Type} [CommMonoid R] {ka K : Type} [Field ka] [Field K] [Algebra ka K]
    {M : Finset (B.HPlace ka K)} {a : Ide ka K →* Rˣ} (ha : IsHecke M a) : IsHecke M a⁻¹ := by
  obtain ⟨⟨na, hna, ha1⟩, ha2, ha3⟩ := ha
  refine ⟨⟨na, hna, fun x => ?_⟩, fun x hx => ?_, fun x hx hM => ?_⟩
  · rw [MonoidHom.inv_apply, inv_pow, ha1, inv_one]
  · rw [MonoidHom.inv_apply, ha2 x hx, inv_one]
  · rw [MonoidHom.inv_apply, ha3 x hx hM, inv_one]

theorem cFDDescGL_of (hR : ArtinReciprocityCharacters) (hHK : HeckeLFunctionRoots) (hW : WeilDifferentialExists) (hPsi : PsiEx) (hFin : FunctionFieldDivisorFiniteness) :
    GaloisCharacterDescentSubgroup := by
  intro l p _ hp hlp ka K _ _ _ _ _ hK pi hpi M n hn hpn ch hch H et0 hker hHo hin0 et1 hko hin1
    hn1 hfr
  obtain ⟨et', hres, het', ⟨D, hD, hD0⟩, x0, hx0⟩ := exists_galoisCharacter_extension hp hK pi M n ch hch.2 H et0 hker
    hHo et1 hko hin1 hn1 hin0 hfr
  obtain ⟨ch', hch', hG'⟩ := hR l p hp hlp ka K hK pi hpi M n hn hpn et' het'
  have het0 : et0 ∈ GaloisCharacterSet l (∅ : Finset (B.HPlace ka K)) D :=
    ⟨by rw [hker]; exact hHo, fun w hw _ i hi => hin0 w hw i hi, hD0⟩
  obtain ⟨ch0, hch0, hG0⟩ := hR l p hp hlp ka K hK pi hpi ∅ D hD (Or.inr rfl) et0 het0
  have hmemH : ∀ g, g ∈ H ↔ et0 g = 1 := fun g => by rw [← hker, MonoidHom.mem_ker]
  set th := ch * ch'⁻¹ with hthdef
  have hth : IsHecke M th := isHecke_mul hch.1 (isHecke_inv_of_isHecke hch'.1)
  have hdiv : ∀ x : B.HPlace ka K, x ∉ M → ∀ r : ℕ, ch0 (piE pi (Finsupp.single x 1)) ^ r = 1 →
      th (piE pi (Finsupp.single x 1)) ^ r = 1 := by
    intro x hx r hr
    have hF := isFrobeniusOverPlace_chosenFrobenius hp hK x
    have h0 : et0 (frX x) = ch0 (piE pi (Finsupp.single x 1)) :=
      hG0.2.2 x (Finset.notMem_empty x) _ hF
    have hFr : frX x ^ r ∈ H := by rw [hmemH, map_pow, h0, hr]
    have h1 := hfr x hx _ hF r hFr
    have h2 : et' (frX x ^ r) = et1 ⟨frX x ^ r, hFr⟩ := hres ⟨_, hFr⟩
    rw [map_pow, hG'.2.2 x hx _ hF, h1] at h2
    rw [hthdef, MonoidHom.mul_apply, MonoidHom.inv_apply, mul_pow, inv_pow, ← h2, mul_inv_cancel]
  obtain ⟨i, ze, hze⟩ := exists_twist_eq_degree_power hHK hW hPsi hFin hp hlp hK pi hpi M th ch0 hth
    (isHecke_of_isHecke_empty hch0.1) D hD hch0.2 hdiv x0 hx0
  have hχ : IsHecke M (th * ch0 ^ i) :=
    isHecke_mul hth (isHecke_pow₂ (isHecke_of_isHecke_empty hch0.1) i)
  obtain ⟨⟨N, hN, hχN⟩, -, -⟩ := hχ
  have hP : DivisorPlaceFiniteness ka K := hFin ka K hK
  have hzx : ∀ x : B.HPlace ka K, (((th * ch0 ^ i) (piE pi (Finsupp.single x 1)) :
      (PadicAlgCl l)ˣ) : PadicAlgCl l) = ze ^ x.deg := by
    intro x
    rw [hze _ _ (isIdeleDivisor_uniformizerIdele pi hpi _), hDiv_deg_single, one_mul, zpow_natCast]
  have hze0 : ze ≠ 0 := by
    intro h0
    have := hzx x0
    rw [h0, zero_pow (Nat.one_le_iff_ne_zero.mp (one_le_place_deg₂ hP x0))] at this
    exact Units.ne_zero _ this
  set ζ : (PadicAlgCl l)ˣ := Units.mk0 ze hze0 with hζdef
  have hζx : ∀ x : B.HPlace ka K, (th * ch0 ^ i) (piE pi (Finsupp.single x 1)) = ζ ^ x.deg := by
    intro x
    apply Units.ext
    rw [hzx x, Units.val_pow_eq_pow_val, hζdef, Units.val_mk0]
  have hζfin : IsOfFinOrder ζ := by
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨x0.deg * N, Nat.mul_pos (one_le_place_deg₂ hP x0) hN, ?_⟩
    rw [pow_mul, ← hζx x0, hχN]
  obtain ⟨etz, -, hzo, hzi, hzf⟩ := existsDegreeCharacter_holds l p hp ka K hK (orderOf ζ) hζfin.orderOf_pos ζ rfl
  set et : HE.GK K →* (PadicAlgCl l)ˣ := et' * etz * (et0 ^ i)⁻¹ with hetdef
  have hGal : GalOf pi M ch et := by
    refine ⟨?_, fun w hw hM j hj => ?_, fun x hx F hF => ?_⟩
    · have hO : IsOpen (((et'.ker ⊓ etz.ker) ⊓ et0.ker : Subgroup (HE.GK K)) : Set (HE.GK K)) := by
        rw [Subgroup.coe_inf, Subgroup.coe_inf, hker]
        exact (het'.1.inter hzo).inter hHo
      refine Subgroup.isOpen_mono ?_ hO
      intro g hg
      simp only [Subgroup.mem_inf, MonoidHom.mem_ker] at hg ⊢
      rw [hetdef, MonoidHom.mul_apply, MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.pow_apply,
        hg.1.1, hg.1.2, hg.2]
      simp
    · rw [hetdef, MonoidHom.mul_apply, MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.pow_apply,
        het'.2.1 w hw hM j hj, hzi w hw j hj, hin0 w hw j hj]
      simp
    · have h0 : et0 F = ch0 (piE pi (Finsupp.single x 1)) := hG0.2.2 x (Finset.notMem_empty x) F hF
      have hz := hζx x
      rw [hthdef, MonoidHom.mul_apply, MonoidHom.mul_apply, MonoidHom.inv_apply,
        MonoidHom.pow_apply] at hz
      rw [hetdef, MonoidHom.mul_apply, MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.pow_apply,
        hG'.2.2 x hx F hF, hzf x F hF, h0, ← hz]
      group
      rw [mul_comm (ch' _) (ch _), mul_assoc, zpow_neg_one, mul_inv_cancel, mul_one]
  have hI : ChebotarevGaloisCharacterUnique := cFInjL_of cFDenL_holds
  refine ⟨et, ⟨hGal.1, hGal.2.1, fun g => ?_⟩, hGal⟩
  have h1 : GalOf pi M (1 : Ide ka K →* (PadicAlgCl l)ˣ) (et ^ n) := by
    refine ⟨?_, fun w hw hM j hj => ?_, fun x hx F hF => ?_⟩
    · refine Subgroup.isOpen_mono ?_ hGal.1
      intro y hy
      rw [MonoidHom.mem_ker] at hy ⊢
      rw [MonoidHom.pow_apply, hy, one_pow]
    · rw [MonoidHom.pow_apply, hGal.2.1 w hw hM j hj, one_pow]
    · rw [MonoidHom.pow_apply, hGal.2.2 x hx F hF, hch.2, MonoidHom.one_apply]
  have h2 : GalOf pi M (1 : Ide ka K →* (PadicAlgCl l)ˣ) 1 := by
    refine ⟨?_, fun w hw hM j hj => rfl, fun x hx F hF => rfl⟩
    rw [MonoidHom.ker_one]
    exact isOpen_univ
  have h3 := hI l p hp hlp ka K hK pi hpi M 1 _ _ h1 h2
  have := congrArg (fun f : HE.GK K →* (PadicAlgCl l)ˣ => f g) h3
  simpa [MonoidHom.pow_apply] using this

end FunctionFieldLFunctionRoots
end G
end PadicSections
