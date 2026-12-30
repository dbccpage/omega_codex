import Gln.ArtinConjecture.GaloisFields.Families.SystemOverGroundFields.BaseChangeMaps
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CoherentFamilySystem
open ArtinGalois.ReciprocityTheoremAssembly
open ArtinGalois.Fam (Base Datum Coef F0 Loci FamilyThroughAnchor Axis Lies DatumLiesOver Off CanP WeightGroup Dg)
set_option genInjectivity false
set_option genSizeOf false
variable [CanP]

theorem charLies {B : Base} {F : DworkFamily.St.Fld} [NumberField F] {s : RamanujanSelberg.Pl F} {P : Ideal DworkFamily.St.Zb}
    (hp : (B.p : NumberField.RingOfIntegers F) ∈ s.asIdeal) (hl : Lies P s) : ringChar (DworkFamily.St.Zb ⧸ P) = B.p := by
  have hmem : (B.p : DworkFamily.St.Zb) ∈ P := by
    rw [← hl.2] at hp
    simpa [Ideal.under, Ideal.mem_comap] using hp
  have := hl.1
  have h0 : ((B.p : ℕ) : DworkFamily.St.Zb ⧸ P) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk P)]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (by exact_mod_cast hmem)
  haveI : CharP (DworkFamily.St.Zb ⧸ P) B.p := (CharP.charP_iff_prime_eq_zero (Fact.out : B.p.Prime)).2 h0
  exact ringChar.eq (DworkFamily.St.Zb ⧸ P) B.p

theorem not_tame_and_mem_SR {B : Base} {Δ : FamilySystemData B} {D : Datum B} {A : F0 D} {S : Setting B.p} (hf : Fits Δ A S) (hS0 : D.S0p)
    {w : Place B.p} (hw : w ∉ S.pR) : ¬ (Tame w ∧ w ∈ FamilyThroughAnchor.SR D) := by
  rintro ⟨ht, g, v, hg, rfl, h⟩
  rcases h with ⟨s, hs, hl⟩ | ⟨i, hi⟩
  · apply ht.2
    rw [Place.smul_mem_pPlaces]
    show (Place.ofSeq B.p v).char = Filter.Germ.const B.p
    rw [ArtinSoluble.Cheb.char_eq_const]
    exact Filter.Eventually.of_forall fun n => charLies ((hS0 s).1 hs) (hl n)
  · apply hw
    apply Or.inr
    have hr : Place.ofSeq B.p v ∈ S.R := (hf.R v).2 ⟨i, hi⟩
    exact S.R_primeSet.stable g (S.K_le_F ((hf.K g).2 hg)) _ hr
end ArtinGaloisProofs.CoherentFamilySystem
