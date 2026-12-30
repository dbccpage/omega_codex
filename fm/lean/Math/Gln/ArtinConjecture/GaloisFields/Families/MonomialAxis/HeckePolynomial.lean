import Gln.ArtinConjecture.GaloisFields.Families.MonomialAxis.TamePlaceOffLevel
import Gln.ArtinConjecture.GaloisFields.Families.AxisConstruction.LimitMap
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.rk_ax
open ArtinGalois.Fam (Base Datum Coef F0 Lies)
open DworkFamily.St (AbsGaloisRat Gal)
open ArtinSoluble ArtinSoluble.R ArtinGalois.ReciprocityTheoremAssembly Filter

theorem iwLim_const_eq (hS : ArtinGalois.Fam.WeightRingProperties) {B : Base} {D : Datum B} (A : F0 D) {c : Coef B} {a b : A.AxisIwasawaAlgebra c}
    (h : ArtinGalois.Fam.IsIwasawaUltralimit B.p (fun _ => a) b) : a = b := by
  obtain ⟨y, -, hy⟩ := ArtinGaloisProofs.F10_one.lim_unique (c := c) hS A (fun _ => a)
  exact (hy a (ArtinGaloisProofs.F10_one.iwasawaUltralimit_const a)).trans (hy b h).symm

variable [ArtinGalois.Fam.CanP]

set_option maxHeartbeats 800000 in
theorem f2_holds (hF : FIn) (hS : SIn) {B : Base} {Δ : ArtinGalois.ReciprocityTheoremAssembly.FamilySystemData B} (x : Pt Δ) (hv : x.A.ValIn x.c)
    (θ : x.S.W →* (WeightAlgebra x.k x.S.d)ˣ) (eI : WeightAlgebra x.k x.S.d ≃+* x.A.AxisIwasawaAlgebra x.c)
    (hC : ∀ (o : x.k.O) (o' : x.c.O), o.1 = o'.1 → eI (MvPowerSeries.C o) = algebraMap _ _ o')
    (hθ : ∀ y, eI (θ y) = Iwasawa.of x.c.O
      ((Multiplicative.ofAdd fun i => y.toAdd (Fin.cast x.fits.d.symm i)) : x.A.Wax))
    (w : Place B.p) (hw : Tame w) (g : x.S.GK) (hg : w.IsFrob x.S.K g) :
    (x.X.H w).map (eI.symm.toRingHom.comp (x.a.α.comp x.l.eT.toRingHom)) =
      (rr x.A x.fits x.k x.hk hv θ g).charpolyRev := by
  obtain ⟨v, hch, ⟨g1, hg1, hweq⟩, hD, hI, hFr⟩ := hS.Place_IsFixed_exists_qPlace hw.1
  haveI := v.isMaximal
  have hp := p_notMem hw.2 hch
  have hvp : v.char ≠ B.p := fun h => hp (by rw [QPlace.natCast_mem_iff, h])
  have hFrob : DworkFamily.St.IsFrob x.D.K v.ideal (toAbsoluteGalois B.p g)⁻¹ := frob_bridge (K := x.S.K) x.fits.K hD hI hFr hg
  have hS0 : x.D.S0p := x.seed.2.1
  have hLies : Lies v.ideal (FrobeniusInertiaGalois₂.placeUnder₆ x.D.K v.ideal) := ⟨v.isMaximal, rfl⟩
  have hOff := off_const hS0 hp
  have hH1 := x.l.H (fun _ => v) _ (fun _ => hLies) hOff
  have hg1K : g1 ∈ x.S.K := (x.fits.K g1).2 (by rw [hg1]; exact one_mem _)
  have hnot : Place.ofQ B.p v ∉ x.S.pR ∪ x.X.lev := by
    rintro (h | h)
    · rcases h with h | h
      · exact hvp (Filter.Germ.const_inj.1 ((char_ofQ v).symm.trans h))
      · exact ofQ_notMem_R x.fits v h
    · exact ofQ_notMem_SR_of_char_ne hS0 hvp ((x.l.lev _).1 h).2
  have hsm : x.X.H w = x.X.H (Place.ofQ B.p v) := by rw [hweq]; exact x.X.H_smul _ hnot g1 hg1K
  have hFI := x.a.αH _ hOff
  have heq : (x.𝓕.FamilyHeckePolynomial fun _ => FrobeniusInertiaGalois₂.placeUnder₆ x.D.K v.ideal).map x.a.α = (x.A.InducedAxisMatrix x.c (toAbsoluteGalois B.p g)).charpolyRev := by
    ext i
    have := hFI (fun _ => v.ideal) (fun _ => (toAbsoluteGalois B.p g)⁻¹) (fun _ => ⟨hLies, hFrob⟩) i
    simp only [inv_inv] at this
    exact (iwLim_const_eq hF.weightRingProperties₂ x.A this).symm
  rw [hsm, ← Polynomial.map_map, ← Polynomial.map_map]
  rw [show Polynomial.map x.l.eT.toRingHom (x.X.H (Place.ofQ B.p v)) = _ from hH1, heq]
  exact (charpoly_eq x.A x.fits x.k x.hk hv θ eI hC hθ g.2).symm

end ArtinGaloisProofs.rk_ax
