import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PRankTower.GenusFromTorsion

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O

theorem kummerCover_out (hO : PartnerCoversCharTwo) (l : ℕ) (k F E k' F' E' : Type) [Field k] [Field F]
    [Algebra k F] [Field E] [Algebra k E] [Algebra F E] [IsScalarTower k F E] [Field k'] [Field F']
    [Algebra k' F'] [Field E'] [Algebra k' E'] [Algebra F' E'] [IsScalarTower k' F' E']
    (hac : IsAlgClosed k) (hac' : IsAlgClosed k') (hch : ringChar k = 2) (hch' : ringChar k' = 2)
    (hs : V.IsAlgebraicOverFiniteField k) (hs' : V.IsAlgebraicOverFiniteField k') (hl : l.Prime) (hl2 : l ≠ 2)
    (hF : IsFunField k F) (hE : IsFunField k E) (hF' : IsFunField k' F') (hE' : IsFunField k' E')
    (c : KummerCyclicCover (k := k) (F := F) l E) (c' : KummerCyclicCover (k := k') (F := F') l E')
    (hPl : Nat.card (picTors k F l) = Nat.card (picTors k' F' l))
    (hPlE : Nat.card (picTors k E l) = Nat.card (picTors k' E' l))
    (hP2 : Nat.card (picTors k F 2) = Nat.card (picTors k' F' 2))
    (hP2E : Nat.card (picTors k E 2) = Nat.card (picTors k' E' 2))
    (t : F) (BB Df : HDiv k F) (t' : F') (BB' Df' : HDiv k' F')
    (h1 : FormDivIs (dd (k := k) t) (2 • BB)) (h2 : IsDivOf k F c.f Df)
    (h3 : FormDivIs (dd (k := k') t') (2 • BB')) (h4 : IsDivOf k' F' c'.f Df') :
    (Ord l BB Df ↔ Ord l BB' Df') := by
  haveI := hac
  haveI := hac'
  haveI : CharP k 2 := ringChar.of_eq hch
  haveI : CharP k' 2 := ringChar.of_eq hch'
  obtain ⟨CF, hCF⟩ := (PadicSections.Z.cartier_properties 2).1 k F Nat.prime_two hF
  obtain ⟨CE, hCE⟩ := (PadicSections.Z.cartier_properties 2).1 k E Nat.prime_two hE
  obtain ⟨CF', hCF'⟩ := (PadicSections.Z.cartier_properties 2).1 k' F' Nat.prime_two hF'
  obtain ⟨CE', hCE'⟩ := (PadicSections.Z.cartier_properties 2).1 k' E' Nat.prime_two hE'
  obtain ⟨gF, hgF, hgF'⟩ := exists_common_genus_of_card_picTors_eq hs hs' hF hF' hl hl2 hPl
  obtain ⟨gE, hgE, hgE'⟩ := exists_common_genus_of_card_picTors_eq hs hs' hE hE' hl hl2 hPlE
  exact hO l k F E k' F' E' hl hl2 hF hE hF' hE' c c' CF CE CF' CE' hCF hCE hCF' hCE'
    (pullComm 2 k F E Nat.prime_two hF hE CF CE hCF hCE)
    (pullComm 2 k' F' E' Nat.prime_two hF' hE' CF' CE' hCF' hCE')
    gF gE hgF hgE hgF' hgE' hP2 hP2E t BB Df t' BB' Df' h1 h2 h3 h4

end G
end PadicSections
