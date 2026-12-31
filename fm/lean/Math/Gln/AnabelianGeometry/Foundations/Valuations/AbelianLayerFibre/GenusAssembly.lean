import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.AbelianLayerFibre.GenusStatements
import Gln.AnabelianGeometry.Foundations.Valuations.ReductionData.ResidueInclusion

noncomputable section

namespace PadicSections
namespace G

open B

theorem grdOne2AbvGen_charP {k : Type} [Field k] (p : ℕ) [CharP k p] (hp : p.Prime)
    (O : ValuationSubring k) : CharP (IsLocalRing.ResidueField O) p := by
  rw [CharP.charP_iff_prime_eq_zero hp]
  have h : (p : O) = 0 := Subtype.ext (by simp)
  rw [← map_natCast (IsLocalRing.residue O) p, h, map_zero]

theorem grdOne2AbvGen_of (hR : GoodRingResidueExtension) (hH : UnramifiedAbelianHurwitz) : RingAboveGoodOfGenus := by
  intro hP p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC hGr O hO hIn N hN hle v gv hv u hu
  obtain ⟨hv0, hvF, hvG⟩ := hv
  obtain ⟨hu0, hcomp, hrest⟩ :=
    hR hP p l n g hp hl hpl k₁ L A hfin S hC hGr O hO hIn N hN hle v gv hv0 ⟨hvF, hvG⟩ u hu
  refine ⟨hu0, ?_⟩
  letI a1 := (grdOneResHom (IntermediateField.inclusion hle).toRingHom v u
    (fun c => by rw [← hu]; rfl)).toAlgebra
  letI a2 := (grdOneResHom (grdOneIota (k₁ := k₁) N) O v hv0).toAlgebra
  letI a3 := (grdOneResHom (grdOneIota (k₁ := k₁) (IntermediateField.fixedField (grdOneH0 (l := l) N)))
    O u hu0).toAlgebra
  obtain ⟨hFD, hGal, hab, hexp, hdeg, hunr⟩ := hrest
  haveI : IsScalarTower (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField v)
      (IsLocalRing.ResidueField u) :=
    IsScalarTower.of_algebraMap_eq (fun c => (RingHom.congr_fun hcomp c).symm)
  have hk : IsAlgClosed (IsLocalRing.ResidueField O) := grdDataExGlueA_algClosed O
  haveI := grdOne2AbvGen_charP p hp O
  have := hH (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField v) (IsLocalRing.ResidueField u)
    p l gv hk hp inferInstance hl (Ne.symm hpl) hvF hvG hFD hGal hab hexp hunr
  rw [hdeg] at this
  refine ⟨this.1, ?_⟩
  have e : ((l ^ (2 * gv.toNat) : ℕ) : ℤ) = (l : ℤ) ^ (2 * gv.toNat) := by push_cast; rfl
  rw [← e]
  exact this.2

end G
end PadicSections
