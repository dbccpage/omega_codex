import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussRing.LocalInclusion
import Gln.AnabelianGeometry.Foundations.Valuations.GaussRing.PrimitiveMultiple

noncomputable section

namespace PadicSections
namespace G
namespace ResidueFieldAlgebraicExtension

open ResidueMapLocalExtension Polynomial

variable {L M : Type} [Field L] [Field M] [Algebra L M]

def iota (Ot : ValuationSubring L) (w : ValuationSubring M) (hw : w.comap (algebraMap L M) = Ot) :
    IsLocalRing.ResidueField Ot →+* IsLocalRing.ResidueField w :=
  haveI := isLocalHom_phi Ot w hw
  IsLocalRing.ResidueField.map (phi Ot w hw)

theorem iota_residue (Ot : ValuationSubring L) (w : ValuationSubring M)
    (hw : w.comap (algebraMap L M) = Ot) (x : Ot) :
    iota Ot w hw (IsLocalRing.residue Ot x) = IsLocalRing.residue w (phi Ot w hw x) := by
  have := isLocalHom_phi Ot w hw
  exact IsLocalRing.ResidueField.map_residue _ _

theorem iota_comp (Ot : ValuationSubring L) (w : ValuationSubring M)
    (hw : w.comap (algebraMap L M) = Ot) :
    (iota Ot w hw).comp (IsLocalRing.residue Ot) = (IsLocalRing.residue w).comp (phi Ot w hw) :=
  RingHom.ext (iota_residue Ot w hw)

theorem isAlgebraic [Algebra.IsAlgebraic L M] (Ot : ValuationSubring L) (w : ValuationSubring M)
    (hw : w.comap (algebraMap L M) = Ot) (xb : IsLocalRing.ResidueField w) :
    ∃ q : Polynomial (IsLocalRing.ResidueField Ot), q ≠ 0 ∧ q.eval₂ (iota Ot w hw) xb = 0 := by
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective xb
  obtain ⟨P, hP, hPx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := L) (x : M)
  obtain ⟨c, i0, hc, hcO, hc1⟩ := GaussRingNormalisation.normalize Ot P hP
  have hlift : C c * P ∈ Polynomial.lifts Ot.subtype := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [coeff_C_mul]
    exact ⟨⟨_, hcO i⟩, rfl⟩
  obtain ⟨Q, hQ⟩ := hlift
  rw [Polynomial.coe_mapRingHom] at hQ
  have hQi0 : Q.coeff i0 = 1 := by
    apply Subtype.ext
    have := congrArg (fun p => Polynomial.coeff p i0) hQ
    simp only [coeff_map, coeff_C_mul] at this
    exact this.trans hc1
  refine ⟨Q.map (IsLocalRing.residue Ot), ?_, ?_⟩
  · intro h0
    have := congrArg (fun p => Polynomial.coeff p i0) h0
    simp only [coeff_map, hQi0, map_one, coeff_zero] at this
    exact one_ne_zero this
  · rw [eval₂_map, iota_comp]
    have hz : Q.eval₂ (phi Ot w hw) x = 0 := by
      apply Subtype.ext
      have h1 := Polynomial.hom_eval₂ Q (phi Ot w hw) w.subtype x
      have h2 : w.subtype.comp (phi Ot w hw) = (algebraMap L M).comp Ot.subtype := rfl
      rw [h2, ← eval₂_map, hQ] at h1
      change w.subtype (Q.eval₂ (phi Ot w hw) x) = 0
      rw [h1]
      change aeval (x : M) (C c * P) = 0
      rw [map_mul, hPx, mul_zero]
    rw [← Polynomial.hom_eval₂, hz, map_zero]

end ResidueFieldAlgebraicExtension
end G
end PadicSections
