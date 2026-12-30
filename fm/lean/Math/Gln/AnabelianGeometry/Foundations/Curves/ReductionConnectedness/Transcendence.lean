import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionConnectedness.ReductionMaps

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

variable {k₁ L : Type} [Field k₁] [Field L] [Algebra k₁ L]

def grdNineCIota (O : ValuationSubring k₁) {z : L} {W : ValuationSubring L} (hW : GrdGauss O z W) :
    O →+* W :=
  ((algebraMap k₁ L).comp O.subtype).codRestrict W.toSubring (fun c => by
    have : (c : k₁) ∈ W.comap (algebraMap k₁ L) := by rw [hW.1]; exact c.2
    exact this)

theorem GrdNineCIdC_eval (O : ValuationSubring k₁) {z : L} {W : ValuationSubring L}
    (hW : GrdGauss O z W) (P : Polynomial O) :
    ((P.eval₂ (grdNineCIota O hW) ⟨z, gauss_parameter_mem hW⟩ : W) : L) =
      Polynomial.aeval z (P.map (algebraMap O k₁)) := by
  show W.subtype (P.eval₂ (grdNineCIota O hW) _) = _
  rw [Polynomial.hom_eval₂, Polynomial.aeval_def, Polynomial.eval₂_map]
  rfl

theorem GrdNineCIdC_trans (O : ValuationSubring k₁) {z : L} {W : ValuationSubring L}
    (hW : GrdGauss O z W) {F : Type} [Field F] [Algebra (IsLocalRing.ResidueField O) F]
    (r : W →+* F) (hker : ∀ a, r a = 0 ↔ W.valuation (a : L) < 1)
    (hcomp : ∀ (c : k₁) (hc : c ∈ O) (h : algebraMap k₁ L c ∈ W),
      r ⟨_, h⟩ = algebraMap _ F (IsLocalRing.residue O ⟨c, hc⟩)) :
    Transcendental (IsLocalRing.ResidueField O) (r ⟨z, gauss_parameter_mem hW⟩) := by
  rintro ⟨Pb, hP0, hP⟩
  obtain ⟨P, rfl⟩ := Polynomial.map_surjective (IsLocalRing.residue O) IsLocalRing.residue_surjective Pb
  have hι : r.comp (grdNineCIota O hW) = (algebraMap _ F).comp (IsLocalRing.residue O) :=
    RingHom.ext fun c => hcomp c.1 c.2 _
  have hre : r (P.eval₂ (grdNineCIota O hW) ⟨z, gauss_parameter_mem hW⟩) = 0 := by
    rw [Polynomial.hom_eval₂, hι, ← hP, Polynomial.aeval_def, Polynomial.eval₂_map]
  rw [hker, GrdNineCIdC_eval] at hre
  obtain ⟨i, hi⟩ : ∃ i, (P.map (IsLocalRing.residue O)).coeff i ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hP0 (Polynomial.ext fun n => by rw [h n, Polynomial.coeff_zero])
  rw [Polynomial.coeff_map] at hi
  have hu : IsUnit (P.coeff i) := (IsLocalRing.residue_ne_zero_iff_isUnit _).1 hi
  have h1 := hW.2 (P.map (algebraMap O k₁)) (fun j => by rw [Polynomial.coeff_map]; exact (P.coeff j).2)
    ⟨i, by rw [Polynomial.coeff_map]; exact (O.valuation_eq_one_iff _).1 hu⟩
  rw [h1] at hre
  exact lt_irrefl _ hre

end G
end PadicSections
