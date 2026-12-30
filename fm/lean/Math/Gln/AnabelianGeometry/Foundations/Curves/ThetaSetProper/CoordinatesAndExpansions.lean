import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ThetaSetProper.ThetaNonzeroToPoints
import Gln.AnabelianGeometry.Foundations.Curves.JetsAtPlace.PBasisCoordinates
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.LaurentExpansion
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.ThetaSetProper.ExpansionExistence
import Gln.AnabelianGeometry.Foundations.Curves.ThetaSetProper.CoordinateValuationBound
import Gln.AnabelianGeometry.Foundations.Curves.ThetaSetProper.CoordinateChange

noncomputable section

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O

theorem existsCoordsAndExpansions_holds : ExistsCoordsAndExpansions := by
  intro k F _ _ _ _ p _ _ hp2 g hF hg hg1 B hB t htd b c gb a hD
  have hp : p.Prime := Fact.out
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  choose u hu using fun r => (existsUniquePBasisCoords_holds k F p hF t htd (gb r)).exists
  have hdeg : ∀ V : HPlace k F, V.deg = 1 := (PadicSections.V.CBaseT_base k F hF).2.2.2.2.2.1
  have hBj : ∀ j, B (b j) = 1 := by
    intro j
    rw [hD.2.1]
    simp only [DivisorOfPlaces, Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      exact Finsupp.single_eq_of_ne (fun h => hij (hD.1 h).symm)
    · intro h; exact absurd (Finset.mem_univ j) h
  have key : ∀ r j s, (b j).1.valuation ((t - algebraMap k F (c j)) * u r s) ≤ 1 := by
    intro r j
    have hπ : IsUnif (b j) (t - algebraMap k F (c j)) := hD.2.2.1 j
    have hdπ : dd (k := k) (t - algebraMap k F (c j)) ≠ 0 := by
      have e : dd (k := k) (t - algebraMap k F (c j)) = dd (k := k) t := by simp [dd]
      rw [e]; exact htd
    obtain ⟨w, hw, -⟩ := existsUniquePBasisCoords_holds k F p hF _ hdπ (gb r)
    choose e he using fun (i s : Fin p) =>
      IsAlgClosed.exists_pow_nat_eq (((i : ℕ).choose s : k) * (-(c j)) ^ ((i : ℕ) - s)) hp.pos
    have hu' : IsPBasisExpansion p t (gb r) (fun s => ∑ i : Fin p, algebraMap k F (e i s) * w i) := by
      unfold IsPBasisExpansion at hw ⊢
      rw [hw]
      exact PBasisTranslation.coord_change p t (c j) w e he
    have hue : u r = fun s => ∑ i : Fin p, algebraMap k F (e i s) * w i :=
      (existsUniquePBasisCoords_holds k F p hF t htd (gb r)).unique (hu r) hu'
    have hgb : (b j).1.valuation (gb r) ≤
        (b j).1.valuation (t - algebraMap k F (c j)) ^ (-(p : ℤ)) := by
      have := (mem_riemannRochSpace_iff_inL₃.1 (hD.2.2.2.1 r)) (b j) _ hπ
      simpa [Finsupp.smul_apply, hBj j] using this
    rw [hw] at hgb
    have hwb := PBasisTermValuations.coef_bound hπ hp.pos w hgb
    intro s
    rw [hue, Finset.mul_sum]
    refine Valuation.map_sum_le _ fun i _ => ?_
    rw [mul_left_comm, map_mul]
    exact mul_le_one' ((b j).1.valuation_le_one_iff _ |>.2 ((b j).2.1 _)) (hwb i)
  choose ah hah using fun r j (s : Fin (p - 1)) =>
    DegreeOnePlaceExpansion₂.ser_exists (hdeg (b j)) (hD.2.2.1 j) (key r j (FinPredSucc s))
  exact ⟨u, ah, hu, hah⟩

end G
end PadicSections

end
