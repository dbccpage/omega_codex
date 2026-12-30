import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ModelCharts.BadValues
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ApproximateAddition.Evaluation
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section PXdA
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
theorem subsingleton_good_places_under (h2 : M2) (M : GaussModel b F) (Q : HPlace Ω F) :
    {w : M.SpecialFibrePlace | M.Gd w ∧ M.PlaceReducesTo₂ Q w}.Subsingleton := by
  rintro w₁ ⟨hg₁, hq₁⟩ w₂ ⟨-, hq₂⟩
  have hs : M.SameChartValues w₁ w₂ := (((h2 l Ω κ F b M).2.2 w₁).2.1 Q w₂ hq₁).1 hq₂
  exact (hg₁.1 w₂ hs).symm
theorem finite_bad_or_under_finite_places (h2 : M2) (h3 : M3) (M : GaussModel b F) (PS : Set (HPlace Ω F)) (hPS : PS.Finite) :
    {w : M.SpecialFibrePlace | ¬ M.Gd w ∨ ∃ Q ∈ PS, M.PlaceReducesTo₂ Q w}.Finite := by
  refine ((h3 l Ω κ F b M).1.union (hPS.biUnion fun Q _ => (subsingleton_good_places_under h2 M Q).finite)).subset ?_
  rintro w (hw | ⟨Q, hQ, hQw⟩)
  · exact Or.inl hw
  · by_cases hg : M.Gd w
    · exact Or.inr (Set.mem_biUnion hQ ⟨hg, hQw⟩)
    · exact Or.inl hg
theorem finite_values_at_finite_places (M : GaussModel b F) (S : Set M.SpecialFibrePlace) (hS : S.Finite) (g : F) :
    {cv : κ | ∃ w ∈ S, Val w.2 (M.red w.1 g) cv}.Finite := by
  refine (hS.biUnion fun w _ => (show {cv : κ | Val w.2 (M.red w.1 g) cv}.Subsingleton from
    fun c₁ h₁ c₂ h₂ => APEv.val_unique h₁ h₂).finite).subset ?_
  rintro cv ⟨w, hw, hv⟩
  exact Set.mem_biUnion hw hv
end PXdA
theorem badAndPoleValuesFinite_holds (h2 : M2) (h3 : M3) : BadAndPoleValuesFinite := by
  intro l _ Ω κ F _ _ _ _ b k τ a ε M k₁ r E _ _ p q cc a' i v c₀ c M' x y xc yc u x' y' m p₀ δ T₀ hA hS hk hs hc₀ hff hrel hδ hT₀ hL hMod hL' hR
  have hF : IsFunField Ω F := M'.ff.1
  let PS : Set (HPlace Ω F) := {Q | x ∉ Q.1} ∪ {Q | y ∉ Q.1} ∪
    ⋃ ι, ⋃ i₀, ({Q | x' ι i₀ ∉ Q.1} ∪ {Q | y' ι i₀ ∉ Q.1})
  have hPS : PS.Finite :=
    ((APEv.pole_fin hF x).union (APEv.pole_fin hF y)).union
      (Set.finite_iUnion fun ι => Set.finite_iUnion fun i₀ =>
        (APEv.pole_fin hF (x' ι i₀)).union (APEv.pole_fin hF (y' ι i₀)))
  refine (finite_values_at_finite_places M' _ (finite_bad_or_under_finite_places h2 h3 M' PS hPS) M'.t).subset ?_
  rintro cv ⟨w, hw, hv⟩
  refine ⟨w, ?_, hv⟩
  rcases hw with hw | ⟨Q, hQw, hQ⟩
  · exact Or.inl hw
  · refine Or.inr ⟨Q, ?_, hQw⟩
    rcases hQ with hQ | hQ | ⟨ι, i₀, -, hQ | hQ⟩
    · exact Or.inl (Or.inl hQ)
    · exact Or.inl (Or.inr hQ)
    · exact Or.inr (Set.mem_iUnion.2 ⟨ι, Set.mem_iUnion.2 ⟨i₀, Or.inl hQ⟩⟩)
    · exact Or.inr (Set.mem_iUnion.2 ⟨ι, Set.mem_iUnion.2 ⟨i₀, Or.inr hQ⟩⟩)
end PadicSections.G.LocalCurveModels
