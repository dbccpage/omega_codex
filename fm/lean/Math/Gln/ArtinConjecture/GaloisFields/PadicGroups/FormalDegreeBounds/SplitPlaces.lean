import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.MassChain
import Gln.ArtinConjecture.GaloisFields.LFunctions.SatakePowerSums.Main
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitPlacesMass
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW ArtinGalois.AW.Places

variable {k : Fld} [NumberField k] [IsCMField k]

theorem conjPl_conjOf (w : RamanujanSelberg.Pl k) : UnitaryTraceFormula.IsConjugatePlace w (conjOf w) := by
  rw [ArtinGaloisProofs.g1true.conjOf_eq]; exact ArtinGaloisProofs.g1true.isConjugatePlace_cv w

theorem conjOf_ne_of_S (Tw : Tower2 k) (w : RamanujanSelberg.Pl k) (hw : w ∈ Tw.S) : conjOf w ≠ w := by
  rcases Finset.mem_union.1 hw with h | h
  · exact (Tw.splitD w h).1 _ (conjPl_conjOf w)
  · exact (Tw.splitF w h).1 _ (conjPl_conjOf w)

theorem split_of_mem_towerPlaces (Tw : Tower2 k) (v : (places k).V) (hv : v ∈ PlacesOfRealSubfield Tw) : (places k).split v := by
  have h : v.1 ∈ Tw.S := by
    unfold PlacesOfRealSubfield at hv
    exact (Finset.mem_subtype.1 hv)
  exact conjOf_ne_of_S Tw v.1 h

theorem conjOf_mem_Sd (Tw : Tower2 k) (w : RamanujanSelberg.Pl k) (hw : w ∈ Tw.Sd) : conjOf w ∈ Tw.Sd :=
  (Tw.splitD w hw).2 _ (conjPl_conjOf w)

theorem chosen_xor (w : RamanujanSelberg.Pl k) (h : conjOf w ≠ w) : (Chosen w ↔ ¬ Chosen (conjOf w)) := by
  unfold Chosen
  rw [ArtinGaloisProofs.g1true.conjOf_conjOf]
  have t := trichotomous_of (WellOrderingRel (α := RamanujanSelberg.Pl k)) (conjOf w) w
  have asy : ∀ a b : RamanujanSelberg.Pl k, WellOrderingRel a b → ¬ WellOrderingRel b a := fun a b hab hba =>
    (irrefl_of WellOrderingRel a) (_root_.trans_of WellOrderingRel hab hba)
  constructor
  · intro h1 h2
    rcases t with t | t | t
    · exact h1 t
    · exact h t
    · exact h2 t
  · intro h1 h2
    exact h1 (fun h3 => asy _ _ h2 h3)

theorem q_conjOf (w : RamanujanSelberg.Pl k) : RamanujanSelberg.q (conjOf w) = RamanujanSelberg.q w := by
  unfold RamanujanSelberg.q
  rw [ArtinGaloisProofs.g1true.absNorm_conjOf]

theorem prod_Sd (Tw : Tower2 k) :
    ∏ w ∈ Tw.Sd, RamanujanSelberg.q w = (∏ v ∈ (PlacesOfRealSubfield Tw).filter (fun v => v.1 ∈ Tw.Sd), RamanujanSelberg.q v.1) ^ 2 := by
  have hsplit : ∀ w ∈ Tw.Sd, conjOf w ≠ w := fun w hw => conjOf_ne_of_S Tw w (Finset.mem_union_left _ hw)
  rw [← Finset.prod_filter_mul_prod_filter_not Tw.Sd Chosen]
  have h1 : ∏ w ∈ Tw.Sd.filter (fun w => ¬ Chosen w), RamanujanSelberg.q w = ∏ w ∈ Tw.Sd.filter Chosen, RamanujanSelberg.q w := by
    refine Finset.prod_nbij' conjOf conjOf ?_ ?_ ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter] at hw ⊢
      refine ⟨conjOf_mem_Sd Tw w hw.1, ?_⟩
      by_contra hc
      exact hw.2 ((chosen_xor w (hsplit w hw.1)).2 hc)
    · intro w hw
      simp only [Finset.mem_filter] at hw ⊢
      refine ⟨conjOf_mem_Sd Tw w hw.1, ?_⟩
      exact (chosen_xor w (hsplit w hw.1)).1 hw.2
    · intro w hw; exact ArtinGaloisProofs.g1true.conjOf_conjOf w
    · intro w hw; exact ArtinGaloisProofs.g1true.conjOf_conjOf w
    · intro w hw; exact (q_conjOf w).symm
  rw [h1, sq]
  have h2 : ∏ v ∈ (PlacesOfRealSubfield Tw).filter (fun v => v.1 ∈ Tw.Sd), RamanujanSelberg.q v.1 = ∏ w ∈ Tw.Sd.filter Chosen, RamanujanSelberg.q w := by
    refine Finset.prod_bij (fun v _ => v.1) ?_ ?_ ?_ ?_
    · intro v hv
      rw [Finset.mem_filter] at hv ⊢
      exact ⟨hv.2, v.2⟩
    · intro v hv v' hv' h
      exact Subtype.ext h
    · intro w hw
      rw [Finset.mem_filter] at hw
      refine ⟨⟨w, hw.2⟩, Finset.mem_filter.2 ⟨?_, hw.1⟩, rfl⟩
      unfold PlacesOfRealSubfield
      exact Finset.mem_subtype.2 (Finset.mem_union_left _ hw.1)
    · intro v hv; rfl
  rw [h2]

end ArtinGaloisProofs.SplitPlacesMass
