import Gln.ArtinConjecture.GaloisFields.Statements.Selmer.CrystallineHypothesis
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftsInTowers.HodgeTateTransfer
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.WeightStep
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Matrix Classical
noncomputable section
open DworkFamily.St ArtinGalois.Data ArtinGalois.Lift ArtinGalois.BMid ArtinGalois.AutomorphyLiftingGlobalData ArtinGalois.Loc

namespace ArtinGaloisProofs.CrystallinityAboveP

theorem fix_of {K : Fld} {g : AbsGaloisRat} (h : ∀ x ∈ K, g x = x) : g ∈ Gal K :=
  (IntermediateField.mem_fixingSubgroup_iff K g).2 h

theorem mem_Gal_sup_of_mem_Dec {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4}
    {d6 : I6 d5} {d7 : I7 d6} {d8 : I8 d7} (d9 : I9 d8) {P : Ideal Zb} (hP : Over p P) {g : AbsGaloisRat}
    (hd : g ∈ DecompositionGroupAt P) (hg : g ∈ Gal d9.F) : g ∈ Gal (d2.k ⊔ d9.F) := by
  have h := d9.large.2.1 P hP g ⟨hd, hg⟩
  have hle : d2.k ⊔ d9.F ≤ Kf d7 d9.F ⊔ d6.Mt := by
    refine sup_le ?_ ?_
    · exact (le_sup_right.trans le_sup_left).trans (le_sup_left.trans le_sup_left)
    · exact (le_sup_right.trans le_sup_left).trans le_sup_left
  exact fix_of fun x hx => h x (hle hx)

theorem main : ArtinGalois.Sel.R0Crys := by
  unfold ArtinGalois.Sel.R0Crys
  intro p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 S x₀ x₁ r₀ r₁ hL P hPm hpP
  have hOver : Over p P := ⟨hPm, hpP⟩
  have hFfd : FiniteDimensional ℚ d9.F := (ArtinGaloisProofs.PolarizedExtensionReduction.F_facts d9).2
  have hkk : d7.kk ≤ d2.k ⊔ d9.F := sup_le le_sup_left ((ArtinGaloisProofs.B3pre2.frakKPlus_le_F d9).trans le_sup_right)
  obtain ⟨X₀, hX₀⟩ := hL.i0
  have hsub : ∀ j : Qb →+* Ql p, localGaloisSubgroup j d9.F P ≤ localGaloisSubgroup j (d2.k ⊔ d9.F) P := fun j γ hγ => by
    obtain ⟨hdec, hgal⟩ := Subgroup.mem_comap.1 hγ
    exact Subgroup.mem_comap.2 ⟨hdec, mem_Gal_sup_of_mem_Dec d9 hOver hdec hgal⟩
  have he : ∀ j : Qb →+* Ql p, ∀ γ ∈ localGaloisSubgroup j d9.F P,
      pullbackToLocalGalois j (LocalLiftingRing.push (ArtinGalois.Lift.toPadicAlgClosure S.E) r₀) γ = X₀ * pullbackToLocalGalois j d8.r0 γ * X₀⁻¹ :=
    fun j γ hγ => hX₀ _ (Subgroup.mem_comap.1 (hsub j hγ)).2
  unfold CrysAt
  refine ⟨fun j hj => ?_, fun j hj γ => ?_⟩
  · exact (ArtinGaloisProofs.BreakOnComponent.res1 X₀ (ArtinGaloisProofs.BreakOnComponent.loc_open hFfd hj) (hsub j) (he j)).1
      (ArtinGaloisProofs.B3pre2.seed_crys d9 hOver hj)
  · obtain ⟨hd, hh⟩ := ArtinGalois.BNodes.seedStep_holds p d1 d2 d3 d4 d5 d6 d7 d8 P hOver j hj
    exact ArtinGaloisProofs.B3pre2.ht_move X₀ (ArtinGaloisProofs.BreakOnComponent.loc_open hFfd hj) ((hsub j).trans (ArtinGaloisProofs.BreakOnComponent.loc_le hkk j P))
      (he j) hd (hh γ)

end ArtinGaloisProofs.CrystallinityAboveP
