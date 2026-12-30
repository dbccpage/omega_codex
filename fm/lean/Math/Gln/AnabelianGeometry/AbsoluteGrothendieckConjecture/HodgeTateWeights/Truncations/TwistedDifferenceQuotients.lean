import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.SenWeights.Uniqueness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZero.GaussPointClasses

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.Js
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {g : ℕ} {G : GaussField₂ p g} {L : Subfield G.CC} {x0 : G.CC} {F : Polynomial G.CC}
  {hL : GaussFieldAbelConverse.GenOver G.FF L x0 F}

def twistedQuotientFilter (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (G.ext hL)) (res : isometricAutFixing A.H →* A.U) (V : Subgroup (padicInertiaSubgroup p)) :
    Filter (isometricAutFixing A.H) :=
  Filter.comap (fun σ => ((res σ : A.U) : padicInertiaSubgroup p)) (𝓝[{u | u ∈ V ∧ inertiaCyclotomicCharVal p u ≠ 1}] 1)

def restrictionRange (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (G.ext hL)) (res : isometricAutFixing A.H →* A.U) : Subgroup (padicInertiaSubgroup p) :=
  (A.U.subtype.comp res).range

theorem restrictionRange_open (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (G.ext hL)) (res : isometricAutFixing A.H →* A.U) (hres : GaussFieldAbelConverse.IsRes A res) :
    IsOpen ((restrictionRange A res : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
  obtain ⟨-, -, -, -, hR⟩ := GaussFieldAbelConverse.restrictionToOpenSubgroup_holds₂ p G.CC (G.ext hL) A
  have h := (hR res hres).2.2.1
  rw [restrictionRange, MonoidHom.coe_range]
  exact h

theorem neBot_nhdsWithin_inertia_chi_ne_one (hp3 : 3 ≤ p) (Hc : Subgroup (padicInertiaSubgroup p)) (hHc : IsOpen (Hc : Set (padicInertiaSubgroup p))) :
    (𝓝[{u | u ∈ Hc ∧ inertiaCyclotomicCharVal p u ≠ 1}] (1 : padicInertiaSubgroup p)).NeBot := by
  constructor
  intro hbot
  have hp : p ≠ 2 := by omega
  have h := AbsoluteGrothendieck.DeterminantFactorization.SenWeights.diffQuotientLimitZero_of_ne_two₂ hp Hc 0 1 hHc (fun σ _ _ => smul_zero σ) (by rw [hbot]; exact tendsto_bot)
  exact one_ne_zero h

theorem twistedQuotientFilter_neBot (hp3 : 3 ≤ p) (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (G.ext hL)) (res : isometricAutFixing A.H →* A.U) (hres : GaussFieldAbelConverse.IsRes A res)
    (V : Subgroup (padicInertiaSubgroup p)) (hV : IsOpen (V : Set (padicInertiaSubgroup p))) : (twistedQuotientFilter A res V).NeBot := by
  have hHc : IsOpen ((V ⊓ restrictionRange A res : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_inf]; exact hV.inter (restrictionRange_open A res hres)
  have hne := neBot_nhdsWithin_inertia_chi_ne_one hp3 _ hHc
  refine Filter.comap_neBot fun t ht => ?_
  have hsub : {u | u ∈ V ⊓ restrictionRange A res ∧ inertiaCyclotomicCharVal p u ≠ 1} ⊆ {u | u ∈ V ∧ inertiaCyclotomicCharVal p u ≠ 1} :=
    fun u hu => ⟨hu.1.1, hu.2⟩
  have h1 : t ∈ 𝓝[{u | u ∈ V ⊓ restrictionRange A res ∧ inertiaCyclotomicCharVal p u ≠ 1}] (1 : padicInertiaSubgroup p) :=
    nhdsWithin_mono _ hsub ht
  have h2 : t ∩ {u | u ∈ V ⊓ restrictionRange A res ∧ inertiaCyclotomicCharVal p u ≠ 1} ∈
      𝓝[{u | u ∈ V ⊓ restrictionRange A res ∧ inertiaCyclotomicCharVal p u ≠ 1}] (1 : padicInertiaSubgroup p) :=
    Filter.inter_mem h1 self_mem_nhdsWithin
  obtain ⟨u, hut, hu⟩ := Filter.nonempty_of_mem h2
  obtain ⟨σ, hσ⟩ := hu.1.2
  refine ⟨σ, ?_⟩
  rw [← hσ] at hut
  exact hut

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.Js
