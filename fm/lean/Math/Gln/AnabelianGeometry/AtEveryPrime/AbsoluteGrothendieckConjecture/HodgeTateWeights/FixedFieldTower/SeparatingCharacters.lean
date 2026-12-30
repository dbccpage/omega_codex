import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.FixedFieldTower.SeparatingCharacters
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.FixedFieldTower.SeparatingCharactersStatement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.FixedFieldTower.UnramifiedPoint

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.FixedFieldTower
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.L0 Polynomial

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem separatingCharacters_holds_atEveryPrime : separatingCharactersAtEveryPrime p := by
  intro hp M _ _ _ _ _ Ω _ _ _ _ F _ _ _ _ _ _ G1 H0 ρ1 ρ s π D S ε n b x a0 hF hA hs hc hG hL hε hC hV ha hU
    O0 hO0
  classical
  rw [kernelFieldTower_x_sub_eq_linearParameter_atEveryPrime] at hO0
  obtain ⟨c0, hb0, -, -⟩ := exists_cusp_isConj_stabilising_place hL hG hε hC ha hU O0 hO0
  obtain ⟨P, hP⟩ := AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.exists_place_liesOverInfty (k := Qb p) (F := M)
  obtain ⟨c1, hc1⟩ := (hC.2.1 P).1 ((hL.2.1 P).2 (Or.inl hP))
  obtain ⟨l, hl, hx⟩ := (hV (Pi.single c0 1 - Pi.single c1 1)).2 (by simp [Finset.sum_sub_distrib])
  refine ⟨l, hl, fun O ν hO hν => ?_⟩
  rw [kernelFieldTower_x_sub_eq_linearParameter_atEveryPrime] at hO
  obtain ⟨c, hb, hv, γ, hγ, hγ1, hγO⟩ := exists_cusp_isConj_stabilising_place hL hG hε hC ha hU O hO
  have hcc : c ≠ c1 := by
    rintro rfl
    exact not_liesOverInfty_of_valuation_lt_one _ hv (hc1 ▸ hP)
  have hD : ∀ v : F, v ∈ (kernelFieldTowerAtEveryPrime hp hF hA hs hc hG).D := fun v => by
    rw [kernelFieldTower_D_atEveryPrime]
    exact Subgroup.mem_top _
  have hm : (kernelFieldTowerAtEveryPrime hp hF hA hs hc hG).MapsPlaceTo₄ (π γ) O O := by
    refine ⟨hD _, fun z => ?_⟩
    have e : (kernelFieldTowerAtEveryPrime hp hF hA hs hc hG).a (π γ) z = (⟨γ (Subtype.val z), algEquiv_apply_mem_kernelFixedField π γ z.2⟩ : kernelFixedField π) :=
      (kernelFieldTower_a_atEveryPrime hp hF hA hs hc hG (π γ) z).trans (Subtype.ext
        ((inl_val hs hc hG (π γ) z).trans (apply_eq_of_mem_kernelFixedField_of_map_eq π (kernelQuotientLift_pi hG.2.1 _) z.2)))
    rw [e]
    exact hγO z
  have h1 : l ν ≠ 0 ↔ l (π γ) ≠ 0 := character_ne_zero_iff_of_mem_procyclic (F := F) hF hl ((hν.1 _).2 ⟨Subgroup.mem_top _, hm⟩) hγ1
  have h2 : l (π γ) ≠ 0 ↔ c = c0 := by
    rw [isHom_top_apply_eq_of_isConj hl hγ, hx, Pi.sub_apply, Pi.single_eq_of_ne hcc, sub_zero]
    by_cases h : c = c0
    · simp [h]
    · simp [h]
  refine h1.trans (h2.trans ⟨fun h => ?_, ?_⟩)
  · subst h
    obtain ⟨v, hv⟩ := exists_semidirectFixedFieldAction_inl_conj_places hs hc hG.2.1 O O0 (hb.symm.trans hb0)
    refine ⟨v, Subgroup.mem_top _, hD v, fun z => ?_⟩
    rw [kernelFieldTower_a_atEveryPrime hp hF hA hs hc hG v z]
    exact hv z
  · rintro ⟨v, -, hv⟩
    refine hC.1 (Subtype.ext (hb.trans (Eq.trans ?_ hb0.symm)))
    ext m
    have e := (M_iff_atEveryPrime hp hF hA hs hc hG _).2 ⟨m, rfl⟩ v ⟨hD v, Subgroup.mem_top _⟩
    have h3 := hv.2 (algebraMap M (kernelFixedField π) m)
    rw [e] at h3
    exact h3

end

end AbsoluteGrothendieck.CurveHodgeTateWeights.FixedFieldTower
