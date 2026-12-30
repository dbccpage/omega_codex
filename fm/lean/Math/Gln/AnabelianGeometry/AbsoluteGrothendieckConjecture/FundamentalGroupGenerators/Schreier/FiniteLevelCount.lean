import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.Schreier.FixingSubgroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.Schreier.BranchValues
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.Schreier.PlacesAbove

namespace AbsoluteGrothendieck.CurveFundamentalGroupGenerators.SchreierCosetGraph
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Polynomial
noncomputable section

theorem sc_fin (hS : Sch_Cut) : Fin_Cut := by
  intro k _ _ _ M _ _ _ _ _ L _ _ _ _ _ _ _ _ _ Q _ ψ S hAn hSne hinf hψ hker
  classical
  obtain ⟨D1, S1, hSS1, hlay1⟩ := CurveSurfaceGroup.exists_isBranchLocusOverLine S
  obtain ⟨D, g, hD1, hgin, hgen⟩ := hAn L D1
  obtain ⟨S', hSS', hlay⟩ := exists_places_over_larger_branch_set S D1 S1 hSS1 hlay1 D hD1
  have hcount := CurveSurfaceGroup.riemann_hurwitz_branchLocus_count D S' hlay
  choose P hP hPk using hgin
  have hover : ∀ W : ↥(S' \ S), ∃ d : ↥D, LiesOver W.1 (X - C d.1) := by
    intro W
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp W.2
    rcases (hlay.2.1 W.1).1 h1 with h | ⟨a, ha, h⟩
    · exact absurd (hinf _ h) h2
    · exact ⟨⟨a, ha⟩, h⟩
  choose i hi using hover
  have hdat : ∀ W : ↥(S' \ S), ∃ (Wt : Place k L) (w : L ≃ₐ[RatFunc k] L),
      Wt.1.comap (algebraMap M L) = W.1.1 ∧ ∀ z : L, z ∈ Wt.1 ↔ w z ∈ (P (i W).1 (i W).2).1 := by
    intro W
    obtain ⟨Wt, hWt⟩ := exists_place_comap_eq₄ (L := L) W.1
    obtain ⟨w, hw⟩ := conj_ex Wt (P (i W).1 (i W).2) (i W).1 (liesOver_up W.1 Wt hWt _ (hi W))
      (hP (i W).1 (i W).2)
    exact ⟨Wt, w, hWt, hw⟩
  choose Wt w hWt hw using hdat
  have hkeep : ∀ (j : ↥(S' \ S)) (e : ℕ) (z : L),
      z ∈ (Wt j).1 ↔ ((w j)⁻¹ * g (i j).1 ^ e * w j) z ∈ (Wt j).1 :=
    fun j e => keep_conj (w j) (w j) (g (i j).1 ^ e) (Wt j).1 (Wt j).1 (P (i j).1 (i j).2).1 (hw j) (hw j)
      (keep_pow (g (i j).1) (P (i j).1 (i j).2).1 (hPk (i j).1 (i j).2) e)
  refine hS (L ≃ₐ[RatFunc k] L) (rs (RatFunc k) M L).range ↥D ↥(S' \ S) (fun d => g d.1) Q (phi ψ) i w
    (2 * gen k M + S.card - 1) ?_ (phi_surj (RatFunc k) M L ψ hψ) ?_ ?_ ?_
  · rw [Set.image_eq_range] at hgen; exact hgen
  · intro j j' e hij hmem
    obtain ⟨σ, hσ⟩ := MonoidHom.mem_range.mp hmem
    have hw' := hw j'
    rw [← hij] at hw'
    apply Subtype.ext
    refine place_eq_of j.1 j'.1 (Wt j) (Wt j') (hWt j) (hWt j') σ (fun z => ?_)
    rw [← restrictScalars_aut_apply (RatFunc k) M L σ z, hσ]
    exact keep_conj (w j) (w j') (g (i j).1 ^ e) (Wt j).1 (Wt j').1 (P (i j).1 (i j).2).1 (hw j) hw'
      (keep_pow (g (i j).1) (P (i j).1 (i j).2).1 (hPk (i j).1 (i j).2) e) z
  · intro j e h
    obtain ⟨σ, hσ, hφ⟩ := phi_eq (RatFunc k) M L ψ ⟨_, h⟩
    rw [hφ]
    refine hker j.1 (Wt j) σ (Finset.mem_sdiff.mp j.2).2 (hWt j) (fun z => ?_)
    rw [← restrictScalars_aut_apply (RatFunc k) M L σ z, hσ]
    exact hkeep j e z
  · rw [index_range_rs_eq_finrank, Fintype.card_coe, Fintype.card_coe, Finset.card_sdiff_of_subset hSS']
    have h2 := hlay.1
    have h3 : 0 < S.card := Finset.card_pos.mpr hSne
    have h4 := Finset.card_le_card hSS'
    obtain ⟨c, hc⟩ : ∃ c, D.card = c + 1 := ⟨D.card - 1, by omega⟩
    rw [hc, Nat.add_sub_cancel] at hcount
    rw [hc, mul_add, mul_one]
    generalize Module.finrank (RatFunc k) M * c = Pn at *
    omega

end
end AbsoluteGrothendieck.CurveFundamentalGroupGenerators.SchreierCosetGraph
