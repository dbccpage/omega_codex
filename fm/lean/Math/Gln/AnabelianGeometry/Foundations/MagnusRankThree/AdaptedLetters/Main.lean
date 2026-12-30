import Gln.AnabelianGeometry.Foundations.MagnusExpansion.HyperbolicPair
import Gln.AnabelianGeometry.Foundations.MagnusRankThree.AdaptedLetters.HyperbolicPair
import Gln.AnabelianGeometry.Foundations.MagnusExpansion.RankThreeNormalFormStatements

namespace PadicSections
namespace MagnusRankThree

open Module MagnusFiltration

theorem s3adapt : RankThreeAdaptedLetters := by
  intro p _ _ g hg e he
  classical
  have he' : LinearIndependent (ZMod p) fun k => CoordReductionModP (e k) := he
  obtain ⟨u, v, huv, heu, hev⟩ := exists_hyperbolic_pair_orthogonal_three hg e he'
  let Y1 : SL g := (⟨0, by omega⟩, true)
  let Y2 : SL g := (⟨0, by omega⟩, false)
  let X1 : SL g := (⟨1, by omega⟩, true)
  let X2 : SL g := (⟨1, by omega⟩, false)
  let X3 : SL g := (⟨2, by omega⟩, true)
  let w : Fin 5 → SL g → ℤ_[p] := ![u, v, e 0, e 1, e 2]
  let j : Fin 5 → SL g := ![Y1, Y2, X1, X2, X3]
  have hj : Function.Injective j := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | (simp [j, X1, X2, X3, Y1, Y2] at hab)
  have hvu : SurfaceSymplecticForm v u = -1 := by rw [surfaceSymplecticForm_antisymm, huv]
  have hw : LinearIndependent (ZMod p) fun i => CoordReductionModP (w i) := by
    rw [Fintype.linearIndependent_iff]
    intro y hy
    have hy' : y 0 • CoordReductionModP u + y 1 • CoordReductionModP v + y 2 • CoordReductionModP (e 0) +
        y 3 • CoordReductionModP (e 1) + y 4 • CoordReductionModP (e 2) = 0 := by
      rw [← hy, Fin.sum_univ_five]; rfl
    clear hy
    have hy := hy'
    have hue : ∀ k, SurfaceSymplecticForm u (e k) = 0 := fun k => by rw [surfaceSymplecticForm_antisymm, heu, neg_zero]
    have hve : ∀ k, SurfaceSymplecticForm v (e k) = 0 := fun k => by rw [surfaceSymplecticForm_antisymm, hev, neg_zero]
    have r1 : ∀ x y : SL g → ℤ_[p], SurfaceSymplecticForm (CoordReductionModP x) (CoordReductionModP y) =
        PadicInt.toZMod (SurfaceSymplecticForm x y) := fun x y => (toZMod_surfaceSymplecticForm x y).symm
    have hu := congrArg (SurfaceSymplecticForm (CoordReductionModP u)) hy
    have hv := congrArg (SurfaceSymplecticForm (CoordReductionModP v)) hy
    simp only [surfaceSymplecticForm_add_right, surfaceSymplecticForm_smul_right, surfaceSymplecticForm_zero_right, r1, surfaceSymplecticForm_self,
      huv, hvu, hue, hve] at hu hv
    simp at hu hv
    rw [hu, hv, zero_smul, zero_smul, zero_add, zero_add] at hy
    have h2 := Fintype.linearIndependent_iff.mp he' ![y 2, y 3, y 4]
    rw [Fin.sum_univ_three] at h2
    have h3 := h2 (by simpa using hy)
    intro i
    fin_cases i
    · exact hv
    · exact hu
    · simpa using h3 0
    · simpa using h3 1
    · simpa using h3 2
  obtain ⟨cb, hcb, hcbj⟩ := exists_linearIndependent_extend_injective (card_letters_eq_finrank (p := p) g) _ hw j hj
  obtain ⟨c, hc, hcj⟩ := exists_lift_family_mod_p_extending cb w j hj (fun i => (hcbj i).symm)
  have hcl : LinearIndependent (ZMod p) fun a => CoordReductionModP (c a) := by
    simpa [hc] using hcb
  have cY1 : c Y1 = u := hcj 0
  have cY2 : c Y2 = v := hcj 1
  have cX1 : c X1 = e 0 := hcj 2
  have cX2 : c X2 = e 1 := hcj 3
  have cX3 : c X3 = e 2 := hcj 4
  let P : (SL g → ℤ_[p]) → (SL g → ℤ_[p]) := fun x => x - SurfaceSymplecticForm x v • u + SurfaceSymplecticForm x u • v
  let β : SL g → SL g → ℤ_[p] := fun a => if a = Y1 then u else if a = Y2 then v else P (c a)
  have hPu : ∀ x, SurfaceSymplecticForm u (P x) = 0 := by
    intro x
    simp only [P, surfaceSymplecticForm_add_right, surfaceSymplecticForm_sub_right, surfaceSymplecticForm_smul_right, surfaceSymplecticForm_self, huv]
    rw [surfaceSymplecticForm_antisymm x u]; ring
  have hPv : ∀ x, SurfaceSymplecticForm v (P x) = 0 := by
    intro x
    simp only [P, surfaceSymplecticForm_add_right, surfaceSymplecticForm_sub_right, surfaceSymplecticForm_smul_right, surfaceSymplecticForm_self, hvu]
    rw [surfaceSymplecticForm_antisymm x v]; ring
  have hβu : ∀ a, a ≠ Y1 → a ≠ Y2 → SurfaceSymplecticForm u (β a) = 0 := by
    intro a h1 h2; simp only [β, if_neg h1, if_neg h2]; exact hPu _
  have hβv : ∀ a, a ≠ Y1 → a ≠ Y2 → SurfaceSymplecticForm v (β a) = 0 := by
    intro a h1 h2; simp only [β, if_neg h1, if_neg h2]; exact hPv _
  have hP0 : ∀ k, P (e k) = e k := by
    intro k; simp [P, heu, hev]
  have hβX1 : β X1 = e 0 := by
    have h1 : X1 ≠ Y1 := by simp [X1, Y1]
    have h2 : X1 ≠ Y2 := by simp [X1, Y2]
    simp only [β, if_neg h1, if_neg h2, cX1, hP0]
  have hβX2 : β X2 = e 1 := by
    have h1 : X2 ≠ Y1 := by simp [X2, Y1]
    have h2 : X2 ≠ Y2 := by simp [X2, Y2]
    simp only [β, if_neg h1, if_neg h2, cX2, hP0]
  have hβX3 : β X3 = e 2 := by
    have h1 : X3 ≠ Y1 := by simp [X3, Y1]
    have h2 : X3 ≠ Y2 := by simp [X3, Y2]
    simp only [β, if_neg h1, if_neg h2, cX3, hP0]
  have hβY1 : β Y1 = u := by simp [β]
  have hβY2 : β Y2 = v := by
    have h1 : Y2 ≠ Y1 := by simp [Y1, Y2]
    simp [β, h1]
  let L : (SL g → ℤ_[p]) →ₗ[ℤ_[p]] (SL g → ℤ_[p]) :=
    { toFun := fun s => ∑ a, s a • β a
      map_add' := by intro s t; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intro r s; simp [Finset.smul_sum, smul_smul] }
  have hLs : ∀ s, L s = ∑ a, s a • β a := fun s => rfl
  have hLsingle : ∀ a (r : ℤ_[p]), L (Pi.single a r) = r • β a := by
    intro a r
    rw [hLs]
    simp [Pi.single_apply, ite_smul]
  have hβr : ∀ a, β a ∈ LinearMap.range L := by
    intro a
    exact ⟨Pi.single a 1, by rw [hLsingle, one_smul]⟩
  have hcr : ∀ a, c a ∈ LinearMap.range L := by
    intro a
    by_cases h1 : a = Y1
    · rw [h1, cY1, ← hβY1]; exact hβr _
    by_cases h2 : a = Y2
    · rw [h2, cY2, ← hβY2]; exact hβr _
    have hca : c a = β a + SurfaceSymplecticForm (c a) v • β Y1 - SurfaceSymplecticForm (c a) u • β Y2 := by
      rw [hβY1, hβY2]
      simp only [β, if_neg h1, if_neg h2, P]
      abel
    rw [hca]
    exact Submodule.sub_mem _ (Submodule.add_mem _ (hβr a) (Submodule.smul_mem _ _ (hβr _)))
      (Submodule.smul_mem _ _ (hβr _))
  have hsurj : Function.Surjective L := by
    intro x
    obtain ⟨s, hs⟩ := exists_sum_smul_eq_of_linearIndependent_mod_p c hcl x
    have : x ∈ LinearMap.range L := by
      rw [← hs]
      exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hcr a)
    exact this
  have hinj : Function.Injective L := IsNoetherian.injective_of_surjective_endomorphism L hsurj
  let L' := LinearEquiv.ofBijective L ⟨hinj, hsurj⟩
  have hL' : ∀ s, L'.symm.symm s = L s := fun s => rfl
  refine ⟨L'.symm, ?_, ?_⟩
  · intro s t
    have hsplit : ∀ s : SL g → ℤ_[p],
        s = zeroFirstPair (by omega) s + Pi.single Y1 (s Y1) + Pi.single Y2 (s Y2) := by
      intro s
      funext ⟨i, b⟩
      by_cases hi : i = ⟨0, by omega⟩
      · subst hi
        cases b <;> simp [zeroFirstPair, Pi.single_apply, Y1, Y2]
      · have h1 : ((i, b) : SL g) ≠ Y1 := by simp [Y1, hi]
        have h2 : ((i, b) : SL g) ≠ Y2 := by simp [Y2, hi]
        simp [zeroFirstPair, hi, Pi.single_apply, h1, h2]
    have hdec : ∀ s : SL g → ℤ_[p],
        L s = L (zeroFirstPair (by omega) s) + s Y1 • u + s Y2 • v := by
      intro s
      conv_lhs => rw [hsplit s]
      rw [map_add, map_add, hLsingle, hLsingle, hβY1, hβY2]
    have horth : ∀ s : SL g → ℤ_[p], SurfaceSymplecticForm u (L (zeroFirstPair (by omega) s)) = 0 ∧
        SurfaceSymplecticForm v (L (zeroFirstPair (by omega) s)) = 0 := by
      intro s
      rw [hLs, surfaceSymplecticForm_sum_smul_right, surfaceSymplecticForm_sum_smul_right]
      constructor
      all_goals
        refine Finset.sum_eq_zero fun a _ => ?_
        by_cases ha : a.1 = ⟨0, by omega⟩
        · simp [zeroFirstPair, ha]
        · have h1 : a ≠ Y1 := fun h => ha (by rw [h])
          have h2 : a ≠ Y2 := fun h => ha (by rw [h])
          first
            | rw [hβu a h1 h2, mul_zero]
            | rw [hβv a h1 h2, mul_zero]
    rw [hL', hL', hL', hL', hdec s, hdec t]
    obtain ⟨hs1, hs2⟩ := horth s
    obtain ⟨ht1, ht2⟩ := horth t
    have hs1' : SurfaceSymplecticForm (L (zeroFirstPair (by omega) s)) u = 0 := by rw [surfaceSymplecticForm_antisymm, hs1, neg_zero]
    have hs2' : SurfaceSymplecticForm (L (zeroFirstPair (by omega) s)) v = 0 := by rw [surfaceSymplecticForm_antisymm, hs2, neg_zero]
    simp only [surfaceSymplecticForm_add_left, surfaceSymplecticForm_add_right, surfaceSymplecticForm_smul_left, surfaceSymplecticForm_smul_right,
      surfaceSymplecticForm_self, huv, hvu, hs1', hs2', ht1, ht2]
    simp only [Y1, Y2]
    ring
  · intro k
    rw [LinearEquiv.symm_apply_eq]
    fin_cases k
    · show e 0 = L (Pi.single X1 1)
      rw [hLsingle, one_smul, hβX1]
    · show e 1 = L (Pi.single X2 1)
      rw [hLsingle, one_smul, hβX2]
    · show e 2 = L (Pi.single X3 1)
      rw [hLsingle, one_smul, hβX3]

end MagnusRankThree
end PadicSections
