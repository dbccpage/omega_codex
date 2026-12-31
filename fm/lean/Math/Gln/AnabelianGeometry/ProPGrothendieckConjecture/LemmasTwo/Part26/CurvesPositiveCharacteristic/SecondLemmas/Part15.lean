import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.SecondLemmas.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.SecondLemmas.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.FirstLemmas.Part16

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open Polynomial IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.G AbsoluteGrothendieck.ResiduesAndForms.C.Res
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv LL)
open AbsoluteGrothendieck.L0 (Qb)

theorem inertial_of_fixes_special_fibre_point (rc : ReductionBasicStatement) (rf : ReductionExists) (u1 : U1) (u2 : U2) (u3 : U3) : UGf := by
  intro p _ F _ _ v D L hp2 hv hc g x hgn hgal hDx hGd L' g' hLL hgn' hgen hσ σ W hW hk
  obtain ⟨⟨k, _, ρ, hρ⟩, hk2⟩ := rc p
  obtain ⟨hkc, _, _⟩ := hk2 k ρ hρ
  have hSm' := (u1 p F v D L hp2 hv hc g x hgn hgal hDx hGd L' g' hLL hgn' hgen hσ).1
  have hU2 := (u2 p F v D L hp2 hv hc g x hgn hgal hDx hGd L' g' hLL hgn' hgen hσ).1
  have h3 := u3 p F v D L hp2 hv hc g x hgn hgal hDx hGd L' g' hLL hgn' hgen hσ
  obtain ⟨T, d', r', hR'⟩ := rf p F v D L' hp2 hv hc g' x hgn' hDx hSm' k ρ hρ
  obtain ⟨Y, d, r, hR⟩ := rf p F v D L hp2 hv hc g x hgn hDx hGd.1 k ρ hρ
  have : Algebra.IsAlgebraic L F := inferInstance
  have : Algebra.IsAlgebraic L' F := isAlgebraic_intermediateField_of_le hLL
  obtain ⟨V, hV⟩ := u2_dn hv hR' hρ hW
  obtain ⟨VL, hVL⟩ := u2_dn hv hR hρ hW
  obtain ⟨ub, hub⟩ := AbsoluteGrothendieck.ClassGroupPTorsion.C.exists_isUnif_thm VL
  obtain ⟨s, hsL, hs1, hrs⟩ := hR.2.2 ub
  have vs : v s = 1 := by
    refine le_antisymm hs1 (not_lt.1 fun h => hub.1 ?_)
    rw [← hrs]; exact (u2_z hR hsL hs1).2 h
  have hUn' : IsParameterAt L' W s := hU2 W s hW ((uniformizer_iff_isUnif_residue hv hR hVL ⟨ub, hub⟩).2 ⟨hsL, vs, hrs ▸ hub⟩)
  have hun : IsUnif V (r' s) := isUnif_residue_of_uniformizer hR' hV hUn' vs
  have s0 : s ≠ 0 := fun h => by rw [h, map_zero] at vs; exact zero_ne_one vs
  have hσs : σ s = s := σ.commutes ⟨s, hsL⟩
  have hσc : ∀ c : Qb p, σ (algebraMap _ F c) = algebraMap _ F c := fun c => σ.commutes ⟨_, L.algebraMap_mem c⟩
  have step : ∀ b ∈ L', b ∈ W → ∃ b' ∈ L', b' ∈ W ∧ σ b - b = s * (σ b' - b') := by
    intro b hb hbW
    have vb := hW.1 b hbW
    obtain ⟨cb, hcb⟩ := AbsoluteGrothendieck.ClassGroupPTorsion.C.exists_value_thm V ((hV.2 b hb vb).1 hbW)
    obtain ⟨c, hc1, rfl⟩ := hρ.2 cb
    have vC : v (algebraMap _ F c) ≤ 1 := by rw [hc]; exact hc1
    have hCL : algebraMap (Qb p) F c ∈ L' := L'.algebraMap_mem c
    have vbc : v (b - algebraMap _ F c) ≤ 1 := by
      rw [sub_eq_add_neg]; exact (hv _ _).trans (max_le vb (by rw [v.map_neg]; exact vC))
    have e1 : r' (b - algebraMap _ F c) = r' b - algebraMap k T.F (ρ c) := by
      have := (hR'.1 _ (L'.sub_mem hb hCL) _ hCL vbc vC).1
      rw [sub_add_cancel, hR'.2.1 c hc1] at this
      rw [this]; ring
    have h1 : W.valuation (b - algebraMap _ F c) < 1 := (u2_lt hv hR' hV (L'.sub_mem hb hCL) vbc).2 (by rw [e1]; exact hcb)
    have h2 := hUn'.2.2 _ (L'.sub_mem hb hCL) h1
    refine ⟨(b - algebraMap _ F c) / s, L'.div_mem (L'.sub_mem hb hCL) hUn'.1, ?_, ?_⟩
    · rw [← W.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ h2 zero_le
    · rw [map_div₀, map_sub, hσc, hσs]; field_simp; ring
  have iter : ∀ j : ℕ, ∀ b ∈ L', b ∈ W → ∃ b' ∈ L', b' ∈ W ∧ σ b - b = s ^ j * (σ b' - b') := by
    intro j
    induction j with
    | zero => intro b hb hbW; exact ⟨b, hb, hbW, by simp⟩
    | succ j ih =>
      intro b hb hbW
      obtain ⟨b1, h1, h2, e1⟩ := ih b hb hbW
      obtain ⟨b2, h4, h5, e2⟩ := step b1 h1 h2
      exact ⟨b2, h4, h5, by rw [e1, e2]; ring⟩
  have rpow : ∀ j : ℕ, v (s ^ j) ≤ 1 ∧ s ^ j ∈ L' ∧ r' (s ^ j) = r' s ^ j := by
    intro j
    induction j with
    | zero => exact ⟨by simp, by rw [pow_zero]; exact L'.one_mem, by rw [pow_zero, pow_zero]; exact residue_map_one hR'⟩
    | succ j ih =>
      refine ⟨by rw [map_pow, vs, one_pow], pow_mem hUn'.1 _, ?_⟩
      rw [pow_succ, (hR'.1 _ ih.2.1 _ hUn'.1 ih.1 vs.le).2.1, ih.2.2, pow_succ]
  have main : ∀ b ∈ L', b ∈ W → v (σ b - b) < 1 := by
    intro b hb hbW
    by_contra hn
    have huL : σ b - b ∈ L' := L'.sub_mem ((hσ σ).1 b hb) hb
    have huW : σ b - b ∈ W := sub_mem ((hk b hb).2 hbW) hbW
    have hu0 : r' (σ b - b) ≠ 0 := fun h => hn ((u2_z hR' huL (hW.1 _ huW)).1 h)
    obtain ⟨n, hn'⟩ : ∃ n : ℕ, n = (ord V (r' (σ b - b))).toNat + 1 := ⟨_, rfl⟩
    obtain ⟨b', h1, h2, e⟩ := iter n b hb hbW
    have hwL : σ b' - b' ∈ L' := L'.sub_mem ((hσ σ).1 b' h1) h1
    have hwW : σ b' - b' ∈ W := sub_mem ((hk b' h1).2 h2) h2
    have e2 : r' (σ b - b) = r' s ^ n * r' (σ b' - b') := by
      rw [e, (hR'.1 _ (rpow _).2.1 _ hwL (rpow _).1 (hW.1 _ hwW)).2.1, (rpow _).2.2]
    have hw0 : r' (σ b' - b') ≠ 0 := fun h => hu0 (by rw [e2, h, mul_zero])
    have hwV : 0 ≤ ord V (r' (σ b' - b')) := (AbsoluteGrothendieck.ClassGroupPTorsion.C.mem_iff_ord V _).1 ((hV.2 _ hwL (hW.1 _ hwW)).1 hwW)
    have e3 := congrArg (ord V) e2
    rw [AbsoluteGrothendieck.ClassGroupPTorsion.C.ord_mul V (pow_ne_zero _ hun.1) hw0, AbsoluteGrothendieck.ClassGroupPTorsion.C.ord_pow, AbsoluteGrothendieck.ClassGroupPTorsion.C.ord_unif V hun] at e3
    have := Int.self_le_toNat (ord V (r' (σ b - b)))
    omega
  intro a ha hva
  rcases W.mem_or_inv_mem a with h | h
  · exact main a ha h
  · by_cases a0 : a = 0
    · rw [a0]; simp
    have h1 := main a⁻¹ (L'.inv_mem ha) h
    have va : v a = 1 := by
      have := hW.1 _ h
      rw [map_inv₀] at this
      exact le_antisymm hva ((inv_le_one₀ (v.pos a0)).1 this)
    have e : σ a - a = -(σ a * a * (σ a⁻¹ - a⁻¹)) := by
      have : σ a ≠ 0 := (map_ne_zero σ).2 a0
      rw [map_inv₀]; field_simp; ring
    rw [e, v.map_neg, map_mul, map_mul, h3 σ a ha, va, one_mul, one_mul]
    exact h1
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
