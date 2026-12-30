import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.GeneralLinearCount.ConjugatePlaceMultiplicity
set_option autoImplicit false
open NumberField ArtinGalois.Data ArtinGalois.BMid ArtinGalois.AutomorphyLiftingGlobalData ArtinGalois.GL
open DefiniteUnitaryGroup (FiniteAdelicUnitaryGroup₄ LocalUnitarySubgroup₂ Datum Frame Hyp IsUnramifiedTwist)
open UnitaryBaseChange (HighestWeightDatum)
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.ConjugatePlaceMultiplicity

theorem group_sum {r c : ℕ} (R : Fin r → Fin r → Prop) (hR : Equivalence R) (m : Fin r → ℕ)
    (hc : ∀ y₀, (Finset.univ.filter fun y => R y y₀).card ≤ c) :
    ∃ s : Finset (Fin r), (∀ y ∈ s, ∀ y' ∈ s, R y y' → y = y') ∧ ∑ y, m y ≤ c * ∑ y ∈ s, m y := by
  let K : Fin r → Finset (Fin r) := fun y => Finset.univ.filter fun y' => R y' y
  have memK : ∀ y y', y' ∈ K y ↔ R y' y := fun y y' => by simp [K]
  have hK : ∀ y, (K y).Nonempty := fun y => ⟨y, (memK y y).2 (hR.refl y)⟩
  let g : {t : Finset (Fin r) // t.Nonempty} → Fin r := fun t => Classical.choose (Finset.exists_max_image t.1 m t.2)
  have hg : ∀ t : {t : Finset (Fin r) // t.Nonempty}, g t ∈ t.1 ∧ ∀ x ∈ t.1, m x ≤ m (g t) :=
    fun t => Classical.choose_spec (Finset.exists_max_image t.1 m t.2)
  let rep : Fin r → Fin r := fun y => g ⟨K y, hK y⟩
  have Keq : ∀ y y', R y y' → K y = K y' := fun y y' h => by
    ext x; rw [memK, memK]; exact ⟨fun h' => hR.trans h' h, fun h' => hR.trans h' (hR.symm h)⟩
  have repeq : ∀ y y', R y y' → rep y = rep y' := fun y y' h => by
    simp only [rep]; congr 1; exact Subtype.ext (Keq y y' h)
  have repR : ∀ y, R (rep y) y := fun y => (memK y _).1 (hg ⟨K y, hK y⟩).1
  have repm : ∀ y, m y ≤ m (rep y) := fun y => (hg ⟨K y, hK y⟩).2 y ((memK y y).2 (hR.refl y))
  refine ⟨Finset.univ.image rep, ?_, ?_⟩
  · intro y hy y' hy' h
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hy'
    exact repeq a b (hR.trans (hR.symm (repR a)) (hR.trans h (repR b)))
  · calc ∑ y, m y ≤ ∑ y, m (rep y) := Finset.sum_le_sum fun y _ => repm y
      _ = ∑ z ∈ Finset.univ.image rep, ∑ y ∈ Finset.univ.filter (fun y => rep y = z), m (rep y) :=
          (Finset.sum_fiberwise_of_maps_to (fun y _ => Finset.mem_image_of_mem rep (Finset.mem_univ y)) _).symm
      _ = ∑ z ∈ Finset.univ.image rep, (Finset.univ.filter (fun y => rep y = z)).card * m z := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_congr rfl (fun y hy => by rw [(Finset.mem_filter.1 hy).2]), Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ z ∈ Finset.univ.image rep, c * m z := by
          refine Finset.sum_le_sum fun z _ => Nat.mul_le_mul_right _ ?_
          refine le_trans (Finset.card_le_card fun y hy => ?_) (hc z)
          have e := (Finset.mem_filter.1 hy).2
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have := repR y
          rw [e] at this
          exact hR.symm this
      _ = c * ∑ y ∈ Finset.univ.image rep, m y := by rw [Finset.mul_sum]

theorem reduce (hS : ArtinGalois.GL.Setup) (hT : ArtinGalois.GL.Theta) (hX : ArtinGalois.GL.Transfer) (hG : ArtinGalois.GL.Group) (hD : ArtinGalois.UnitaryFormCount.DCount) :
    GLCount2 := by
  intro p _ d1 d2 d3 κ _ Sf f₀ r₀ w₀ w₁ w₁' hκ hB h0 h1 hc
  obtain ⟨hwc, e₀, B, _, _, _, _, _, C, A, F, l, π₀, σ₀, hOk⟩ := hS p d1 d2 d3 κ Sf f₀ r₀ w₀ w₁ w₁' hκ hB h0 h1 hc
  have hyp231 := hOk
  obtain ⟨hU, hDat, hHyp, hA, hpS, hp0, hp0', hq0, hp1, hq1, h01, h01', htf, hCst, hsph, hsat, hSf⟩ := hyp231
  have hOdd : Odd p := ⟨d3.b, d3.hb⟩
  have h1p : 1 < p := (Fact.out : p.Prime).one_lt
  obtain ⟨c, hc'⟩ := hD d2.k B p C Sf A F l hU hOdd h1p hDat hHyp p d3.b κ 2 d3.ι w₀ w₁ π₀ σ₀ d3.hb hκ hA hpS hp0 hp0'
    hq0 hp1 h01 h01' htf hCst hsph
  obtain ⟨cG, hcG⟩ := hG p d1 d2 d3 κ Sf f₀ r₀ w₀ w₁ w₁' hκ hB h0 h1 hc e₀ B C A F l π₀ σ₀ hOk
  refine ⟨e₀, c * cG, ?_⟩
  intro e ϖ ψ₀ β he hϖ hψ hβ
  obtain ⟨θ, hθm, hθ1, hθmult, hidx⟩ := hT d2.k w₁ p e ϖ ψ₀ β he hϖ
  obtain ⟨r, π, σ, hind, hy, hcount⟩ := hc' (e - 1) e θ (by omega) (by omega) hθm hθ1
  have hX' := fun y => hX p d1 d2 d3 κ Sf f₀ r₀ w₀ w₁ w₁' hκ hB h0 h1 hc e₀ B C A F l π₀ σ₀ hOk e ϖ ψ₀ β θ (π y) (σ y)
    he hϖ hψ hβ hθm hθ1 hθmult (hy y).1 (hy y).2.1 (hy y).2.2.1 (fun w hw h2 h3 h4 => ((hy y).2.2.2.1 w hw h2 h3 h4).1)
  choose φ hφ σ' t Pi hprop using hX'
  have hne : ∀ w, w ≠ AutomorphyLiftingStatement.conjPlace d2.k w₁ → w ≠ w₁' := fun w h h' => h (h'.trans hwc)
  let R : Fin r → Fin r → Prop := fun y y' => ∀ w ∉ Sf, w ≠ w₁ → w ≠ AutomorphyLiftingStatement.conjPlace d2.k w₁ →
    AutomorphicTensorProduct.sat ((Pi y).loc w) = AutomorphicTensorProduct.sat ((Pi y').loc w)
  have hR : Equivalence R := ⟨fun y w _ _ _ => rfl, fun h w a b c' => (h w a b c').symm,
    fun h h' w a b c' => (h w a b c').trans (h' w a b c')⟩
  obtain ⟨s, hsd, hsum⟩ := group_sum R hR (fun y => ArtinGalois.UnitaryFormCount.mlt (e - 1) θ (σ y w₁))
    (hcG r π σ Pi hind fun y => ⟨(hy y).1, (hprop y).1,
      fun w hw h3 h4 => ((hprop y).2.2.2.2.2.2.2.2.2 w hw h3 (hne w h4)).2.1⟩)
  have hmult : ∀ y, ArtinGalois.EllipticPrimeRank.mult e ϖ ψ₀ β (σ' y) = ArtinGalois.UnitaryFormCount.mlt (e - 1) θ (σ y w₁) := fun y => by
    rw [hθmult, multiplicity_eq_of_iso _ _ (hprop y).2.2.2.2.1]
  have hspl : ∀ w : RamanujanSelberg.Pl d2.k, ArtinGalois.FieldTowers.IsSplitPlace d2.k w → AutomorphyLiftingStatement.conjPlace d2.k w ≠ w := fun w h => h _ (conjPl_cPl w)
  refine ⟨s, inferInstance, fun y => φ y.1, fun y => hφ y.1, fun y => σ' y.1, fun y => t y.1, ?_⟩
  refine ⟨fun y => ?_, fun y y' h => ?_, ?_⟩
  · obtain ⟨-, P1, P2, P3, P4, P5, P6, P7, P8, P9⟩ := hprop y.1
    refine ⟨P1, P2, P3, by rw [hmult]; exact (hy y.1).2.1, P5, P6, P7, P8, fun w hw hw1 hw1' => ?_⟩
    have hw1'' : w ≠ AutomorphyLiftingStatement.conjPlace d2.k w₁ := fun h => hw1' (h.trans hwc.symm)
    refine ⟨(P9 w hw hw1 hw1').1, fun a₀ ha₀ => ⟨fun hp hsp i => ?_, fun hw0 i hi => ?_⟩⟩
    · have hs := hspl w hsp
      dsimp only
      rw [(P9 w hw hw1 hw1').2.2.2 hs, ← hsat w hw hs a₀ ha₀]
      exact ((hy y.1).2.2.2.1 w hw hs hw1 hw1'').2 hp i
    · subst hw0
      have hs := (hpS _ hp0).1
      dsimp only
      rw [(P9 _ hw hw1 hw1').2.2.2 hs, ← hsat _ hw hs a₀ ha₀]
      exact (hy y.1).2.2.2.2 i hi
  · refine Subtype.ext (hsd y.1 y.2 y'.1 y'.2 fun w hw hw1 hw1'' => ?_)
    have hw1' := hne w hw1''
    rw [((hprop y.1).2.2.2.2.2.2.2.2.2 w hw hw1 hw1').2.2.1, ((hprop y'.1).2.2.2.2.2.2.2.2.2 w hw hw1 hw1').2.2.1]
    exact h w hw hw1 hw1'
  · have h2 : ((p : ℝ) ^ 2) ^ (p ^ 2 * (e - 2)) ≤ ((UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ p (e - 1)).relIndex (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ p 1) : ℝ) := by
      rw [← hq1]; exact hidx
    have h3 : (p ^ 2) ^ (p ^ 2 * (e - 2)) ≤ (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ p (e - 1)).relIndex (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ p 1) := by exact_mod_cast h2
    calc (p ^ 2) ^ (p ^ 2 * (e - 2)) ≤ c * ∑ y, ArtinGalois.UnitaryFormCount.mlt (e - 1) θ (σ y w₁) := h3.trans hcount
      _ ≤ c * (cG * ∑ y ∈ s, ArtinGalois.UnitaryFormCount.mlt (e - 1) θ (σ y w₁)) := Nat.mul_le_mul_left _ hsum
      _ = c * cG * ∑ y : s, ArtinGalois.EllipticPrimeRank.mult e ϖ ψ₀ β (σ' y.1) := by
          rw [mul_assoc, Finset.sum_coe_sort s (fun y => ArtinGalois.EllipticPrimeRank.mult e ϖ ψ₀ β (σ' y))]
          simp only [hmult]

end ArtinGaloisProofs.ConjugatePlaceMultiplicity
