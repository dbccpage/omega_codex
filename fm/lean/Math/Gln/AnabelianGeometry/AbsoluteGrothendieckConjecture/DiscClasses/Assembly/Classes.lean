import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.Assembly.Representatives

namespace AbsoluteGrothendieck.DiscClassDeformation.Top
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.DiscClassDeformation
noncomputable section

theorem discClassesOfParts_holds (p : ℕ) [Fact p.Prime] : ClassesOnLineOfParts p := by
  intro hB hSt hCh hSpl hTh hRes hIso M CC _ _ _ _ io β w L μ hL h1 hT hμ hex
  classical
  haveI := charZero_of_padicComplex_ringHom io
  subst hL
  have gens := fun (r : Fin 1 → ℝ) (μ : ℝ) (hμ : 0 < μ) (hG : (M.lf io β w).Good μ r) =>
    exists_horizontalCoordinates_split_generators hSt hCh hSpl hTh M CC io 0 β w r μ hT (fun j => j.elim0) (h1 CC io β w hT) hμ hG
  have c2a : ∀ (μ : ℝ), 0 < μ → ∀ r r' x, (M.lf io β w).Good μ r → (M.lf io β w).Good μ r' → r 0 ≤ r' 0 →
      (M.lf io β w).GrowthClassSpan r μ x = (M.lf io β w).GrowthClassSpan r' μ x := fun μ hμ r r' x hr hr' hle => by
    obtain ⟨s1, s2, -, q, v, γ, s3⟩ := gens r' μ hμ hr'
    obtain ⟨s4, s5⟩ := hRes CC _ _ _ _ r r' μ s1 s2 hr.1 hle (good_cond hμ hr) q v γ s3
    rw [((hTh CC _ _ _ _ _ r μ s4 (good_cond hμ hr)).2 q v γ s5).2.1,
      ((hTh CC _ _ _ _ _ r' μ s1 (good_cond hμ hr')).2 q v γ s3).2.1]
  have c2 : ∀ (μ : ℝ), 0 < μ → ∀ r r' x, (M.lf io β w).Good μ r → (M.lf io β w).Good μ r' →
      (M.lf io β w).GrowthClassSpan r μ x = (M.lf io β w).GrowthClassSpan r' μ x := fun μ hμ r r' x hr hr' => by
    rcases le_total (r 0) (r' 0) with h | h
    · exact c2a μ hμ r r' x hr hr' h
    · exact (c2a μ hμ r' r x hr' hr h).symm
  have cm : ∀ (μ : ℝ), 0 < μ → ∀ r, (M.lf io β w).Good μ r → ∀ x, (M.lf io β w).mul μ x =
      Module.finrank (LeafSeriesFractionField 0 CC) ((M.lf io β w).GrowthClassSpan r μ x) - 1 := fun μ hμ r hr x => by
    unfold LeafModule₂.mul
    rw [c2 μ hμ _ r x (Classical.epsilon_spec ⟨r, hr⟩) hr]
  obtain ⟨r0, hr0⟩ := hex
  obtain ⟨s1, s2, -, q, v, γ, s3⟩ := gens r0 μ hμ hr0
  have hC := good_cond hμ hr0
  refine ⟨fun r r' hr' hle hg hm => ?_, c2 μ hμ, fun r x x' hr hx => ?_, ?_, fun XX hX => ?_, fun y x => ?_⟩
  · obtain ⟨t1, t2, -, q', v', γ', t3⟩ := gens r' μ hμ hr'
    have hC' : Cond (M.lf io β w) μ r := ⟨hμ, hm, fun i => i.elim0⟩
    obtain ⟨t4, t5⟩ := hRes CC _ _ _ _ r r' μ t1 t2 hg hle hC' q' v' γ' t3
    exact good_of_generators hTh t4 hC' t5
  · obtain ⟨t1, -, -, q', v', γ', t3⟩ := gens r μ hμ hr
    exact Wc_eq_of_near hTh t1 (good_cond hμ hr) t3 hx
  · obtain ⟨XX, a1, a2, a3⟩ := exists_class_representatives hB hTh s1 hC s3
    exact ⟨XX, fun x hx => by rw [cm μ hμ r0 hr0]; exact a1 x hx, a2,
      fun x hx => a3 x (by rwa [cm μ hμ r0 hr0] at hx)⟩
  · obtain ⟨a1, a2⟩ := sup_classSpace_representatives_eq hB hTh s1 hC s3 XX fun x hx => hX.2.2 x (by rwa [cm μ hμ r0 hr0])
    have a3 := ((hTh CC _ _ _ _ _ r0 μ s1 hC).2 q v γ s3).2.2.2.2
    refine ⟨?_, fun r hr => ?_, fun μ' hμ' x' => ?_⟩
    · have a4 := (a3 XX hX.2.1).2
      obtain ⟨hh, U, hD⟩ := s1
      have a5 := (hB CC _ _ _ _ _ r0 hh U hD).2.2.2.2.2.1
      rw [a1] at a4
      have a6 := M.rk
      rw [Finset.sum_congr rfl fun x _ => cm μ hμ r0 hr0 x]
      omega
    · rw [← a1]
      simp only [c2 μ hμ r r0 _ hr hr0]
    · obtain ⟨b1, b2⟩ := cond_and_generators_mono s1 hC s3 hμ'
      rw [cm μ' b1.1 r0 (good_of_generators hTh s1 b1 b2), a2 μ' hμ' x', Finset.sum_congr rfl fun x _ => cm μ hμ r0 hr0 x]
      have a4 := (a3 (XX.filter fun x => Near (β 0) μ' x' x) fun x hx x1 hx1 =>
        hX.2.1 x (Finset.mem_filter.1 hx).1 x1 (Finset.mem_filter.1 hx1).1).2
      exact (congrArg (· - 1) a4).trans (Nat.add_sub_cancel_left _ _)
  · rw [cm μ hμ r0 hr0, cm μ hμ r0 hr0, (hIso CC _ _ _ _ _ r0 μ s1 hC y (fun i => i.elim0) x).2]

end
end AbsoluteGrothendieck.DiscClassDeformation.Top
