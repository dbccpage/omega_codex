import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.DiscRefinement.InductionStep

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Polynomial
noncomputable section

section
variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [IsAlgClosed CC] {μ0 : ℝ} {r m : ℕ}

theorem loop_run (hG : GradedOrGrowthStatement CC μ0 r) (hA : ActionOnCurveDatum CC μ0 r)
    (hD : WeightZeroOneDecomposition CC μ0 r) (hC : PolynomialExistsApproxUnique CC μ0 r) (hY : SymAuxiliaryStatement CC μ0 r) (hP : SplittingProperty CC μ0 r)
    (hU : TransferStatement CC μ0 r) (hK : PolynomialAlmostConstant CC μ0 r) (S : Fam CC μ0 r m) (μ : ℝ) (hμ0 : 0 < μ0) (hμ : μ0 < μ)
    (hI : S.AlmostInvariantAlmostConstant₂) (k : ℕ) : ∀ (H : Set S.G) (Γ : Finset CC) (lam : ℝ) (a : Fin m → ℕ) (n : ℕ), S.Op H →
      (∀ σ ∈ H, ‖S.v σ - 1‖ ≤ μ0 / μ) → r - Γ.card = k → loop_Good S Γ lam a n → S.Splits μ := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro H0 Γ0 lam0 a0 n0 hH0 hv0 hk hg0
  have hμp : 0 < μ := hμ0.trans hμ
  have he0 : 0 < μ0 / μ := div_pos hμ0 hμp
  have he1 : μ0 / μ < 1 := (div_lt_one hμp).2 hμ
  have hl0 : 0 < lam0 := hμ0.trans hg0.1
  obtain ⟨H, hH, hsub, hac0⟩ := loop_shrink S H0 hH0 Γ0 lam0 hl0
  have hv : ∀ σ ∈ H, ‖S.v σ - 1‖ ≤ μ0 / μ := fun σ hσ => hv0 σ (hsub hσ)
  obtain ⟨ε, hε1, hε⟩ := hK m S hI H hH (μ0 / μ) he0 he1 hv
  obtain ⟨q, hq, hq1, hqr⟩ := loop_q (μ0 / μ) ε r he0 he1 hε1
  have inner : ∀ (M : ℕ) (Γ : Finset CC) (lam : ℝ) (a : Fin m → ℕ) (n : ℕ), Γ.card = Γ0.card →
      loop_Good S Γ lam a n → (∀ σ ∈ H, ∀ x ∈ Γ, ‖S.ac σ x / S.v σ - x‖ ≤ lam) →
      ((q + 1) / 2) ^ M * lam ≤ μ → S.Splits μ := by
    have fin : ∀ (Γ : Finset CC) (lam : ℝ) (a : Fin m → ℕ) (n : ℕ), loop_Good S Γ lam a n → lam ≤ μ →
        S.Splits μ := fun Γ lam a n hg hl => ⟨Γ, a, n, fun z hz hn => (hA _).1 Γ Γ lam μ (hμ0.trans hg.1) hl
          (fun x hx => ⟨x, hx, by rw [sub_self, norm_zero]; exact hμp.le⟩) (hg.2.2.1 z hz hn)⟩
    intro M
    induction M with
    | zero => intro Γ lam a n _ hg _ hl; exact fin Γ lam a n hg (by simpa using hl)
    | succ M ihM =>
      intro Γ lam a n hc hg hac hl
      rcases le_or_gt lam μ with h | h
      · exact fin Γ lam a n hg h
      obtain ⟨Γ', A, N, hg', hc1, hc2⟩ := loop_step hG hA hD hC hY hP hU S μ hμ0 hμ H
        (fun σ hσ => (hv σ hσ).trans_lt he1) ε q ((q + 1) / 2) hε hq (by linarith) (by linarith) hqr Γ lam a n
        hg hac h
      rcases le_or_gt Γ'.card Γ.card with h2 | h2
      · refine ihM Γ' _ A N (by omega) hg' (hc2 h2) ?_
        rw [← mul_assoc, ← pow_succ]; exact hl
      · have hr := loop_card hG hD _ Γ' _ (hμ0.trans hg'.1) hg'.1.le hg'.2.1
          (hg'.2.2.1 (loop_top m N) (fun _ => le_top) le_rfl) hg'.2.2.2
        exact ih (r - Γ'.card) (by omega) H Γ' _ A N hH hv rfl hg'
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (div_pos hμp hl0) (show (q + 1) / 2 < 1 by linarith)
  exact inner M Γ0 lam0 a0 n0 rfl hg0 hac0 ((lt_div_iff₀ hl0).1 hM).le
end

theorem loop_main (h : ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [IsAlgClosed CC] (μ0 : ℝ) (r : ℕ), GradedOrGrowthStatement CC μ0 r ∧ ActionOnCurveDatum CC μ0 r ∧ WeightZeroOneDecomposition CC μ0 r ∧
      PolynomialExistsApproxUnique CC μ0 r ∧ SymAuxiliaryStatement CC μ0 r ∧ SplittingProperty CC μ0 r ∧ TransferStatement CC μ0 r ∧ PolynomialAlmostConstant CC μ0 r) :
    FamilySplitting₂ := by
  intro CC _ _ _ _ μ0 μ r m S hμ0 hμ hB hI
  obtain ⟨hG, hA, hD, hC, hY, hP, hU, hK⟩ := h CC μ0 r
  obtain ⟨la, hla, hB⟩ := hB
  have hμp : 0 < μ := hμ0.trans hμ
  have h1 : μ0 < max la μ := hμ.trans_le (le_max_right _ _)
  have h0 : 0 < max la μ := hμ0.trans h1
  have hs : IsSeparatedPointSet ({0} : Finset CC) (max la μ) := fun x hx x' hx' hne =>
    absurd ((Finset.mem_singleton.1 hx).trans (Finset.mem_singleton.1 hx').symm) hne
  have hst : S.Stage {0} (max la μ) (fun _ => 0) 0 := fun z _ _ =>
    (hU m S {0} _ h0 h1.le).1 ⟨z.n, fun _ => 0, fun _ => Or.inr zero_le⟩ z rfl (fun _ => zero_le)
      ((hA _).1 {0} {0} la _ hla (le_max_left _ _)
        (fun x hx => ⟨x, hx, by rw [sub_self, norm_zero]; exact h0.le⟩) (hB _ rfl))
  by_cases hz : (S.pt (loop_top m 0)).GrowthSpace₂ 0 (max la μ) = {0}
  · refine ⟨∅, fun _ => 0, 0, fun z hz1 hz2 => ⟨0, fun P B w _ => ?_⟩⟩
    have h2 := ((hU m S {0} _ h0 h1.le).2 _ _ hs hst 0 (Finset.mem_singleton_self _) z (loop_top m 0) hz1 hz2
      (fun _ => le_top) le_rfl).2 hz
    obtain ⟨e, hsum, he⟩ := hD _ _ _ h0 h1.le hs (hst z hz1 hz2)
    have h3 := (he 0 (Finset.mem_singleton_self _)).1 w
    have h4 := hsum w
    rw [Finset.sum_singleton] at h4
    rw [h2, h4] at h3
    rw [Set.mem_singleton_iff.1 h3]
    simp
  · obtain ⟨H, hH, hv⟩ := S.v_near (μ0 / μ) (div_pos hμ0 hμp)
    exact loop_run hG hA hD hC hY hP hU hK S μ hμ0 hμ hI _ H {0} _ _ 0 hH hv rfl
      ⟨h1, hs, hst, fun x hx => by rw [Finset.mem_singleton.1 hx]; exact hz⟩

end
end AbsoluteGrothendieck.DifferentialModuleFamily
