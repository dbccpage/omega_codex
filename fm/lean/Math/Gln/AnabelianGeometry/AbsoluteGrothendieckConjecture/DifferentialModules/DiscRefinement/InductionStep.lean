import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.DiscRefinement.Splitting
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.DiscRefinement.NonzeroGrowthDiscs

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Polynomial
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] {μ0 : ℝ} {r m : ℕ}

def loop_Good (S : Fam CC μ0 r m) (Γ : Finset CC) (lam : ℝ) (a : Fin m → ℕ) (n : ℕ) : Prop :=
  μ0 < lam ∧ IsSeparatedPointSet Γ lam ∧ S.Stage Γ lam a n ∧ ∀ x ∈ Γ, (S.pt (loop_top m n)).GrowthSpace₂ x lam ≠ {0}

theorem loop_step [IsUltrametricDist CC] [IsAlgClosed CC] (hG : GradedOrGrowthStatement CC μ0 r) (hA : ActionOnCurveDatum CC μ0 r)
    (hD : WeightZeroOneDecomposition CC μ0 r) (hC : PolynomialExistsApproxUnique CC μ0 r) (hY : SymAuxiliaryStatement CC μ0 r) (hP : SplittingProperty CC μ0 r)
    (hU : TransferStatement CC μ0 r) (S : Fam CC μ0 r m) (μ : ℝ) (hμ0 : 0 < μ0) (hμ : μ0 < μ) (H : Set S.G)
    (hv : ∀ σ ∈ H, ‖S.v σ - 1‖ < 1) (ε q q1 : ℝ) (hε : loop_Con S H (μ0 / μ) ε) (hq : μ0 / μ < q)
    (hq1 : q < q1) (hq2 : q1 < 1) (hqr : max ε (μ0 / μ) < q ^ r) (Γ : Finset CC) (lam : ℝ) (a : Fin m → ℕ)
    (n : ℕ) (hg : loop_Good S Γ lam a n) (hac : ∀ σ ∈ H, ∀ x ∈ Γ, ‖S.ac σ x / S.v σ - x‖ ≤ lam)
    (hl : μ < lam) : ∃ Γ' A N, loop_Good S Γ' (q1 * lam) A N ∧ Γ.card ≤ Γ'.card ∧
      (Γ'.card ≤ Γ.card → ∀ σ ∈ H, ∀ γ ∈ Γ', ‖S.ac σ γ / S.v σ - γ‖ ≤ q1 * lam) := by
  classical
  obtain ⟨hg1, hs, hst, hnz⟩ := hg
  have hμp : 0 < μ := hμ0.trans hμ
  have h0 : 0 < lam := hμp.trans hl
  have hq0 : 0 < q := (div_pos hμ0 hμp).trans hq
  obtain ⟨b, hb, hbΓ⟩ := loop_gap Γ lam hs
  obtain ⟨l, hl1, hl2⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.Split.exists_norm_between_of_isAlgClosed (K := CC) h0
    (lt_min hb ((lt_div_iff₀ hq0).2 (show lam * q < q1 * lam by nlinarith)))
  have hlb : ‖l‖ < b := hl2.trans_le (min_le_left _ _)
  have hρ : q * ‖l‖ < q1 * lam := by
    have := (lt_div_iff₀ hq0).1 (hl2.trans_le (min_le_right _ _)); linarith
  have hρ1 : μ0 ≤ q * ‖l‖ := by
    have := (div_lt_iff₀ hμp).1 hq; nlinarith
  have hL : q1 * lam ≤ ‖l‖ := by nlinarith
  have hl'1 : μ0 < q1 * lam := hρ1.trans_lt hρ
  have hl'0 : 0 < q1 * lam := hμ0.trans hl'1
  obtain ⟨A, N, Γ1, haA, hnN, hsp⟩ := loop_split hC hP S H (μ0 / μ) ε q hε hq0 (hq1.trans hq2) hqr Γ lam a n h0
    hg1.le hs hst hac l hl1 (div_le_div_of_nonneg_left hμ0.le hμp (hl.trans hl1).le)
  obtain ⟨Γ', hs', hst', hnz', hch⟩ := loop_prune hG hA hD hU S Γ Γ1 lam (q1 * lam) (q * ‖l‖) ‖l‖ A N h0 hg1.le
    hs (fun z hz hn => hst z (fun i => (Nat.cast_le.2 (haA i)).trans (hz i)) (hnN.trans hn))
    (hμ0.le.trans hρ1) hρ1 hρ hL hsp
  have hf : ∀ x : CC, ∃ γ : CC, x ∈ Γ → γ ∈ Γ' ∧ ‖γ - x‖ ≤ ‖l‖ := by
    intro x
    by_cases hx : x ∈ Γ
    · obtain ⟨γ, h1, h2⟩ := hch x hx fun h => hnz x hx
        (((hU m S Γ lam h0 hg1.le).2 a n hs hst x hx (loop_top m N) (loop_top m n) (fun _ => le_top) hnN
          (fun _ => le_top) le_rfl).1 h)
      exact ⟨γ, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose f hf using hf
  have hpar : ∀ x ∈ Γ, ∀ x' ∈ Γ, ∀ γ, ‖γ - x‖ ≤ ‖l‖ → ‖γ - x'‖ ≤ ‖l‖ → x = x' := by
    intro x hx x' hx' γ h1 h2
    by_contra hne
    rw [norm_sub_rev] at h1
    have := (hbΓ x hx x' hx' hne).trans ((loop_tri x γ x').trans (max_le h1 h2))
    linarith
  have hinj : Set.InjOn f Γ := fun x hx x' hx' h =>
    hpar x hx x' hx' (f x) (hf x hx).2 (by rw [h]; exact (hf x' hx').2)
  have hsub : Γ.image f ⊆ Γ' := Finset.image_subset_iff.2 fun x hx => (hf x hx).1
  have hcard : (Γ.image f).card = Γ.card := Finset.card_image_of_injOn hinj
  refine ⟨Γ', A, N, ⟨hl'1, hs', hst', hnz'⟩, hcard ▸ Finset.card_le_card hsub, fun hc σ hσ γ hγ => ?_⟩
  have heq : Γ.image f = Γ' := Finset.eq_of_subset_of_card_le hsub (hcard ▸ hc)
  obtain ⟨x, hx, hxγ⟩ := Finset.mem_image.1 (heq ▸ hγ : γ ∈ Γ.image f)
  have h1 : (S.pt (loop_top m N)).GrowthSpace₂ (S.ac σ γ / S.v σ) (q1 * lam) ≠ {0} := fun h => hnz' γ hγ
    (((hY _ _ _ (S.sD (loop_top m N) rfl σ) (S.ac_norm σ) (hv σ hσ)).1 γ (q1 * lam)).2 h)
  obtain ⟨w, hw, hw0⟩ := exists_mem_Gr_ne_zero hG _ _ _ hl'1.le h1
  have h2 : ∃ γ' ∈ Γ', ‖γ' - S.ac σ γ / S.v σ‖ ≤ q1 * lam := by
    by_contra hno
    push Not at hno
    exact hw0 (loop_far hD _ Γ' _ hl'0 hl'1.le hs' (hst' _ (fun _ => le_top) le_rfl) _ hno w hw)
  obtain ⟨γ', hγ', hd⟩ := h2
  obtain ⟨x', hx', hxγ'⟩ := Finset.mem_image.1 (heq ▸ hγ' : γ' ∈ Γ.image f)
  have h3 : ‖S.ac σ γ / S.v σ - x‖ ≤ ‖l‖ := by
    refine (loop_tri _ (S.ac σ x / S.v σ) _).trans (max_le ?_ ((hac σ hσ x hx).trans hl1.le))
    rw [loop_div_sub _ (S.ac_norm σ) _ (loop_norm_v _ (hv σ hσ)), ← hxγ]
    exact (hf x hx).2
  have h4 : x = x' := hpar x hx x' hx' γ' ((loop_tri _ (S.ac σ γ / S.v σ) _).trans (max_le (hd.trans hL) h3))
    (by rw [← hxγ']; exact (hf x' hx').2)
  have h5 : γ' = γ := by rw [← hxγ', ← hxγ, h4]
  rw [norm_sub_rev, ← h5]
  rw [← h5] at hd
  exact hd

end
end AbsoluteGrothendieck.DifferentialModuleFamily
