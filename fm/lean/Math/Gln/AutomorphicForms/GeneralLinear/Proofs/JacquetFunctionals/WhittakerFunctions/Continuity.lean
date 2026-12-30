import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.WhittakerGrowth

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetWhittakerContinuity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

lemma exists_one_le_entry_bound (g : GL (Fin n) 𝕜) : ∃ C, 1 ≤ C ∧ HasEntriesBoundedBy C g := by
  refine ⟨1 + ∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖), le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity), fun a b => ?_⟩
  have h : ‖g.val a b‖ + ‖g.inv a b‖ ≤ ∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖) :=
    calc ‖g.val a b‖ + ‖g.inv a b‖ ≤ ∑ b', (‖g.val a b'‖ + ‖g.inv a b'‖) :=
          Finset.single_le_sum (f := fun b' => ‖g.val a b'‖ + ‖g.inv a b'‖) (fun _ _ => by positivity) (Finset.mem_univ b)
      _ ≤ _ := Finset.single_le_sum (f := fun a' => ∑ b', (‖g.val a' b'‖ + ‖g.inv a' b'‖)) (fun _ _ => by positivity) (Finset.mem_univ a)
  exact ⟨by linarith [norm_nonneg (g.inv a b)], by linarith [norm_nonneg (g.val a b)]⟩

theorem main : InducedSpaceStability → SmoothNormPolynomialGrowth → SmoothNormTranslationLipschitz → ExponentListShiftRules → WhittakerContinuousEquivariant := by
  intro hk1d h3 h4 hlst 𝕜 _ _ _ μ n c _ hl L f hf
  refine ⟨?_, fun y g hy => ?_⟩
  · have hII0 : NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) (auxiliaryItem₄ L (0 : Fin n → ℂ)) = NormalisedPrincipalSeries L := by
      refine (hlst n L 0 0 0 0).2.2.2.2.2.2 𝕜 _ fun i hi => ?_
      have := (hlst n L 0 0 0 0).2.1 ⟨i, hi⟩
      simp only [Pi.zero_apply, add_zero] at this
      exact this
    obtain ⟨N, C, hN0⟩ := hl.cts L 0
    have hN : ∀ u ∈ NormalisedPrincipalSeries (n := n) L, ∀ B, PBk N u B → ‖lam μ c L u‖ ≤ C * B := by
      intro u hu B hB
      have := hN0 0 (by simp) u (by rw [hII0]; exact hu) B hB
      rwa [← hl.nrm L] at this
    obtain ⟨A3, r, hA3⟩ := h3 𝕜 n L 0 N
    obtain ⟨A4, δ, hδ, hA4⟩ := h4 𝕜 n L 0 N
    obtain ⟨_, _, hk⟩ := h3 𝕜 n L 0 (N + 1)
    have hNr : IsNearExponentList n L 0 L := fun i _ => by simp
    obtain ⟨B, hB⟩ := (hk L hNr f hf).1
    rw [continuous_iff_continuousAt]
    intro g₀
    obtain ⟨C₀, hC₀, hg₀⟩ := exists_one_le_entry_bound g₀
    set K : ℝ := C * (A3 * C₀ ^ r * (A4 * B)) with hK
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    set η : ℝ := min δ (ε / (|K| + 1)) with hη
    have hη0 : 0 < η := lt_min hδ (by positivity)
    have hc : Continuous fun g : GL (Fin n) 𝕜 => ∑ a, ∑ b, ‖((g₀⁻¹ * g).val - 1) a b‖ := by
      refine continuous_finset_sum _ fun a _ => continuous_finset_sum _ fun b _ => ?_
      have h1 : Continuous fun g : GL (Fin n) 𝕜 => (g₀⁻¹ * g).val := Units.continuous_val.comp (continuous_const.mul continuous_id)
      exact (((continuous_apply b).comp ((continuous_apply a).comp (h1.sub continuous_const)))).norm
    have hev : ∀ᶠ g in 𝓝 g₀, ∑ a, ∑ b, ‖((g₀⁻¹ * g).val - 1) a b‖ < η := by
      refine hc.continuousAt.eventually (gt_mem_nhds ?_)
      simp [hη0]
    filter_upwards [hev] with g hg
    set y := g₀⁻¹ * g with hy
    have hent : ∀ a b, ‖(y.val - 1) a b‖ ≤ η := fun a b => by
      refine le_trans ?_ hg.le
      calc ‖(y.val - 1) a b‖ ≤ ∑ b', ‖(y.val - 1) a b'‖ := Finset.single_le_sum (f := fun b' => ‖(y.val - 1) a b'‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ b)
        _ ≤ _ := Finset.single_le_sum (f := fun a' => ∑ b', ‖(y.val - 1) a' b'‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ a)
    have p1 := hA4 L hNr f hf B y η hη0.le (min_le_left _ _) hent hB
    have hm : (fun x => f (x * y) - f x) ∈ NormalisedPrincipalSeries (n := n) L := by
      have e : (fun x => f (x * y) - f x) = (-1 : ℂ) • f + fun x => f (x * y) := by funext x; simp; ring
      rw [e]; exact (hk1d 𝕜 n L _ _ hf ((hk1d 𝕜 n L f f hf hf).2.2.2.2 y)).1 _
    have p2 := (hA3 L hNr _ hm).2 _ g₀ C₀ hC₀ hg₀ p1
    have p3 := hN _ ((hk1d 𝕜 n L _ _ hm hm).2.2.2.2 g₀) _ p2
    have e2 : Wf μ c L f g - Wf μ c L f g₀ = lam μ c L (fun x => f (x * g₀ * y) - f (x * g₀)) := by
      unfold Wf
      rw [← map_sub]
      congr 1
      funext x
      simp only [Pi.sub_apply, hy, mul_assoc, mul_inv_cancel_left]
    rw [dist_eq_norm, e2]
    calc _ ≤ C * (A3 * C₀ ^ r * (A4 * η * B)) := p3
      _ = K * η := by rw [hK]; ring
      _ ≤ |K| * η := mul_le_mul_of_nonneg_right (le_abs_self K) hη0.le
      _ ≤ |K| * (ε / (|K| + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg _)
      _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [abs_nonneg K]
  · have := hl.typ L _ ((hk1d 𝕜 n L f f hf hf).2.2.2.2 g) y hy
    unfold Wf
    simp only [mul_assoc] at this ⊢
    exact this

end GeneralLinearForms.Proofs₂.JacquetWhittakerContinuity
