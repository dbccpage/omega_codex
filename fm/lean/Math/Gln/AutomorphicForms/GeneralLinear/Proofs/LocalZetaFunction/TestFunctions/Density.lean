import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.BallIndicators

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalTestFunctionDecomposition
open GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions

open Matrix GeneralLinearForms.GodementJacquet

theorem exUnif {k : Type} [Field k] [NumberField k] (v : Pl k) : ∃ ϖ : (v.adicCompletion k)ˣ, Unif v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
  have h1 : Valued.v ((π : k) : v.adicCompletion k) = WithZero.exp (-1 : ℤ) := by
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']; exact hπ
  have h0 : ((π : k) : v.adicCompletion k) ≠ 0 := by
    intro h; rw [h, map_zero] at h1; exact WithZero.exp_ne_zero.symm h1
  exact ⟨Units.mk0 _ h0, h1⟩

theorem unif {X : Type} [PseudoMetricSpace X] (Ψ : X → ℂ) (h1 : IsLocallyConstant Ψ) (h2 : HasCompactSupport Ψ) : ∃ δ : ℝ, 0 < δ ∧ ∀ x y, dist x y < δ → Ψ x = Ψ y := by
  obtain ⟨δ, hδ, H⟩ := lebesgue_number_lemma_of_metric (s := tsupport Ψ) (c := fun z : X => Ψ ⁻¹' {Ψ z}) h2 (fun z => h1 _) (fun z _ => Set.mem_iUnion.2 ⟨z, rfl⟩)
  have key : ∀ x ∈ tsupport Ψ, ∀ y, dist y x < δ → Ψ y = Ψ x := fun x hx y hy => by
    obtain ⟨z, hz⟩ := H x hx
    have a1 : Ψ y = Ψ z := hz (Metric.mem_ball.2 hy)
    have a2 : Ψ x = Ψ z := hz (Metric.mem_ball_self hδ)
    rw [a1, a2]
  refine ⟨δ, hδ, fun x y hxy => ?_⟩
  by_cases hx : x ∈ tsupport Ψ
  · exact (key x hx y (by rwa [dist_comm])).symm
  · by_cases hy : y ∈ tsupport Ψ
    · exact key y hy x hxy
    · rw [image_eq_zero_of_notMem_tsupport hx, image_eq_zero_of_notMem_tsupport hy]

theorem small {k : Type} [Field k] [NumberField k] (B : AdelicAnalysis.AdeleComponentProperties k) (v : Pl k) (ε : ℝ) (hε : 0 < ε) : ∃ t : v.adicCompletion k, t ≠ 0 ∧ ‖t‖ < ε ∧ ‖t‖ < 1 := by
  obtain ⟨ϖ, hϖ⟩ := exUnif v
  have hlt : ‖ϖ.val‖ < 1 := by
    by_contra h
    push_neg at h
    have := (((B.nrm v (1 : v.adicCompletion k)).2.2 ϖ.val).1).1 (by rwa [norm_one])
    rw [map_one, hϖ] at this
    exact absurd this (not_le.2 (by rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 (by norm_num)))
  have hp : 0 < ‖ϖ.val‖ := norm_pos_iff.2 ϖ.ne_zero
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hlt
  refine ⟨ϖ.val ^ (N + 1), pow_ne_zero _ ϖ.ne_zero, ?_, ?_⟩
  · rw [norm_pow]; exact lt_of_le_of_lt (pow_le_pow_of_le_one hp.le hlt.le (Nat.le_succ N)) hN
  · rw [norm_pow]; exact pow_lt_one₀ hp.le hlt (Nat.succ_ne_zero N)

def gg {X : Type} [Zero X] (S : Finset X) : X := if h : S.Nonempty then h.choose else 0
theorem chosenElement_mem {X : Type} [Zero X] (S : Finset X) (h : S.Nonempty) : gg S ∈ S := by
  unfold gg; rw [dif_pos h]; exact h.choose_spec

theorem main : AdelicAnalysis.St_bas → GodementJacquet.AdicCompletionProperMeasure → TestFunctionBallDecomposition := by
  intro hbas hlc k _ _ v n Ψ hΨ
  have B := hbas k
  haveI : ProperSpace (v.adicCompletion k) := (hlc k v).1
  have um : ∀ x y : v.adicCompletion k, ‖x + y‖ ≤ max ‖x‖ ‖y‖ := fun x y => ((B.nrm v x).2.2 y).2
  obtain ⟨δ, hδ, hu⟩ := unif Ψ hΨ.1 hΨ.2
  obtain ⟨t, ht0, ht1, -⟩ := small B v δ hδ
  have hn : 0 < ‖t‖ := norm_pos_iff.2 ht0
  have nle : ∀ y : Mx n (v.adicCompletion k), ‖y‖ ≤ ‖t‖ ↔ ∀ a b, ‖y a b‖ ≤ ‖t‖ := fun y => by
    rw [pi_norm_le_iff_of_nonneg hn.le]
    exact forall_congr' fun a => pi_norm_le_iff_of_nonneg hn.le
  have htr : ∀ x y z : Mx n (v.adicCompletion k), ‖x - y‖ ≤ ‖t‖ → ‖y - z‖ ≤ ‖t‖ → ‖x - z‖ ≤ ‖t‖ := fun x y z h1 h2 =>
    (nle _).2 fun a b => by
      have e : (x - z) a b = (x - y) a b + (y - z) a b := by simp
      rw [e]; exact le_trans (um _ _) (max_le ((nle _).1 h1 a b) ((nle _).1 h2 a b))
  have same : ∀ x y : Mx n (v.adicCompletion k), ‖x - y‖ ≤ ‖t‖ → Ψ x = Ψ y := fun x y h => hu x y (by rw [dist_eq_norm]; exact lt_of_le_of_lt h ht1)
  obtain ⟨T, -, hTf, hTc⟩ := hΨ.2.isCompact.finite_cover_balls hn
  set X₀ := hTf.toFinset with hX₀
  set F : Mx n (v.adicCompletion k) → Finset (Mx n (v.adicCompletion k)) := fun a => X₀.filter fun z => ‖z - a‖ ≤ ‖t‖ with hF
  have hFeq : ∀ a b, ‖a - b‖ ≤ ‖t‖ → F a = F b := fun a b h => by
    ext z
    simp only [hF, Finset.mem_filter]
    exact ⟨fun hz => ⟨hz.1, htr z a b hz.2 h⟩, fun hz => ⟨hz.1, htr z b a hz.2 (by rwa [norm_sub_rev])⟩⟩
  have hFne : ∀ a ∈ X₀, (F a).Nonempty := fun a ha => ⟨a, Finset.mem_filter.2 ⟨ha, by simp⟩⟩
  have hf : ∀ a ∈ X₀, ‖gg (F a) - a‖ ≤ ‖t‖ := fun a ha => (Finset.mem_filter.1 (chosenElement_mem _ (hFne a ha))).2
  refine ⟨t, X₀.image fun a => gg (F a), ht0, fun x => ?_⟩
  by_cases hx : Ψ x = 0
  · rw [hx]
    refine (Finset.sum_eq_zero fun x₀ _ => ?_).symm
    unfold BallIndicator
    split_ifs with h
    · rw [← same x x₀ h, hx, zero_mul]
    · rw [mul_zero]
  · have hxs : x ∈ tsupport Ψ := subset_tsupport _ hx
    obtain ⟨a, haT, hxa⟩ := Set.mem_iUnion₂.1 (hTc hxs)
    have ha : a ∈ X₀ := hTf.mem_toFinset.2 haT
    have hxa' : ‖x - a‖ ≤ ‖t‖ := by rw [← dist_eq_norm]; exact (Metric.mem_ball.1 hxa).le
    have hx1 : ‖x - gg (F a)‖ ≤ ‖t‖ := htr x a _ hxa' (by rw [norm_sub_rev]; exact hf a ha)
    rw [Finset.sum_eq_single (gg (F a))]
    · unfold BallIndicator; rw [if_pos hx1, mul_one]; exact same _ _ hx1
    · intro b' hb' hne
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hb'
      unfold BallIndicator
      rw [if_neg, mul_zero]
      intro h
      apply hne
      have h' : ‖x - gg (F b)‖ ≤ ‖t‖ := h
      have hax : ‖a - x‖ ≤ ‖t‖ := by rw [norm_sub_rev]; exact hxa'
      have h0 : ‖x - b‖ ≤ ‖t‖ := htr x (gg (F b)) b h' (hf b hb)
      have h1 : ‖a - b‖ ≤ ‖t‖ := htr a x b hax h0
      show gg (F b) = gg (F a)
      rw [hFeq a b h1]
    · intro h; exact absurd (Finset.mem_image_of_mem _ ha) h

end GeneralLinearForms.Proofs₂.LocalTestFunctionDecomposition
