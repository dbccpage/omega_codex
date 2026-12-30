import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.TwistBounds.TwistLocalFactors

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.BoundedOrderTwistBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.RankinSelbergIntegrals

theorem main : NumberFieldPlaces.St_q1 → TwistsAndConjugates.St_one → St_patch → St_I0 → SatakeTheoryBasicProperties → St_chi → St_ext2 → St_b1 := by
  intro hq1 hone hpatch hI0 hapi hchi hext k _ _
  have hq : ∀ v : Pl k, 2 ≤ q v := (hq1 k).1
  have A := hapi k
  obtain ⟨g, hg⟩ := hone k
  obtain ⟨S₀, hIP⟩ := hI0 k
  intro S₁ a hca r R hr hR
  obtain ⟨f, hf⟩ := hca
  have key : ∀ T ∈ S₀.powerset, ∃ C : ℝ, ∀ S ⊇ S₁, S ∩ S₀ = T → ∀ e : Pl k → ℂ, satakeSystemTheory.Cusp S (SatakeSystemBackground.ch e) →
      (∀ v ∉ S, e v ^ r = 1) → (¬ ∃ u : ℝ, EqOff S (SatakeSystemBackground.tw a e) (SatakeSystemBackground.ch fun v => qs v (u * I))) →
      ∃ L : ℂ → ℂ, DifferentiableOn ℂ L {s | 0 < s.re} ∧ IsEuler S (fun v => eulerFactorPolynomial (SatakeSystemBackground.tw a e v)) L ∧
        ∀ s : ℂ, 1 / R < s.re → ‖s‖ < R → ‖L s‖ ≤ Real.exp (C * lg S) := by
    intro T _
    obtain ⟨u, σ₀, hσ, hI⟩ := hIP f g (S₁ ∪ T) a SatakeSystemBackground.one trivial
      (fun v hv => hf v (fun h => hv (Finset.mem_union_left _ h))) (fun v _ => hg v)
    set s₀ : ℂ := 1 + u * I with hs₀def
    have hs₀ : s₀.re = 1 := by simp [s₀]
    set R' := R + ‖s₀‖ + σ₀ + 3 with hR'def
    have hR'1 : 1 < R' := by linarith [norm_nonneg s₀]
    obtain ⟨C₀, hC₀⟩ := hI r R' hr hR'1
    refine ⟨C₀ + Real.log 2, fun S hS hST e hce her hne => ?_⟩
    have hS' : S₁ ∪ T ⊆ S := Finset.union_subset hS (hST ▸ Finset.inter_subset_left)
    have hint : S ∩ S₀ ⊆ S₁ ∪ T := hST ▸ Finset.subset_union_right
    obtain ⟨χ, hχ, hχv, hχr⟩ := hchi k S e hce
    have hχr' := hχr r her
    have hG : ∀ R₂ : ℝ, 1 < R₂ → ∃ B, GeneralLinearForms.RankinSelbergIntegrals.Good S (fun v Y => eulerFactorPolynomial (ten (a v) (SatakeSystemBackground.one v)) (e v * Y)) s₀ σ₀ R₂ B
        (∀ v ∉ S, a v = (SatakeSystemBackground.one v).map fun z => (qs v (u * I))⁻¹ / e v / z) := by
      intro R₂ hR₂
      obtain ⟨C₂, hC₂⟩ := hI r R₂ hr hR₂
      exact ⟨_, hC₂ S hS' hint χ e hχ hχr' hχv⟩
    obtain ⟨H, hHd, hHp, hHP, hHb⟩ := hpatch k S _ s₀ σ₀ _ hs₀ hσ hG
    have hH0 : H s₀ = 0 := by
      by_contra h
      refine hne ⟨-u, fun v hv => ?_⟩
      have h1 := hHP h v hv
      have he : e v ≠ 0 := (A.nrm S (SatakeSystemBackground.ch e) hce v hv).2 (e v) (Multiset.mem_singleton_self _)
      simp only [SatakeSystemBackground.tw, SatakeSystemBackground.ch, SatakeSystemBackground.one, h1, Multiset.map_singleton, qs]
      congr 1
      rw [div_one, div_mul_cancel₀ _ he, ← Complex.cpow_neg]
      push_cast
      ring_nf
    have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hLd : DifferentiableOn ℂ (dslope H s₀) {s | 0 < s.re} :=
      (differentiableOn_dslope (hopen.mem_nhds (by simp [hs₀]))).2 hHd
    have hct : satakeSystemTheory.Cusp S (SatakeSystemBackground.tw a e) := A.tw S a e (A.mono S₁ S a hS ⟨f, hf⟩) hce
    obtain ⟨n, -, hn⟩ := A.card S _ hct
    have hsmall : Small S n (SatakeSystemBackground.tw a e) := fun v hv => ⟨(hn v hv).le, fun z hz => by
      have := (A.uni S _ hct v hv).2 z hz
      have h2 := hq v
      nlinarith [norm_nonneg z]⟩
    have hprod : ∀ s : ℂ, σ₀ < s.re →
        HasProd (fun v : {v // v ∉ S} => (eulerFactorPolynomial (SatakeSystemBackground.tw a e v.1) (qs v.1 s))⁻¹) (H s / (s - s₀)) := by
      intro s hs
      have h := hHp s hs
      simp only [SatakeSystemBackground.one, eul_tw] at h
      exact h
    have hE := hext k S n (SatakeSystemBackground.tw a e) H s₀ σ₀ hsmall hs₀ hHd hprod
    refine ⟨dslope H s₀, hLd, fun s hs => ?_, fun s hs1 hs2 => ?_⟩
    · have hne' : s ≠ s₀ := fun h => by rw [h, hs₀] at hs; norm_num at hs
      rw [dslope_of_ne _ hne', slope_def_field, hH0, sub_zero]
      exact hE s hs
    · have hb := dslope_bound hs₀ hHd hH0 hR (R' := R') (by linarith)
        (hHb R' _ (by linarith [norm_nonneg s₀]) (hC₀ S hS' hint χ e hχ hχr' hχv)) s hs1 hs2
      have hl := one_le_logSize_of_two_le_norm hq S
      calc ‖dslope H s₀ s‖ ≤ 2 * Real.exp (C₀ * lg S) := hb
        _ = Real.exp (Real.log 2 + C₀ * lg S) := by rw [Real.exp_add, Real.exp_log (by norm_num)]
        _ ≤ Real.exp ((C₀ + Real.log 2) * lg S) := by
          apply Real.exp_le_exp.2
          have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
          nlinarith
  choose! Cf hCf using key
  refine ⟨∑ T ∈ S₀.powerset, |Cf T|, fun S hS e hce her hne => ?_⟩
  have hT : S ∩ S₀ ∈ S₀.powerset := Finset.mem_powerset.2 Finset.inter_subset_right
  obtain ⟨L, hL1, hL2, hL3⟩ := hCf _ hT S hS rfl e hce her hne
  refine ⟨L, hL1, hL2, fun s hs1 hs2 => (hL3 s hs1 hs2).trans (Real.exp_le_exp.2 ?_)⟩
  have hl := one_le_logSize_of_two_le_norm hq S
  have : Cf (S ∩ S₀) ≤ ∑ T ∈ S₀.powerset, |Cf T| :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun T => |Cf T|) (fun T _ => abs_nonneg _) hT)
  nlinarith

end GeneralLinearForms.Proofs₂.BoundedOrderTwistBound
