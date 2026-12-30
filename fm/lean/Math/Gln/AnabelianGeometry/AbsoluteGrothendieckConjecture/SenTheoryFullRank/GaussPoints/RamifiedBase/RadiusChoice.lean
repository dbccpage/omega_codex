import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.GaussPointBase.Base.Bounds
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.HodgeTateLatticeBase.Bound

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.PB

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem iSup_norm_add_eq_of_lt {n : ℕ} (u v : Fin (n + 1) → ℂ_[p]) (hv : ∀ j, ‖v j‖ < ⨆ j, ‖u j‖) :
    (⨆ j, ‖u j + v j‖) = ⨆ j, ‖u j‖ := by
  have hbu : BddAbove (Set.range fun j => ‖u j‖) := (Set.finite_range _).bddAbove
  have hbuv : BddAbove (Set.range fun j => ‖u j + v j‖) := (Set.finite_range _).bddAbove
  apply le_antisymm
  · refine ciSup_le fun j => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (hv j).le)
    exact le_ciSup hbu j
  · obtain ⟨j0, hj0⟩ := exists_eq_ciSup_of_finite (f := fun j => ‖u j‖)
    have h1 : ‖v j0‖ < ‖u j0‖ := by rw [hj0]; exact hv j0
    have h2 : ‖u j0 + v j0‖ = ‖u j0‖ := by
      rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h1.ne', max_eq_left h1.le]
    rw [← hj0, ← h2]
    exact le_ciSup hbuv j0

theorem exists_finite_values_iSup_norm_mod_zpow {h d : ℕ} (c : Fin (d + 1) → (padicRationalSpace p h →+ ℂ_[p])) (hc : ∀ j, Continuous (c j))
    (hinj : ∀ a, (∀ j, c j a = 0) → a = 0) :
    ∃ W : Finset ℝ, ∀ a : padicRationalSpace p h, a ≠ 0 →
      ∃ w ∈ W, ∃ k : ℤ, (⨆ j, ‖c j a‖) = (p : ℝ) ^ k * w := by
  classical
  obtain ⟨m0, hm0, M, hM, hb⟩ := AbsoluteGrothendieck.GaussPointSenTheory.G.exists_norm_bounds_of_jointly_injective c c hc hc hinj
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (M / m0) hp1
  have hKpos : (0 : ℝ) < (p : ℝ) ^ K := pow_pos hp0 K
  have hMK : M * (p : ℝ) ^ (-(K : ℤ)) < m0 := by
    rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_lt_iff₀ hKpos]
    rw [div_lt_iff₀ hm0] at hK
    linarith
  have hιn : ∀ q : ℚ_[p], ‖algebraMap ℚ_[p] ℂ_[p] q‖ = ‖q‖ := padicComplex_norm_algebraMap
  have hι : Continuous (algebraMap ℚ_[p] ℂ_[p]) :=
    AddMonoidHomClass.continuous_of_bound (algebraMap ℚ_[p] ℂ_[p]) 1
      (fun q => by rw [hιn, one_mul])
  let rep : (Fin h → Fin (p ^ K)) → padicRationalSpace p h := fun r i => (((r i : ℕ) : ℤ_[p]) : ℚ_[p])
  refine ⟨Finset.univ.image (fun r => ⨆ j, ‖c j (rep r)‖), fun a ha => ?_⟩
  obtain ⟨x, b, hb1, hxa, rfl⟩ := AbsoluteGrothendieck.MultivariableSenOperator.Base.exists_smul_norm_one_eq a ha
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact ha (zero_smul _ b)
  have hbi : ∀ i, ‖b i‖ ≤ 1 := fun i => (norm_le_pi_norm b i).trans hb1.le
  let z : Fin h → ℤ_[p] := fun i => ⟨b i, hbi i⟩
  let r : Fin h → Fin (p ^ K) := fun i => ⟨(z i).appr K, PadicInt.appr_lt _ _⟩
  have hr : ‖rep r - b‖ ≤ (p : ℝ) ^ (-(K : ℤ)) := by
    refine (pi_norm_le_iff_of_nonneg (zpow_pos hp0 _).le).2 fun i => ?_
    have h1 := (PadicInt.norm_le_pow_iff_mem_span_pow (z i - ((z i).appr K : ℤ_[p])) K).2
      (PadicInt.appr_spec K (z i))
    have h2 : (rep r - b) i = -(((z i - ((z i).appr K : ℤ_[p]) : ℤ_[p]) : ℚ_[p])) := by
      rw [PadicInt.coe_sub, neg_sub]
      rfl
    rw [h2, norm_neg]
    exact h1
  have hMb : m0 ≤ ⨆ j, ‖c j b‖ := by
    have := (hb b).1
    rwa [hb1, mul_one] at this
  have hloc : (⨆ j, ‖c j (rep r)‖) = ⨆ j, ‖c j b‖ := by
    have he : rep r = b + (rep r - b) := by abel
    rw [he]
    simp only [map_add]
    refine iSup_norm_add_eq_of_lt (fun j => c j b) (fun j => c j (rep r - b)) fun j => ?_
    calc ‖c j (rep r - b)‖ ≤ M * ‖rep r - b‖ := (hb _).2 j
      _ ≤ M * (p : ℝ) ^ (-(K : ℤ)) := mul_le_mul_of_nonneg_left hr hM
      _ < m0 := hMK
      _ ≤ _ := hMb
  refine ⟨⨆ j, ‖c j (rep r)‖, Finset.mem_image.2 ⟨r, Finset.mem_univ _, rfl⟩, -x.valuation, ?_⟩
  rw [hloc, ← Padic.norm_eq_zpow_neg_valuation hx0]
  have hsm : ∀ j, ‖c j (x • b)‖ = ‖x‖ * ‖c j b‖ := fun j => by
    rw [AbsoluteGrothendieck.MultivariableSenOperator.Base.continuous_addHom_map_padic_smul _ hι (c j) (hc j) x b, norm_mul, hιn]
  simp only [hsm]
  exact (Real.mul_iSup_of_nonneg (norm_nonneg x) _).symm

theorem exists_pow_mul_ne_expConvergenceRadius (W : Finset ℝ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {m : ℕ} (hm : W.card < m)
    (hsm : s ^ m = (p : ℝ)⁻¹) :
    ∃ t : ℕ, t < m ∧ ∀ w ∈ W, ∀ k : ℤ, s ^ t * ((p : ℝ) ^ k * w) ≠ expConvergenceRadius p := by
  classical
  by_contra hcon
  push Not at hcon
  have hall : ∀ t : Fin m, ∃ w ∈ W, ∃ k : ℤ, s ^ (t : ℕ) * ((p : ℝ) ^ k * w) = expConvergenceRadius p :=
    fun t => hcon t t.2
  choose wf hwW kf hf using hall
  let g : Fin m → W := fun t => ⟨wf t, hwW t⟩
  have hcard : Fintype.card W < Fintype.card (Fin m) := by
    rw [Fintype.card_fin, Fintype.card_coe]; exact hm
  obtain ⟨t, t', htt, hg⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard
  have hw : wf t = wf t' := congrArg Subtype.val hg
  have hom : 0 < expConvergenceRadius p := Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have hp : (p : ℝ) = s ^ (-(m : ℤ)) := by
    rw [zpow_neg, zpow_natCast, hsm, inv_inv]
  have hw0 : wf t ≠ 0 := by
    intro h0
    have := hf t
    rw [h0, mul_zero, mul_zero] at this
    exact hom.ne this
  have e1 : s ^ ((t : ℕ) : ℤ) * s ^ (-(m : ℤ) * kf t) * wf t =
      s ^ ((t' : ℕ) : ℤ) * s ^ (-(m : ℤ) * kf t') * wf t := by
    have h1 := hf t
    have h2 := hf t'
    rw [← hw] at h2
    rw [hp, ← zpow_mul] at h1 h2
    rw [zpow_natCast, zpow_natCast, mul_assoc, mul_assoc, h1, h2]
  have e2 : s ^ ((t : ℕ) + -(m : ℤ) * kf t) = s ^ ((t' : ℕ) + -(m : ℤ) * kf t') := by
    rw [zpow_add₀ hs0.ne', zpow_add₀ hs0.ne']
    exact mul_right_cancel₀ hw0 e1
  have e3 := zpow_right_injective₀ hs0 hs1.ne e2
  have ht : (t : ℕ) < m := t.2
  have ht' : (t' : ℕ) < m := t'.2
  have hne : (t : ℕ) ≠ (t' : ℕ) := fun h => htt (Fin.ext h)
  have e4 : ((t : ℕ) : ℤ) - (t' : ℕ) = (m : ℤ) * (kf t - kf t') := by linarith
  rcases lt_trichotomy (kf t - kf t') 0 with hq | hq | hq
  · have : (m : ℤ) * (kf t - kf t') ≤ -(m : ℤ) := by nlinarith
    omega
  · rw [hq, mul_zero] at e4
    omega
  · have : (m : ℤ) ≤ (m : ℤ) * (kf t - kf t') := by nlinarith
    omega

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.PB
