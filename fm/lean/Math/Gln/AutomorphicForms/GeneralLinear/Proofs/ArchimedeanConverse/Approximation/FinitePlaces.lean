import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.Gluing

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.ApproximationAtFinitePlaces
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ArchimedeanConverse

variable {k : Type} [Field k] [NumberField k]

theorem completionEmbed_add (u : Pl k) (a b : k) : cv u (a + b) = cv u a + cv u b := by simp [cv]
theorem um (hb : AdeleComponentProperties k) (u : Pl k) (x y : u.adicCompletion k) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := ((hb.nrm u x).2.2 y).2

theorem near_one (hb : AdeleComponentProperties k) (u : Pl k) (z : u.adicCompletion k) (h : ‖z - 1‖ < 1) : ‖z‖ = 1 := by
  refine le_antisymm ?_ ?_
  · have := um hb u (z - 1) 1
    rw [sub_add_cancel, norm_one] at this
    exact this.trans (max_le h.le le_rfl)
  · by_contra hc
    have hz : ‖z‖ < 1 := not_le.1 hc
    have := um hb u z (-(z - 1))
    have e : z + -(z - 1) = 1 := by ring
    rw [e, norm_one, norm_neg] at this
    exact absurd this (not_le.2 (max_lt hz h))

theorem main : AdelicAnalysis.St_bas → ChineseRemainderAtPlaces → PrimitiveVectorApproximation := by
  intro hbas hcrt k _ _ n S x ε hn hε ⟨u₀, hu₀, hx₀⟩
  have hb := hbas k
  obtain ⟨j, hj⟩ : ∃ j, x u₀ j ≠ 0 := by
    by_contra hc; push_neg at hc; exact hx₀ (funext hc)
  have hjn : 0 < ‖x u₀ j‖ := norm_pos_iff.2 hj
  obtain ⟨j', hjj⟩ : ∃ j' : Fin n, j' ≠ j := by
    by_cases h0 : j.val = 0
    · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
  set ε₁ : ℝ := min (ε / 2) (‖x u₀ j‖ / 2) with hε₁
  have hε₁0 : 0 < ε₁ := lt_min (by positivity) (by positivity)
  choose ξ₀ h1 h2 using fun a : Fin n => hcrt k S (fun u => x u a) ε₁ hε₁0
  have hne : ξ₀ j ≠ 0 := by
    intro h0
    have := h1 j u₀ hu₀
    rw [h0] at this
    have e : cv u₀ (0 : k) = 0 := by simp [cv]
    rw [e, zero_sub, norm_neg] at this
    have : ‖x u₀ j‖ ≤ ‖x u₀ j‖ / 2 := this.trans (min_le_right _ _)
    linarith
  have hfin : {u : Pl k | ¬ (‖pv u (algebraMap k (Ad k) (ξ₀ j))‖ ≤ 1 ∧ ‖pv u (algebraMap k (Ad k) (ξ₀ j)⁻¹)‖ ≤ 1)}.Finite := (hb.ae _).and (hb.ae _)
  have hunit : ∀ u, u ∉ hfin.toFinset → ‖cv u (ξ₀ j)‖ = 1 := by
    intro u hu
    have hu' : ‖pv u (algebraMap k (Ad k) (ξ₀ j))‖ ≤ 1 ∧ ‖pv u (algebraMap k (Ad k) (ξ₀ j)⁻¹)‖ ≤ 1 := by
      by_contra hc; exact hu (by simpa using hc)
    have hm : ‖pv u (algebraMap k (Ad k) (ξ₀ j))‖ * ‖pv u (algebraMap k (Ad k) (ξ₀ j)⁻¹)‖ = 1 := by
      rw [← norm_mul, ← map_mul, ← map_mul, mul_inv_cancel₀ hne, map_one, map_one, norm_one]
    refine le_antisymm hu'.1 ?_
    by_contra hc
    have hc' : ‖pv u (algebraMap k (Ad k) (ξ₀ j))‖ < 1 := not_le.1 hc
    have : ‖pv u (algebraMap k (Ad k) (ξ₀ j))‖ * ‖pv u (algebraMap k (Ad k) (ξ₀ j)⁻¹)‖ < 1 := by
      calc _ ≤ ‖pv u (algebraMap k (Ad k) (ξ₀ j))‖ * 1 := mul_le_mul_of_nonneg_left hu'.2 (norm_nonneg _)
        _ < 1 := by rw [mul_one]; exact hc'
    linarith
  set ε₂ : ℝ := min (ε / 2) (1 / 2) with hε₂
  have hε₂0 : 0 < ε₂ := lt_min (by positivity) (by norm_num)
  obtain ⟨t, t1, t2⟩ := hcrt k (S ∪ hfin.toFinset) (fun u => if u ∈ S then 0 else 1 - cv u (ξ₀ j')) ε₂ hε₂0
  refine ⟨fun a => if a = j' then ξ₀ a + t else ξ₀ a, fun u hu => ?_, fun u hu => ?_⟩
  · refine (pi_norm_le_iff_of_nonneg hε.le).2 fun a => ?_
    show ‖cv u (if a = j' then ξ₀ a + t else ξ₀ a) - x u a‖ ≤ ε
    have ha := (h1 a u hu).trans (min_le_left _ _)
    split_ifs with h
    · have ht := t1 u (Finset.mem_union_left _ hu)
      rw [if_pos hu, sub_zero] at ht
      have ht' := ht.trans (min_le_left _ _)
      rw [completionEmbed_add]
      have e : cv u (ξ₀ a) + cv u t - x u a = (cv u (ξ₀ a) - x u a) + cv u t := by ring
      rw [e]
      exact (norm_add_le _ _).trans (by linarith)
    · linarith
  · have hle : ∀ a, ‖cv u (if a = j' then ξ₀ a + t else ξ₀ a)‖ ≤ 1 ∨ u ∈ hfin.toFinset := by
      intro a
      by_cases hF : u ∈ hfin.toFinset
      · exact Or.inr hF
      · left
        split_ifs with h
        · rw [completionEmbed_add]
          exact (um hb u _ _).trans (max_le (h2 a u hu) (t2 u fun h' => by
            rcases Finset.mem_union.1 h' with h' | h'
            · exact hu h'
            · exact hF h'))
        · exact h2 a u hu
    by_cases hF : u ∈ hfin.toFinset
    · have ht := t1 u (Finset.mem_union_right _ hF)
      rw [if_neg hu] at ht
      have hz : ‖cv u (ξ₀ j' + t) - 1‖ < 1 := by
        rw [completionEmbed_add]
        have e : cv u (ξ₀ j') + cv u t - 1 = cv u t - (1 - cv u (ξ₀ j')) := by ring
        rw [e]
        exact lt_of_le_of_lt (ht.trans (min_le_right _ _)) (by norm_num)
      have h1' := near_one hb u _ hz
      refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun a => ?_) ?_
      · show ‖cv u (if a = j' then ξ₀ a + t else ξ₀ a)‖ ≤ 1
        split_ifs with h
        · subst h; exact h1'.le
        · exact h2 a u hu
      · have := norm_le_pi_norm (cw u fun a => if a = j' then ξ₀ a + t else ξ₀ a) j'
        have e : cw u (fun a => if a = j' then ξ₀ a + t else ξ₀ a) j' = cv u (ξ₀ j' + t) := by simp [cw]
        rw [e, h1'] at this
        exact this
    · refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun a => (hle a).resolve_right hF) ?_
      have := norm_le_pi_norm (cw u fun a => if a = j' then ξ₀ a + t else ξ₀ a) j
      have e : cw u (fun a => if a = j' then ξ₀ a + t else ξ₀ a) j = cv u (ξ₀ j) := by simp [cw, hjj.symm]
      rw [e, hunit u hF] at this
      exact this

end GeneralLinearForms.Proofs₂.ApproximationAtFinitePlaces
