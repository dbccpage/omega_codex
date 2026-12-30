import Gln.AutomorphicForms.GeneralLinear.EulerProductPoles.DirichletSeriesPoles

open Complex RamanujanSelberg Set Filter
open scoped ComplexConjugate Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.StrongMultiplicityOne
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis

variable {k : Type} [Field k] [NumberField k]

theorem ps_le (m : Multiset ℂ) (σ : ℝ) (hσ : ∀ z ∈ m, ‖z‖ ≤ σ) (j : ℕ) :
    ‖(m.map (· ^ j)).sum‖ ≤ m.card * σ ^ j := by
  refine (norm_multiset_sum_le _).trans ?_
  rw [Multiset.map_map]
  refine (Multiset.sum_le_card_nsmul _ (σ ^ j) ?_).trans ?_
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hx
    simp only [Function.comp, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hσ z hz) _
  · rw [Multiset.card_map, nsmul_eq_mul]

theorem exists_sigma (m : Multiset ℂ) {Q : ℝ} (hQ : 0 < Q) (h : ∀ z ∈ m, ‖z‖ ^ 2 < Q) :
    ∃ σ : ℝ, 0 ≤ σ ∧ σ ^ 2 < Q ∧ ∀ z ∈ m, ‖z‖ ≤ σ := by
  induction m using Multiset.induction_on with
  | empty => exact ⟨0, le_rfl, by simpa using hQ, fun z hz => absurd hz (Multiset.notMem_zero z)⟩
  | cons z m ih =>
    obtain ⟨σ, h0, h1, h2⟩ := ih (fun y hy => h y (Multiset.mem_cons_of_mem hy))
    refine ⟨max σ ‖z‖, le_max_of_le_left h0, ?_, ?_⟩
    · rcases max_cases σ ‖z‖ with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
      · exact h1
      · exact h z (Multiset.mem_cons_self z m)
    · intro y hy
      rcases Multiset.mem_cons.1 hy with rfl | hy
      · exact le_max_right _ _
      · exact (h2 y hy).trans (le_max_left _ _)

theorem growth (hq : ∀ v : Pl k, 2 ≤ q v) {Θ : CuspFormTheory} (hok : Θ.Ok) {S : Finset (Pl k)} {a b : Sys k}
    (ha : Θ.Cusp S a) (hb : Θ.Cusp S b) {v : Pl k} (hv : v ∉ S) :
    ∃ C t : ℝ, (∀ x ∈ Ici (1 : ℝ), t < x) ∧
      ∀ j : ℕ+, ‖ps 1 a (v, j) * conj (ps 1 b (v, j))‖ ≤ C * Qp (v, j) ^ t := by
  have hua := ((hok.api k).uni S a ha v hv).2
  have hub := ((hok.api k).uni S b hb v hv).2
  have hq1 : 1 < q v := by linarith [hq v]
  have hq0 : 0 ≤ q v := by linarith [hq v]
  obtain ⟨σ, h0, hσq, hσ⟩ := exists_sigma (a v + b v) (by linarith [hq v]) (fun z hz => by
    rcases Multiset.mem_add.1 hz with h | h
    · exact hua z h
    · exact hub z h)
  have hρ0 : 0 < max (σ ^ 2) 1 := lt_max_of_lt_right one_pos
  have hρq : max (σ ^ 2) 1 < q v := max_lt hσq hq1
  refine ⟨(a v).card * (b v).card, Real.logb (q v) (max (σ ^ 2) 1), fun x hx => ?_, fun j => ?_⟩
  · have h1 : Real.logb (q v) (max (σ ^ 2) 1) < 1 := by
      rw [Real.logb_lt_iff_lt_rpow hq1 hρ0, Real.rpow_one]; exact hρq
    exact lt_of_lt_of_le h1 hx
  · have hA := ps_le (a v) σ (fun z hz => hσ z (Multiset.mem_add.2 (Or.inl hz))) (j : ℕ)
    have hB := ps_le (b v) σ (fun z hz => hσ z (Multiset.mem_add.2 (Or.inr hz))) (j : ℕ)
    have hQ : Qp (v, j) ^ Real.logb (q v) (max (σ ^ 2) 1) = (max (σ ^ 2) 1) ^ (j : ℕ) := by
      show (q v ^ (j : ℕ)) ^ Real.logb (q v) (max (σ ^ 2) 1) = _
      calc (q v ^ (j : ℕ)) ^ Real.logb (q v) (max (σ ^ 2) 1)
          = q v ^ (((j : ℕ) : ℝ) * Real.logb (q v) (max (σ ^ 2) 1)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hq0]
        _ = (q v ^ Real.logb (q v) (max (σ ^ 2) 1)) ^ (j : ℕ) := by
            rw [mul_comm, Real.rpow_mul hq0, Real.rpow_natCast]
        _ = _ := by rw [Real.rpow_logb (by linarith) (by linarith) hρ0]
    rw [hQ, norm_mul, Complex.norm_conj]
    unfold ps; simp only [one_mul]
    calc ‖((a v).map (· ^ (j : ℕ))).sum‖ * ‖((b v).map (· ^ (j : ℕ))).sum‖
        ≤ ((a v).card * σ ^ (j : ℕ)) * ((b v).card * σ ^ (j : ℕ)) :=
          mul_le_mul hA hB (norm_nonneg _) (by positivity)
      _ = (a v).card * (b v).card * (σ ^ 2) ^ (j : ℕ) := by ring
      _ ≤ (a v).card * (b v).card * (max (σ ^ 2) 1) ^ (j : ℕ) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (le_max_left _ _) _) (by positivity)

theorem main : DirichletAnalysis.St_pole → NumberFieldPlaces.St_q1 → EulerProductPoles.St_fin → EulerProductPoles.St_pair → EulerProductPoles.StrongMultiplicityOneParameters := by
  intro hpole hq1 hfin hpair Θ hok k _ _ S a b ha hb hab
  have hq := (hq1 k).1
  have api := hok.api k
  have hQ : ∀ p : PlaceExponentPair k, 1 < Qp p := fun p => one_lt_pow₀ (by linarith [hq p.1]) p.2.ne_zero
  have hP : DirichletSeriesPoleRules (Qp : PlaceExponentPair k → ℝ) := hpole (PlaceExponentPair k) Qp hQ
  have hfinite := Filter.eventually_cofinite.1 hab
  have hSS' : S ⊆ S ∪ hfinite.toFinset := Finset.subset_union_left
  have haS' := api.mono S _ a hSS' ha
  have hbS' := api.mono S _ b hSS' hb
  have hE' : EqOff (S ∪ hfinite.toFinset) a b := fun v hv => by
    by_contra h; exact hv (Finset.mem_union_right _ (hfinite.mem_toFinset.2 h))
  have h1 := hpair Θ hok k _ a b haS' hbS'
  rw [if_pos hE'] at h1
  have h2 := hpair Θ hok k S a b ha hb
  have h1' := (hfin k S _ _ (Ici 1) 1 hSS' (fun v _ hv => growth hq hok ha hb hv)).2 h1
  have he := hP.uniq _ _ _ h1' h2
  by_contra hne
  rw [if_neg hne] at he
  exact one_ne_zero he

end GeneralLinearForms.Proofs₂.StrongMultiplicityOne
