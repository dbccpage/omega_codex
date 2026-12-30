import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SteinbergSymbols.CupProductNonvanishing.RootNearOne
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SteinbergSymbols.Basic
namespace AbsoluteGrothendieck.LocalSteinbergForms.CupProductNonvanishing
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "𝒢" => PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p

theorem nz_pow_norm {ρ : ℝ} (hρ : 0 < ρ) {c η : PadicAlgCl p} {n : ℤ} (hc : ‖c‖ = ρ ^ n)
    (hη : ‖η‖ ^ p = ρ) (i : ℕ) : ‖c * η ^ i‖ ^ p = ρ ^ ((p : ℤ) * n + i) := by
  rw [norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm i p, pow_mul, hη, hc, ← zpow_natCast,
    ← zpow_mul, ← zpow_natCast ρ i, ← zpow_add₀ hρ.ne']
  ring_nf

theorem nz_exp_eq {p' : ℤ} (hp : 0 < p') {n m i j : ℤ} (hi : 0 ≤ i) (hi' : i < p') (hj : 0 ≤ j)
    (hj' : j < p') (h : p' * n + i = p' * m + j) : i = j := by
  have h1 : p' * (n - m) = j - i := by linarith
  rcases lt_trichotomy (n - m) 0 with h2 | h2 | h2
  · nlinarith
  · rw [h2, mul_zero] at h1; linarith
  · nlinarith

theorem nz_orth (E : IntermediateField ℚ_[p] (PadicAlgCl p)) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (disc : ∀ x : E, x ≠ 0 → ∃ n : ℤ, ‖(x : PadicAlgCl p)‖ = ρ ^ n)
    (V : IntermediateField E (PadicAlgCl p)) (hV : Module.finrank E V = p) (η : PadicAlgCl p)
    (hηV : η ∈ V) (hη : ‖η‖ ^ p = ρ) (t : PadicAlgCl p) (ht : t ∈ V) (htn : ‖t‖ ≤ 1) (s : 𝒢)
    (hsE : ∀ y ∈ E, s y = y) (hs : ∀ y, ‖s y‖ = ‖y‖) : ‖s t - t‖ < 1 := by
  classical
  have hp : p.Prime := Fact.out
  have hp0 : 0 < p := hp.pos
  have : NeZero p := ⟨hp.ne_zero⟩
  have hη0 : η ≠ 0 := by
    rintro rfl; rw [norm_zero, zero_pow hp.ne_zero] at hη; exact hρ0.ne hη
  have hdist : ∀ c : Fin p → E, ∀ i ∈ (Finset.univ : Finset (Fin p)), ∀ j ∈ (Finset.univ : Finset (Fin p)),
      ((c i : PadicAlgCl p) * η ^ (i : ℕ)) ≠ 0 → ((c j : PadicAlgCl p) * η ^ (j : ℕ)) ≠ 0 →
      ‖(c i : PadicAlgCl p) * η ^ (i : ℕ)‖ = ‖(c j : PadicAlgCl p) * η ^ (j : ℕ)‖ → i = j := by
    intro c i _ j _ hi hj hij
    have hci : c i ≠ 0 := by rintro h; apply hi; rw [h]; simp
    have hcj : c j ≠ 0 := by rintro h; apply hj; rw [h]; simp
    obtain ⟨n, hn⟩ := disc _ hci
    obtain ⟨m, hm⟩ := disc _ hcj
    have h1 := congrArg (· ^ p) hij
    rw [nz_pow_norm hρ0 hn hη, nz_pow_norm hρ0 hm hη] at h1
    have h2 := zpow_right_injective₀ hρ0 hρ1.ne h1
    have h3 := nz_exp_eq (p' := (p : ℤ)) (by exact_mod_cast hp0) (by positivity)
      (by exact_mod_cast i.2) (by positivity) (by exact_mod_cast j.2) h2
    exact Fin.ext (by exact_mod_cast h3)
  let w : Fin p → V := fun i => ⟨η ^ (i : ℕ), pow_mem hηV _⟩
  have hcoe : ∀ c : Fin p → E, ((∑ i, c i • w i : V) : PadicAlgCl p) =
      ∑ i, (c i : PadicAlgCl p) * η ^ (i : ℕ) := by
    intro c
    rw [IntermediateField.coe_sum]
    rfl
  have hli : LinearIndependent E w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congrArg (fun v : V => (v : PadicAlgCl p)) hg
    rw [hcoe, IntermediateField.coe_zero] at h0
    have h1 := nz_le_sum Finset.univ _ (hdist g) i (Finset.mem_univ _)
    rw [h0, norm_zero] at h1
    have h2 := norm_le_zero_iff.1 h1
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact_mod_cast h3
    · exact absurd h3 (pow_ne_zero _ hη0)
  have hfin : FiniteDimensional E V := Module.finite_of_finrank_pos (by rw [hV]; exact hp0)
  have hspan := hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hV])
  have htm : (⟨t, ht⟩ : V) ∈ Submodule.span E (Set.range w) := by rw [hspan]; exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 htm
  have ht' : t = ∑ i, (c i : PadicAlgCl p) * η ^ (i : ℕ) := by
    have := congrArg (fun v : V => (v : PadicAlgCl p)) hc
    rw [hcoe] at this; exact this.symm
  have hle : ∀ i : Fin p, ‖(c i : PadicAlgCl p) * η ^ (i : ℕ)‖ ≤ 1 := fun i => by
    have h := nz_le_sum Finset.univ (fun i : Fin p => (c i : PadicAlgCl p) * η ^ (i : ℕ)) (hdist c) i
      (Finset.mem_univ _)
    exact h.trans ((congrArg norm ht').symm.le.trans htn)
  have hlt : ∀ i : Fin p, (i : ℕ) ≠ 0 → ‖(c i : PadicAlgCl p) * η ^ (i : ℕ)‖ < 1 := by
    intro i hi
    by_cases hci : c i = 0
    · rw [hci]; simp
    obtain ⟨n, hn⟩ := disc _ hci
    refine lt_of_le_of_ne (hle i) (fun h1 => ?_)
    have h2 := nz_pow_norm hρ0 hn hη (i : ℕ)
    rw [h1, one_pow, ← zpow_zero ρ] at h2
    have h3 := zpow_right_injective₀ hρ0 hρ1.ne h2
    have h4 : (0 : ℤ) < ((i : ℕ) : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hi
    have h5 : ((i : ℕ) : ℤ) < p := by exact_mod_cast i.2
    rcases lt_trichotomy n 0 with h6 | h6 | h6 <;> nlinarith
  have hst : s t - t = ∑ i, (s ((c i : PadicAlgCl p) * η ^ (i : ℕ)) - (c i : PadicAlgCl p) * η ^ (i : ℕ)) := by
    rw [Finset.sum_sub_distrib, ← map_sum, ← ht']
  have : Nonempty (Fin p) := ⟨⟨0, hp0⟩⟩
  rw [hst]
  apply nz_sum_lt Finset.univ _ one_pos
  intro i _
  by_cases hi : (i : ℕ) = 0
  · rw [hi, pow_zero, mul_one, hsE _ (c i).2, sub_self, norm_zero]; exact one_pos
  · refine (SteinbergSymbolBasics.norm_sub_le _ _).trans_lt ?_
    rw [hs, max_self]; exact hlt i hi

end
end AbsoluteGrothendieck.LocalSteinbergForms.CupProductNonvanishing
