import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CompletionsAndLevels.Steps

open NumberField Filter RamanujanSelberg Complex
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.MainTheorems₃.MaassForms₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Link GeneralLinearForms.Local GeneralLinearForms.Link.G GeneralLinearForms.Proofs₂.SelbergMembership_one
variable {K : Type} [Field K] [NumberField K] {γ : Sys K} {l : Multiset ℂ} {T T' : Multiset ℝ}

theorem pol_le {A B : ℂ → ℂ} (hA : Differentiable ℂ A) (hB : Differentiable ℂ B) (b0 : ∀ s : ℂ, s.re = 1 → B s ≠ 0) (T T' : Multiset ℝ)
    (h : ∀ s : ℂ, 2 < s.re → A s * G.pol T s = B s * G.pol T' s) : T ≤ T' := by
  induction T using Multiset.induction_on generalizing T' with
  | empty => exact Multiset.zero_le _
  | cons τ T ih =>
    have e := idt (hA.mul (pol_diff _)).differentiableOn (hB.mul (pol_diff T')).differentiableOn h (s := 1 + τ * I) (by simp)
    have z : G.pol (τ ::ₘ T) (1 + τ * I) = 0 := by simp [G.pol]
    simp only [Pi.mul_apply, z, mul_zero] at e
    obtain ⟨σ, hσ, e⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 ((mul_eq_zero.1 e.symm).resolve_left (b0 _ (by simp))))
    obtain rfl : τ = σ := by simpa [sub_eq_zero] using congrArg im e
    obtain ⟨T', rfl⟩ := Multiset.exists_cons_of_mem hσ
    refine Multiset.cons_le_cons _ (ih T' fun s hs => ?_)
    have := h s hs
    have n : s - 1 - τ * I ≠ 0 := fun z => pol_ne {τ} (s := s) (by linarith) (by simp [z])
    simp only [G.pol, Multiset.map_cons, Multiset.prod_cons] at this
    exact mul_left_cancel₀ n (by linear_combination this)

theorem whole_at (W : Whole γ l T) : ∃ (μ : Multiset ℂ) (N : ℝ) (ε : ℂ) (Λ : ℂ → ℂ), Artin.Match l μ ∧ (∀ m ∈ μ, 0 ≤ m.re) ∧ 0 < N ∧ Differentiable ℂ Λ ∧
    (∀ s, Λ s = ε * conj (Λ (1 - conj s))) ∧ (∃ L, IsEuler ∅ (fun v => eulerFactorPolynomial (lr γ v)) L) ∧ ∀ S : Finset (Pl K), (∀ s : ℂ, 1 / 2 < s.re → Λ s * loc S (lr γ) μ s ≠ 0) ∧
      ∀ s L : ℂ, 1 < s.re → HasProd (fun v : {v // v ∉ S} => (eulerFactorPolynomial (lr γ v) (qs v.1 s))⁻¹) L → Λ s * loc S (lr γ) μ s = (N : ℂ) ^ (s / 2) * (imaginaryAxisPolynomial T s * G.pol T s) * L := by
  obtain ⟨b, μ, N, ε, Λ, M, h3, h4, -, h6, h7, h8, h9⟩ := W
  refine ⟨μ, N, ε, Λ, M, h3, h4, h6, h7, ⟨_, fun s hs => (Y.all_iff _).2 (h9 s (by linarith))⟩, fun S => ⟨fun s hs => mul_ne_zero (fun z => hs.ne' (h8 s z))
    (mul_ne_zero (prod_eulerFactor_ne_zero (fun v _ => b v) (by linarith)) (invGammaProd_ne_zero_of_re_pos μ h3 s (by linarith))), fun s L hs p => ?_⟩⟩
  have e := (h9 s hs).unique ((S.hasProd fun v => (eulerFactorPolynomial (lr γ v) (qs v s))⁻¹).mul_compl p)
  have n1 := prod_eulerFactor_ne_zero (S := S) (fun v _ => b v) (s := s) (by linarith)
  rw [Multiset.prod_map_mul, div_eq_iff (mul_ne_zero (pow_ne h4 _) (mul_ne_zero (imaginaryAxisPolynomial_ne_zero T (by linarith)) (pol_ne T hs.ne'))), Finset.prod_inv_distrib] at e
  rw [loc, mul_left_comm, e, mul_assoc, mul_inv_cancel_left₀ n1, mul_comm]

theorem zeros (K : Type) [Field K] [NumberField K] : ZerosOfCompletions K := fun γ l T W => by
  obtain ⟨μ₀, N₀, ε₀, Λ₀, M, h3, h4, h6, h7, ⟨L₀, hL₀⟩, h⟩ := whole_at W
  refine ⟨⟨μ₀, N₀, ε₀, Λ₀, M, h3, h4, h6, h7, L₀, hL₀, fun s hs => by rw [Multiset.prod_map_mul]; exact (h ∅).2 s _ (one_lt_two.trans hs) (hL₀ s hs)⟩, ?_⟩
  rintro S β μ N ε T' Λ ⟨hN, d, fe, L, hL, e⟩
  have dA := (d.mul (loc_diff S β μ)).mul (pow_diff h4)
  have dB := (h6.mul (loc_diff S (lr γ) μ₀)).mul (pow_diff hN)
  have nB : ∀ s : ℂ, 1 / 2 < s.re → Λ₀ s * loc S (lr γ) μ₀ s * (N : ℂ) ^ (s / 2) ≠ 0 := fun s hs => mul_ne_zero ((h S).1 s hs) (pow_ne hN _)
  have le : T ≤ T' := pol_le (dA.mul (differentiable_imaginaryAxisPolynomial T)) (dB.mul (differentiable_imaginaryAxisPolynomial T')) (fun s hs => mul_ne_zero (nB s (by linarith)) (imaginaryAxisPolynomial_ne_zero _ (by linarith))) _ _ fun s hs => by
    simp only [Pi.mul_apply]
    rw [e s hs, (h S).2 s _ (one_lt_two.trans hs) (hL s hs), Multiset.prod_map_mul]; ring
  obtain ⟨D, rfl⟩ := Multiset.le_iff_exists_add.1 le
  have right : ∀ s : ℂ, 1 / 2 < s.re → Λ s = 0 → ∃ τ ∈ D, s = 1 + τ * I := fun s hs z => by
    have := idt dA.differentiableOn (dB.mul ((differentiable_imaginaryAxisPolynomial D).mul (pol_diff D))).differentiableOn (fun s hs => by
      simp only [Pi.mul_apply]
      rw [e s hs, (h S).2 s _ (one_lt_two.trans hs) (hL s hs), Multiset.map_add, Multiset.prod_add, Multiset.prod_map_mul, Multiset.prod_map_mul]; ring) (s := s) (by linarith)
    simp only [Pi.mul_apply, z, zero_mul] at this
    obtain ⟨τ, hτ, e⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 ((mul_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_left (nB s hs))).resolve_left (imaginaryAxisPolynomial_ne_zero D (by linarith))))
    exact ⟨τ, hτ, by linear_combination e⟩
  refine ⟨le, fun s z => ?_⟩
  rw [add_tsub_cancel_left]
  rcases lt_trichotomy s.re (1 / 2) with x | x | x
  · obtain ⟨τ, hτ, e⟩ := right (1 - conj s) (by simp; linarith) (by rw [fe]; simp [z])
    refine .inr ⟨τ, hτ, .inl ?_⟩
    have := congrArg conj e
    simp only [map_sub, map_add, map_one, conj_conj, map_mul, conj_ofReal, conj_I] at this
    linear_combination -this
  · exact .inl x
  · exact .inr ((right s x z).imp fun τ h => ⟨h.1, .inr h.2⟩)

theorem poles_unique {l'} (W : Whole γ l T) (W' : Whole γ l' T') : T = T' :=
  have le : ∀ {l l' T T'}, Whole γ l T → Whole γ l' T' → T ≤ T' := fun W W' =>
    have ⟨_, _, _, _, _, _, c⟩ := (zeros K _ _ _ W').1
    ((zeros K _ _ _ W).2 _ _ _ _ _ _ _ c).1
  le_antisymm (le W W') (le W' W)

end GeneralLinearForms.MainTheorems₃.MaassForms₂
