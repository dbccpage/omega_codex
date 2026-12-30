import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.RankinSelbergZeros

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PolynomialRootBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.EigenvectorFromZeros

theorem root_mem (a : Multiset ℂ) (b : ℂ) (h : ∑ i ∈ Finset.range (a.card + 1), (-1) ^ i * a.esymm i * b ^ (a.card - i) = 0) : b ∈ a := by
  have e := congrArg (Polynomial.eval b) (Multiset.prod_X_sub_X_eq_sum_esymm a)
  rw [Polynomial.eval_finset_sum] at e
  have e2 : ∑ i ∈ Finset.range (a.card + 1), Polynomial.eval b ((-1) ^ i * (C (a.esymm i) * X ^ (a.card - i))) = 0 := by
    rw [← h]; refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_assoc]
  rw [e2, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.map_map] at e
  obtain ⟨z, hz, hz'⟩ := Multiset.mem_map.1 e
  have : b = z := by simpa [sub_eq_zero] using hz'
  exact this ▸ hz

theorem main : CommutingOperatorsPieriGrowth → PieriFunctionExponentialBound := by
  intro gJT n a s ρ hP hρ
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨‖s 0‖, fun l _ => by rw [Subsingleton.elim l 0]; simp⟩
  have hne : a.toFinset.Nonempty := by
    rw [Multiset.toFinset_nonempty]; intro h0; rw [h0] at hP; have := hP.card; simp at this; omega
  obtain ⟨z₀, hz₀, hmax⟩ := a.toFinset.exists_max_image (fun z => ‖z‖) hne
  have hρ0 : 0 < ρ := (norm_nonneg z₀).trans_lt (hρ z₀ (Multiset.mem_toFinset.1 hz₀))
  let s' : ℂ →ₗ[ℂ] (Unit → (Fin n → ℤ) → ℂ) :=
    { toFun := fun ψ _ μ => ψ * if Antitone μ ∧ 0 ≤ μ then s μ else 0
      map_add' := fun x y => by funext _ μ; exact add_mul _ _ _
      map_smul' := fun c x => by funext _ μ; exact mul_assoc _ _ _ }
  obtain ⟨N, e, he⟩ := gJT n ℂ Unit (fun i => a.esymm i • (1 : Module.End ℂ ℂ)) s' ‖z₀‖ ρ (norm_nonneg _) (hρ z₀ (Multiset.mem_toFinset.1 hz₀))
    (by simp [Multiset.esymm]) (fun i j => ((Commute.one_right (1 : Module.End ℂ ℂ)).smul_left _).smul_right _)
    (fun ψ _ μ h => by show ψ * _ = 0; rw [if_neg h, mul_zero])
    (fun ψ _ μ i h1 h2 hi => by
      show (a.esymm i • (1 : Module.End ℂ ℂ)) ψ * _ = ∑ I ∈ _, ψ * _
      rw [if_pos ⟨h1, h2⟩, ← Finset.mul_sum]
      have : ∀ I ∈ Finset.powersetCard i (Finset.univ : Finset (Fin n)),
          (if Antitone (μ + fun j => if j ∈ I then (1 : ℤ) else 0) ∧ 0 ≤ (μ + fun j => if j ∈ I then (1 : ℤ) else 0) then s (μ + fun j => if j ∈ I then 1 else 0) else 0) =
            s (μ + fun j => if j ∈ I then 1 else 0) := fun I _ => by
        by_cases hA : Antitone (μ + fun j => if j ∈ I then (1 : ℤ) else 0)
        · rw [if_pos ⟨hA, fun j => by
            have := h2 j
            simp only [Pi.zero_apply, Pi.add_apply] at this ⊢
            split_ifs <;> omega⟩]
        · rw [if_neg (fun h => hA h.1), hP.zero _ hA]
      rw [Finset.sum_congr rfl this, hP.rule μ h1 i hi]
      simp; ring)
    (fun ψ hψ τ hτ b hb => by
      have ht : ∀ i ≤ n, τ i = a.esymm i := fun i hi => by
        have := hτ i hi
        simp only [LinearMap.smul_apply, Module.End.one_apply, smul_eq_mul] at this
        exact (mul_right_cancel₀ hψ this).symm
      refine hmax b (Multiset.mem_toFinset.2 (root_mem a b ?_))
      rw [hP.card, ← hb]
      exact Finset.sum_congr rfl fun i hi => by rw [ht i (by have := Finset.mem_range.1 hi; omega)])
  obtain ⟨cf, C, hcf, hs⟩ := he 1
  refine ⟨∑ r, |C| * ‖e r * s 0‖, fun l hl => ?_⟩
  have hpos : 0 ≤ ρ ^ (∑ i, l i) := (zpow_pos hρ0 _).le
  by_cases hA : Antitone l
  · have h1 := hs () l hA hl
    have e1 : s' 1 () l = s l := by show (1 : ℂ) * _ = _; rw [if_pos ⟨hA, hl⟩, one_mul]
    have e2 : ∀ r, s' (e r) () 0 = e r * s 0 := fun r => by
      show e r * _ = _; rw [if_pos ⟨fun _ _ _ => le_rfl, le_rfl⟩]
    rw [e1] at h1
    rw [h1, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    rw [e2, norm_mul]
    calc ‖cf l r‖ * ‖e r * s 0‖ ≤ (C * ρ ^ (∑ i, l i)) * ‖e r * s 0‖ := mul_le_mul_of_nonneg_right (hcf l r hl) (norm_nonneg _)
      _ ≤ (|C| * ρ ^ (∑ i, l i)) * ‖e r * s 0‖ := by gcongr; exact le_abs_self C
      _ = |C| * ‖e r * s 0‖ * ρ ^ (∑ i, l i) := by ring
  · rw [hP.zero l hA, norm_zero]
    exact mul_nonneg (Finset.sum_nonneg fun r _ => mul_nonneg (abs_nonneg _) (norm_nonneg _)) hpos

end GeneralLinearForms.Proofs₂.PolynomialRootBound
