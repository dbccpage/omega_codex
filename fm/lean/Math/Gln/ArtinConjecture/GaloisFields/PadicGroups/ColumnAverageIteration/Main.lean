import Gln.ArtinConjecture.GaloisFields.PadicGroups.ColumnAverageIteration.ChainOfSteps
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.a5y_x1iter3

theorem ArtinGalois.EllipticWhittakerLocal.yX1iter3_holds : ArtinGalois.EllipticWhittakerLocal.InertDoublingIterationOfSteps := by
  unfold ArtinGalois.EllipticWhittakerLocal.InertDoublingIterationOfSteps
  intro F k _ _ _ _ _ h0 h1 h521
  unfold ArtinGalois.EllipticWhittakerLocal.InertOrbitalIterationDoubling
  intro G m r' hN Q a εf rr lam hL hlam hx hy
  obtain ⟨cA, jA, hA⟩ := h521 G m r' hN Q a εf rr lam hL hlam hx hy
  have hs : ∀ j : ℕ, r' + 1 < j → j < m + 1 → ∃ (c : kˣ) (j' : ℤ), ∀ (ω : Q.x.Kˣ →* ℂˣ)
      (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Φ →
      ∀ η : (Fin (r' + 1) → Q.x.K) → ℂ, IsLocallyConstant η → HasCompactSupport η → ∀ g : Q.x.G (r' + 1),
        Q.IteratedOrbitalIntegralOnSection (m + 1) (r' + 1) (j - 1) (fun s => ∫ x, η x * Φ (Q.act s (Q.nRow (m + 1) (r' + 1) j x))
            ∂Measure.pi fun _ => Q.Dx.dx) g.val =
          ((‖algebraMap k Q.x.K c‖ : ℝ) : ℂ) ^ (1 / 2 : ℂ) * lam ^ j' * ((‖g.val.det‖ : ℝ) : ℂ) *
          Q.IteratedOrbitalIntegralOnSection (m + 1) (r' + 1) j (fun s => ∫ z, (∫ x, η x * (Q.Dx.ψ (-(∑ i, x i * z i)) : ℂ)
            ∂Measure.pi fun _ => Q.Dx.dx) * Φ (Q.act s (Q.nCol (m + 1) (r' + 1) j z)) ∂Measure.pi fun _ => Q.Dx.dx) g.val := by
    intro j hj1 hj2
    by_cases hP : j + (r' + 1) ≤ m + 1
    · exact h0 G m r' hN Q a εf rr lam hL hlam hx hy j hj1 hj2 hP
    · exact h1 G m r' hN Q a εf rr lam hL hlam hx hy j hj1 hj2 (by omega)
  choose! cf jf hf using hs
  obtain ⟨c₀, hc₀, x₀, hx₀, hψ0⟩ := SymplecticTransfer.exists_conductor (F := k) (v := Q.w) Q.Dx.ψ Q.Dx.cont Q.Dx.ne
  set S := m + 1 - (r' + 1) - 1 with hS
  set Cst : ℕ → ℂ := fun i => ((‖algebraMap k Q.x.K (cf (r' + 1 + 1 + i))‖ : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
    lam ^ (jf (r' + 1 + 1 + i)) with hCst
  obtain ⟨cT, JT, hT⟩ : IsDot Q lam ((∏ i ∈ Finset.range S, Cst i) *
      (((‖algebraMap k Q.x.K cA‖ : ℝ) : ℂ) ^ (1 / 2 : ℂ) * lam ^ jA)) :=
    isDot_mul Q (isDot_prod Q lam Cst (fun i => ⟨_, _, rfl⟩) _) ⟨_, _, rfl⟩
  refine ⟨cT, JT, 4 * (m + 1) ^ 2 + c₀.toNat, ?_⟩
  intro ω Φ lev hTest hΦ lv hlv0 hlv g
  have hmono : Monotone lv := monotone_nat_of_le_succ fun i => by have := hlv i; omega
  have hc0 := Int.self_le_toNat c₀
  have hstep : ∀ i < S, Q.IteratedOrbitalIntegralOnSection (m + 1) (r' + 1) (r' + 1 + i) (Phi Q (m + 1) (r' + 1) lv Φ i) g.val =
      Cst i * ((‖g.val.det‖ : ℝ) : ℂ) *
        Q.IteratedOrbitalIntegralOnSection (m + 1) (r' + 1) (r' + 1 + (i + 1)) (Phi Q (m + 1) (r' + 1) lv Φ (i + 1)) g.val := by
    intro i hi
    have hM : ∀ k < i, lv k ≤ (if i = 0 then 0 else lv (i - 1)) := by
      intro k hk; rw [if_neg (by omega)]; exact hmono (by omega)
    have hd : 2 * (((if i = 0 then 0 else lv (i - 1)) : ℕ) : ℤ) + lev + ((4 * (m + 1) ^ 2 : ℕ) : ℤ) + c₀ ≤ lv i := by
      rcases i with _ | i
      · have := hlv0
        simp only [if_pos rfl]
        generalize 4 * (m + 1) ^ 2 = L at *
        generalize c₀.toNat = t at *
        push_cast
        omega
      · have := hlv i
        simp only [if_neg (Nat.succ_ne_zero i), Nat.add_sub_cancel]
        generalize 4 * (m + 1) ^ 2 = L at *
        generalize c₀.toNat = t at *
        push_cast
        omega
    exact step_eq Q m r' lv Φ lev hΦ c₀ hc₀ x₀ hx₀ hψ0 i _ hM hd g.val _
      (hf (r' + 1 + 1 + i) (by omega) (by omega) ω _ (test_phi Q _ _ lv hTest i) _ (eta_lc Q _ _) (eta_cs Q _ _) g)
  have hc := chain (fun i => Q.IteratedOrbitalIntegralOnSection (m + 1) (r' + 1) (r' + 1 + i) (Phi Q (m + 1) (r' + 1) lv Φ i) g.val) Cst
    ((‖g.val.det‖ : ℝ) : ℂ) S hstep S le_rfl
  simp only [Nat.add_zero, Phi_zero] at hc
  rw [show r' + 1 + S = m by omega, correctedOrbitalIntegral_last] at hc
  have hA' := hA ω (Phi Q (m + 1) (r' + 1) lv Φ S) (test_phi Q _ _ lv hTest S) g
  have hne : ((‖g.val.det‖ : ℝ) : ℂ) ≠ 0 := by
    have hu : IsUnit g.val.det := (Matrix.isUnit_iff_isUnit_det _).mp g.isUnit
    exact_mod_cast norm_ne_zero_iff.mpr hu.ne_zero
  have hSc : (S : ℂ) = (m : ℂ) - r' - 1 := by
    have e : S + r' + 1 = m := by omega
    have := congrArg (Nat.cast (R := ℂ)) e
    push_cast at this
    linear_combination this
  have hdet : ((‖g.val.det‖ : ℝ) : ℂ) ^ S = Q.absDetPow g (((m + 1 : ℂ) - (r' + 1) - 1) / 2) *
      Q.absDetPow g (((m + 1 : ℂ) - (r' + 1) - 1) / 2) := by
    unfold QL.absDetPow
    rw [← Complex.cpow_add _ _ hne, ← Complex.cpow_natCast]
    congr 1
    rw [hSc]; ring
  rw [orbitalIntegral_eq_correctedOrbitalIntegral_first Q (m + 1) (r' + 1) hN, natPhi_eq, hc, ← hT, hdet]
  linear_combination (∏ i ∈ Finset.range S, Cst i) * Q.absDetPow g (((m + 1 : ℂ) - (r' + 1) - 1) / 2) * hA'
