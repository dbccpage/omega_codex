import Gln.ArtinConjecture.GaloisFields.LFunctions.ArchimedeanFibreIntegral.IntegrandBound
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.KernelIntegralOmega
open ArtinGalois.Z

theorem absorb {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) {c : ℝ} (hc : 0 < c) (E0 : ℕ)
    {x' : X.H} (hx' : x' ∈ X.cone) :
    (1 + ‖x'‖) ^ E0 * Real.exp (-c * ∑ σ, ∑ i, x' σ i i) ≤
      ((4 / c) ^ E0 * E0.factorial * Real.exp (c / 4)) * Real.exp (-(c / 2) * ∑ σ, ∑ i, x' σ i i) := by
  set T := ∑ σ, ∑ i, x' σ i i with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun τ _ => Finset.sum_nonneg fun i _ => (ArtinGaloisProofs.PosDefFormDomain.posDef_diag_pos (hx' τ) i).le
  have hn : ‖x'‖ ≤ 2 * T := ArtinGaloisProofs.PosDefFormDomain.norm_le_tr X hx'
  have hy0 : 0 ≤ c / 4 * (1 + 2 * T) := by positivity
  have hy := Real.pow_div_factorial_le_exp (c / 4 * (1 + 2 * T)) hy0 E0
  have hf : (0 : ℝ) < E0.factorial := by exact_mod_cast Nat.factorial_pos E0
  rw [div_le_iff₀ hf] at hy
  have h1 : (1 + ‖x'‖) ^ E0 ≤ (4 / c) ^ E0 * (c / 4 * (1 + 2 * T)) ^ E0 := by
    rw [← mul_pow]
    have : 4 / c * (c / 4 * (1 + 2 * T)) = 1 + 2 * T := by
      rw [← mul_assoc, div_mul_div_comm, mul_comm 4 c, div_self (by positivity), one_mul]
    rw [this]
    gcongr
  have e : Real.exp (c / 4 * (1 + 2 * T)) * Real.exp (-c * T) = Real.exp (c / 4) * Real.exp (-(c / 2) * T) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc (1 + ‖x'‖) ^ E0 * Real.exp (-c * T)
      ≤ (4 / c) ^ E0 * (Real.exp (c / 4 * (1 + 2 * T)) * E0.factorial) * Real.exp (-c * T) := by
        gcongr
        exact h1.trans (by gcongr)
    _ = (4 / c) ^ E0 * E0.factorial * (Real.exp (c / 4 * (1 + 2 * T)) * Real.exp (-c * T)) := by ring
    _ = _ := by rw [e]; ring

theorem operatorIntegrandIntegrable_of (hKB : ArtinGalois.ConeSegmentHomotopy.KerBdS) (hE2 : EtaGr2) : OperatorIntegrandIntegrable := by
  intro _ _ hG K _ _ N X
  obtain ⟨P, hP⟩ := hKB K N X
  obtain ⟨M, hM⟩ := hE2 K N X X.q
  obtain ⟨r, hr⟩ := hG K N X (P + M)
  refine ⟨r, fun η hη s hs x hx a v => ?_⟩
  obtain ⟨c, hc, hk⟩ := hP s x hx
  obtain ⟨C, L, hev⟩ := hk 0
  have hb := hev.self_of_nhds
  obtain ⟨Cη, hCη⟩ := hM 0 false η hη a
  set W0 := ∑ i, ‖X.e i‖ + ∑ i, ‖v i‖ with hW0
  have hW : 0 ≤ W0 := add_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  set nI := Fintype.card X.ι with hnI
  set Kc : ℝ := |C| * (‖((nI.factorial * X.q.factorial : ℕ) : ℂ)⁻¹‖ *
    (Fintype.card (Equiv.Perm (X.ι ⊕ Fin X.q)) * (nI.factorial * (|C| * W0) ^ nI *
      (Fintype.card X.δ * |C| * (|Cη| * W0 ^ X.q))))) with hKc
  have hKc0 : 0 ≤ Kc := mul_nonneg (abs_nonneg _) (mul_nonneg (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (mul_nonneg (abs_nonneg _) hW) _))
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) (mul_nonneg (abs_nonneg _) (pow_nonneg hW _))))))
  set Ca := (4 / c) ^ (L + nI) * ((L + nI).factorial : ℝ) * Real.exp (c / 4) with hCa
  have hgi := hr s.re (c / 2) hs (half_pos hc)
  refine Integrable.mono' (hgi.const_mul (Kc * Ca)) (operatorIntegrand_aestronglyMeasurable X hη s x a v) ?_
  refine (ae_restrict_iff' (ArtinGaloisProofs.z6quo.cone_meas X)).2 (Filter.Eventually.of_forall fun x' hx' => ?_)
  obtain ⟨hkc, -, hdu, hQ⟩ := hb x' hx'
  rw [norm_iteratedFDeriv_zero] at hkc
  have hS : 0 ≤ X.sz x' := zero_le_one.trans (one_le_sz X x')
  have hdp : 0 < X.detProduct₂ x' := ArtinGaloisProofs.z6quo.coneDeterminant_pos_of_mem X hx'
  have hη' : ‖η x' a‖ ≤ |Cη| * X.sz x' ^ M := by
    have := hCη x' hx'
    rw [norm_iteratedFDeriv_zero, add_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hS _))
  have hdu' : ∀ w σ i j, ‖X.du x x' 1 w σ i j‖ ≤ (|C| * (1 + ‖x'‖)) * ‖w‖ := fun w σ i j => by
    have := hdu w σ i j
    rw [norm_iteratedFDeriv_zero] at this
    refine this.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) ?_) (norm_nonneg _))
    positivity
  have hQ' : ∀ b b', ‖X.Q x x' 1 b b'‖ ≤ |C| * X.sz x' ^ P := fun b b' => by
    have := (hQ b b').1
    rw [norm_iteratedFDeriv_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hS _))
  have hR : 0 ≤ X.detProduct₂ x' ^ s.re * Real.exp (-c * ∑ σ, ∑ i, x' σ i i) * (1 + ‖x'‖) ^ L :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hdp.le _) (Real.exp_pos _).le) (by positivity)
  have hkc' : ‖ArtinGalois.ConeSegmentHomotopy.kc X s x x'‖ ≤
      |C| * (X.detProduct₂ x' ^ s.re * Real.exp (-c * ∑ σ, ∑ i, x' σ i i) * (1 + ‖x'‖) ^ L) :=
    calc _ ≤ _ := hkc
      _ = C * (X.detProduct₂ x' ^ s.re * Real.exp (-c * ∑ σ, ∑ i, x' σ i i) * (1 + ‖x'‖) ^ L) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_abs_self C) hR
  have hA : 0 ≤ |C| * (1 + ‖x'‖) := mul_nonneg (abs_nonneg _) (by positivity)
  have hB : 0 ≤ |C| * X.sz x' ^ P := mul_nonneg (abs_nonneg _) (pow_nonneg hS _)
  have hE : 0 ≤ |Cη| * X.sz x' ^ M := mul_nonneg (abs_nonneg _) (pow_nonneg hS _)
  have hRest : 0 ≤ ‖((nI.factorial * X.q.factorial : ℕ) : ℂ)⁻¹‖ *
      (Fintype.card (Equiv.Perm (X.ι ⊕ Fin X.q)) * (nI.factorial * ((|C| * (1 + ‖x'‖)) * W0) ^ nI *
        (Fintype.card X.δ * (|C| * X.sz x' ^ P) * ((|Cη| * X.sz x' ^ M) * W0 ^ X.q)))) :=
    mul_nonneg (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (mul_nonneg hA hW) _))
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hB) (mul_nonneg hE (pow_nonneg hW _)))))
  have hab := absorb X hc (L + nI) hx'
  calc ‖ArtinGaloisProofs.KernelOperatorEquivariance.operatorIntegrand X η s x a v x'‖
      ≤ ‖ArtinGalois.ConeSegmentHomotopy.kc X s x x'‖ * (‖((nI.factorial * X.q.factorial : ℕ) : ℂ)⁻¹‖ *
        (Fintype.card (Equiv.Perm (X.ι ⊕ Fin X.q)) * (nI.factorial * ((|C| * (1 + ‖x'‖)) * W0) ^ nI *
          (Fintype.card X.δ * (|C| * X.sz x' ^ P) * ((|Cη| * X.sz x' ^ M) * W0 ^ X.q))))) :=
        operatorIntegrand_bd X η s x a v x' hA hB hdu' hQ' hη'
    _ ≤ (|C| * (X.detProduct₂ x' ^ s.re * Real.exp (-c * ∑ σ, ∑ i, x' σ i i) * (1 + ‖x'‖) ^ L)) *
        (‖((nI.factorial * X.q.factorial : ℕ) : ℂ)⁻¹‖ *
        (Fintype.card (Equiv.Perm (X.ι ⊕ Fin X.q)) * (nI.factorial * ((|C| * (1 + ‖x'‖)) * W0) ^ nI *
          (Fintype.card X.δ * (|C| * X.sz x' ^ P) * ((|Cη| * X.sz x' ^ M) * W0 ^ X.q))))) :=
        mul_le_mul_of_nonneg_right hkc' hRest
    _ = Kc * (X.detProduct₂ x' ^ s.re * ((1 + ‖x'‖) ^ (L + nI) * Real.exp (-c * ∑ σ, ∑ i, x' σ i i))) *
        X.sz x' ^ (P + M) := by
          rw [hKc]
          clear_value nI W0 Ca Kc
          generalize 1 + ‖x'‖ = t
          ring
    _ ≤ Kc * (X.detProduct₂ x' ^ s.re * (Ca * Real.exp (-(c / 2) * ∑ σ, ∑ i, x' σ i i))) * X.sz x' ^ (P + M) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hab (Real.rpow_nonneg hdp.le _)) hKc0) (pow_nonneg hS _)
    _ = Kc * Ca * (X.sz x' ^ (P + M) * X.detProduct₂ x' ^ s.re * Real.exp (-(c / 2) * ∑ σ, ∑ i, x' σ i i)) := by ring

end ArtinGaloisProofs.KernelIntegralOmega
