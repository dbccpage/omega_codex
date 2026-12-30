import Gln.AutomorphicForms.GeneralLinear.ClassicalHecke.MaassToAdelicForms

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Topology MatrixGroups

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicExtensionCharacter
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ClassicalForms GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ClassicalMaassForms GeneralLinearForms.ClassicalHecke

theorem main : AdelicAnalysis.St_cmp → ClassicalMaassForms.St_q0 → ClassicalMaassForms.St_y1 → ClassicalHecke.St_cor → ClassicalHecke.St_row → ClassicalHecke.St_k0 := by
  intro _ hq0 _ hcor hrow n N χ τ e φ Φ hn hN hχ hXt κ c hK g
  obtain ⟨hInv, hY, hZ⟩ := hXt
  obtain ⟨q1, -, -, q4, -, q6, -⟩ := hq0 (n + 1) τ e
  obtain ⟨σ, d, hcd, hσ, hσ'⟩ := hcor n N c hn hK.1
  have hQ : ∀ (γ : GL (Fin (n + 1)) ℚ) g, Φ (rat γ * g) = Φ g := fun γ g => hInv γ g (fun a b h => absurd a.2 (by omega))
  have hYR : ∀ g, MemAdelicCongruenceGroup τ {Fin.last n} N g ↔ 0 < (gr τ g).val.det ∧ ∀ v, IsIntegralWithLastRowModN v N (gv v g) 1 := by
    intro g
    simp only [MemAdelicCongruenceGroup, IsIntegralWithLastRowModN, Set.mem_singleton_iff, forall_eq, Int.cast_one, one_smul]
  have step : ∀ (s k y : G ℚ (n + 1)) (a b : ℤ), (∀ v, IsIntegralWithLastRowModN v N (gv v s) a) → (∀ v, IsIntegralWithLastRowModN v N (gv v k) b) → (N : ℤ) ∣ a * b - 1 →
      0 < (gr τ s).val.det → gr τ k = 1 → MemAdelicCongruenceGroup τ {Fin.last n} N y → MemAdelicCongruenceGroup τ {Fin.last n} N (s * y * k) := by
    intro s k y a b hs hk hab hds hk1 hy
    rw [hYR] at hy ⊢
    refine ⟨by rw [map_mul, map_mul, hk1, mul_one, Units.val_mul, Matrix.det_mul]; exact mul_pos hds hy.1, fun v => ?_⟩
    rw [map_mul, map_mul]
    have h1 := ((hrow n N v a 1).1 _ _ (hs v)).1 (hy.2 v)
    have h2 := ((hrow n N v (a * 1) b).1 _ _ h1).1 (hk v)
    have h3 := ((hrow n N v (a * 1 * b) 1).1 _ 1 h2).2 (by simpa only [mul_one] using hab)
    have h4 := ((hrow n N v 1 1).1 _ 1 h3).2 (by simp)
    rwa [inv_inv] at h4
  have hzr : gr τ (specialLinearIntToAdelic σ) = integralToRealGL σ := by rw [q6]; exact SpecialLinearGroup.map_mapGL σ
  have hdet : ∀ σ' : SpecialLinearGroup (Fin (n + 1)) ℤ, (integralToRealGL σ').val.det = 1 := by
    intro σ'
    have := SpecialLinearGroup.det_mapGL (S := ℝ) σ'
    exact congrArg Units.val this
  have hκ1 : gr τ κ = 1 := (q4 κ).2 hK.2.1
  have hσv : ∀ v, IsIntegralWithLastRowModN v N (gv v (specialLinearIntToAdelic σ)) c := fun v => (hrow n N v c d).2 σ hσ
  have hσi : ∀ v, IsIntegralWithLastRowModN v N (gv v (specialLinearIntToAdelic σ)⁻¹) d := fun v => by rw [map_inv]; exact ((hrow n N v c d).1 _ 1 (hσv v)).2 hcd
  have hκi : ∀ v, IsIntegralWithLastRowModN v N (gv v κ⁻¹) d := fun v => by rw [map_inv]; exact ((hrow n N v c d).1 _ 1 (hK.2.2 v).1).2 hcd
  have hχd : χ (((σ⁻¹).val (Fin.last n) (Fin.last n) : ℤ) : ZMod N) = χ ((d : ℤ) : ZMod N) := by
    congr 1
    rw [eq_comm, ZMod.intCast_eq_intCast_iff_dvd_sub]
    have := hσ' (Fin.last n)
    simpa only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] using this
  have hχcd : χ ((c : ℤ) : ZMod N) * χ ((d : ℤ) : ZMod N) = 1 := by
    rw [← map_mul, ← Int.cast_mul]
    have : ((c * d : ℤ) : ZMod N) = ((1 : ℤ) : ZMod N) := by
      rw [eq_comm, ZMod.intCast_eq_intCast_iff_dvd_sub]; exact hcd
    rw [this, Int.cast_one, map_one]
  by_cases h : ∃ γ, MemAdelicCongruenceGroup τ {Fin.last n} N (rat γ * g)
  · obtain ⟨γ, hy⟩ := h
    have hA := step (specialLinearIntToAdelic σ)⁻¹ κ _ d c hσi (fun v => (hK.2.2 v).1) (by rw [mul_comm]; exact hcd)
      (by rw [map_inv, hzr, ← map_inv, hdet]; exact one_pos) hκ1 hy
    have e1 : Φ (g * κ) = Φ ((specialLinearIntToAdelic σ)⁻¹ * (rat γ * g) * κ) := by
      rw [← hQ γ (g * κ), ← hQ (SpecialLinearGroup.mapGL ℚ σ)⁻¹ (rat γ * (g * κ)), map_inv]
      congr 1; group
    rw [e1, hY _ hA, ← hQ γ g, hY _ hy, map_mul, map_mul, hκ1, mul_one, map_inv, hzr, ← map_inv,
      hχ σ⁻¹ (fun b => by
        have := hσ' b.castSucc
        simpa only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne (Fin.castSucc_lt_last b).ne', smul_eq_mul, mul_zero, sub_zero] using this), hχd, ← mul_assoc, hχcd, one_mul]
  · rw [hZ g (fun γ hγ => h ⟨γ, hγ⟩), hZ (g * κ) (fun γ hγ => h ⟨SpecialLinearGroup.mapGL ℚ σ * γ, by
      have hBB := step (specialLinearIntToAdelic σ) κ⁻¹ _ c d hσv hκi hcd (by rw [hzr, hdet]; exact one_pos) (by rw [map_inv, hκ1, inv_one]) hγ
      have e2 : specialLinearIntToAdelic σ * (rat γ * (g * κ)) * κ⁻¹ = rat (SpecialLinearGroup.mapGL ℚ σ * γ) * g := by rw [map_mul]; group
      rwa [e2] at hBB⟩), mul_zero]

end GeneralLinearForms.Proofs₂.AdelicExtensionCharacter
