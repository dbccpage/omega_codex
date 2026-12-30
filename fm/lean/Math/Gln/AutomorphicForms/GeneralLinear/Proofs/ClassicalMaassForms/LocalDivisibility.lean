import Gln.AutomorphicForms.GeneralLinear.ClassicalMaassForms.Adelisation

open NumberField IsDedekindDomain Complex RamanujanSelberg Matrix
open scoped Classical MatrixGroups Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MaassCongruenceSubgroup
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.ClassicalForms GeneralLinearForms.ClassicalMaassForms

variable {n : ℕ}

theorem itg (B : AdeleComponentProperties ℚ) (x : ℚ) :
    (∀ v : Pl ℚ, ‖algebraMap ℚ (v.adicCompletion ℚ) x‖ ≤ 1) ↔ ∃ z : ℤ, (z : ℚ) = x := by
  obtain ⟨-, h2, h3⟩ := B.alg x
  have : IsIntegralAdele₂ (algebraMap ℚ (Ad ℚ) x) ↔ ∀ v : Pl ℚ, ‖algebraMap ℚ (v.adicCompletion ℚ) x‖ ≤ 1 := by
    unfold IsIntegralAdele₂
    exact forall_congr' fun v => by rw [h2 v]
  rw [← this, h3]
  constructor
  · rintro ⟨o, rfl⟩
    refine ⟨Rat.ringOfIntegersEquiv o, ?_⟩
    have := Rat.ringOfIntegersEquiv.symm_apply_apply o
    conv_rhs => rw [← this]
    simp
  · rintro ⟨z, rfl⟩
    exact ⟨(z : 𝓞 ℚ), by simp⟩

theorem localComponent_rational_apply (v : Pl ℚ) (γ : GL (Fin n) ℚ) (a b : Fin n) (B : AdeleComponentProperties ℚ) :
    (gv v (rat γ)).val a b = algebraMap ℚ _ (γ.val a b) ∧ (gv v (rat γ)).inv a b = algebraMap ℚ _ (γ.inv a b) :=
  ⟨(B.alg _).2.1 v, (B.alg _).2.1 v⟩

theorem nN (v : Pl ℚ) (N : ℕ) (hN : N ≠ 0) : 0 < ‖(N : v.adicCompletion ℚ)‖ := by
  rw [norm_pos_iff]
  rw [← map_natCast (algebraMap ℚ (v.adicCompletion ℚ)) N]
  exact (map_ne_zero _).2 (by exact_mod_cast hN)

theorem cong (B : AdeleComponentProperties ℚ) (N : ℕ) (hN : N ≠ 0) (z : ℤ) :
    (∀ v : Pl ℚ, ‖algebraMap ℚ (v.adicCompletion ℚ) (z : ℚ)‖ ≤ ‖(N : v.adicCompletion ℚ)‖) ↔ (N : ℤ) ∣ z := by
  have hQ : (N : ℚ) ≠ 0 := by exact_mod_cast hN
  have : ∀ v : Pl ℚ, (‖algebraMap ℚ (v.adicCompletion ℚ) (z : ℚ)‖ ≤ ‖(N : v.adicCompletion ℚ)‖ ↔
      ‖algebraMap ℚ (v.adicCompletion ℚ) ((z : ℚ) / N)‖ ≤ 1) := fun v => by
    rw [map_div₀, norm_div, map_natCast, div_le_one (nN v N hN)]
  rw [forall_congr' this, itg B]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rw [eq_div_iff hQ] at hc
    have : ((c * N : ℤ) : ℚ) = z := by push_cast; exact hc
    rw [mul_comm]; exact (by exact_mod_cast this : c * (N : ℤ) = z).symm
  · rintro ⟨c, rfl⟩
    exact ⟨c, by push_cast; field_simp⟩

end GeneralLinearForms.Proofs₂.MaassCongruenceSubgroup
