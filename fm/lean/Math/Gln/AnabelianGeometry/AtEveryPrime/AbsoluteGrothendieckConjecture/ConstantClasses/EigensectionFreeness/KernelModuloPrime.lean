import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.EigensectionFreeness.KernelModuloPrime
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.EigensectionFreeness.Basis
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.EigensectionFreeness.DivisionByPrime
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.EigensectionFreeness.LevelDifferentialEquation


namespace AbsoluteGrothendieck.ConstantClassPlane.Free
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ} (D : PBAtEveryPrime p h)

theorem fr_div_prod_atEveryPrime {n : ℕ} {π : TT D.K (D.ρ n)} (hπ : Prime π) {ι : Type} (s : Finset ι) {q : ι → IteratedPowerSeries D.K}
    (hq : ∀ c, T2 (D.r n) (D.ρ n) (q c)) (hu : ∀ c, ∃ t ∈ TT D.K (D.ρ n), PowerSeries.coeff 1 (q c) * t = 1)
    {g : IteratedPowerSeries D.K} (hg : g ∈ frAAtEveryPrime D n) : ∀ f ∈ frAAtEveryPrime D n, (∏ c ∈ s, q c) * f = PowerSeries.C (π : PowerSeries D.K) * g →
    ∃ f' ∈ frAAtEveryPrime D n, f = PowerSeries.C (π : PowerSeries D.K) * f' := by
  classical
  induction s using Finset.induction_on with
  | empty => intro f _ e; exact ⟨g, hg, by simpa using e⟩
  | insert a s ha ih =>
    intro f hf e
    rw [Finset.prod_insert ha, mul_comm (q a), mul_assoc] at e
    obtain ⟨g', hg', e'⟩ := ih _ (mul_mem (fr_T2_A_atEveryPrime D (hq a)) hf) e
    exact fr_div_A_atEveryPrime D hπ (hq a) (hu a) hf hg' e'

theorem exists_prime_pow_smul_mem_levelSublattice_atEveryPrime (n : ℕ) (a : Fin h → ℤ_[p]) : ∃ k : ℕ, D.InLevelSublattice n ((p : ℤ_[p]) ^ k • a) := by
  have h1 : ‖(p : ℤ_[p])‖ < 1 := by
    rw [PadicInt.norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have h2 := ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) h1).mul_const ‖D.β a‖).const_mul (D.r n)
  rw [zero_mul, mul_zero] at h2
  obtain ⟨k, hk⟩ := (h2.eventually (gt_mem_nhds (expConvergenceRadius_pos₅ (p := p)))).exists
  exact ⟨k, by rw [PBAtEveryPrime.InLevelSublattice, (D.β_smul _ _).1, norm_mul, D.norm_embedding_padicInt, norm_pow]; exact hk⟩

theorem bracket_sub_one_tate_and_coeff_one_unit_atEveryPrime {n : ℕ} {a : Fin h → ℤ_[p]} (ha : D.InLevelSublattice n a) (h0 : a ≠ 0) : T2 (D.r n) (D.ρ n) (D.br a - 1) ∧
    ∃ t ∈ TT D.K (D.ρ n), PowerSeries.coeff 1 (D.br a - 1) * t = 1 := by
  have hr := D.r_pos n
  have hρ := D.ρ_pos n
  obtain ⟨S, hS⟩ := T2_ring (K := D.K) hr hρ
  refine ⟨(hS _).1 (sub_mem ((hS _).2 (D.br_OP_and_ga_eq_one n ha).1.1) (one_mem _)), ?_⟩
  have h1 := (fr_TT_iff hρ _).2 (((T2_slice hr hρ _).1 (D.br_OP_and_ga_eq_one n ((D.Tn_zero_add_neg_act n).2.2.1 a ha)).1.1).1 0)
  have hb : D.β a ≠ 0 := fun e => h0 (D.β_inj (e.trans (fr_β_zero_atEveryPrime D).symm))
  refine ⟨_, mul_mem (fr_C_TT hρ (D.β a)⁻¹) h1, ?_⟩
  simp only [PBAtEveryPrime.br, ex, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_one, (D.β_neg a).2]
  simp only [pow_one, pow_zero, Nat.factorial_one, Nat.factorial_zero, Nat.cast_one, div_one, map_one, one_mul,
    one_ne_zero, if_false, sub_zero]
  rw [mul_mul_mul_comm, ← map_mul, mul_inv_cancel₀ hb, ← expSeries_add₅, add_neg_cancel, expSeries_zero₅, map_one, one_mul]

theorem fr_prime_of_nonunit_atEveryPrime {n : ℕ} {d : TT D.K (D.ρ n)} (hd : ¬ IsUnit d) :
    ∃ π : TT D.K (D.ρ n), Prime π ∧ π ∣ d := by
  have := fr_TT_pid_atEveryPrime D n
  have key : ∀ d : TT D.K (D.ρ n), d ≠ 0 → ¬ IsUnit d → ∃ π : TT D.K (D.ρ n), Prime π ∧ π ∣ d := by
    intro d h0 hd
    obtain ⟨π, h1, h2⟩ := WfDvdMonoid.exists_irreducible_factor hd h0
    exact ⟨π, h1.prime, h2⟩
  by_cases h0 : d = 0
  · obtain ⟨π, h1, -⟩ := key ⟨PowerSeries.X, fr_X_TT (D.ρ_pos n)⟩
      (fun e => PowerSeries.X_ne_zero (congrArg Subtype.val e)) (fun hu => by
        have := (hu.map (TT D.K (D.ρ n)).subtype).map (PowerSeries.constantCoeff (R := D.K))
        simp at this)
    exact ⟨π, h1, h0 ▸ dvd_zero π⟩
  · exact key d h0 hd

end

end AbsoluteGrothendieck.ConstantClassPlane.Free
