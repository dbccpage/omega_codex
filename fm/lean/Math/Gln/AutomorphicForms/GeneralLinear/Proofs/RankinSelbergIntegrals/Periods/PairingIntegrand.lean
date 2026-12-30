import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.Periods.LocalDeterminant

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PairingPeriod
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.RankinSelbergIntegrals

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def PairingIntegrand (φ φ' : G k n → ℂ) (χ : (Ad k)ˣ →* ℂ) (v : Pl k) (g h : GL (Fin n) (v.adicCompletion k)) (z : G k n) : ℂ :=
  φ (z * finitePlaceEmbedding v g) * (φ' (z * finitePlaceEmbedding v h) * χ (GeneralLinearGroup.det z))

theorem det_cont : Continuous (GeneralLinearGroup.det : G k n → (Ad k)ˣ) :=
  Units.continuous_iff.2 ⟨Units.continuous_val.matrix_det, Units.continuous_coe_inv.matrix_det⟩

theorem orb_fin (hcos : SymmetricFunctions.St_cos) (v : Pl k) (i : ℕ) (ϖ : (v.adicCompletion k)ˣ) (hϖ : Unif v ϖ) (hi : i ≤ n) :
    (MulAction.orbit (KO v n) ((blockScalarDiagonal i ϖ : GL (Fin n) _) : _ ⧸ KO v n)).Finite := by
  obtain ⟨U, -, hb⟩ := hcos k v n i ϖ hϖ hi
  rw [← hb.image_eq]
  refine Set.Finite.image _ ((Set.finite_univ.prod (Set.finite_iUnion fun I => (U I).finite_toSet)).subset ?_)
  rintro ⟨I, y⟩ ⟨-, hy⟩
  exact ⟨Set.mem_univ _, Set.mem_iUnion.2 ⟨I, hy⟩⟩

variable [AdeleTopologyProperties k]

theorem per_smul (u : ℝ) (c : ℂ) (H : G k n → ℂ) : per u (fun z => c * H z) = c * per u H := by
  unfold per; simp only [mul_assoc]; exact integral_const_mul c _

theorem per_sum (hlnd : Continuous (lnd : G k n → ℝ)) (u : ℝ) {ι : Type} (T : Finset ι) (H : ι → G k n → ℂ)
    (hH : ∀ i ∈ T, IntegrableOn (H i) {g | lnd g ∈ Set.Icc (0 : ℝ) 1} (qm k n n)) :
    per u (fun z => ∑ i ∈ T, H i z) = ∑ i ∈ T, per u (H i) := by
  have hE : Continuous fun g : G k n => exp (u * lnd g * I) :=
    Complex.continuous_exp.comp ((continuous_const.mul (continuous_ofReal.comp hlnd)).mul continuous_const)
  have hE1 : ∀ g : G k n, ‖exp (u * lnd g * I)‖ ≤ 1 := fun g => by
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  unfold per
  simp only [Finset.sum_mul]
  exact integral_finsetSum T fun i hi =>
    Integrable.mul_bdd (c := 1) (hH i hi) hE.aestronglyMeasurable (Eventually.of_forall hE1)

theorem hecke_per (hlnd : Continuous (lnd : G k n → ℝ)) (u : ℝ) {Q : Type} (O : Set Q) (hO : O.Finite)
    (H : Q → G k n → ℂ) (hH : ∀ y, IntegrableOn (H y) {g | lnd g ∈ Set.Icc (0 : ℝ) 1} (qm k n n)) :
    ∑ᶠ y ∈ O, per u (H y) = per u (fun z => ∑ᶠ y ∈ O, H y z) := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hO]
  simp_rw [finsum_mem_eq_finite_toFinset_sum _ hO]
  exact (per_sum hlnd u _ _ fun y _ => hH y).symm

theorem chi_rat {χ : (Ad k)ˣ →* ℂ} (hχ : IsChar χ) (γ : GL (Fin n) k) : χ (GeneralLinearGroup.det (rat γ : G k n)) = 1 := by
  show χ (GeneralLinearGroup.det (GeneralLinearGroup.map (algebraMap k (Ad k)) γ)) = 1
  rw [det_map]; exact hχ.triv _

theorem sl_F (hS : St_sl) (hn : 0 < n) (u : ℝ) (φ φ' : AdelicBoundedContinuous k n) {χ : (Ad k)ˣ →* ℂ} (hφ : IsInvariantRationalUnipotentFromRow n φ) (hφ' : IsInvariantRationalUnipotentFromRow n φ')
    (hχ : IsChar χ) (hz : ∀ y g g', φ (blockScalarDiagonal n (zr k y) * g) * φ' (blockScalarDiagonal n (zr k y) * g') * χ (zr k y ^ n) =
      exp (-(n * u * y) * I) * (φ g * φ' g')) (v : Pl k) (g h : GL (Fin n) (v.adicCompletion k)) :
    IntegrableOn (PairingIntegrand φ φ' χ v g h) {g | lnd g ∈ Set.Icc (0 : ℝ) 1} (qm k n n) ∧
      ∀ y, per u (fun z => PairingIntegrand φ φ' χ v g h (z * y)) = exp (-(u * lnd y) * I) * per u (PairingIntegrand φ φ' χ v g h) := by
  obtain ⟨B0, hB0⟩ := hS k n hn
  have := hB0 u (‖φ‖ * ‖φ'‖) (PairingIntegrand φ φ' χ v g h)
    ((φ.continuous.comp (continuous_mul_const _)).mul ((φ'.continuous.comp (continuous_mul_const _)).mul
      (hχ.cont.comp det_cont))).measurable
    (fun γ z hγ => by
      simp only [PairingIntegrand]
      rw [mul_assoc, hφ γ _ hγ, mul_assoc, hφ' γ _ hγ, map_mul GeneralLinearGroup.det, map_mul χ, chi_rat hχ, one_mul])
    (fun z => by
      simp only [PairingIntegrand, norm_mul, hχ.abs, mul_one]
      exact mul_le_mul (φ.norm_coe_le_norm _) (φ'.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _))
    (fun x z => by
      have e := hz x (z * finitePlaceEmbedding v g) (z * finitePlaceEmbedding v h)
      simp only [PairingIntegrand]
      rw [map_mul GeneralLinearGroup.det, GeneralLinearForms.Proofs₂.TwistsOfForms.det_partialScalar₄ le_rfl, map_mul χ]
      simp only [mul_assoc] at e ⊢
      linear_combination (χ (GeneralLinearGroup.det z)) * e)
  exact ⟨this.2.1, this.2.2.1⟩

end GeneralLinearForms.Proofs₂.PairingPeriod
