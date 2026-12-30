import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.Sections.ParabolicEquivariance
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.Unfolding.Main
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.FourierCoefficients.Continuity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SectionWhittakerCoefficient
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.GodementJacquet GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk
open GeneralLinearForms.Proofs₂.SectionParabolicEquivariance (shiftD blockDiag_one₃)
open GeneralLinearForms.Proofs₂.BlockUnfolding (coU co_mulC)

variable {k : Type} [Field k] [NumberField k] {i l : ℕ}

theorem sec_at (hF : BigCellSectionWellDefined) (S : Finset (Pl k)) M b (Φ : G k i → ℂ) (Φ' : G k l → ℂ) (z : ℂ) (hS : SecD S M b Φ Φ') (D : BigCellDecomposition₂ k i l) (hD : D.IsAdaptedToPlaces S) (a₀ : G k i) (d₀ : G k l) :
    sec S M b Φ Φ' z (bl a₀ d₀ * D.el) = exp (((l : ℂ) * lnd (a₀ * D.a) - i * lnd (d₀ * D.d)) / 2 - z * lnd (d₀ * D.d)) * Φ (a₀ * D.a) * Φ' (d₀ * D.d) * rho S M b D.x := by
  obtain ⟨u₁, e⟩ := shiftD D 0 a₀ d₀
  rw [unipotentBlock_zero, one_mul] at e
  rw [e, hF k i l S M b Φ Φ' z hS ⟨u₁, a₀ * D.a, d₀ * D.d, D.x, D.κ⟩ hD]; rfl
theorem sec_off (S : Finset (Pl k)) M b (Φ : G k i → ℂ) (Φ' : G k l → ℂ) (z : ℂ) (g : G k (i + l)) (hg : ¬ ∃ D : BigCellDecomposition₂ k i l, D.IsAdaptedToPlaces S ∧ D.el = g) (a₀ : G k i) (d₀ : G k l) :
    sec S M b Φ Φ' z (bl a₀ d₀ * g) = 0 := by
  unfold sec
  rw [dif_neg]
  rintro ⟨D, hD, e⟩
  obtain ⟨u₁, e1⟩ := shiftD D 0 a₀⁻¹ d₀⁻¹
  refine hg ⟨_, (show BigCellDecomposition₂.IsAdaptedToPlaces S (⟨u₁, a₀⁻¹ * D.a, d₀⁻¹ * D.d, D.x, D.κ⟩ : BigCellDecomposition₂ k i l) from hD), ?_⟩
  rw [← e1, e, unipotentBlock_zero, one_mul, ← mul_assoc, ← GeneralLinearForms.Proofs₂.SectionParabolicEquivariance.blockDiag_mul₄]; simp [blockDiag_one₃]

variable [AdeleTopologyProperties k]

theorem co_cont (hp : St_psi) (ha : St_avg) (c : k) {n : ℕ} (p : ℕ) {F : G k n → ℂ} (hF : Continuous F) : Continuous (co c p F) := by
  have : ∀ j, Continuous (coF c F j) := by
    intro j
    induction j with
    | zero => exact hF
    | succ j ih => exact GeneralLinearForms.Proofs₂.FourierCoefficientContinuity.step_cont' hp ha c _ ih
  exact this _
theorem co_lev (h1 : St_co1) (c : k) {n : ℕ} (p : ℕ) {F : G k n → ℂ} (M : (Ad k)ˣ) (hF : Lev Set.univ M F) : Lev Set.univ M (co c p F) := by
  intro y g hy
  rw [← (h1 k n c).rt p F y g]
  congr 1; funext x; exact hF y x hy
theorem co_zero (c : k) {n : ℕ} : co c 0 (fun _ : G k n => (0 : ℂ)) 1 = 0 := by
  have := co_mulC c (fun _ : G k n => (0 : ℂ)) 0
  simpa using this

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.St_psi → AdelicAnalysis.St_avg → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → MirabolicCoefficientProperties → FourierCoefficientSlowlyIncreasing → BigCellSectionWellDefined → BigCellSectionInvariance → BigCellSectionWhittaker := by
  intro _ _ hl hp ha hm h1 _ _ hF _ k _ _ _ i l c S M b Φ Φ' z hS
  have hS1 : SecD S M b (co c 0 Φ) Φ' := ⟨hS.md, hS.lt, ⟨co_lev h1 c 0 M hS.lev.1, hS.lev.2⟩, ⟨co_cont hp ha c 0 hS.cont.1, hS.cont.2.1, hS.cont.2.2⟩, hS.cpt, hS.pos⟩
  have hS2 : SecD S M b (co c 0 Φ) (co c 0 Φ') := ⟨hS.md, hS.lt, ⟨co_lev h1 c 0 M hS.lev.1, co_lev h1 c 0 M hS.lev.2⟩, ⟨co_cont hp ha c 0 hS.cont.1, co_cont hp ha c 0 hS.cont.2.1, hS.cont.2.2⟩, hS.cpt, hS.pos⟩
  have A : ca c (sec S M b Φ Φ' z) = sec S M b (co c 0 Φ) Φ' z := by
    funext g
    unfold ca
    by_cases hg : ∃ D : BigCellDecomposition₂ k i l, D.IsAdaptedToPlaces S ∧ D.el = g
    · obtain ⟨D, hD, rfl⟩ := hg
      rw [hF k i l S M b _ Φ' z hS1 D hD]
      rw [coU hm c _ (fun a => Φ (a * D.a) * (exp (((l : ℂ) * lnd D.a - i * lnd D.d) / 2 - z * lnd D.d) * Φ' D.d * rho S M b D.x)) (fun a ua => by
        rw [sec_at hF S M b Φ Φ' z hS D hD, logNormDet_mul₄ hl, GeneralLinearForms.Proofs₂.IntegrabilityTorusMajorant.logNormDet_eq_zero_of_unipotent₂ (hl k) (hm _ i) a ua, one_mul, zero_add]; ring), co_mulC, (h1 k i c).rt 0 Φ D.a 1, one_mul]
      unfold BigCellDecomposition₂.vl; ring
    · simp only [sec_off S M b Φ Φ' z g hg]
      rw [co_zero]
      unfold sec; rw [dif_neg hg]
  have B : cd c (sec S M b (co c 0 Φ) Φ' z) = sec S M b (co c 0 Φ) (co c 0 Φ') z := by
    funext g
    unfold cd
    by_cases hg : ∃ D : BigCellDecomposition₂ k i l, D.IsAdaptedToPlaces S ∧ D.el = g
    · obtain ⟨D, hD, rfl⟩ := hg
      rw [hF k i l S M b _ _ z hS2 D hD]
      rw [coU hm c _ (fun d => Φ' (d * D.d) * (exp (((l : ℂ) * lnd D.a - i * lnd D.d) / 2 - z * lnd D.d) * co c 0 Φ D.a * rho S M b D.x)) (fun d ud => by
        rw [sec_at hF S M b _ Φ' z hS1 D hD, logNormDet_mul₄ hl 1, logNormDet_mul₄ hl d, GeneralLinearForms.Proofs₂.IntegrabilityTorusMajorant.logNormDet_eq_zero_of_unipotent₂ (hl k) (hm _ l) d ud, one_mul, zero_add]
        have : lnd (1 : G k i) = 0 := by have := logNormDet_mul₄ hl (1 : G k i) 1; rw [mul_one] at this; linarith
        rw [this, zero_add]; ring), co_mulC, (h1 k l c).rt 0 Φ' D.d 1, one_mul]
      unfold BigCellDecomposition₂.vl; ring
    · simp only [sec_off S M b _ Φ' z g hg]
      rw [co_zero]
      unfold sec; rw [dif_neg hg]
  rw [A, B]

end GeneralLinearForms.Proofs₂.SectionWhittakerCoefficient
