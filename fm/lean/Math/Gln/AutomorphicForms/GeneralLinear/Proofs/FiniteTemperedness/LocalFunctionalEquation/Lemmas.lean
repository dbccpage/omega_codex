import Gln.AutomorphicForms.GeneralLinear.Proofs.FiniteTemperedness.LocalFunctionalEquation.CommonLevel
import Gln.AutomorphicForms.GeneralLinear.Proofs.FiniteTemperedness.LocalFunctionalEquation.LaurentCoefficients
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.Admissibility.TranslateFactorisation
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.SatakeParameters.Nonzero
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalIntertwining.CoefficientVanishingCriterion
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalIntertwining.CoefficientLowerBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TemperednessLocalFunctionalEquation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.EisensteinSums GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalIntertwining GeneralLinearForms.AdelicAnalysis

open GeneralLinearForms.Proofs₂.GammaMultiplicativityPair (q_gt small_level_mono_of_norm_le act_single pack)
open GeneralLinearForms.Proofs₂.CuspFormAdmissibility₂ (sat_tr split lev_tr)

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem fourierCoeff_ne_zero_of_isCuspForm [AdeleTopologyProperties k] (h4 : MirabolicExpansion.CoefficientFourierRelation) (hcusp : AdelicAnalysis.St_cusp) {c : k} (hc : c ≠ 0) {φ : G k n → ℂ} (hcf : IsCuspForm φ) : co c 0 φ ≠ 0 := by
  obtain ⟨C, hC⟩ := hcf.bdd
  exact (h4 k n c (BoundedContinuousFunction.ofNormedAddCommGroup φ hcf.cont C hC) hc ((hcusp k n φ).1 hcf)).2
    (fun h => hcf.ne (by have := congrArg (fun F : AdelicBoundedContinuous k n => (F : G k n → ℂ)) h; exact this))

theorem aa [AdeleTopologyProperties k] (hbas : AdelicAnalysis.St_bas) (hcmp : AdelicAnalysis.St_cmp) (h1 : MirabolicExpansion.St_co1) (h4 : MirabolicExpansion.CoefficientFourierRelation) (hcusp : AdelicAnalysis.St_cusp) (hsh : EisensteinSums.St_sh) (hkcj : LocalZetaFunction.CongruenceSubgroupConjugate) (c : k) (S : Finset (Pl k)) (a : Sys k)
    (φ : G k n → ℂ) (hcf : IsCuspForm φ) (M : (Ad k)ˣ) (hMd : IsModulus₂ S M) (hLev : Lev Set.univ M φ) (hSat : ∀ u ∉ S, Sat u φ (a u)) (hUn : IsUnramifiedCharacterOff c (S : Set (Pl k))) :
    ∃ y, AA c S a fun h => φ (h * y) := by
  have hc := hcmp k n
  have hinv : IsInvariantRationalUnipotentFromRow n φ := fun γ g _ => hcf.inv γ g
  obtain ⟨g0, hg0⟩ := Function.ne_iff.1 (fourierCoeff_ne_zero_of_isCuspForm h4 hcusp hUn.1 hcf)
  obtain ⟨C, hC⟩ := hcf.bdd
  obtain ⟨y, x, rfl, hy, hx⟩ := split hc S g0
  have h0 : ∀ u ∉ S, (0 : ℂ) ∉ a u := fun u hu => GeneralLinearForms.Proofs₂.EigenvectorSatakeParameters.sat_ne hcf.ne (hSat u hu)
  obtain ⟨Sh, -, -, -, hfac⟩ := hsh k n c S a (fun _ => 0) hUn (fun u hu => ⟨by simpa using (hSat u hu).1, h0 u hu, by simp⟩)
  have hWy : co c 0 φ y ≠ 0 := by
    intro h
    apply hg0
    rw [hfac 0 φ hcf.cont hinv (fun u hu => by simpa [aZ] using hSat u hu) y x hy hx, h, zero_mul]
    rfl
  refine ⟨y, ⟨0, hcf.cont.comp (continuous_id.mul continuous_const), C, fun g => by simpa using hC (g * y)⟩, fun γ g _ => ?_, fun z => ?_, lev_tr (hbas k) hkcj S M hMd φ hLev y hy,
    fun u hu => ⟨sat_tr hc u y (hy u hu) φ _ (hSat u hu), h0 u hu⟩, ?_⟩
  · show φ (rat γ * g * y) = φ (g * y)
    rw [mul_assoc]; exact hcf.inv γ _
  · obtain ⟨e, he⟩ := hcf.cen z
    exact ⟨e, fun g => by show φ (blockScalarDiagonal n z * g * y) = e * φ (g * y); rw [mul_assoc]; exact he _⟩
  · rw [(h1 k n c).rt 0 φ y 1, one_mul]
    exact hWy

theorem exists_abs_sum_le_of_cn [AdeleTopologyProperties k] (hb : AdelicAnalysis.St_bas) (hm : ReductionTheory.St_mat) (v : Pl k) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) {f : GL (Fin m) (v.adicCompletion k) → ℂ} (h : HasCompactSupportModUnipotent f) :
    ∃ N : ℕ, ∀ l : Fin m → ℤ, ∀ κ ∈ KO v m, f (dg (fun i => ϖ ^ l i) * κ) ≠ 0 → |∑ i, l i| ≤ N := by
  obtain ⟨Ω, hΩ, hf⟩ := h
  have c1 : Continuous fun g : GL (Fin m) (v.adicCompletion k) => ‖g.val.det‖ + ‖g⁻¹.val.det‖ :=
    (Units.continuous_val.matrix_det.norm).add (Units.continuous_coe_inv.matrix_det.norm)
  obtain ⟨B, hB⟩ := (hΩ.image c1).bddAbove
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt B (q_gt v)
  refine ⟨N, fun l κ hκ hne => ?_⟩
  obtain ⟨y, hy, hΩ'⟩ := hf _ hne
  have e := GeneralLinearForms.Proofs₂.VanishingCriterionNormDet.nrm_det hb hm v hϖ l hκ
  generalize dg (fun i => ϖ ^ l i) * κ = g at *
  have d1 : y.val.det = 1 := congrArg Units.val (((hm _ m).z0 y).2.2.2.2.2.2 hy)
  have e1 : ‖(y * g).val.det‖ = q v ^ (-∑ i, l i) := by rw [Units.val_mul, det_mul, d1, one_mul, e]
  have e2 : ‖(y * g)⁻¹.val.det‖ = q v ^ (∑ i, l i) := by
    have : (y * g)⁻¹.val.det * (y * g).val.det = 1 := by rw [← det_mul, Units.inv_mul, det_one]
    rw [eq_inv_of_mul_eq_one_left this, norm_inv, e1, _root_.zpow_neg, inv_inv]
  have := hB ⟨_, hΩ', rfl⟩
  beta_reduce at this
  rw [e1, e2] at this
  have q0 : 0 < q v := by linarith [q_gt v]
  have p1 := zpow_pos q0 (-∑ i, l i)
  have p2 := zpow_pos q0 (∑ i, l i)
  rw [← zpow_natCast] at hN
  have a1 := (zpow_lt_zpow_iff_right₀ (q_gt v)).1 (show q v ^ (-∑ i, l i) < q v ^ (N : ℤ) by linarith)
  have a2 := (zpow_lt_zpow_iff_right₀ (q_gt v)).1 (show q v ^ (∑ i, l i) < q v ^ (N : ℤ) by linarith)
  rw [abs_le]; omega

theorem addChar_eq_one_of_norm_le_one₃ (hb : AdelicAnalysis.St_bas) (hp : AdelicAnalysis.St_psi) (v : Pl k) (x : v.adicCompletion k) (hx : ‖x‖ ≤ 1) : psi (algebraMap k (Ad k) 1 * ev v x) = 1 := by
  rw [map_one, one_mul, (hp k).2.2.2.2 _ fun w => ?_, ((hb k).ev v x).1]
  · simp [ee]
  · by_cases h : w = v
    · subst h; rw [((hb k).ev w x).2.1]; exact hx
    · rw [((hb k).ev v x).2.2 w h]; simp

theorem t3 {v : Pl k} (t t' : v.adicCompletion k) (h : t ≠ 0) (h' : t' ≠ 0) : ∃ s : v.adicCompletion k, s ≠ 0 ∧ ‖s‖ ≤ 1 ∧ ‖s‖ ≤ ‖t‖ ∧ ‖s‖ ≤ ‖t'‖ := by
  rcases le_total ‖t‖ ‖t'‖ with a | a
  · rcases le_total ‖t‖ 1 with b | b
    · exact ⟨t, h, b, le_rfl, a⟩
    · exact ⟨1, one_ne_zero, by simp, by simpa using b, by simpa using b.trans a⟩
  · rcases le_total ‖t'‖ 1 with b | b
    · exact ⟨t', h', b, a, le_rfl⟩
    · exact ⟨1, one_ne_zero, by simp, by simpa using b.trans a, by simpa using b⟩

end GeneralLinearForms.Proofs₂.TemperednessLocalFunctionalEquation
