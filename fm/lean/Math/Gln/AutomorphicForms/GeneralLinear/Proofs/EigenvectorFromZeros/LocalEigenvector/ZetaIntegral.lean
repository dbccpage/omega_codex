import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.LocalGodementJacquetIntegral
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.AdelicBasics
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.MatrixMeasures.LinearChangeOfVariables
import Gln.AutomorphicForms.GeneralLinear.Proofs.IntegralMatrices.MaximalCompactMembership
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalSphericalIntegrals.HaarMeasure.Preservation
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.LocalEigenvector.ZetaIntegralTerm

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalEigenvectorZetaIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem ultra (hb : AdeleComponentProperties k) (v : Pl k) : IsUltrametricDist (v.adicCompletion k) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => ((hb.nrm v x).2.2 y).2

theorem norm_le_one_iff_valuation_le_one₃ (hb : AdeleComponentProperties k) (v : Pl k) (x : v.adicCompletion k) : ‖x‖ ≤ 1 ↔ Valued.v x ≤ 1 :=
  (hb.nrm v x).1.trans (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _)

theorem nrm2 (hb : AdeleComponentProperties k) (v : Pl k) (x : v.adicCompletion k) : Valued.v x = 1 ↔ ‖x‖ = 1 := by
  have := (hb.nrm v x).2.1 0
  simpa using this

theorem K1_iff (hb : AdeleComponentProperties k) (v : Pl k) (M : (Ad k)ˣ) (y : GL (Fin (m + 1)) (v.adicCompletion k)) :
    K1 v M y ↔ of.symm y.val ∈ (LastRowLevelSet ‖pv v M.val‖ : Set (Mx (m + 1) (v.adicCompletion k))) := by
  have e : ∀ b, (y.val - 1) (Fin.last m) b = y.val (Fin.last m) b - if b = Fin.last m then 1 else 0 := by
    intro b; rw [Matrix.sub_apply, Matrix.one_apply]; simp only [eq_comm]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨e1, e2⟩ := GeneralLinearForms.Proofs₂.MaximalCompactMembership₂.valued_entry_le_one_and_det_of_mem_maximalCompact v h1
    exact ⟨⟨fun a b => (norm_le_one_iff_valuation_le_one₃ hb v _).2 (e1 a b), fun b => by have := h2 b; rw [e b] at this; exact this⟩, (nrm2 hb v _).1 e2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨GeneralLinearForms.Proofs₂.MaximalCompactMembership₂.mem_maximalCompact_of_valued_entry_le_one v (fun a b => (norm_le_one_iff_valuation_le_one₃ hb v _).1 (h1 a b)) ((nrm2 hb v _).2 h3), fun b => by rw [e b]; exact h2 b⟩

theorem testFunction_eq_ite_isIntegralLastRowNear (v : Pl k) (M : (Ad k)ˣ) (x : Mx (m + 1) (v.adicCompletion k)) : IntegralLastRowIndicator v M x = if IsIntegralLastRowNear ‖pv v M.val‖ x then 1 else 0 := by
  by_cases h : IsIntegralLastRowNear ‖pv v M.val‖ x
  · rw [if_pos h]; exact if_pos h
  · rw [if_neg h]; exact if_neg h

theorem mem_doubleCoset_iff_isIntegralLastRowNear (v : Pl k) (M : (Ad k)ˣ) (j : ℕ) (x : GL (Fin (m + 1)) (v.adicCompletion k)) :
    x ∈ IntegralLastRowDeterminantSet v M j ↔ IsIntegralLastRowNear ‖pv v M.val‖ (of.symm x.val) ∧ ‖x.val.det‖ = (q v ^ j)⁻¹ := by
  have : IntegralLastRowIndicator v M (fun a b => x.val a b) ≠ 0 ↔ IsIntegralLastRowNear ‖pv v M.val‖ (of.symm x.val) := by
    rw [testFunction_eq_ite_isIntegralLastRowNear]; simp; rfl
  exact and_congr_left fun _ => this

theorem hdet (hb : AdeleComponentProperties k) (v : Pl k) (t : v.adicCompletion k) (h0 : t ≠ 0) (h1 : ‖t‖ ≤ 1) : ∃ j : ℕ, ‖t‖ = (q v ^ j)⁻¹ := by
  have hv : Valued.v t ≠ 0 := (Valuation.ne_zero_iff _).2 h0
  have h2 := (norm_le_one_iff_valuation_le_one₃ hb v t).1 h1
  rw [← WithZero.exp_log hv, ← WithZero.exp_zero, WithZero.exp_le_exp] at h2
  refine ⟨(-WithZero.log (Valued.v t)).toNat, ?_⟩
  have h3 : Valued.v t = WithZero.exp (-(((-WithZero.log (Valued.v t)).toNat : ℕ) : ℤ)) := by
    rw [Int.toNat_of_nonneg (by omega), neg_neg, WithZero.exp_log hv]
  rw [((hb.nrm v t).2.1 _).1 h3, _root_.zpow_neg, zpow_natCast]

theorem main : AdelicBasicFactsHold → GodementJacquet.St_lcF2 → GodementJacquet.ZetaIntegrandIntegrable → St_herm → LocalGodementJacquetCosetSum := by
  intro hk hlc hzi hherm k _ _ m v ϖ M μ _ r α hϖ hM
  have hb := hk.bas k
  have := ultra hb v
  have hq : 2 ≤ q v := (hk.q1 k).1 v
  have : ProperSpace (v.adicCompletion k) := GeneralLinearForms.Proofs₂.SphericalMeasureScaling.proper hb v (by linarith)
  have hL := hlc k v μ inferInstance
  have hlin := ((GeneralLinearForms.GodementJacquet.LocalFieldLinearChange.main _ μ _ _ hL).2 (m + 1 + 1) (m + 1 + 1)).2.2.1
  obtain ⟨hmeas, σ₀, hσ⟩ := hzi _ μ _ _ hL (m + 1 + 1) r
  choose R hR using fun j => hherm k m v ϖ M j hϖ hM
  have hc : 0 < ‖pv v M.val‖ := norm_pos_iff.2 ((M.isUnit.map (pv v)).ne_zero)
  refine ⟨(muM μ (m + 1 + 1) (m + 1 + 1)).real (LastRowLevelSet ‖pv v M.val‖), σ₀ + ((m + 1 + 1 : ℕ) + 1) / 2, vol_pos μ hc, ?_⟩
  rintro f hf ⟨B, hB⟩ hfK hT s hs
  have hint := hint_gen μ ‖pv v M.val‖ r f (hmeas f hf) B hB (s - ((m + 1 + 1 : ℕ) + 1) / 2)
    (hσ _ (by simp at hs ⊢; linarith) _ (Psi_meas _) (Psi_dec _))
  have H := core μ (q v) ‖pv v M.val‖ (by linarith) hc.ne' hlin R
    (fun j x h1 h2 => by
      obtain ⟨x₀, ⟨a1, a2⟩, a3⟩ := (hR j).1 x ((mem_doubleCoset_iff_isIntegralLastRowNear v M j x).2 ⟨h1, h2⟩)
      exact ⟨x₀, ⟨a1, (K1_iff hb v M _).1 a2⟩, fun y hy => a3 y ⟨hy.1, (K1_iff hb v M _).2 hy.2⟩⟩)
    (fun j x₀ h₀ => (mem_doubleCoset_iff_isIntegralLastRowNear v M j x₀).1 ((hR j).2.1 x₀ h₀).1) (hdet hb v) f
    (fun x κ h => hfK x κ ((K1_iff hb v M κ).2 h)) _ hint
  have Z : LocalGodementJacquetZeta μ (MonoidHom.id _) (IntegralLastRowIndicator v M) f s 1 = ∫ x : Mx (m + 1 + 1) (v.adicCompletion k), ex0 f x * (if IsIntegralLastRowNear ‖pv v M.val‖ x then 1 else 0) *
      cexp ((s - ((m + 1 + 1 : ℕ) + 1) / 2) * Real.log ‖(of x).det‖) ∂muM μ (m + 1 + 1) (m + 1 + 1) := by
    unfold LocalGodementJacquetZeta
    simp only [one_mul, MonoidHom.id_apply, testFunction_eq_ite_isIntegralLastRowNear]
    rfl
  rw [Z]
  apply geo
  convert H using 2 with j
  rw [← Finset.mul_sum, ← Finset.sum_mul, hT j (R j) (hR j)]
  exact term (q v) (by linarith) m s α _ _ _ j rfl

end GeneralLinearForms.Proofs₂.LocalEigenvectorZetaIntegral
