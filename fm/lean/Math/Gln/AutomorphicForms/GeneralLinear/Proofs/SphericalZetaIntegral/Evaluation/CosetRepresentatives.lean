import Gln.AutomorphicForms.GeneralLinear.SphericalZetaIntegral.ZetaIntegral
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.LocalEigenvector.ZetaIntegral
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.LocalEigenvector.Main
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.SphericalFunction.Splitting
import Gln.AutomorphicForms.GeneralLinear.Proofs.SphericalZetaIntegral.Evaluation.Convergence
import Gln.AutomorphicForms.GeneralLinear.Proofs.SphericalZetaIntegral.Evaluation.Finiteness

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SphericalZetaEvaluation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SphericalZetaIntegral GeneralLinearForms.Proofs₂.LocalEigenvectorZetaIntegral

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem mem_maximalCompact_iff₇ (hb : AdeleComponentProperties k) (v : Pl k) [ProperSpace (v.adicCompletion k)] (y : GL (Fin (m + 1)) (v.adicCompletion k)) :
    y ∈ KO v (m + 1) ↔ of.symm y.val ∈ (LastRowLevelSet 1 : Set (Mx (m + 1) (v.adicCompletion k))) := by
  have := ultra hb v
  constructor
  · intro h1
    obtain ⟨e1, e2⟩ := GeneralLinearForms.Proofs₂.MaximalCompactMembership₂.valued_entry_le_one_and_det_of_mem_maximalCompact v h1
    exact ⟨bounded_by_one_iff_norm_le_one.2 fun a b => (norm_le_one_iff_valuation_le_one₃ hb v _).2 (e1 a b), (nrm2 hb v _).1 e2⟩
  · rintro ⟨h1, h3⟩
    exact GeneralLinearForms.Proofs₂.MaximalCompactMembership₂.mem_maximalCompact_of_valued_entry_le_one v (fun a b => (norm_le_one_iff_valuation_le_one₃ hb v _).1 (h1.1 a b)) ((nrm2 hb v _).2 h3)

theorem order_eq_iff_norm_eq (hb : AdeleComponentProperties k) (v : Pl k) (t : v.adicCompletion k) (h0 : t ≠ 0) (j : ℕ) : SpinorDefinitions.od t = (j : ℤ) ↔ ‖t‖ = (q v ^ j)⁻¹ := by
  have hv : Valued.v t ≠ 0 := (Valuation.ne_zero_iff _).2 h0
  rw [← zpow_natCast, ← _root_.zpow_neg, ← (hb.nrm v t).2.1 (j : ℤ)]
  unfold SpinorDefinitions.od
  constructor
  · intro h; rw [← WithZero.exp_log hv]; congr 1; omega
  · intro h; rw [h, WithZero.log_exp]; omega

def IntegralCosetsOfOrder (v : Pl k) (m j : ℕ) : Set (GL (Fin (m + 1)) (v.adicCompletion k) ⧸ KO v (m + 1)) :=
  {x | MatrixZetaIntegrals.Inv x.out ∧ SpinorDefinitions.od (GeneralLinearGroup.det x.out).val = j}

theorem det_ne (v : Pl k) (x : GL (Fin (m + 1)) (v.adicCompletion k)) : x.val.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).1 x.isUnit).ne_zero

theorem mem_integralCosetsOfOrder_iff (hb : AdeleComponentProperties k) (v : Pl k) [ProperSpace (v.adicCompletion k)] (j : ℕ) (x : GL (Fin (m + 1)) (v.adicCompletion k) ⧸ KO v (m + 1)) :
    x ∈ IntegralCosetsOfOrder v m j ↔ IsIntegralLastRowNear 1 (of.symm x.out.val) ∧ ‖x.out.val.det‖ = (q v ^ j)⁻¹ := by
  have := ultra hb v
  exact and_congr bounded_by_one_iff_norm_le_one.symm (order_eq_iff_norm_eq hb v _ (det_ne v _) j)

theorem Sfin (hb : AdeleComponentProperties k) (v : Pl k) (hq : 0 < q v) [ProperSpace (v.adicCompletion k)] (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure]
    (hlin : ∀ g : GL (Fin (m + 1)) (v.adicCompletion k), (muM μ (m + 1) (m + 1)).map (fun x => of.symm (g.val * of x)) = ENNReal.ofReal (‖g.val.det‖⁻¹ ^ (m + 1)) • muM μ (m + 1) (m + 1))
    (j : ℕ) : (IntegralCosetsOfOrder v m j).Finite := by
  have := ultra hb v
  refine Set.Finite.of_finite_image (f := Quotient.out) (fin_gen μ hlin (q v ^ j)⁻¹ (by positivity) _ ?_ ?_) Quotient.out_injective.injOn
  · rintro _ ⟨x, hx, rfl⟩; exact (mem_integralCosetsOfOrder_iff hb v j x).1 hx
  · rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩ κ κ' hκ hκ' e
    congr 1
    rw [← QuotientGroup.out_eq' x, ← QuotientGroup.out_eq' y, ← QuotientGroup.mk_mul_of_mem x.out ((mem_maximalCompact_iff₇ hb v κ).2 hκ), e,
      QuotientGroup.mk_mul_of_mem y.out ((mem_maximalCompact_iff₇ hb v κ').2 hκ')]

theorem reps (hb : AdeleComponentProperties k) (v : Pl k) [ProperSpace (v.adicCompletion k)] (j : ℕ) (hS : (IntegralCosetsOfOrder v m j).Finite) (x : GL (Fin (m + 1)) (v.adicCompletion k))
    (h1 : IsIntegralLastRowNear 1 (of.symm x.val)) (h2 : ‖x.val.det‖ = (q v ^ j)⁻¹) :
    ∃! x₀, x₀ ∈ hS.toFinset.image Quotient.out ∧ of.symm (x₀⁻¹ * x).val ∈ (LastRowLevelSet 1 : Set (Mx (m + 1) (v.adicCompletion k))) := by
  have := ultra hb v
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (KO v (m + 1)) x
  have hκ := (mem_maximalCompact_iff₇ hb v _).1 h.2
  refine ⟨(x : _ ⧸ KO v (m + 1)).out, ⟨Finset.mem_image.2 ⟨_, hS.mem_toFinset.2 ((mem_integralCosetsOfOrder_iff hb v j _).2 ?_), rfl⟩, ?_⟩, ?_⟩
  · rw [hh]; exact ⟨PO_matrix_mul h1 hκ.1, (norm_det_mul_of_mem_lastRowLevelSet hκ).trans h2⟩
  · rw [hh, _root_.mul_inv_rev, inv_mul_cancel_right]; exact (mem_maximalCompact_iff₇ hb v _).1 (inv_mem h.2)
  · rintro y ⟨hy, hy2⟩
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hy
    congr 1
    rw [← QuotientGroup.out_eq' z]
    exact QuotientGroup.eq.2 ((mem_maximalCompact_iff₇ hb v _).2 hy2)

end GeneralLinearForms.Proofs₂.SphericalZetaEvaluation
