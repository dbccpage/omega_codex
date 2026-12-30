import Gln.AutomorphicForms.GeneralLinear.SphericalVectors.UnramifiedPrincipalSeries
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LaurentExpansion.DeterminantUnit
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.IwahoriEigenvectors.IwahoriSet
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Matrices.LongElementIntegral

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnramifiedSphericalFunctional
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.LocalIntertwining GeneralLinearForms.SphericalVectors GeneralLinearForms.AdelicAnalysis
open GeneralLinearForms.Proofs₂.TorusLaurentExpansion

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem nz (hb : St_bas) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) (m : ℤ) :
    ‖((ϖ ^ m : (v.adicCompletion k)ˣ) : v.adicCompletion k)‖ = (q v : ℝ) ^ (-m) := by
  rw [Units.val_zpow_eq_zpow_val, norm_zpow, nrm_unif hb v hϖ, _root_.inv_zpow, _root_.zpow_neg]

theorem nprod (hb : St_bas) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) (l : Fin n → ℤ) (s : Finset (Fin n)) :
    ‖∏ i ∈ s, ((ϖ ^ l i : (v.adicCompletion k)ˣ) : v.adicCompletion k)‖ = (q v : ℝ) ^ (-∑ i ∈ s, l i) := by
  have hq : (q v : ℝ) ≠ 0 := by have := q_gt v; positivity
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, norm_mul, ih, nz hb hϖ, neg_add, zpow_add₀ hq]

theorem unramifiedCharacter_eq_zpow_of_norm_eq (α : List ℂ) (i : ℕ) (t : (v.adicCompletion k)ˣ) (m : ℤ) (h : ‖t.val‖ = (q v : ℝ) ^ m) : IwahoriForms.chU v α i t = α.getD i 1 ^ (-m) := by
  have hq := q_gt v
  have hl : Real.log (q v) ≠ 0 := (Real.log_pos hq).ne'
  unfold IwahoriForms.chU
  rw [h, Real.log_zpow, show -((m : ℝ) * Real.log (q v)) / Real.log (q v) = ((-m : ℤ) : ℝ) by push_cast; field_simp]
  rw [Complex.ofReal_intCast, Complex.cpow_intCast]

def HalfModulusTorusWeight (v : Pl k) (l : Fin n → ℤ) : ℂ := ∏ i : Fin n, ((((q v : ℝ) ^ (-l i)) ^ (((n : ℝ) - 1) / 2 - i.val) : ℝ) : ℂ)

theorem Wt_zero : HalfModulusTorusWeight v (0 : Fin n → ℤ) = 1 := by simp [HalfModulusTorusWeight]

theorem sph_val (hb : St_bas) (hc : St_cmp) (h1 : IsLaurentInducedFamily v 1 (Sph v (n := n))) (h2 : ∀ β ∈ Tor n, Sph v β 1 = 1)
    {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) {β : Fin n → ℂ} (hβ : β ∈ Tor n) {y x : GL (Fin n) (v.adicCompletion k)} (l : Fin n → ℤ)
    (hy : Uni y) (hx : x ∈ KO v n) : Sph v β (y * dg (fun j => ϖ ^ l j) * x) = (∏ i, β i ^ l i) * HalfModulusTorusWeight v l := by
  have hI := h1.1 β hβ
  rw [hI.1 y _ x hy]
  have e : Sph v β x = 1 := by
    have := hI.2 x (GeneralLinearForms.Proofs₂.LocalZetaIwahoriEigenvector.mem_congruenceSubgroup_one_of_mem_integralGL (hb k) (hc k n) hx) 1
    rw [MonoidHom.id_apply, one_mul] at this
    rw [this, h2 β hβ]
  rw [e, mul_one, HalfModulusTorusWeight, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [unramifiedCharacter_eq_zpow_of_norm_eq _ _ _ (-l i) (nz hb hϖ _), neg_neg, nz hb hϖ, List.getD_eq_getElem _ _ (by simp)]
  simp

theorem det_uni {R : Type} [CommRing R] {y : GL (Fin n) R} (h : Uni y) : y.val.det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (M := y.val) (fun a b hab => by
    have hab' : b < a := hab
    rw [h a b hab'.le, if_neg hab'.ne'])]
  simp [h _ _ le_rfl]

theorem key (hb : St_bas) (hcone : St_cone) {c : k} (hchr : Chr (fun x : v.adicCompletion k => psi (algebraMap k _ c * ev v x)) 1)
    {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) {y y' κ : GL (Fin n) (v.adicCompletion k)} {l : Fin n → ℤ}
    (hy : Uni y) (hy' : Uni y') (hκ : κ ∈ KO v n) (h : wl n * y = y' * dg (fun j => ϖ ^ l j) * κ) :
    ∑ i, l i = 0 ∧ (∀ m : ℕ, ∑ i : Fin n with m ≤ i.val, l i ≤ 0) ∧ (l = 0 → psN v c y = 1) := by
  have hq := q_gt v
  obtain ⟨c1, c2⟩ := hcone k v n y y' κ _ hy hy' hκ h
  refine ⟨?_, fun m => ?_, fun h0 => ?_⟩
  · have e := congrArg (fun g : GL (Fin n) (v.adicCompletion k) => ‖g.val.det‖) h
    simp only [Units.val_mul, det_mul, norm_mul, det_uni hy, det_uni hy', one_mul, mul_one] at e
    have w1 : ‖(wl n : GL (Fin n) (v.adicCompletion k)).val.det‖ = 1 := norm_det_eq_one_of_mem_maximalCompact₆ hb v (GeneralLinearForms.Proofs₂.TriangularSubgroupsLongWeyl.wl_mem_KO v)
    have w2 : ‖κ.val.det‖ = 1 := norm_det_eq_one_of_mem_maximalCompact₆ hb v hκ
    have w3 : (dg (fun j => ϖ ^ l j) : GL (Fin n) (v.adicCompletion k)).val.det = ∏ i, ((ϖ ^ l i : (v.adicCompletion k)ˣ) : v.adicCompletion k) := by
      show (diagonal _).det = _
      rw [det_diagonal]
    rw [w1, w2, w3, nprod hb hϖ, mul_one] at e
    have := zpow_right_injective₀ (by linarith : (0 : ℝ) < q v) hq.ne' (e.symm.trans (zpow_zero _).symm)
    simpa using this
  · have := c1 m
    rw [nprod hb hϖ, one_le_zpow_iff_right₀ hq] at this
    linarith
  · have hi := c2 fun m => by rw [nprod hb hϖ, h0]; simp
    refine hchr.one _ ?_
    unfold sup
    refine norm_sum_le_adicCompletion₂ (hb k) v _ _ zero_le_one fun a _ => norm_sum_le_adicCompletion₂ (hb k) v _ _ zero_le_one fun b _ => ?_
    split_ifs
    · exact hi a b
    · simp

end GeneralLinearForms.Proofs₂.UnramifiedSphericalFunctional
