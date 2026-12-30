import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.CongruenceSubgroups
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.AutomorphicModels
import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.WhittakerCutoff

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerFunctionalEquivariance
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem contVal {v : Pl k} : Continuous fun y : GL (Fin n) (v.adicCompletion k) => (y.val : Matrix (Fin n) (Fin n) (v.adicCompletion k)) := Units.continuous_val

theorem continuous_unipotentChar (hbas : AdelicAnalysis.St_bas) (hpsi : AdelicAnalysis.St_psi) (v : Pl k) (c : k) : Continuous (psN (n := n) v c) := by
  unfold psN
  refine (hpsi k).2.2.1.comp (continuous_const.mul (((hbas k).cont.2.2 v).2.comp ?_))
  unfold SymmetricFunctions.sup
  refine continuous_finset_sum _ fun a _ => continuous_finset_sum _ fun b _ => ?_
  split_ifs
  · exact contVal.matrix_elem a b
  · exact continuous_const

theorem evAdd (hbas : AdelicAnalysis.St_bas) (v : Pl k) (x y : v.adicCompletion k) : ev v (x + y) = ev v x + ev v y := by
  have B := hbas k
  refine B.ext _ _ (by rw [map_add, (B.ev v _).1, (B.ev v _).1, (B.ev v _).1, add_zero]) fun w => ?_
  rw [map_add]
  by_cases hw : w = v
  · subst hw; rw [(B.ev w _).2.1, (B.ev w _).2.1, (B.ev w _).2.1]
  · rw [(B.ev v _).2.2 w hw, (B.ev v _).2.2 w hw, (B.ev v _).2.2 w hw, add_zero]

theorem psNmul (hbas : AdelicAnalysis.St_bas) (hpsi : AdelicAnalysis.St_psi) (hmat : ReductionTheory.St_mat) (v : Pl k) (c : k) (y y' : GL (Fin n) (v.adicCompletion k)) (hy : Uni y) (hy' : Uni y') : psN v c (y * y') = psN v c y * psN v c y' := by
  unfold psN
  rw [(hmat _ n).sup 0 y y' hy hy', evAdd hbas, mul_add, (hpsi k).1]

theorem uniInv (hmat : ReductionTheory.St_mat) {R : Type} [CommRing R] (y : GL (Fin n) R) (hy : Uni y) : Uni y⁻¹ :=
  ((hmat R n).z0 _).2.1.2 (((hmat R n).zs 0).2.2 y (((hmat R n).z0 y).2.1.1 hy))

theorem uniOne (hmat : ReductionTheory.St_mat) {R : Type} [CommRing R] : Uni (1 : GL (Fin n) R) := ((hmat R n).z0 1).2.1.2 ((hmat R n).zs 0).1

theorem conj_unipotentChar_inv (hbas : AdelicAnalysis.St_bas) (hpsi : AdelicAnalysis.St_psi) (hmat : ReductionTheory.St_mat) (v : Pl k) (c : k) (y : GL (Fin n) (v.adicCompletion k)) (hy : Uni y) : conj (psN v c y⁻¹) = psN v c y := by
  have h1 : psN v c y * psN v c y⁻¹ = psN (n := n) v c 1 := by rw [← psNmul hbas hpsi hmat v c y y⁻¹ hy (uniInv hmat y hy), mul_inv_cancel]
  have h2 : psN (n := n) v c 1 = 1 := by
    have := psNmul hbas hpsi hmat v c (1 : GL (Fin n) (v.adicCompletion k)) 1 (uniOne hmat) (uniOne hmat)
    rw [mul_one] at this
    have hne : psN (n := n) v c 1 ≠ 0 := by
      intro h0
      have := (hpsi k).2.1 (algebraMap k _ c * ev v (sup 0 (1 : GL (Fin n) (v.adicCompletion k))))
      unfold psN at h0
      rw [h0] at this; simp at this
    exact (mul_right_cancel₀ hne (by rw [one_mul]; exact this)).symm
  have h3 : ‖psN v c y⁻¹‖ = 1 := (hpsi k).2.1 _
  have h4 : psN v c y⁻¹ * conj (psN v c y⁻¹) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h3]; simp
  rw [h2] at h1
  have hne : psN v c y⁻¹ ≠ 0 := by intro h0; rw [h0] at h3; simp at h3
  apply mul_left_cancel₀ hne
  rw [h4, mul_comm, h1]

theorem intN {v : Pl k} (J : Subgroup (GL (Fin n) (v.adicCompletion k))) (ν : Measure (GL (Fin n) (v.adicCompletion k))) (hJ : IsCompact (J : Set (GL (Fin n) (v.adicCompletion k)))) (hν : IsHaarProbabilityOn J ν)
    (f : GL (Fin n) (v.adicCompletion k) → ℂ) (hf : Continuous f) : Integrable f ν := by
  haveI := hν.prob
  obtain ⟨B, hB⟩ := hJ.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable B (hν.ae.mono fun y hy => hB y hy)

end GeneralLinearForms.Proofs₂.WhittakerFunctionalEquivariance
