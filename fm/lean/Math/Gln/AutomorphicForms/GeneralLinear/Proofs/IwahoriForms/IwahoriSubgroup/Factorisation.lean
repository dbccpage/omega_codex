import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.IwahoriSubgroup.TriangularFactorisation
import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.RationalField
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement
import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.Estimates
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.SeriesConvergence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriFactorisation₃
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.IwahoriForms GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion
open GeneralLinearForms.Proofs₂.TypeSubgroup

theorem norm_diag_entry_eq_one_of_iwahori {K : Type} [NormedField K] [IsUltrametricDist K] {n : ℕ} (κ : GL (Fin n) K) (h1 : IsIntegralMatrix₁₄ κ.val) (h2 : IsIntegralMatrix₁₄ κ.inv)
    (hl : Lw κ.val) (a : Fin n) : ‖κ.val a a‖ = 1 := by
  have hd : ‖κ.val.det‖ = 1 := by
    have e : ‖κ.val.det‖ * ‖κ.inv.det‖ = 1 := by rw [← norm_mul, ← det_mul, κ.val_inv, det_one, norm_one]
    have a1 := det_le _ h1
    have a2 := det_le _ h2
    nlinarith [norm_nonneg κ.val.det, norm_nonneg κ.inv.det]
  by_contra hne
  have hlt : ‖κ.val a a‖ < 1 := lt_of_le_of_ne (h1 a a) hne
  have p := norm_prod_lt_one Finset.univ (fun i => κ.val i i) (fun i _ => h1 i i) a (Finset.mem_univ a) hlt
  have c := det_cg _ h1 hl
  have : ‖κ.val.det‖ < 1 := by
    have e : κ.val.det = (κ.val.det - ∏ i, κ.val i i) + ∏ i, κ.val i i := by ring
    rw [e]; exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt c p)
  rw [hd] at this; exact lt_irrefl _ this

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q3 → SatakeUniqueness.SatakeParametersUnique₂ → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_cusp → AdelicAnalysis.St_char → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef5 → SymmetricFunctions.St_cos → SymmetricFunctions.LocalIwasawaDecomposition₃ → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.ClassClosedUnderSpan → ClassAdmissibility.ClassRightTranslate → ClassAdmissibility.ClassFiniteTranslateCombination → ClassAdmissibility.ClassInnerProductProperties → St_g1 := by
  intro _ _ _ hb hc _ _ _ hm _ _ _ _ _ _ _ _ _ _ _ _ _ k _ _ v n t κ ht hκ hlo
  have : IsUltrametricDist (v.adicCompletion k) :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => (((hb k).nrm v x).2.2 y).2
  have C := hc k n
  have H := hm (v.adicCompletion k) n
  have hk := (C.ko v κ).1 hκ
  have hU : ∀ g h : GL (Fin n) (v.adicCompletion k), Uni g → Uni h → Uni (g * h) := fun g h a b =>
    ((H.z0 _).2.1).2 ((H.zs 0).2.1 g h (((H.z0 _).2.1).1 a) (((H.z0 _).2.1).1 b))
  have I : Inv ‖t‖ n κ.val := ⟨fun a b => (hk a b).1, hlo,
    norm_diag_entry_eq_one_of_iwahori κ (fun a b => (hk a b).1) (fun a b => (hk a b).2) (fun a b hab => lt_of_le_of_lt (hlo a b hab) ht),
    fun a b _ hh => absurd hh (by have := a.2; have := b.2; omega)⟩
  obtain ⟨y, l, d, hy, hl, hd, e⟩ := fac hU (norm_nonneg t) ht n le_rfl _ I
  have hd0 : ∀ i, d i ≠ 0 := fun i => norm_ne_zero_iff.1 (by rw [hd i]; norm_num)
  refine ⟨y, fun i => Units.mk0 (d i) (hd0 i), l, (C.ko v y).2 fun a b => ⟨hy.1 a b, hy.2.1 a b⟩, hy.2.2, hd,
    (C.ko v l).2 fun a b => ⟨hl.1 a b, hl.2.1 a b⟩, hl.2.2.1, hl.2.2.2, Units.ext ?_⟩
  rw [e]
  rfl

end GeneralLinearForms.Proofs₂.IwahoriFactorisation₃
