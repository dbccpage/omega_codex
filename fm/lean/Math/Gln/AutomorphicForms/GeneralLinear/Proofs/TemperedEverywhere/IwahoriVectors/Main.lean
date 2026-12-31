import Gln.AutomorphicForms.GeneralLinear.Proofs.TemperedEverywhere.IwahoriVectors.Eigenvectors
import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.HeckeOperators.OpenStabiliser

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriTypeExponentProof
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.PoincareParseval

open GeneralLinearForms.IwahoriForms GeneralLinearForms.Proofs₂.HeckeOpenStabiliser

theorem main : NumberFieldPlaces.St_q1 → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → IwahoriForms.St_res → ClassAdmissibility.ClassRightTranslate → ClassAdmissibility.ClassInnerProductProperties → LocalZetaFunction.CommutingJointEigenvector → LocalZetaFunction.ClassClosedUnderSpan → IwahoriForms.St_vPt → IwahoriForms.CharacterIwahoriOperatorPreserves → IwahoriForms.CharacterIwahoriOperatorsCommute → TemperedEverywhere.IwahoriTypeHasExponent := by
  intro hq hbas hcmp hr clX ipT hj hclsp hvPt huI1 huI2 k _ _ _ v ϖ ξ f hϖ hC hD hCl hI0
  have B := hbas k
  have C := hcmp k f.n
  obtain ⟨ψ, hψ, hI, c, hU⟩ := eig hj hclsp hvPt huI1 huI2 hϖ hC hCl hI0
  have hq0 : 0 < q v := by have := (hq k).1 v; linarith
  have hs0 := Real.sqrt_pos.mpr hq0
  have hsq : ((√(q v) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  obtain ⟨hcusp, hSame, -⟩ := id hψ
  set d : ℕ → ℂ := fun i => if 0 < i ∧ i ≤ f.n then c i / ((√(q v) : ℝ) : ℂ) ^ (i * (f.n - i)) else 1 with hd
  have hd1 : ∀ j, ‖d j‖ = 1 := by
    intro j
    simp only [hd]
    split_ifs with hj
    · rw [norm_div, nrm B hr clX ipT C hϖ hC hD hψ hI hj.2 (hU j hj.1 hj.2), norm_pow, Complex.norm_real, Real.norm_of_nonneg hs0.le, div_self (pow_ne_zero _ hs0.ne')]
    · exact norm_one
  have hd0 : ∀ j, d j ≠ 0 := fun j => norm_ne_zero_iff.1 (by rw [hd1]; exact one_ne_zero)
  have hd00 : d 0 = 1 := by simp [hd]
  set α : List ℂ := (List.range f.n).map fun j => d (j + 1) / d j with hα
  have htake : ∀ i ≤ f.n, (α.take i).prod = d i := by
    intro i hi
    rw [hα, ← List.map_take, List.take_range, min_eq_left hi, prod_ratio_telescope₃ d hd0, hd00, div_one]
  refine ⟨α, ⟨one_pos, by simp [hα], ?_, ⟨f.n, f.pos, ψ, hcusp⟩, hSame, fun x hx e he hl => hI x hx e he fun a b hab => ((B.nrm v _).2.2 _).1.2 (by rw [hϖ]; exact hl a b hab),
    fun i hi hi' => ⟨stab_open B C v _ ϖ.ne_zero ψ (fixK hC ψ hI), fun x g => ?_, ϖ, hϖ, fun g => ?_⟩⟩, fun z hz => ?_⟩
  · intro h0
    obtain ⟨j, -, hj⟩ := List.mem_map.mp h0
    exact div_ne_zero (hd0 _) (hd0 _) hj
  · have hx : ∀ p, ‖((x p).val : v.adicCompletion k)‖ ≤ 1 := fun p => (B.nrm v _).1.2 (x p).2
    have hb : ∀ a b, ‖(blk fun p => (x p).val : Matrix (Fin f.n) (Fin f.n) (v.adicCompletion k)) a b‖ ≤ 1 := fun a b => by
      simp only [blk, Matrix.of_apply]
      split_ifs
      · exact hx _
      · simp
    have h1 : ∀ a b, ‖(1 : Matrix (Fin f.n) (Fin f.n) (v.adicCompletion k)) a b‖ ≤ 1 := fun a b => by rw [one_apply]; split_ifs <;> simp
    have hk : (uni fun p => (x p).val : GL (Fin f.n) (v.adicCompletion k)) ∈ KO v f.n := by
      refine (C.ko v _).mpr fun a b => ⟨?_, ?_⟩
      · show ‖(1 + blk fun p => (x p).val : Matrix (Fin f.n) (Fin f.n) (v.adicCompletion k)) a b‖ ≤ 1
        rw [Matrix.add_apply]; exact ((B.nrm v _).2.2 _).2.trans (max_le (h1 a b) (hb a b))
      · show ‖(1 - blk fun p => (x p).val : Matrix (Fin f.n) (Fin f.n) (v.adicCompletion k)) a b‖ ≤ 1
        rw [Matrix.sub_apply]; exact norm_sub_le_of_norm_le₂ B (h1 a b) (hb a b)
    refine (hI _ hk (fun _ => 1) (fun a => ?_) (fun a b hab => ?_) g).trans (by simp)
    · show (1 + blk fun p => (x p).val : Matrix (Fin f.n) (Fin f.n) (v.adicCompletion k)) a a = 1
      simp [blk]
    · show ‖(1 + blk fun p => (x p).val : Matrix (Fin f.n) (Fin f.n) (v.adicCompletion k)) a b‖ ≤ _
      rw [Matrix.add_apply, Matrix.one_apply_ne hab.ne']
      simp only [blk, Matrix.of_apply]
      have : b.val < a.val := hab
      rw [dif_neg (by omega)]; simp
  · have h1 := congrFun (hU i hi hi') g
    show IwahoriHeckeOperator₆ v ϖ i ψ g = _
    rw [h1, htake i hi']
    simp only [hd, if_pos (And.intro hi hi'), Pi.smul_apply, smul_eq_mul]
    have hp : ((√(q v) : ℝ) : ℂ) ^ (i * (f.n - i)) ≠ 0 := pow_ne_zero _ hsq
    push_cast
    field_simp
  · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hz
    rw [norm_div, hd1, hd1, div_one]

end GeneralLinearForms.Proofs₂.IwahoriTypeExponentProof
