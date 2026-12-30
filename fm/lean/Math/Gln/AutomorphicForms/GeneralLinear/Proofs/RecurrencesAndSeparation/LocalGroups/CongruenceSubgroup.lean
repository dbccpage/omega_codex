import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.LocalGroups.CongruenceNormality
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.LocalGroups.OpenStabilisers

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_kl GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem norm_add_le_of_le_adicCompletion (Bs : AdeleComponentProperties k) {v : Pl k} (x y : v.adicCompletion k) {c : ℝ} (hx : ‖x‖ ≤ c) (hy : ‖y‖ ≤ c) : ‖x + y‖ ≤ c :=
  (((Bs.nrm v x).2.2 y).2).trans (max_le hx hy)

def KlS (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (v : Pl k) (t : v.adicCompletion k) : Subgroup (GL (Fin n) (v.adicCompletion k)) where
  carrier := PrincipalCongruenceSubgroup₉ v n t
  one_mem' := ⟨one_mem _, fun a b => by simp⟩
  mul_mem' := fun {x y} hx hy => ⟨mul_mem hx.1 hy.1, fun a b => by
    have e : (x * y).val - 1 = (x.val - 1) * y.val + (y.val - 1) := by rw [Units.val_mul]; noncomm_ring
    rw [e, Matrix.add_apply]
    refine norm_add_le_of_le_adicCompletion Bs _ _ ?_ (hy.2 a b)
    rw [Matrix.mul_apply]
    refine norm_sum_le_ultrametric Bs _ _ (norm_nonneg _) fun c _ => ?_
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (((C.ko v y).1 hy.1 c b).1) (norm_nonneg _)).trans (by rw [mul_one]; exact hx.2 a c)⟩
  inv_mem' := fun {x} hx => ⟨inv_mem hx.1, fun a b => by
    have e : (x⁻¹).val - 1 = -(x⁻¹.val * (x.val - 1)) := by rw [mul_sub, Units.inv_mul, mul_one]; abel
    rw [e, Matrix.neg_apply, norm_neg, Matrix.mul_apply]
    refine norm_sum_le_ultrametric Bs _ _ (norm_nonneg _) fun c _ => ?_
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (((C.ko v x).1 hx.1 a c).2) (norm_nonneg _)).trans (by rw [one_mul]; exact hx.2 c b)⟩

theorem mem_congruenceSubgroup_iff₂ (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (v : Pl k) (t : v.adicCompletion k) (x) : x ∈ KlS Bs C v t ↔ x ∈ PrincipalCongruenceSubgroup₉ v n t := Iff.rfl

theorem isOpen_congruenceSubgroup₄ (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (v : Pl k) {t : v.adicCompletion k} (ht : t ≠ 0) : IsOpen (KlS Bs C v t : Set (GL (Fin n) (v.adicCompletion k))) := by
  have o1 : IsOpen {x : v.adicCompletion k | ‖x‖ ≤ 1} := by
    have : {x : v.adicCompletion k | ‖x‖ ≤ 1} = (v.adicCompletionIntegers k : Set (v.adicCompletion k)) := by
      ext x; exact (Bs.nrm v x).1
    rw [this]; exact Valued.isOpen_valuationSubring _
  have o : IsOpen {x : v.adicCompletion k | ‖x‖ ≤ ‖t‖} := by
    have : {x : v.adicCompletion k | ‖x‖ ≤ ‖t‖} = (fun x => x * t⁻¹) ⁻¹' {x | ‖x‖ ≤ 1} := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_preimage, norm_mul, norm_inv]
      rw [← div_eq_mul_inv, div_le_one (norm_pos_iff.2 ht)]
    rw [this]; exact o1.preimage (continuous_id.mul continuous_const)
  have e : (KlS Bs C v t : Set (GL (Fin n) (v.adicCompletion k))) = (KO v n : Set _) ∩ ⋂ a, ⋂ b, {y | ‖(y.val - 1) a b‖ ≤ ‖t‖} := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_iInter, SetLike.mem_coe]
    exact Iff.rfl
  rw [e]
  refine (isOpen_integralGL₇ Bs C v).inter (isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => ?_)
  have c1 : Continuous fun y : GL (Fin n) (v.adicCompletion k) => (y.val - 1) a b := (Units.continuous_val.sub continuous_const).matrix_elem a b
  exact o.preimage c1

theorem congruenceSubgroup_relIndex_ne_zero (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (v : Pl k) {t : v.adicCompletion k} (ht : t ≠ 0) (hK : IsCompact (KO v n : Set (GL (Fin n) (v.adicCompletion k)))) :
    (KlS Bs C v t).relIndex (KO v n) ≠ 0 := by
  have : CompactSpace (KO v n) := isCompact_iff_compactSpace.1 hK
  have o : IsOpen (((KlS Bs C v t).subgroupOf (KO v n) : Subgroup (KO v n)) : Set (KO v n)) := (isOpen_congruenceSubgroup₄ Bs C v ht).preimage continuous_subtype_val
  have := Subgroup.quotient_finite_of_isOpen _ o
  have := Subgroup.finiteIndex_of_finite_quotient (H := (KlS Bs C v t).subgroupOf (KO v n))
  exact this.index_ne_zero

end GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS
