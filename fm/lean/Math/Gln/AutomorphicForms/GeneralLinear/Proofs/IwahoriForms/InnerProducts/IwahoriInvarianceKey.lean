import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.LocalField.UltrametricBounds

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriHeckeIdentityKey
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.IwahoriForms GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassAdmissibility GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.Proofs₂.LocalUltrametricBounds (add_lt norm_sum_lt_one_adicCompletion mul_lt)
open GeneralLinearForms.Proofs₂.IwahoriBlockMatrices (vlt)

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

def IwahoriCarrier (v : Pl k) (n : ℕ) : Set (GL (Fin n) (v.adicCompletion k)) := {κ | κ ∈ KO v n ∧ ∀ a b : Fin n, b < a → ‖κ.val a b‖ < 1}

theorem mul_mem_iwahoriCarrier (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) {x y : GL (Fin n) (v.adicCompletion k)} (hx : x ∈ IwahoriCarrier v n) (hy : y ∈ IwahoriCarrier v n) : x * y ∈ IwahoriCarrier v n := by
  refine ⟨mul_mem hx.1 hy.1, fun a b hab => ?_⟩
  rw [Units.val_mul, Matrix.mul_apply]
  refine norm_sum_lt_one_adicCompletion Bs _ _ fun c _ => ?_
  by_cases hc : c < a
  · rw [mul_comm]; exact mul_lt (((C.ko v y).1 hy.1 _ _).1) (hx.2 a c hc)
  · exact mul_lt (((C.ko v x).1 hx.1 _ _).1) (hy.2 c b (lt_of_lt_of_le hab (not_lt.1 hc)))

theorem inv_mem_iwahoriCarrier (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) {x : GL (Fin n) (v.adicCompletion k)} (hx : x ∈ IwahoriCarrier v n) : x⁻¹ ∈ IwahoriCarrier v n := by
  have xb := (C.ko v x).1 hx.1
  have hX : ∀ a b, ‖(x⁻¹).val a b‖ ≤ 1 := fun a b => (xb a b).2
  have e : ∀ a b, (x⁻¹).val a b * x.val b b + ∑ c ∈ Finset.univ.erase b, (x⁻¹).val a c * x.val c b = (1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) a b := fun a b => by
    rw [Finset.add_sum_erase _ (fun c => (x⁻¹).val a c * x.val c b) (Finset.mem_univ b), ← Matrix.mul_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  refine ⟨inv_mem hx.1, fun a b hab => ?_⟩
  revert a
  refine WellFoundedLT.induction (motive := fun b => ∀ a, b < a → ‖(x⁻¹).val a b‖ < 1) b fun b IH a hab => ?_
  have sm : ∀ a, b ≤ a → ‖∑ c ∈ Finset.univ.erase b, (x⁻¹).val a c * x.val c b‖ < 1 := fun a hba => by
    refine norm_sum_lt_one_adicCompletion Bs _ _ fun c hc => ?_
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hc) with h | h
    · rw [mul_comm]; exact mul_lt (xb _ _).1 (IH c h a (lt_of_lt_of_le h hba))
    · exact mul_lt (hX _ _) (hx.2 c b h)
  have hu : ‖x.val b b‖ = 1 := by
    refine le_antisymm (xb _ _).1 (not_lt.1 fun hlt => ?_)
    have h1 := add_lt Bs (mul_lt (hX b b) hlt) (sm b le_rfl)
    rw [e, Matrix.one_apply_eq, norm_one] at h1
    exact lt_irrefl _ h1
  have h2 : (x⁻¹).val a b * x.val b b = -∑ c ∈ Finset.univ.erase b, (x⁻¹).val a c * x.val c b := by
    have := e a b
    rw [Matrix.one_apply_ne hab.ne'] at this
    exact eq_neg_of_add_eq_zero_left this
  have h3 : ‖(x⁻¹).val a b * x.val b b‖ < 1 := by rw [h2, norm_neg]; exact sm a hab.le
  rwa [norm_mul, hu, mul_one] at h3

def IwahoriSubgroup₆ (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (v : Pl k) : Subgroup (GL (Fin n) (v.adicCompletion k)) where
  carrier := IwahoriCarrier v n
  mul_mem' := fun hx hy => mul_mem_iwahoriCarrier Bs C hx hy
  one_mem' := ⟨one_mem _, fun a b hab => by rw [Units.val_one, Matrix.one_apply_ne hab.ne']; simp⟩
  inv_mem' := fun hx => inv_mem_iwahoriCarrier Bs C hx

theorem iwahoriFixed_iff_forall_mem_iwahoriCarrier (Bs : AdeleComponentProperties k) (φ : G k n → ℂ) : IsIwahoriFixed v φ ↔ ∀ x ∈ IwahoriCarrier v n, ∀ g, φ (g * finitePlaceEmbedding v x) = φ g :=
  ⟨fun h x hx g => h x hx.1 (fun a b hab => (vlt Bs _).2 (hx.2 a b hab)) g,
    fun h x hx hx' g => h x ⟨hx, fun a b hab => (vlt Bs _).1 (hx' a b hab)⟩ g⟩

end GeneralLinearForms.Proofs₂.IwahoriHeckeIdentityKey
