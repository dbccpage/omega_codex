import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.LocalZetaIntegral

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_kl
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem norm_sum_le_ultrametric (Bs : AdeleComponentProperties k) {ι : Type} (s : Finset ι) (f : ι → v.adicCompletion k) {c : ℝ} (c0 : 0 ≤ c) (h : ∀ i ∈ s, ‖f i‖ ≤ c) : ‖∑ i ∈ s, f i‖ ≤ c := by
  induction s using Finset.induction_on with
  | empty => simpa using c0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (((Bs.nrm v (f i)).2.2 _).2).trans (max_le (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem kl_normal (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) {t : v.adicCompletion k} {κ κ' : GL (Fin n) (v.adicCompletion k)} (hκ : κ ∈ KO v n) (h : κ' ∈ PrincipalCongruenceSubgroup₉ v n t) :
    κ⁻¹ * κ' * κ ∈ PrincipalCongruenceSubgroup₉ v n t := by
  refine ⟨(KO v n).mul_mem ((KO v n).mul_mem ((KO v n).inv_mem hκ) h.1) hκ, fun a b => ?_⟩
  have e : (κ⁻¹ * κ' * κ).val - 1 = κ⁻¹.val * (κ'.val - 1) * κ.val := by
    simp [Units.val_mul, mul_sub, sub_mul]
  have k1 := (C.ko v κ).1 hκ
  rw [e, Matrix.mul_apply]
  refine norm_sum_le_ultrametric Bs _ _ (norm_nonneg _) fun d _ => ?_
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left (k1 d b).1 (norm_nonneg _)).trans ?_
  rw [mul_one, Matrix.mul_apply]
  refine norm_sum_le_ultrametric Bs _ _ (norm_nonneg _) fun c _ => ?_
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_right (k1 a c).2 (norm_nonneg _)).trans ?_
  rw [one_mul]
  exact h.2 c d

theorem congruence_invariant_translate (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) {t : v.adicCompletion k} {κ : GL (Fin n) (v.adicCompletion k)} (hκ : κ ∈ KO v n)
    {Λ : GL (Fin n) (v.adicCompletion k) → ℂ} (h : HasLevelAlong v (MonoidHom.id _) t Λ) : HasLevelAlong v (MonoidHom.id _) t fun g => Λ (g * κ) := fun κ' hκ' g => by
  have := h _ (kl_normal Bs C hκ hκ') (g * κ)
  simp only [MonoidHom.id_apply] at this ⊢
  rw [← this]
  congr 1
  group

theorem wt_tr {κ : GL (Fin n) (v.adicCompletion k)} {Λ : GL (Fin n) (v.adicCompletion k) → ℂ} (h : IsBoundedWhittakerType v Λ) : IsBoundedWhittakerType v fun g => Λ (g * κ) :=
  ⟨fun y g hy => by show Λ (y * g * κ) = _ * Λ (g * κ); rw [mul_assoc]; exact h.1 y _ hy, h.2.imp fun C hC g => hC _⟩

end GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_kl
