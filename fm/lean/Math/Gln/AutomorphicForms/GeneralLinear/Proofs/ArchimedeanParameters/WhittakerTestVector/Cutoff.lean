import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.RamifiedCutoff
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.TestFunctions.WhittakerCutoff
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.TestFunctions.UnitsLevel
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.TestFunctions.GaugeVectors
import Gln.AutomorphicForms.GeneralLinear.Proofs.SmoothVectors.CongruenceNeighbourhoods

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerTestVectorFinitePart
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.Proofs₂.RankinSelbergWhittakerCutoff (cut_iff cl lastRow_eq_of_pos₂ lastRow_one_apply_eq_ite vec_int lastRow_localComponent)
open GeneralLinearForms.Proofs₂.TestFunctionGauge (norm_localPart_inv_mul_norm near_mono)
open GeneralLinearForms.Proofs₂.NearIdentityTestVectors (near_inv infinite_component_eq_one_of_near_zero)

variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

theorem cl_step (B : AdeleComponentProperties k) (C : AdelicGLComponentProperties k m) (hm : 0 < m) {v : Pl k} (Mt : MatApi (v.adicCompletion k) m) (c μ : v.adicCompletion k) (hcμ : ‖c‖ * ‖μ‖ = 1)
    (a κ : GL (Fin m) (v.adicCompletion k)) (hκ : κ ∈ KO v m) (hκ' : ∀ a b, ‖(κ.val - 1) a b‖ ≤ ‖μ‖) (h : cl v c (lastRow₄ a)) : cl v c (lastRow₄ (a * κ)) := by
  unfold cl at *
  intro i
  have he : ∀ j, lastRow₄ (1 : GL (Fin m) (v.adicCompletion k)) j = if (⟨m - 1, by omega⟩ : Fin m) = j then 1 else 0 := lastRow_one_apply_eq_ite hm
  have e1 : c * (lastRow₄ (a * κ) i - lastRow₄ 1 i) = ((fun j => c * (lastRow₄ a j - lastRow₄ 1 j)) ᵥ* κ.val) i + c * ((κ.val - 1) ⟨m - 1, by omega⟩ i) := by
    rw [Mt.lrow]
    simp only [vecMul, dotProduct, he, mul_sub, sub_mul, Finset.sum_sub_distrib, Matrix.sub_apply, Matrix.one_apply, Finset.mul_sum]
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_assoc]
    ring
  rw [e1]
  refine (((B.nrm v _).2.2 _).2).trans (max_le (vec_int B v _ _ h (fun a b => (((C.ko v κ).1 hκ) a b).1) i) ?_)
  rw [norm_mul, ← hcμ]
  exact mul_le_mul_of_nonneg_left (hκ' _ _) (norm_nonneg _)

theorem cut_lastRow_mul_of_near (B : AdeleComponentProperties k) (C : AdelicGLComponentProperties k m) (Mt : St_mat) (hm : 0 < m) {M' : (Ad k)ˣ} {σ g : G k m} (hσ : Near Set.univ 0 M' σ)
    (h : cut M' (lastRow₄ g)) : cut M' (lastRow₄ (g * σ)) := by
  rw [cut_iff (Mt _ _)] at h ⊢
  intro v
  rw [map_mul]
  exact cl_step B C hm (Mt _ _) _ (pv v M'.val) (norm_localPart_inv_mul_norm M' v) _ _ (hσ.2.2 v).1 (hσ.2.2 v).2 (h v)

theorem cut_near (B : AdeleComponentProperties k) (C : AdelicGLComponentProperties k m) (Mt : St_mat) (hm : 0 < m) {M' : (Ad k)ˣ} {σ g : G k m} (hσ : Near Set.univ 0 M' σ) :
    cut M' (lastRow₄ (g * σ)) ↔ cut M' (lastRow₄ g) :=
  ⟨fun h => by have := cut_lastRow_mul_of_near B C Mt hm (near_inv C hσ) h; rwa [mul_inv_cancel_right] at this, cut_lastRow_mul_of_near B C Mt hm hσ⟩

theorem cut_fin (Mt : St_mat) {M' : (Ad k)ˣ} {g g' : G k m} (h : ∀ v, lastRow₄ (gv v g) = lastRow₄ (gv v g')) : cut M' (lastRow₄ g) ↔ cut M' (lastRow₄ g') := by
  rw [cut_iff (Mt _ _), cut_iff (Mt _ _)]
  exact forall_congr' fun v => by rw [h v]

theorem lastRow_mul_of_unipotent {R : Type} [CommRing R] (Mt : MatApi R m) (hm : 0 < m) (y g : GL (Fin m) R) (hy : Uni y) : lastRow₄ (y * g) = lastRow₄ g := by
  have : lastRow₄ y = lastRow₄ 1 := ((Mt.z0 y).2.2.2.2.2.1 hm).1 (fun a b ha hb => hy a b hb)
  rw [Mt.lrow, this, ← Mt.lrow, one_mul]

section
variable {l : ℕ} {M' : (Ad k)ˣ} {P : (Fin m → Ad k) → Prop}

theorem P_near (B : AdeleComponentProperties k) (C : AdelicGLComponentProperties k m) (Mt : St_mat) (hm : 0 < m) (hP : RankCaseCondition m n l M' (1 : Fin m → (Ad k)ˣ) P) {σ : G k m} (g : G k m) (hσ : Near Set.univ 0 M' σ) :
    P (lastRow₄ (g * σ)) ↔ P (lastRow₄ g) := by
  rcases hP with ⟨-, -, rfl, -⟩ | ⟨-, -, rfl⟩
  · exact cut_near B C Mt hm hσ
  · exact Iff.rfl

theorem P_fin (Mt : St_mat) (hP : RankCaseCondition m n l M' (1 : Fin m → (Ad k)ˣ) P) {g g' : G k m} (h : ∀ v, gv v g = gv v g') : P (lastRow₄ g) ↔ P (lastRow₄ g') := by
  rcases hP with ⟨-, -, rfl, -⟩ | ⟨-, -, rfl⟩
  · exact cut_fin Mt fun v => by rw [h v]
  · exact Iff.rfl

theorem P_one (hP : RankCaseCondition m n l M' (1 : Fin m → (Ad k)ˣ) P) : P (lastRow₄ (1 : G k m)) := by
  rcases hP with ⟨-, -, rfl, -⟩ | ⟨-, -, rfl⟩
  · intro i v; simp
  · trivial
end

end GeneralLinearForms.Proofs₂.WhittakerTestVectorFinitePart
