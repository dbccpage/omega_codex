import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.WhittakerGrowth
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.LocalEigenvector.CosetPermutation
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.Preliminaries.UnitEntryDecomposition
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Matrices.LongWeylElement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.WhittakerLevelInvariance
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.IwahoriForms
open GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂

variable {k : Type} [Field k] [NumberField k] {J : ℕ} {u : Pl k}

theorem disc (hb : St_bas) {ϖ : (u.adicCompletion k)ˣ} (hϖ : Unif u ϖ) {x : u.adicCompletion k} (hx : ‖x‖ < 1) : ‖x‖ ≤ ‖ϖ.val‖ := by
  have hv : Valued.v x ≤ Valued.v ϖ.val := by
    rw [hϖ, ← WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero, ← WithZero.exp_add]
    have : ¬ (‖(1 : u.adicCompletion k)‖ ≤ ‖x‖) := by rw [norm_one]; exact not_le.2 hx
    rw [(((hb k).nrm u 1).2.2 x).1, map_one] at this
    simpa using this
  exact ((((hb k).nrm u x).2.2 ϖ.val).1).2 hv

theorem pi_lt (hb : St_bas) (hq : NumberFieldPlaces.St_q1) {ϖ : (u.adicCompletion k)ˣ} (hϖ : Unif u ϖ) : ‖ϖ.val‖ < 1 := by
  have h := (((hb k).nrm u ϖ.val).2.1 1).1 hϖ
  have := (hq k).1 u
  rw [h, _root_.zpow_neg_one]
  exact inv_lt_one_of_one_lt₀ (by linarith)

theorem mem_iff (hb : St_bas) (a : 𝓞 k) : ‖algebraMap (𝓞 k) (u.adicCompletion k) a‖ < 1 ↔ a ∈ u.asIdeal := by
  rw [← u.valuation_lt_one_iff_mem (K := k), ← u.valuedAdicCompletion_eq_valuation']
  have e : algebraMap (𝓞 k) (u.adicCompletion k) a = ((algebraMap (𝓞 k) k a : k) : u.adicCompletion k) := rfl
  rw [e]
  have h := (((hb k).nrm u 1).2.2 ((algebraMap (𝓞 k) k a : k) : u.adicCompletion k)).1
  rw [norm_one, map_one] at h
  rw [← not_le, h, not_le]

theorem res_ex (hb : St_bas) (hs : St_sa) (z : u.adicCompletion k) (hz : ‖z‖ ≤ 1) :
    ∃ c : 𝓞 k ⧸ u.asIdeal, ‖z - algebraMap (𝓞 k) (u.adicCompletion k) c.out‖ < 1 := by
  set U : Set (Ad k) := {x | IsIntegralAdele₂ x} ∩ {x | ‖pv u x - z‖ < 1} with hU
  have hUo : IsOpen U := (hb k).opn.isOpen.inter (isOpen_lt (((hb k).cont.2.2 u).1.sub continuous_const).norm continuous_const)
  have hm : ev u z ∈ U := by
    refine ⟨fun w => ?_, ?_⟩
    · by_cases hw : w = u
      · subst hw; rw [((hb k).ev w z).2.1]; exact hz
      · rw [((hb k).ev u z).2.2 w hw, norm_zero]; exact zero_le_one
    · show ‖pv u (ev u z) - z‖ < 1
      rw [((hb k).ev u z).2.1, sub_self, norm_zero]; exact one_pos
  obtain ⟨⟨ξ, e⟩, hc⟩ := (hs k).2.2.2.2.1.exists_mem_open hUo ⟨_, hm⟩
  have hp : ∀ w, pv w (algebraMap k (Ad k) ξ + infiniteInclusion e) = pv w (algebraMap k (Ad k) ξ) := fun w => by
    rw [map_add, ((hb k).infiniteEmbeddingComponents e).2 w, add_zero]
  have hI : IsIntegralAdele₂ (algebraMap k (Ad k) ξ) := fun w => by rw [← hp]; exact hc.1 w
  obtain ⟨o, rfl⟩ := ((hb k).alg ξ).2.2.1 hI
  have h1 : ‖pv u (algebraMap k (Ad k) (o : k)) - z‖ < 1 := by rw [← hp]; exact hc.2
  rw [((hb k).alg _).2.1 u] at h1
  refine ⟨Ideal.Quotient.mk _ o, ?_⟩
  have h2 : ‖algebraMap (𝓞 k) (u.adicCompletion k) (o - (Ideal.Quotient.mk u.asIdeal o).out)‖ < 1 := by
    rw [mem_iff hb, ← Ideal.Quotient.eq]
    exact (Quotient.out_eq' _).symm
  have e3 : z - algebraMap (𝓞 k) (u.adicCompletion k) (Ideal.Quotient.mk u.asIdeal o).out =
      -(algebraMap k (u.adicCompletion k) (o : k) - z) + algebraMap (𝓞 k) (u.adicCompletion k) (o - (Ideal.Quotient.mk u.asIdeal o).out) := by
    rw [map_sub]
    have : algebraMap (𝓞 k) (u.adicCompletion k) o = algebraMap k (u.adicCompletion k) (o : k) := rfl
    rw [this]; ring
  rw [e3]
  refine lt_of_le_of_lt ((((hb k).nrm u _).2.2 _).2) (max_lt ?_ h2)
  rw [norm_neg]; exact h1

theorem res_inj (hb : St_bas) {c c' : 𝓞 k ⧸ u.asIdeal}
    (h : ‖algebraMap (𝓞 k) (u.adicCompletion k) c.out - algebraMap (𝓞 k) (u.adicCompletion k) c'.out‖ < 1) : c = c' := by
  rw [← map_sub, mem_iff hb, ← Ideal.Quotient.eq] at h
  have e1 : Ideal.Quotient.mk u.asIdeal c.out = c := Quotient.out_eq' _
  have e2 : Ideal.Quotient.mk u.asIdeal c'.out = c' := Quotient.out_eq' _
  rwa [e1, e2] at h

theorem norm_residueLift_le_one (hb : St_bas) {ι : Type} (c : ι → 𝓞 k ⧸ u.asIdeal) (a : ι) : ‖lf u c a‖ ≤ 1 := by
  unfold lf
  rw [((hb k).nrm u _).1]
  exact (algebraMap (𝓞 k) (u.adicCompletionIntegers k) (c a).out).2

theorem bd_mul_l (hb : St_bas) {n : ℕ} {C : ℝ} (hC : 0 ≤ C) {X Y : Matrix (Fin n) (Fin n) (u.adicCompletion k)} (hX : ∀ a b, ‖X a b‖ ≤ C) (hY : In Y) :
    ∀ a b, ‖(X * Y) a b‖ ≤ C := fun a b => by
  rw [Matrix.mul_apply]
  exact norm_sum_le' hb _ _ hC fun c _ => by
    rw [norm_mul]; exact (mul_le_mul (hX a c) (hY c b) (norm_nonneg _) hC).trans (by rw [mul_one])

theorem bd_mul_r (hb : St_bas) {n : ℕ} {C : ℝ} (hC : 0 ≤ C) {X Y : Matrix (Fin n) (Fin n) (u.adicCompletion k)} (hX : In X) (hY : ∀ a b, ‖Y a b‖ ≤ C) :
    ∀ a b, ‖(X * Y) a b‖ ≤ C := fun a b => by
  rw [Matrix.mul_apply]
  exact norm_sum_le' hb _ _ hC fun c _ => by
    rw [norm_mul]; exact (mul_le_mul (hX a c) (hY c b) (norm_nonneg _) zero_le_one).trans (by rw [one_mul])

theorem bd_vec (hb : St_bas) {n : ℕ} {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) {X : Matrix (Fin n) (Fin n) (u.adicCompletion k)} {x : Fin n → u.adicCompletion k}
    (hX : ∀ a b, ‖X a b‖ ≤ C) (hx : ∀ a, ‖x a‖ ≤ D) : ∀ a, ‖(X *ᵥ x) a‖ ≤ C * D := fun a => by
  show ‖∑ b, X a b * x b‖ ≤ _
  exact norm_sum_le' hb _ _ (mul_nonneg hC hD) fun c _ => by
    rw [norm_mul]; exact mul_le_mul (hX a c) (hx c) (norm_nonneg _) hC

end GeneralLinearForms.Proofs₂.WhittakerLevelInvariance
