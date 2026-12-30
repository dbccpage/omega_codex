import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.DerivationConstants.EmbeddingsAgree
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.DerivationConstants.ChangeOfVariables

noncomputable section
namespace AbsoluteGrothendieck.W80.Ker
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.W72 AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.GaussFieldAbelConverse.Ch AbsoluteGrothendieck.W72.Eta

theorem bounded_embeddings_agree_of_generators {A B : Type} [NormedField A] [NormedField B] (s : Set A) (K L : Subfield A)
    (hK : (K : Set A) = closure (Subfield.closure s : Set A)) (hle : ∀ a ∈ K, a ∈ L) (j1 j2 : L →+* B) (M : ℝ)
    (hM : ∀ a : L, ‖j2 a - j1 a‖ ≤ M * ‖(a : A)‖) (hs : ∀ a : L, (a : A) ∈ s → j2 a = j1 a) (a : L)
    (ha : (a : A) ∈ K) : j2 a = j1 a := by
  classical
  have := bounded_twisted_derivation_eq_zero_of_generators s K hK (fun a => if h : a ∈ L then j2 ⟨a, h⟩ - j1 ⟨a, h⟩ else 0)
    (fun a => if h : a ∈ L then j2 ⟨a, h⟩ else 0) (fun a => if h : a ∈ L then j1 ⟨a, h⟩ else 0) M
    (fun a ha b hb => by
      simp only [dif_pos (hle a ha), dif_pos (hle b hb), dif_pos (hle _ (add_mem ha hb))]
      rw [show (⟨a + b, hle _ (add_mem ha hb)⟩ : L) = ⟨a, hle a ha⟩ + ⟨b, hle b hb⟩ from rfl, map_add, map_add]
      ring)
    (fun a ha b hb => by
      simp only [dif_pos (hle a ha), dif_pos (hle b hb), dif_pos (hle _ (mul_mem ha hb))]
      rw [show (⟨a * b, hle _ (mul_mem ha hb)⟩ : L) = ⟨a, hle a ha⟩ * ⟨b, hle b hb⟩ from rfl, map_mul, map_mul]
      ring)
    (fun a ha h => by
      simp only [dif_pos (hle a ha)]
      exact (map_ne_zero j2).2 fun h' => h (congrArg Subtype.val h'))
    (fun a ha => by simp only [dif_pos (hle a ha)]; exact hM _)
    (by
      simp only [dif_pos L.one_mem]
      rw [show (⟨1, L.one_mem⟩ : L) = 1 from rfl, map_one, map_one, sub_self])
    (fun a ha => by
      by_cases h : a ∈ L
      · simp only [dif_pos h]; exact sub_eq_zero.2 (hs _ ha)
      · simp only [dif_neg h]) a ha
  simp only [dif_pos a.2] at this
  exact sub_eq_zero.1 this

theorem moved_variable_derivation_relation {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC) {D : Fin S.g → CC → CC}
    (hD : isLogDerivations S D) (j : Fin S.g) (y : Fin S.g → CC) (T : Finset (Fin S.g)) (hj : j ∉ T)
    (hy : ∀ m ∈ T, y m ∈ S.FF) (l : Fin S.g) (hl : l ∈ T)
    (h : ∀ m ∈ T, D l (y m) / S.y l = y l * (D j (y m) / S.y j)) :
    D l (S.y j + ∑ m ∈ T, S.y m * y m) / S.y l = y l * (D j (S.y j + ∑ m ∈ T, S.y m * y m) / S.y j) := by
  have hθ : ∀ m, S.y m ∈ S.FF := fun m => coe_FF0_subset_FF S (gaussVariable_mem_FF0 S m)
  have hlj : l ≠ j := fun e => hj (e ▸ hl)
  have e : ∀ k, D k (S.y j + ∑ m ∈ T, S.y m * y m) / S.y k = (if k = j then S.y j else 0) / S.y k +
      (∑ m ∈ T, S.y m * (D k (y m) / S.y k) + (∑ m ∈ T, if k = m then y m * S.y m else 0) / S.y k) := fun k => by
    rw [(hD k).2.1 _ (hθ j) _ (sum_mem fun m hm => mul_mem (hθ m) (hy m hm)),
      isLogDerivations_sum hD k _ _ (fun m hm => mul_mem (hθ m) (hy m hm)), (hD k).2.2.2.2.1, add_div, Finset.sum_div,
      Finset.sum_div, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [isLogDerivations_mul hD k (hθ m) (hy m hm), (hD k).2.2.2.2.1]
    split_ifs <;> ring
  rw [e, e, Finset.sum_ite_eq, Finset.sum_ite_eq, if_neg hlj, if_pos rfl, if_pos hl, if_neg hj,
    Finset.sum_congr rfl fun m hm => by rw [h m hm], mul_div_assoc, div_self (gaussField_variable_ne_zero S l),
    div_self (gaussField_variable_ne_zero S j), mul_add, mul_add, Finset.mul_sum]
  simp only [zero_div, mul_zero, mul_left_comm (y l)]
  ring

end AbsoluteGrothendieck.W80.Ker
end
