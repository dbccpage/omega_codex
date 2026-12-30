import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CoordinateOnTheLine.CanonicalGeneratorsUnit
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ActionOnTower.Forms

namespace AbsoluteGrothendieck.CrossedProductTowers.CoordinateOnTheLine
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers.LN AbsoluteGrothendieck.CrossedProductTowers.GA AbsoluteGrothendieck.CrossedProductTowers.E3
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

theorem zero_mem_weightOneHomomorphisms_top : (fun _ : X.F => (0 : ℂ_[p])) ∈ WeightOneHomomorphisms A ⊤ :=
  ⟨continuousOn_const, fun _ _ _ _ => by simp, ⊤, by rw [Subgroup.coe_top]; exact isOpen_univ,
    fun _ _ _ _ => ⟨Subgroup.mem_top _, by
      show (0 : ℂ_[p]) = _ * _ • (0 : ℂ_[p])
      exact (mul_eq_zero_of_right _ (smul_zero _)).symm⟩⟩

section
variable (hO : DifferentialOfCharacter p) (T : Pre A) [FiniteDimensional (RatFunc (Qb p)) (T.M ⊤)]
include hO

theorem weightOne_and_om_add_algebraMap_mul {w w' : X.F → ℂ_[p]} (hw : w ∈ WeightOneHomomorphisms A ⊤) (hw' : w' ∈ WeightOneHomomorphisms A ⊤) {g g' : T.KK} (hg : T.IsFormOfHomomorphism ⊤ w g)
    (hg' : T.IsFormOfHomomorphism ⊤ w' g') (s : Qb p) :
    (fun v => w v + algebraMap (Qb p) ℂ_[p] s * w' v) ∈ WeightOneHomomorphisms A ⊤ ∧
      T.IsFormOfHomomorphism ⊤ (fun v => w v + algebraMap (Qb p) ℂ_[p] s * w' v) (g + algebraMap (Qb p) T.KK s * g') :=
  (((hO X A T ⊤ isOpen_coe_top_subgroup).1 w hw).2 g hg).2.2.2.1 w' hw' g' hg' s

theorem mem_fixedField_top_of_mem_frm {g : T.KK} (hg : g ∈ T.Frm ⊤) : g ∈ T.M ⊤ := by
  obtain ⟨w, hw, hg⟩ := hg
  obtain ⟨g0, h0, -⟩ := (((hO X A T ⊤ isOpen_coe_top_subgroup).1 w hw).2 g hg).2.1
  rw [← h0]; exact g0.2

theorem zero_mem_frm_top : (0 : T.KK) ∈ T.Frm ⊤ := by
  obtain ⟨g, hg⟩ := ((hO X A T ⊤ isOpen_coe_top_subgroup).1 _ zero_mem_weightOneHomomorphisms_top).1.exists
  have h := weightOne_and_om_add_algebraMap_mul hO T zero_mem_weightOneHomomorphisms_top zero_mem_weightOneHomomorphisms_top hg hg (-1)
  refine ⟨_, h.1, ?_⟩
  have he : g + algebraMap (Qb p) T.KK (-1) * g = 0 := by rw [map_neg, map_one]; ring
  rw [← he]; exact h.2

def weightOneFormSubspace : Submodule (Qb p) (T.M ⊤) where
  carrier := {g | (g : T.KK) ∈ T.Frm ⊤}
  zero_mem' := zero_mem_frm_top hO T
  add_mem' := by
    rintro a b ⟨w, hw, ha⟩ ⟨w', hw', hb⟩
    have h := weightOne_and_om_add_algebraMap_mul hO T hw hw' ha hb 1
    refine ⟨_, h.1, ?_⟩
    have he : ((a + b : T.M ⊤) : T.KK) = a + algebraMap (Qb p) T.KK 1 * b := by
      rw [map_one, one_mul]; rfl
    rw [he]; exact h.2
  smul_mem' := by
    rintro s a ⟨w, hw, ha⟩
    obtain ⟨w0, hw0, h0⟩ := zero_mem_frm_top hO T
    have h := weightOne_and_om_add_algebraMap_mul hO T hw0 hw h0 ha s
    refine ⟨_, h.1, ?_⟩
    have he : ((s • a : T.M ⊤) : T.KK) = 0 + algebraMap (Qb p) T.KK s * a := by
      rw [zero_add, ← Algebra.smul_def]; rfl
    rw [he]; exact h.2

theorem mem_weightOneFormSubspace_iff (g : T.M ⊤) : g ∈ weightOneFormSubspace hO T ↔ (g : T.KK) ∈ T.Frm ⊤ := Iff.rfl

end
end
end AbsoluteGrothendieck.CrossedProductTowers.CoordinateOnTheLine
