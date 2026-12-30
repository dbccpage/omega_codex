import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.OrderAtPlace
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.LogarithmicResiduesDlog
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Additivity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Values
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.LogarithmicFormStatements

namespace AbsoluteGrothendieck.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

omit [IsAlgClosed k] in
theorem resF_sum_smul {m : ℕ} (V : Place k F) (β : Fin m → k) (g : Fin m → F) :
    placeResidue V (∑ i, β i • g i) = ∑ i, β i * placeResidue V (g i) := by
  let r : F →ₗ[k] k := { toFun := placeResidue V, map_add' := resF_add_eq V, map_smul' := resF_smul_eq V }
  show r _ = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => resF_smul_eq V _ _

theorem neg_one_le_ordw_sum_smul {m : ℕ} (V : Place k F) (β : Fin m → k) (g : Fin m → F) (hg : ∀ i, -1 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ V (g i)) :
    -1 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ V (∑ i, β i • g i) := by
  obtain ⟨t, ht⟩ := exists_isUnif_thm V
  simp only [FunctionFieldAdelesRiemannRoch.ordw_eq_ord_div_dx_uniformizer V ht] at hg ⊢
  rw [Finset.sum_div]
  rcases FunctionFieldAdelesRiemannRoch.ord_sum_ge V Finset.univ (fun i => β i • g i / dx k F t) (n := -1) (fun i _ => by
    by_cases hb : β i = 0
    · left; simp [hb]
    · right; rw [smul_div_assoc, FunctionFieldAdelesRiemannRoch.ord_smul V hb]; exact hg i) with h | h
  · rw [h, FunctionFieldAdelesRiemannRoch.ord_zero]; norm_num
  · exact h

theorem ordw_nonneg_of_resF_eq_zero (V : Place k F) (f : F) (h1 : -1 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ V f) (h2 : placeResidue V f = 0) : 0 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ V f := by
  by_cases hf : f = 0
  · rw [hf, FunctionFieldAdelesRiemannRoch.ordw_zero_eq_zero]
  obtain ⟨t, ht⟩ := exists_isUnif_thm V
  have hd := dx_ne_zero_of_uniformiser V ht
  have h0 : f / dx k F t ≠ 0 := div_ne_zero hf hd
  rw [FunctionFieldAdelesRiemannRoch.ordw_eq_ord_div_dx_uniformizer V ht] at h1 ⊢
  have ho : FunctionFieldAdelesRiemannRoch.ord V (f / dx k F t * t) = FunctionFieldAdelesRiemannRoch.ord V (f / dx k F t) + 1 := by
    rw [FunctionFieldAdelesRiemannRoch.ord_mul V h0 ht.1, FunctionFieldAdelesRiemannRoch.ord_unif V ht]
  obtain ⟨c, hc⟩ := exists_value_thm V (g := f / dx k F t * t) ((FunctionFieldAdelesRiemannRoch.mem_iff_ord V _).2 (by omega))
  have h3 := resF_mul_dlog_uniformiser V ht hc
  rw [show f / dx k F t * t * dx k F t / t = f by have := ht.1; field_simp, h2] at h3
  rw [← h3, map_zero, sub_zero, FunctionFieldAdelesRiemannRoch.val_lt_one_iff] at hc
  rcases hc with hc | hc
  · exact absurd hc (mul_ne_zero h0 ht.1)
  · omega

end
end AbsoluteGrothendieck.CrossedProductTowers.OM
