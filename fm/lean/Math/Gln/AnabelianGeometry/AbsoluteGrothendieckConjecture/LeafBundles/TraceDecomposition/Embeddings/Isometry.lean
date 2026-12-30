import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.TraceDecomposition.Embeddings.FiniteExtension

namespace AbsoluteGrothendieck.LeafBundles.TraceDecomposition

noncomputable section

variable {Cp : Type} [NontriviallyNormedField Cp] [IsUltrametricDist Cp] [CompleteSpace Cp]

def ringHomPullbackAbsValue {E : Type} [Field E] (g : E →+* Cp) : AbsoluteValue E ℝ where
  toFun y := ‖g y‖
  map_mul' a b := by simp only [map_mul, norm_mul]
  nonneg' _ := norm_nonneg _
  eq_zero' a := by simp only [norm_eq_zero, map_eq_zero]
  add_le' a b := by simp only [map_add]; exact norm_add_le _ _

theorem ringHomPullbackAbsValue_apply {E : Type} [Field E] (g : E →+* Cp) (y : E) :
    ringHomPullbackAbsValue g y = ‖g y‖ := rfl

theorem norm_algHom_eq_of_isClosed (F0 : Subfield Cp) (x0 : Cp) (hx : x0 ∈ F0) (h1 : 1 < ‖x0‖)
    (hcl : IsClosed (F0 : Set Cp)) (E : IntermediateField F0 Cp) [FiniteDimensional F0 E]
    (φ : E →ₐ[F0] Cp) (y : E) : ‖φ y‖ = ‖(y : Cp)‖ := by
  let : NontriviallyNormedField F0 := subfieldNontriviallyNormedField₂ F0 x0 hx h1
  have : CompleteSpace F0 := completeSpace_subfield_of_isClosed F0 hcl
  have : IsUltrametricDist F0 := IsUltrametricDist.subtype _
  have : Algebra.IsAlgebraic F0 E := Algebra.IsAlgebraic.of_finite F0 E
  have h2 := spectralNorm_unique_field_norm_ext (K := F0) (L := E)
    (f := ringHomPullbackAbsValue φ.toRingHom) (fun x => ?_) y
  have h3 := spectralNorm_unique_field_norm_ext (K := F0) (L := E)
    (f := ringHomPullbackAbsValue (algebraMap E Cp)) (fun x => ?_) y
  · rw [ringHomPullbackAbsValue_apply] at h2 h3
    exact h2.trans h3.symm
  · rw [ringHomPullbackAbsValue_apply]; rfl
  · rw [ringHomPullbackAbsValue_apply]
    show ‖φ (algebraMap F0 E x)‖ = ‖(x : Cp)‖
    rw [φ.commutes]; rfl

end

end AbsoluteGrothendieck.LeafBundles.TraceDecomposition
