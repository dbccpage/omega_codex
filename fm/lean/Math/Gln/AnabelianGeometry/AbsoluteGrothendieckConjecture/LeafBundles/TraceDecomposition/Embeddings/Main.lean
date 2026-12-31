import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.TraceDecomposition.Embeddings.Isometry

namespace AbsoluteGrothendieck.LeafBundles.TraceDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift

noncomputable section

variable {Cp : Type} [NontriviallyNormedField Cp] [IsUltrametricDist Cp] [CompleteSpace Cp]
  [IsAlgClosed Cp] [CharZero Cp]

open Classical in
def embeddingExtendZero {F0 F : Subfield Cp} (h : F0 ≤ F) (φ : subfieldAsIntermediateField h →ₐ[F0] Cp) (x : Cp) : Cp :=
  if hx : x ∈ subfieldAsIntermediateField h then φ ⟨x, hx⟩ else 0

def toIntermediateFieldElem {F0 F : Subfield Cp} (h : F0 ≤ F) (c : Cp) (hc : c ∈ F) : subfieldAsIntermediateField h :=
  ⟨c, (mem_subfieldAsIntermediateField h c).2 hc⟩

theorem embeddingExtendZero_coe {F0 F : Subfield Cp} (h : F0 ≤ F) (φ : subfieldAsIntermediateField h →ₐ[F0] Cp)
    (z : subfieldAsIntermediateField h) : embeddingExtendZero h φ z = φ z := by
  unfold embeddingExtendZero
  rw [dif_pos z.2]

theorem embeddingExtendZero_isEmb {F0 F : Subfield Cp} (h : F0 ≤ F) (x0 : Cp) (hx : x0 ∈ F0)
    (h1 : 1 < ‖x0‖) (hcl : IsClosed (F0 : Set Cp)) [FiniteDimensional F0 (subfieldAsIntermediateField h)]
    (φ : subfieldAsIntermediateField h →ₐ[F0] Cp) : isIsometricEmbeddingOver F0 F (embeddingExtendZero h φ) := by
  refine ⟨fun c hc d hd => ⟨?_, ?_⟩, fun c hc => ?_, fun c hc => ?_⟩
  · have := embeddingExtendZero_coe h φ ((toIntermediateFieldElem h c hc) + (toIntermediateFieldElem h d hd))
    rw [map_add] at this
    rw [← embeddingExtendZero_coe h φ (toIntermediateFieldElem h c hc), ← embeddingExtendZero_coe h φ (toIntermediateFieldElem h d hd)] at this
    exact this
  · have := embeddingExtendZero_coe h φ ((toIntermediateFieldElem h c hc) * (toIntermediateFieldElem h d hd))
    rw [map_mul] at this
    rw [← embeddingExtendZero_coe h φ (toIntermediateFieldElem h c hc), ← embeddingExtendZero_coe h φ (toIntermediateFieldElem h d hd)] at this
    exact this
  · have := embeddingExtendZero_coe h φ (algebraMap F0 (subfieldAsIntermediateField h) ⟨c, hc⟩)
    rw [φ.commutes] at this
    exact this
  · have := embeddingExtendZero_coe h φ (toIntermediateFieldElem h c hc)
    change embeddingExtendZero h φ c = φ (toIntermediateFieldElem h c hc) at this
    rw [this, norm_algHom_eq_of_isClosed F0 x0 hx h1 hcl (subfieldAsIntermediateField h) φ]
    rfl

theorem emb_core (F0 F : Subfield Cp) (x0 : Cp) (hx : x0 ∈ F0) (h1 : 1 < ‖x0‖)
    (hcl : IsClosed (F0 : Set Cp)) (h : F0 ≤ F) (hfin : isFinitelySpannedOver F0 F) :
    hasTraceDualEmbeddings F0 F := by
  classical
  have : FiniteDimensional F0 (subfieldAsIntermediateField h) := finiteDimensional_subfieldAsIntermediateField h hfin
  have : CharZero F0 := (algebraMap F0 Cp).charZero
  have : Algebra.IsSeparable F0 (subfieldAsIntermediateField h) := Algebra.IsSeparable.of_integral _ _
  let b := Module.finBasis F0 (subfieldAsIntermediateField h)
  have hB := traceForm_nondegenerate F0 (subfieldAsIntermediateField h)
  let d := (Algebra.traceForm F0 (subfieldAsIntermediateField h)).dualBasis hB b
  have htr : ∀ z : subfieldAsIntermediateField h,
      ((Algebra.trace F0 (subfieldAsIntermediateField h) z : F0) : Cp) = ∑ φ : subfieldAsIntermediateField h →ₐ[F0] Cp, φ z :=
    fun z => by
      have := trace_eq_sum_embeddings (K := F0) (L := subfieldAsIntermediateField h) Cp (x := z)
      convert this using 1
      rfl
  have hsig : ∀ c (hc : c ∈ F) i, ∑ φ : subfieldAsIntermediateField h →ₐ[F0] Cp, embeddingExtendZero h φ (c * (b i : Cp)) =
      ((Algebra.trace F0 (subfieldAsIntermediateField h) ((toIntermediateFieldElem h c hc) * b i) : F0) : Cp) := by
    intro c hc i
    rw [htr]
    refine Finset.sum_congr rfl fun φ _ => ?_
    exact embeddingExtendZero_coe h φ ((toIntermediateFieldElem h c hc) * b i)
  refine ⟨Fin (Module.finrank F0 (subfieldAsIntermediateField h)), subfieldAsIntermediateField h →ₐ[F0] Cp, inferInstance, inferInstance,
    fun i => (d i : Cp), fun i => (b i : Cp), embeddingExtendZero h, fun i => (b i).2,
    fun φ => embeddingExtendZero_isEmb h x0 hx h1 hcl φ, fun c hc => ?_, fun c hc i => ?_⟩
  · have hrepr := d.sum_repr (toIntermediateFieldElem h c hc)
    have hc' := congrArg (fun z : subfieldAsIntermediateField h => (z : Cp)) hrepr
    rw [IntermediateField.coe_sum] at hc'
    refine hc'.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [hsig c hc i, LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply,
      IntermediateField.coe_smul]
    rfl
  · rw [hsig c hc i]
    exact (Algebra.trace F0 (subfieldAsIntermediateField h) ((toIntermediateFieldElem h c hc) * b i)).2

end

end AbsoluteGrothendieck.LeafBundles.TraceDecomposition
