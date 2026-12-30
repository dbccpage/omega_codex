import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneDuality.FormMatrix

namespace AbsoluteGrothendieck.ConstantClassPlane.Dual
open Matrix PowerSeries
noncomputable section
variable {k k' : Type} [Field k] [Field k'] {R : ℕ}

theorem rescale_neg_one_smul (c : k) (f : k⟦X⟧) : rescale (-1 : k) (c • f) = c • rescale (-1 : k) f := by
  ext n
  simp only [coeff_rescale, coeff_smul, smul_eq_mul]
  ring

def seriesMatrixForm (B : Matrix (Fin R) (Fin R) k⟦X⟧) : (Fin R → k⟦X⟧) →ₗ[k] (Fin R → k⟦X⟧) →ₗ[k] k⟦X⟧ :=
  LinearMap.mk₂ k (fun w w' => w ⬝ᵥ (B *ᵥ fun r => rescale (-1 : k) (w' r)))
    (fun a b c => add_dotProduct _ _ _) (fun c a b => smul_dotProduct _ _ _)
    (fun a b c => by
      rw [← dotProduct_add, ← mulVec_add]
      congr 2
      funext r
      exact map_add _ _ _)
    (fun c a b => by
      rw [← dotProduct_smul, ← mulVec_smul]
      congr 2
      funext r
      exact rescale_neg_one_smul c _)

theorem seriesMatrixForm_apply (B : Matrix (Fin R) (Fin R) k⟦X⟧) (w w' : Fin R → k⟦X⟧) :
    seriesMatrixForm B w w' = w ⬝ᵥ (B *ᵥ fun r => rescale (-1 : k) (w' r)) := rfl

theorem seriesMatrixForm_map (φ : k →+* k') (B : Matrix (Fin R) (Fin R) k⟦X⟧) (w w' : Fin R → k⟦X⟧) :
    seriesMatrixForm (B.map (PowerSeries.map φ)) (PowerSeries.map φ ∘ w) (PowerSeries.map φ ∘ w') =
      PowerSeries.map φ (seriesMatrixForm B w w') := by
  rw [seriesMatrixForm_apply, seriesMatrixForm_apply, ← ringHom_comp_dotProduct, ringHom_comp_mulVec₂]
  congr 2
  funext r
  ext n
  simp [coeff_rescale]

theorem exists_sum_basis_smul_map_of_mem_span (φ : k →+* k') : ∃ (I : Type) (b : I → k'),
    (∀ (T : Finset I) (c : I → k), ∑ i ∈ T, b i * φ (c i) = 0 → ∀ i ∈ T, c i = 0) ∧
    ∀ (K : Submodule k (Fin R → k⟦X⟧)),
      ∀ W ∈ Submodule.span k' ((fun v r => PowerSeries.map φ (v r)) '' (K : Set (Fin R → k⟦X⟧))),
      ∃ (T : Finset I) (w : I → Fin R → k⟦X⟧), (∀ i, w i ∈ K) ∧ W = ∑ i ∈ T, b i • (PowerSeries.map φ ∘ w i) := by
  classical
  let _ : Algebra k k' := φ.toAlgebra
  let b := Module.Basis.ofVectorSpace k k'
  refine ⟨_, b, fun T c h => linearIndependent_iff'.1 b.linearIndependent T c ?_, fun K W hW => ?_⟩
  · rw [← h]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  obtain ⟨m, f, x, rfl⟩ := Submodule.mem_span_set'.1 hW
  choose y hy hyx using fun i => (x i).2
  refine ⟨Finset.univ.biUnion fun i => (b.repr (f i)).support, fun j => ∑ i, b.repr (f i) j • y i,
    fun j => K.sum_mem fun i _ => K.smul_mem _ (hy i), ?_⟩
  have e : ∀ i, f i = ∑ j ∈ Finset.univ.biUnion fun i => (b.repr (f i)).support, b j * φ (b.repr (f i) j) := by
    intro i
    conv_lhs => rw [← b.linearCombination_repr (f i), Finsupp.linearCombination_apply]
    rw [Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem (fun i => (b.repr (f i)).support)
      (Finset.mem_univ i)) (fun j a => a • b j) (fun _ _ => zero_smul _ _)]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  funext r
  ext n
  simp only [Finset.sum_apply, Pi.smul_apply, map_sum, coeff_smul, smul_eq_mul, Function.comp_apply, coeff_map,
    map_mul, Finset.mul_sum, ← hyx]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [e i]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _

theorem seriesMatrixForm_baseChange_swap_and_eq_zero (φ : k →+* k') (K : Submodule k (Fin R → k⟦X⟧)) (K' : Submodule k' (Fin R → k'⟦X⟧))
    (hK : K' = Submodule.span k' ((fun v r => PowerSeries.map φ (v r)) '' (K : Set (Fin R → k⟦X⟧))))
    (B : Matrix (Fin R) (Fin R) k⟦X⟧) (h1 : ∀ w ∈ K, (∀ w' ∈ K, seriesMatrixForm B w w' = 0) → w = 0)
    (h2 : ∀ w ∈ K, ∀ w' ∈ K, seriesMatrixForm B w w' = seriesMatrixForm B w' w)
    (h3 : ∀ w ∈ K, ∀ w' ∈ K, (∀ r, constantCoeff (w r) = 0) → (∀ r, constantCoeff (w' r) = 0) → seriesMatrixForm B w w' = 0) :
    ∀ W ∈ K', ((∀ W' ∈ K', seriesMatrixForm (B.map (PowerSeries.map φ)) W W' = 0) → W = 0) ∧
      ∀ W' ∈ K', seriesMatrixForm (B.map (PowerSeries.map φ)) W W' = seriesMatrixForm (B.map (PowerSeries.map φ)) W' W ∧
        ((∀ r, constantCoeff (W r) = 0) → (∀ r, constantCoeff (W' r) = 0) →
          seriesMatrixForm (B.map (PowerSeries.map φ)) W W' = 0) := by
  obtain ⟨I, b, hb, hd⟩ := exists_sum_basis_smul_map_of_mem_span (R := R) φ
  subst hK
  intro W hW
  obtain ⟨T, w, hw, rfl⟩ := hd K W hW
  have hc : ∀ (T : Finset I) (w : I → Fin R → k⟦X⟧),
      (∀ r, constantCoeff ((∑ i ∈ T, b i • (PowerSeries.map φ ∘ w i)) r) = 0) →
      ∀ i ∈ T, ∀ r, constantCoeff (w i r) = 0 := by
    intro T w h i hi r
    refine hb T (fun i => constantCoeff (w i r)) ?_ i hi
    have := h r
    simpa only [← coeff_zero_eq_constantCoeff_apply, Finset.sum_apply, Pi.smul_apply, map_sum, coeff_smul,
      smul_eq_mul, Function.comp_apply, coeff_map] using this
  refine ⟨fun h => Finset.sum_eq_zero fun i hi => ?_, fun W' hW' => ?_⟩
  · have : w i = 0 := by
      refine h1 _ (hw i) fun w' hw' => ?_
      have e := h (PowerSeries.map φ ∘ w') (Submodule.subset_span ⟨w', hw', rfl⟩)
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, seriesMatrixForm_map] at e
      ext n
      refine hb T (fun i => coeff n (seriesMatrixForm B (w i) w')) ?_ i hi
      simpa only [map_sum, coeff_smul, smul_eq_mul, coeff_map, map_zero] using congrArg (coeff n) e
    rw [this]
    funext r
    simp
  obtain ⟨T', w', hw', rfl⟩ := hd K W' hW'
  refine ⟨?_, fun a a' => ?_⟩
  · simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, seriesMatrixForm_map, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [smul_comm, h2 _ (hw i) _ (hw' j)]
  · simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, seriesMatrixForm_map, Finset.smul_sum]
    refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun i hi => ?_
    rw [h3 _ (hw i) _ (hw' j) (hc T w a i hi) (hc T' w' a' j hj), map_zero, smul_zero, smul_zero]

end
end AbsoluteGrothendieck.ConstantClassPlane.Dual
