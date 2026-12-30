import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.CrossedMapsCoboundaries.MeasureTransport

namespace AbsoluteGrothendieck.ProPTreeDecomposition.CrossedMapsCoboundaries
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section mul
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def measureMul (χ : locallyConstantModP p X) (μ : measureModP p X) : measureModP p X := μ.comp (LinearMap.mulLeft (ZMod p) χ)

theorem measureMul_apply (χ : locallyConstantModP p X) (μ : measureModP p X) (f : locallyConstantModP p X) : measureMul p χ μ f = μ (χ * f) := rfl

theorem measureMul_add (χ : locallyConstantModP p X) (μ ν : measureModP p X) :
    measureMul p χ (μ + ν) = measureMul p χ μ + measureMul p χ ν := rfl

theorem measureMul_sub (χ : locallyConstantModP p X) (μ ν : measureModP p X) :
    measureMul p χ (μ - ν) = measureMul p χ μ - measureMul p χ ν := rfl

theorem measureMul_sum {ι : Type} (s : Finset ι) (χ : ι → locallyConstantModP p X) (μ : measureModP p X) :
    measureMul p (∑ i ∈ s, χ i) μ = ∑ i ∈ s, measureMul p (χ i) μ := by
  ext f
  rw [measureMul_apply, LinearMap.sum_apply, Finset.sum_mul, map_sum]
  rfl

theorem measureTransport_measureMul (η : X ≃ₜ Y) (χ : locallyConstantModP p Y) (μ : measureModP p Y) :
    measureTransport p η (measureMul p χ μ) = measureMul p (homeomorphPullback₂ p η χ) (measureTransport p η μ) := by
  ext f
  rw [measureTransport_apply, measureMul_apply, measureMul_apply, measureTransport_apply]
  congr 1
  ext z
  simp [homeomorphPullback_apply]

variable {G : Type} [Group G] [MulAction G X] [ContinuousConstSMul G X]

theorem measureTranslate_measureMul (g : G) (χ χ' : locallyConstantModP p X) (h : ∀ x, χ' (g • x) = χ x) (μ : measureModP p X) :
    measureSmul p g (measureMul p χ μ) = measureMul p χ' (measureSmul p g μ) := by
  ext f
  rw [measureTranslate_apply, measureMul_apply, measureMul_apply, measureTranslate_apply]
  congr 1
  ext x
  show χ x * f (g • x) = χ' (g • x) * f (g • x)
  rw [h]

theorem measureMul_coboundary (g : G) (χ : locallyConstantModP p X) (h : ∀ x, χ (g • x) = χ x) (m : measureModP p X) :
    measureMul p χ (measureCoboundary p m g) = measureCoboundary p (measureMul p χ m) g := by
  simp only [measureCoboundary]
  rw [measureMul_sub, measureTranslate_measureMul p g χ χ h]

theorem measureTranslate_zero (g : G) : measureSmul p g (0 : measureModP p X) = 0 := rfl

theorem measure_coboundary_mul (m : measureModP p X) (g h : G) :
    measureCoboundary p m (g * h) = measureCoboundary p m g + measureSmul p g (measureCoboundary p m h) := by
  have e : measureSmul p g (m - measureSmul p h m) = measureSmul p g m - measureSmul p g (measureSmul p h m) := rfl
  simp only [measureCoboundary, measureTranslate_mul, e]
  abel

theorem measureTranslate_coboundary (m : measureModP p X) (g w w' : G) (h : w' * g = g * w) :
    measureSmul p g (measureCoboundary p m w) = measureCoboundary p (measureSmul p g m) w' := by
  show measureSmul p g m - measureSmul p g (measureSmul p w m) = measureSmul p g m - measureSmul p w' (measureSmul p g m)
  rw [← measureTranslate_mul, ← measureTranslate_mul, h]

theorem crossedMap_conj_eq_smul_add_coboundary (D : G → measureModP p X) (hD : ∀ g h, D (g * h) = D g + measureSmul p g (D h)) (g w w' : G)
    (h : w' * g = g * w) : D w' = measureSmul p g (D w) + measureCoboundary p (D g) w' := by
  have h1 := hD w' g
  rw [h, hD g w] at h1
  simp only [measureCoboundary]
  rw [eq_sub_of_add_eq h1.symm]
  abel

theorem measureMul_eq_coboundary_of_translate (W : Subgroup G) [W.Normal] (D : G → measureModP p X)
    (hD : ∀ g h, D (g * h) = D g + measureSmul p g (D h)) (χ χ' : locallyConstantModP p X) (g : G)
    (hg : ∀ x, χ' (g • x) = χ x) (hχ : ∀ w ∈ W, ∀ x, χ' (w • x) = χ' x) (m : measureModP p X)
    (hm : ∀ w ∈ W, measureMul p χ (D w) = measureCoboundary p m w) :
    ∀ w ∈ W, measureMul p χ' (D w) = measureCoboundary p (measureSmul p g m + measureMul p χ' (D g)) w := by
  intro w' hw'
  have hw : g⁻¹ * w' * g ∈ W := by
    have := (inferInstance : W.Normal).conj_mem w' hw' g⁻¹
    simpa using this
  have e : w' * g = g * (g⁻¹ * w' * g) := by group
  rw [crossedMap_conj_eq_smul_add_coboundary p D hD g _ w' e, measureMul_add, ← measureTranslate_measureMul p g χ χ' hg, hm _ hw,
    measureTranslate_coboundary p m g _ w' e, measureMul_coboundary p w' χ' (hχ w' hw'), measure_coboundary_add]

theorem crossedMap_invariant_of_vanish_on_normal (W : Subgroup G) [W.Normal] (δ : G → measureModP p X)
    (hδ : ∀ g h, δ (g * h) = δ g + measureSmul p g (δ h)) (h0 : ∀ w ∈ W, δ w = 0) (g w : G) (hw : w ∈ W) :
    measureSmul p w (δ g) = δ g := by
  have hw' : g⁻¹ * w * g ∈ W := by
    have := (inferInstance : W.Normal).conj_mem w hw g⁻¹
    simpa using this
  have e : w * g = g * (g⁻¹ * w * g) := by group
  have h1 := hδ w g
  have h2 := hδ g (g⁻¹ * w * g)
  rw [h0 w hw, zero_add] at h1
  rw [h0 _ hw', measureTranslate_zero, add_zero] at h2
  rw [← h1, e, h2]
end mul

theorem measurePart_eq_mul_indicator {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k : ℕ}
    (c : Fin k → F) (i : Fin k) (μ : measureModP p (procyclicCosetSpace c)) :
    measureOrbitPart p c i μ = measureMul p (edgeOrbitIndicator p c i) μ := rfl
end
end AbsoluteGrothendieck.ProPTreeDecomposition.CrossedMapsCoboundaries
