import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.EulerProductFactorisation.FrobeniusValueStatement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical RestrictedProduct

namespace ArtinAllFieldsLemmas.UniformiserIdeleClass
open ArtinAllFieldsProofs.Z
variable {K : Type} [Field K] [NumberField K]

theorem exists_isUnif (w : FinitePlaceType K) : ∃ y, IsUnif K w y := by
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer K
  have hv : Valued.v (π : w.adicCompletion K) = w.valuation K π :=
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w π
  have hne : (π : w.adicCompletion K) ≠ 0 := fun h => by
    rw [h, map_zero, hπ] at hv; exact WithZero.coe_ne_zero hv.symm
  have hmul : ∀ a b : w.adicCompletion K, a * b = 1 →
      (RestrictedProduct.mulSingle (fun v : FinitePlaceType K => v.adicCompletionIntegers K) w a : FiniteAdeles₆ K) *
        RestrictedProduct.mulSingle (fun v : FinitePlaceType K => v.adicCompletionIntegers K) w b = 1 := by
    intro a b h
    ext v
    rcases eq_or_ne v w with rfl | hne
    · simp [h]
    · simp [RestrictedProduct.mulSingle_eq_of_ne _ _ hne]
  refine ⟨⟨_, _, hmul _ _ (mul_inv_cancel₀ hne), hmul _ _ (inv_mul_cancel₀ hne)⟩, ?_, fun w' hw => ?_⟩
  · show Valued.v (RestrictedProduct.mulSingle (fun v : FinitePlaceType K => v.adicCompletionIntegers K) w _ w) = _
    rw [RestrictedProduct.mulSingle_eq_same, hv, hπ]; rfl
  · exact RestrictedProduct.mulSingle_eq_of_ne _ _ hw

theorem cls_eq (S : Set (FinitePlaceType K)) (w : FinitePlaceType K) (hw : w ∉ S) (y y' : (FiniteAdeles₆ K)ˣ) (h : IsUnif K w y) (h' : IsUnif K w y') :
    cls K S y = cls K S y' := by
  refine QuotientGroup.eq.2 ?_
  refine Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_right (Subgroup.subset_closure ?_))
  intro v
  have hval : (y⁻¹).val v * y.val v = 1 := congrArg (fun z : FiniteAdeles₆ K => z v) y.inv_mul
  rcases eq_or_ne v w with rfl | hne
  · refine ⟨fun hS => absurd hS hw, fun _ => ?_⟩
    show Valued.v ((y⁻¹).val v * y'.val v) = 1
    rw [map_mul, h'.1, ← h.1, ← map_mul, hval, map_one]
  · have h1 : (y⁻¹).val v = 1 := by rwa [h.2 v hne, mul_one] at hval
    have h2 : (y⁻¹ * y').val v = 1 := by
      show (y⁻¹).val v * y'.val v = 1
      rw [h1, h'.2 v hne, mul_one]
    exact ⟨fun _ => h2, fun _ => by rw [h2, map_one]⟩

end ArtinAllFieldsLemmas.UniformiserIdeleClass

open ArtinAllFieldsProofs.Z in
theorem ArtinAllFieldsProofs.Z.B.headFrobSpec_holds : ArtinAllFieldsProofs.Z.B.HeadFrobSpec := by
  unfold ArtinAllFieldsProofs.Z.B.HeadFrobSpec
  intro p _ K _ _ S w hw
  refine ⟨ArtinAllFieldsLemmas.UniformiserIdeleClass.exists_isUnif w, fun χ y hy => ?_⟩
  have hex : ∃ a : ℂ_[p], ∀ y, IsUnif K w y → (χ (cls K S y) : ℂ_[p]) = a :=
    ⟨(χ (cls K S y) : ℂ_[p]), fun y' hy' => by rw [ArtinAllFieldsLemmas.UniformiserIdeleClass.cls_eq S w hw y' y hy' hy]⟩
  exact (Classical.epsilon_spec hex y hy).symm
