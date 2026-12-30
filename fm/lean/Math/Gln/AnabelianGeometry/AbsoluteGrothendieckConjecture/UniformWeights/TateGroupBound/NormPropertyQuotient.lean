import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TateGroupBound.Invariants

namespace AbsoluteGrothendieck.UniformWeights.TateGroupBound
open Classical Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {M : Type} [AddCommGroup M] [Module (ZMod p) M]
variable {U : Subgroup G} {x : G} {χ : G → ZMod p}

theorem isOpen_stabilizer_locConstRep (f : locConstFuns p G M) : IsOpen {z : G | locConstRep p G M z f = f} := smooth_locConstRep f

theorem apply_mul_of_mem_stabilizer (f : locConstFuns p G M) (z : G) (hz : z ∈ {z : G | locConstRep p G M z f = f}) (y : G) :
    f.1 (y * z) = f.1 y := by
  have := congrArg (fun F : locConstFuns p G M => F.1 y) hz; exact this

variable (M) in
def indicatorMulEnd (hUo : IsOpen (U : Set G)) : Module.End (ZMod p) (locConstFuns p G M) where
  toFun f := ⟨fun y => if y ∈ U then f.1 y else 0,
    isLocallyConstant_of_mul_right_invariant₂ _ _ ((isOpen_stabilizer_locConstRep f).inter hUo) ⟨by simp, U.one_mem⟩ (fun y w hw => by
      simp only [U.mul_mem_cancel_right hw.2, apply_mul_of_mem_stabilizer f w hw.1 y])⟩
  map_add' f g := Subtype.ext (funext fun y => by
    show (if y ∈ U then f.1 y + g.1 y else 0) = (if y ∈ U then f.1 y else 0) + (if y ∈ U then g.1 y else 0)
    split_ifs <;> simp)
  map_smul' c f := Subtype.ext (funext fun y => by
    show (if y ∈ U then c • f.1 y else 0) = c • (if y ∈ U then f.1 y else 0)
    split_ifs <;> simp)

theorem eE_apply_eq_ite (hUo : IsOpen (U : Set G)) (f : locConstFuns p G M) (y : G) :
    (indicatorMulEnd M hUo f).1 y = if y ∈ U then f.1 y else 0 := rfl

theorem hasE_E (hc : isCharacterWithKernel₂ p U x χ) (hUo : IsOpen (U : Set G)) : IdIsNormOfEndomorphism p U x (locConstRep p G M) := by
  refine ⟨indicatorMulEnd M hUo, fun u hu => ?_, ?_⟩
  · refine LinearMap.ext fun f => Subtype.ext (funext fun y => ?_)
    show (if y ∈ U then f.1 (y * u) else 0) = (if y * u ∈ U then f.1 (y * u) else 0)
    rw [U.mul_mem_cancel_right hu]
  · refine LinearMap.ext fun f => Subtype.ext (funext fun y => ?_)
    rw [LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply]
    show ∑ j ∈ Finset.range p, (if y * x ^ j ∈ U then f.1 (y * x ^ j * (x ^ j)⁻¹) else 0) = f.1 y
    simp only [mul_inv_cancel_right]
    exact sum_ite_mul_pow_mem hc y (f.1 y)

variable (r : Representation (ZMod p) G M)

def pointwiseConjEnd (hUo : IsOpen (U : Set G)) (e : Module.End (ZMod p) M) (he : ∀ u ∈ U, e * r u = r u * e) :
    Module.End (ZMod p) (locConstFuns p G M) where
  toFun f := ⟨fun y => r y (e (r y⁻¹ (f.1 y))),
    isLocallyConstant_of_mul_right_invariant₂ _ _ ((isOpen_stabilizer_locConstRep f).inter hUo) ⟨by simp, U.one_mem⟩ (fun y w hw => by
      simp only [apply_mul_of_mem_stabilizer f w hw.1 y, mul_inv_rev, map_mul, Module.End.mul_apply]
      congr 1
      have := congrArg (fun F : Module.End (ZMod p) M => F (r w⁻¹ (r y⁻¹ (f.1 y)))) (he w hw.2)
      simp only [Module.End.mul_apply] at this
      rw [← this, ← Module.End.mul_apply (r w), ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply])⟩
  map_add' f g := Subtype.ext (funext fun y => by
    show r y (e (r y⁻¹ (f.1 y + g.1 y))) = r y (e (r y⁻¹ (f.1 y))) + r y (e (r y⁻¹ (g.1 y)))
    simp only [map_add])
  map_smul' c f := Subtype.ext (funext fun y => by
    show r y (e (r y⁻¹ (c • f.1 y))) = c • r y (e (r y⁻¹ (f.1 y)))
    simp only [map_smul])

theorem eT_app (hUo : IsOpen (U : Set G)) (e : Module.End (ZMod p) M) (he : ∀ u ∈ U, e * r u = r u * e)
    (f : locConstFuns p G M) (y : G) : (pointwiseConjEnd r hUo e he f).1 y = r y (e (r y⁻¹ (f.1 y))) := rfl

theorem eT_S (hUo : IsOpen (U : Set G)) (e : Module.End (ZMod p) M) (he : ∀ u ∈ U, e * r u = r u * e) :
    orbitFuns r ≤ (orbitFuns r).comap (pointwiseConjEnd r hUo e he) := by
  rintro f ⟨m, hm⟩
  refine ⟨e m, fun y => ?_⟩
  rw [eT_app, hm, ← Module.End.mul_apply (r y⁻¹), ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

theorem hasE_Q (hc : isCharacterWithKernel₂ p U x χ) (hUo : IsOpen (U : Set G)) (h : IdIsNormOfEndomorphism p U x r) :
    IdIsNormOfEndomorphism p U x (locConstQuotientRep r) := by
  obtain ⟨e, he, hs⟩ := h
  refine ⟨Submodule.mapQ _ _ (pointwiseConjEnd r hUo e he) (eT_S r hUo e he), fun u hu => ?_, ?_⟩
  · refine LinearMap.ext fun q => ?_
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    show Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    congr 1
    refine Subtype.ext (funext fun y => ?_)
    show r y (e (r y⁻¹ (f.1 (y * u)))) = r (y * u) (e (r (y * u)⁻¹ (f.1 (y * u))))
    have := congrArg (fun F : Module.End (ZMod p) M => F (r u⁻¹ (r y⁻¹ (f.1 (y * u))))) (he u hu)
    simp only [Module.End.mul_apply] at this
    rw [mul_inv_rev, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, ← this,
      ← Module.End.mul_apply (r u), ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  · refine LinearMap.ext fun q => ?_
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [LinearMap.sum_apply, Module.End.one_apply]
    have : ∀ j ∈ Finset.range p, (locConstQuotientRep r (x ^ j) * Submodule.mapQ _ _ (pointwiseConjEnd r hUo e he) (eT_S r hUo e he) *
        locConstQuotientRep r (x ^ j)⁻¹) (Submodule.Quotient.mk f) =
        Submodule.Quotient.mk (locConstRep p G M (x ^ j) (pointwiseConjEnd r hUo e he (locConstRep p G M (x ^ j)⁻¹ f))) :=
      fun j _ => rfl
    rw [Finset.sum_congr rfl this]
    simp only [← Submodule.mkQ_apply, ← map_sum]
    congr 1
    refine Subtype.ext (funext fun y => ?_)
    rw [Submodule.coe_sum, Finset.sum_apply]
    show ∑ j ∈ Finset.range p, r (y * x ^ j) (e (r (y * x ^ j)⁻¹ (f.1 (y * x ^ j * (x ^ j)⁻¹)))) = f.1 y
    have hv := congrArg (fun F : Module.End (ZMod p) M => F (r y⁻¹ (f.1 y))) hs
    simp only [LinearMap.sum_apply, Module.End.mul_apply, Module.End.one_apply] at hv
    simp only [mul_inv_cancel_right, mul_inv_rev, map_mul, Module.End.mul_apply]
    rw [← map_sum, hv, ← Module.End.mul_apply (r y), ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

end
end AbsoluteGrothendieck.UniformWeights.TateGroupBound
