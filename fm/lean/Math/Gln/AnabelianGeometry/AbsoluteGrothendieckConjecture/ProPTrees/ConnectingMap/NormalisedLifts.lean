import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.ConnectingMap.EdgeCocycle

namespace AbsoluteGrothendieck.ProPTreeDecomposition.ConnectingMap
open AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ MulAction
noncomputable section

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {R : Type} [CommRing R]
  {k : ℕ} {c : Fin k → F} {V : Type} [TopologicalSpace V] [MulAction F V] [ContinuousConstSMul F V]
  {o t : procyclicCosetSpace c → V}
  (L : LocallyConstant (procyclicCosetSpace c) R → LocallyConstant V R) (v0 : V)

def normalisedLift (φ : F → LocallyConstant (procyclicCosetSpace c) R) (g : F) : LocallyConstant V R :=
  L (φ g) - LocallyConstant.const V (L (φ g) v0)

variable (hL : ∀ h e, L h (t e) - L h (o e) = h e)
  (hker : ∀ f : LocallyConstant V R, (∀ e, f (t e) = f (o e)) → ∃ s, ∀ v, f v = s)
include hL in
theorem psi_jump (φ : F → LocallyConstant (procyclicCosetSpace c) R) (g : F) (e : procyclicCosetSpace c) :
    normalisedLift L v0 φ g (t e) - normalisedLift L v0 φ g (o e) = φ g e := by
  simp only [normalisedLift, LocallyConstant.sub_apply, LocallyConstant.coe_const, Function.const_apply]
  rw [← hL]; ring

theorem psi_v0 (φ : F → LocallyConstant (procyclicCosetSpace c) R) (g : F) : normalisedLift L v0 φ g v0 = 0 := by
  simp only [normalisedLift, LocallyConstant.sub_apply, LocallyConstant.coe_const, Function.const_apply, sub_self]

include hker in
theorem eq_zero_of_jumps_eq_zero_of_apply_eq_zero (A : LocallyConstant V R) (hA : ∀ e, A (t e) - A (o e) = 0) (h0 : A v0 = 0) :
    ∀ v, A v = 0 := by
  obtain ⟨s, hs⟩ := hker A (fun e => sub_eq_zero.mp (hA e))
  intro v
  rw [hs v, ← hs v0, h0]

include hL hker in
theorem normalisedLift_one (φ : F → LocallyConstant (procyclicCosetSpace c) R) (h1 : φ 1 = 0) : normalisedLift L v0 φ 1 = 0 := by
  ext v
  refine eq_zero_of_jumps_eq_zero_of_apply_eq_zero v0 hker _ (fun e => ?_) (psi_v0 L v0 φ 1) v
  rw [psi_jump L v0 hL, h1]; rfl

def cocycleDefectFun (ψ : F → LocallyConstant V R) (g g' : F) : LocallyConstant V R :=
  ψ g + (ψ g').comap ⟨fun v => g⁻¹ • v, continuous_const_smul _⟩ - ψ (g * g')

include hL hker in
theorem psi_cst (heo : ∀ (g : F) e, o (g • e) = g • o e) (het : ∀ (g : F) e, t (g • e) = g • t e)
    (φ : F → LocallyConstant (procyclicCosetSpace c) R)
    (hφ : ∀ g g' e, φ (g * g') e = φ g e + φ g' (g⁻¹ • e)) : DefectConstant₂ (normalisedLift L v0 φ) := by
  intro g g' v w
  obtain ⟨s, hs⟩ := hker (cocycleDefectFun (normalisedLift L v0 φ) g g') (fun e => by
    have h1 := psi_jump L v0 hL φ g e
    have h2 := psi_jump L v0 hL φ g' (g⁻¹ • e)
    have h3 := psi_jump L v0 hL φ (g * g') e
    rw [heo, het] at h2
    simp only [cocycleDefectFun, LocallyConstant.sub_apply, LocallyConstant.add_apply,
      LocallyConstant.coe_comap_apply, ContinuousMap.coe_mk]
    rw [hφ] at h3
    linear_combination h1 + h2 - h3)
  have hv := hs v
  have hw := hs w
  simp only [cocycleDefectFun, LocallyConstant.sub_apply, LocallyConstant.add_apply,
    LocallyConstant.coe_comap_apply, ContinuousMap.coe_mk] at hv hw
  rw [hv, hw]

theorem liftDefect_isCocycle {A : Type} [AddCommGroup A] [ContinuousSMul F V] (ψ : F → LocallyConstant V A)
    (h1 : ψ 1 = 0) (hc : DefectConstant₂ ψ) {U : Subgroup F} (hU : IsOpen (U : Set F))
    (hψ : ∀ g, ∀ u ∈ U, ψ (g * u) = ψ g) : IsNormalisedLocConstTwoCocycle (cocycleDefect v0 ψ) := by
  refine ⟨isLocallyConstant_cocycleDefect v0 ψ hU hψ, fun x => ?_, fun x => ?_, b_cocycle v0 ψ hc⟩
  · simp [cocycleDefect, h1]
  · simp [cocycleDefect, h1]
end
end
end AbsoluteGrothendieck.ProPTreeDecomposition.ConnectingMap
