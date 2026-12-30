import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.LocalSection.CrossedProductMap
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Theorems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.OpennessWithWeights

namespace AbsoluteGrothendieck.SurfaceGroupCrossedProduct.Lc
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceGroups AbsoluteGrothendieck.CrossedProductExtension.CuspidalSection
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem lc_main : Loc_Of p := by
  intro hT hPt hSec hTrf hp Γ E _ _ _ _ _ _ π g a b hΓ hπ hsurj hP hS hH hWE hHT hNS
  obtain ⟨G1, ρ, ⟨hG1, h1, hO⟩, hM⟩ := hHT
  have : CompactSpace π.ker := InertiaExtension.compactSpace_ker_galois_extension p π hπ
  have h := lc_hyp p hp π G1 hG1 hπ hP hS hH hWE ρ hO
  have hN := noStableProcyclicClass_of_inertia_action p hp π hΓ hπ hsurj hP hS hH hWE hNS G1 h1 ρ hO
  obtain ⟨A, θ, hθ, hθπ, hA⟩ := lc_cross p π hΓ hπ hsurj G1 hG1 h1 ρ hO a b h hH hWE
  obtain ⟨T, hTw⟩ := hT _ A hM hN
  obtain ⟨G3, s0, hG3, hs0c, hs0⟩ := hSec _ A T
  let s : G3 →* E := θ.comp s0
  have hsc : Continuous s := hθ.comp hs0c
  have hs : ∀ σ : G3, ((π (s σ) : Γ) : padicAbsGaloisGroup p) = σ := fun σ => (hθπ (s0 σ)).trans (hs0 σ)
  let ρ3 : G3 →* MulAut π.ker := MulAut.conjNormal.comp s
  have hρ3 : ∀ (σ : G3) (v : π.ker), ((ρ3 σ v : π.ker) : E) = s σ * v * (s σ)⁻¹ :=
    fun σ v => MulAut.conjNormal_apply _ _
  have hO3 : isInertiaSectionConjugation p π G3 (ρ3.comp (inertiaInclusion p G3)) :=
    ⟨s.comp (inertiaInclusion p G3), hsc.comp (continuous_subgroupInclusion p G3), fun τ => hs _, fun τ v => MulAut.conjNormal_apply _ _⟩
  obtain ⟨⟨k1, -, -⟩, k5⟩ := lc_hyp p hp π G3 hG3 hπ hP hS hH hWE _ hO3
  have hx := Ext_conj_section p π G3 hG3 s hsc hs (Fin.elim0 : Fin 0 → π.ker) (fun c => c.elim0)
  have k3 : AbsoluteGrothendieck.CurveSurfaceGroup.Act p ρ3 (ρ3.comp (inertiaInclusion p G3)) := ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1⟩
  have k4 : AbsoluteGrothendieck.ClosedSurfaceTowers.H2G p ρ3 a b := fun σ l l' hl hl' => by
    have k := hH (s σ) l l' hl hl'
    rw [hs σ] at k
    exact k
  obtain ⟨m1, m2⟩ := hTrf _ _ A (AbsoluteGrothendieck.ClosedSurfaceTowers.CompleteCurveRecognition.as_arith k1 hS k3 k4 k5) (MulEquiv.refl π.ker) continuous_id
    ⟨⊤, isOpen_univ, fun τ τ' _ e => by
      obtain ⟨x, hx1, hx2⟩ := hA τ
      have hπe : π x = π (s τ') := Subtype.ext (hx1.trans ((hs τ').trans e).symm)
      let u : π.ker := ⟨x * (s τ')⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, hπe, mul_inv_cancel]⟩
      have hu : (u : E) = x * (s τ')⁻¹ := rfl
      have key : ∀ y : π.ker, MulAut.conjNormal (H := π.ker) x y = u * ρ3 τ' y * u⁻¹ := fun y => by
        apply Subtype.ext
        rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, hρ3 τ' y, hu, MulAut.conjNormal_apply]
        group
      refine ⟨u, fun y => ?_⟩
      rw [hx2]
      exact key y⟩
  obtain ⟨T', hT'⟩ := m1 T hTw
  exact ⟨G3, ρ3, ⟨hG3, continuous_id, s, hsc, hs, hρ3⟩,
    AbsoluteGrothendieck.ClosedSurfaceTowers.closedSurfaceTowers_End p _ (AbsoluteGrothendieck.ClosedSurfaceTowers.CompleteCurveRecognition.as_arith k1 hS k3 k4 k5)
      ⟨T', hT', AbsoluteGrothendieck.UnramifiedTowerOpen.unramifiedTowerOpen_Op p _ _ T' hT'⟩ (m2 (hPt _ A hM hN))⟩

end
end AbsoluteGrothendieck.SurfaceGroupCrossedProduct.Lc
