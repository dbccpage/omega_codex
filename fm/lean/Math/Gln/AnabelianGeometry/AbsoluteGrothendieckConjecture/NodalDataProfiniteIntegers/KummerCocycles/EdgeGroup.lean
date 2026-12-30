import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.KummerCocycles.DecompositionGroup

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (IsCompatiblePrimitiveRootSystem₃ MkAll)
open AbsoluteGrothendieck.NodalDataConverse.Lc (isClosed_valuationSubring_stabilizer lc_conj_cont)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {Γ : Subgroup (padicAbsGaloisGroup p)} {B1 B2 : Type} [Group B1] [TopologicalSpace B1] [IsTopologicalGroup B1]
  [Group B2] [TopologicalSpace B2] [IsTopologicalGroup B2]

theorem kummerDecomposition_cocycle_one (hχ : CyclotomicCharacterLaws p) {pr : B1 →* Γ} {y : pr.ker} {h : ProfiniteInt₂ˣ} {K : Subgroup B1} {κ : B1 → ProfiniteInt₂}
    (hD : isKummerDecompositionGroup pr y h K κ) : κ 1 = 0 := by
  have h1 := hD.2.2.1 1 K.one_mem 1 K.one_mem
  rw [one_mul, map_one, OneMemClass.coe_one, hχ.2.1, one_mul] at h1
  exact left_eq_add.1 h1

theorem cyclotomicCocycle_apply_one (hχ : CyclotomicCharacterLaws p) {θ : Γ → ProfiniteInt₂} (hθ : IsCyclotomicCocycleProfinite θ) : θ 1 = 0 := by
  have h1 := hθ.2 1 1
  rw [one_mul, OneMemClass.coe_one, hχ.2.1, one_mul] at h1
  exact left_eq_add.1 h1

def edgeGroupOfClass (hχ : CyclotomicCharacterLaws p) {pr1 : B1 →* Γ} {y1 : pr1.ker} {h1 : ProfiniteInt₂ˣ} {K1 : Subgroup B1} {κ1 : B1 → ProfiniteInt₂}
    {pr2 : B2 →* Γ} {y2 : pr2.ker} {h2 : ProfiniteInt₂ˣ} {K2 : Subgroup B2} {κ2 : B2 → ProfiniteInt₂} {θ : Γ → ProfiniteInt₂}
    (d1 : isKummerDecompositionGroup pr1 y1 h1 K1 κ1) (d2 : isKummerDecompositionGroup pr2 y2 h2 K2 κ2) (hθ : IsCyclotomicCocycleProfinite θ) : Subgroup (B1 × B2) where
  carrier := {η | ((η.1 ∈ K1 ∧ η.2 ∈ K2) ∧ pr1 η.1 = pr2 η.2) ∧ θ (pr1 η.1) = h1 * κ1 η.1 + h2 * κ2 η.2}
  one_mem' := by
    refine ⟨⟨⟨K1.one_mem, K2.one_mem⟩, (map_one pr1).trans (map_one pr2).symm⟩, ?_⟩
    show θ (pr1 1) = h1 * κ1 1 + h2 * κ2 1
    rw [map_one, cyclotomicCocycle_apply_one hχ hθ, kummerDecomposition_cocycle_one hχ d1, kummerDecomposition_cocycle_one hχ d2]
    simp
  mul_mem' := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨⟨⟨ha, hb⟩, e1⟩, e2⟩ ⟨⟨⟨ha', hb'⟩, e1'⟩, e2'⟩
    dsimp only at *
    refine ⟨⟨⟨K1.mul_mem ha ha', K2.mul_mem hb hb'⟩, ?_⟩, ?_⟩
    · show pr1 (a * a') = pr2 (b * b')
      rw [map_mul, map_mul, e1, e1']
    · show θ (pr1 (a * a')) = h1 * κ1 (a * a') + h2 * κ2 (b * b')
      rw [map_mul, hθ.2, d1.2.2.1 a ha a' ha', d2.2.2.1 b hb b' hb', e2, e2', ← e1]
      ring
  inv_mem' := by
    rintro ⟨a, b⟩ ⟨⟨⟨ha, hb⟩, e1⟩, e2⟩
    dsimp only at *
    refine ⟨⟨⟨K1.inv_mem ha, K2.inv_mem hb⟩, ?_⟩, ?_⟩
    · show pr1 a⁻¹ = pr2 b⁻¹
      rw [map_inv, map_inv, e1]
    · show θ (pr1 a⁻¹) = h1 * κ1 a⁻¹ + h2 * κ2 b⁻¹
      have t1 := hθ.2 (pr1 a⁻¹) (pr1 a)
      have t2 := d1.2.2.1 a⁻¹ (K1.inv_mem ha) a ha
      have t3 := d2.2.2.1 b⁻¹ (K2.inv_mem hb) b hb
      rw [← map_mul, inv_mul_cancel, map_one, cyclotomicCocycle_apply_one hχ hθ] at t1
      rw [inv_mul_cancel, kummerDecomposition_cocycle_one hχ d1] at t2
      rw [inv_mul_cancel, kummerDecomposition_cocycle_one hχ d2, map_inv, ← e1, ← map_inv] at t3
      linear_combination (-1 : ProfiniteInt₂) * t1 + (h1 : ProfiniteInt₂) * t2 + (h2 : ProfiniteInt₂) * t3 -
        chA p (pr1 a⁻¹ : Γ) * e2

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
