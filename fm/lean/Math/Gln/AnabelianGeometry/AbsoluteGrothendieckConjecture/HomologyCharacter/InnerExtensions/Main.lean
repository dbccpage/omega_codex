import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.InnerExtensions.InnerAutomorphismAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProPNodal.ConverseFixedGraph
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.CrossedProduct.SetSection

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.InnerExtensions
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.SufficientConditions AbsoluteGrothendieck.NodalSurfaceGroup.CircleWithSection
open AbsoluteGrothendieck.NodalSurfaceGroup (HasNode)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable (Γ : Subgroup (padicAbsGaloisGroup p)) (F : Type) [Group F]

def is_ker : (MonoidHom.snd F Γ).ker ≃* F where
  toFun v := v.1.1
  invFun y := ⟨(y, 1), rfl⟩
  left_inv v := Subtype.ext (Prod.ext rfl (show (1 : Γ) = v.1.2 from v.2.symm))
  right_inv _ := rfl
  map_mul' _ _ := rfl

def is_tau : F × Γ →* (MonoidHom.snd F Γ).ker := (is_ker Γ F).symm.toMonoidHom.comp (MonoidHom.fst F Γ)

theorem is_inner (e : F × Γ) (z : (MonoidHom.snd F Γ).ker) :
    e * (z : F × Γ) * e⁻¹ = ((is_tau Γ F e * z * (is_tau Γ F e)⁻¹ : (MonoidHom.snd F Γ).ker) : F × Γ) := by
  refine Prod.ext rfl ?_
  have h : z.1.2 = 1 := z.2
  show e.2 * z.1.2 * e.2⁻¹ = 1 * z.1.2 * 1⁻¹
  rw [h, mul_one, mul_inv_cancel, mul_one, inv_one, mul_one]

variable [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

theorem is_prod (hp : p ≠ 2) (hΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p))) {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)}
    (hP : ProP p F) (hS : SurfSys p ⊤ g a b) {c : F} (hc : MaxCyc c) :
    HypW p (MonoidHom.snd F Γ) (pb (is_ker Γ F) a) (pb (is_ker Γ F) b) ∧ HasNode (MonoidHom.snd F Γ) ∧
      ¬ H2I p (MonoidHom.snd F Γ) (pb (is_ker Γ F) a) (pb (is_ker Γ F) b) := by
  have c1 : Continuous (is_ker Γ F) := continuous_fst.comp continuous_subtype_val
  have c2 : Continuous (is_ker Γ F).symm := (continuous_id.prodMk continuous_const).subtype_mk _
  have : CompactSpace (MonoidHom.snd F Γ).ker := ⟨by
    rw [← (is_ker Γ F).symm.surjective.range_eq]
    exact isCompact_range c2⟩
  have hP1 := sh_prop _ c2 hP
  have hS1 := sh_surf _ c1 c2 hS
  have hs : Function.Surjective (MonoidHom.snd F Γ) := fun σ => ⟨(1, σ), rfl⟩
  refine ⟨⟨hΓ, continuous_snd, hs, hP1, hS1,
    weight_condition_of_inner_action (is_tau Γ F) (c2.comp continuous_fst) (is_inner Γ F) hP1 ⟨g, _, _, hS1⟩⟩,
    ⟨(is_ker Γ F).symm c, ⟨fun e => hc.1 ((is_ker Γ F).symm.injective (e.trans (map_one _).symm)),
      fun c1 hc1 => ?_⟩, is_fin (is_tau Γ F) (is_inner Γ F) _⟩,
    fun ⟨U, hU, h⟩ => is_not (is_tau Γ F) hp hΓ hs (is_inner Γ F) hS1 U hU h⟩
  obtain ⟨d, rfl⟩ := (is_ker Γ F).symm.surjective c1
  exact (procyclic_mulEquiv_le_iff _ c2 _ _).2 (hc.2 d ((procyclic_mulEquiv_le_iff _ c2 _ _).1 hc1))
end

theorem is_main (h1 : InertiaChiOnH2Iff p) (h2 : CircleGivesWeightCondition p) : WeightedExtensionsExist p := by
  intro hp Γ g hΓ hg
  obtain ⟨E, i1, i2, i3, i4, i5, i6, π, a, b, ⟨-, hπ, hs, hP, hS, -, hW⟩, hN, -, hC⟩ :=
    ClosedProPSurfaceNodal.closedNodalExtensionsExist_holds p hp Γ g hΓ hg
  have hH : HypW p π a b := ⟨hΓ, hπ, hs, hP, hS, hW⟩
  refine ⟨⟨E, i1, i2, i3, i4, i5, i6, π, a, b, hH, (h2 hp Γ E π g a b hH hC).1, hN, hC⟩, ?_⟩
  obtain ⟨c, hc, -⟩ := hN
  have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p hπ
  have := CrossedProductExtension.FactorSystem.compactSpace_open_padicGalois_subgroup p Γ hΓ
  obtain ⟨k1, k2, k3⟩ := is_prod Γ π.ker hp hΓ hP hS hc
  exact ⟨π.ker × Γ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    MonoidHom.snd π.ker Γ, _, _, k1, k2, fun h => k3 ((h1 hp Γ _ _ g _ _ k1).1.1 h), k3⟩

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.InnerExtensions
