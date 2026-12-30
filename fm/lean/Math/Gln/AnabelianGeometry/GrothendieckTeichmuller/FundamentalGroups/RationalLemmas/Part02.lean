import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Part02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalLemmas.Part08
noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups
namespace PadicSections.GrothendieckTeichmullerTheory.R

def UpperHalfPlaneProj (K : Type) : C(X K, ℍ) := ⟨fun z => z.1.1, by fun_prop⟩
def UpperHalfPlaneIncl : C(ℍ, X Empty) :=
  ⟨fun τ => ⟨(τ, Empty.elim), fun i => i.elim, fun i => i.elim⟩, by fun_prop⟩

theorem forget_valueMap_factor_upperHalfPlane (e : El) {K : Type} [Finite K] (p : G (X K)) : profinitePathMap (fg .inl) (e.w p) =
    profinitePathMap ((fg .inl).comp ((e.Wm Empty).comp UpperHalfPlaneIncl)) (profinitePathMap (UpperHalfPlaneProj K) p) := by
  rw [El.w, ← profinitePathMap_comp, ← profinitePathMap_comp]
  congr 2
  refine ContinuousMap.ext fun x => ?_
  have := forget_valueMap_subtuple e (⟨Empty.elim, fun a => a.elim⟩ : Empty ↪ K) x (UpperHalfPlaneIncl x.1.1)
    ⟨rfl, funext fun i => i.elim⟩
  show _ = fg .inl (e.Wm Empty (UpperHalfPlaneIncl x.1.1))
  rw [← this]
  exact DFunLike.congr_fun (fg_trans .inl (sb ⟨Empty.elim, fun a => a.elim⟩)) (e.Wm K x)

theorem upperHalfPlane_paths_eq {a b : ℍ} {g h : G ℍ} (hg : g ∈ P a b) (hh : h ∈ P a b) : g = h := by
  have : P a b ⊆ {cls (PathConnectedSpace.somePath a b)} :=
    P.ind isClosed_singleton fun p => cls_hom (SimplyConnectedSpace.paths_homotopic _ _)
  exact (this hg).trans (this hh).symm

theorem J0_of_Lib (_L : BaseFacts) : J0 := by
  intro e K K' _ _ x y x' y' hx hy p hp
  have m : profinitePathMap (UpperHalfPlaneProj K) p ∈ P x.1.1 y.1.1 := P.map (UpperHalfPlaneProj K) hp
  refine ⟨fun p' hp' => ?_, fun h => ?_⟩
  · rw [hx, hy] at m
    rw [forget_valueMap_factor_upperHalfPlane, forget_valueMap_factor_upperHalfPlane, upperHalfPlane_paths_eq m (P.map (UpperHalfPlaneProj K') hp')]
  · rw [h] at m
    rw [forget_valueMap_factor_upperHalfPlane, upperHalfPlane_paths_eq m (P.one _), map_one]

end PadicSections.GrothendieckTeichmullerTheory.R
