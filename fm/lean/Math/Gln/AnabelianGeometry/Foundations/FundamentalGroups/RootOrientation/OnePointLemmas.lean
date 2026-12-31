import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RootOrientation.OnePointDatum
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CanonicalGenerators.FirstCusp
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.TowerMonotone
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.CrossedHomomorphisms.InfiniteTorsionFree

noncomputable section

namespace PadicSections
namespace G
namespace OnePointDatumRestriction

open B FrattiniFrame

section gen

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem dat (S : Set (HPlace k L)) (x : HPlace k L) (hT : twTowHyp k L A l S) (hS : ∀ V, V ∉ S)
    (z : ℕ → k) (hz : twRoots k l z) (S' : Set (HPlace k L)) (hS' : S' = insert x S)
    (W : towerPlace k L A l S') (hW : W.1.comap (algebraMap L _) = x.1) :
    ∃ (D : SdDatum l) (e : D.E ≃ₜ* towerGaloisGroup₂ k L A l S') (eb : DatumQuotientGroup D ≃ₜ* towerGaloisGroup₂ k L A l S),
      D.r = 0 ∧ LfSdAx D ∧
      (∀ g : D.E, IsRes l (e g) (eb (QuotientGroup.mk g))) ∧
      twCan z W (e D.de) ∧ twStab W = (Subgroup.zpowers (e D.de)).topologicalClosure := by
  subst hS'
  obtain ⟨D, e, hr, eb, hres, hc, -, hst, -, -, h1, h2, h3, h4⟩ := twDatumC_final k L A l S x hT (hS x) z hz W hW 0
    Fin.elim0 (fun i => i.elim0) (fun V hV => absurd hV (hS V))
  exact ⟨D, e, eb, hr, ⟨h1, h2, h3, h4⟩, fun g y y' hy => hres g y y' hy, hc, hst⟩

theorem res_unique {S₀ S₁ : Set (HPlace k L)} (hle : twT k L A l S₀ ≤ twT k L A l S₁)
    {si : towerGaloisGroup₂ k L A l S₁} {ta ta' : towerGaloisGroup₂ k L A l S₀} (h : IsRes l si ta) (h' : IsRes l si ta') : ta = ta' := by
  apply AlgEquiv.ext
  intro y
  apply Subtype.ext
  rw [h y ⟨(y : A), hle y.2⟩ rfl, h' y ⟨(y : A), hle y.2⟩ rfl]

end gen

theorem map_topologicalClosure_continuousMulEquiv {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (e : G ≃ₜ* H) (K : Subgroup G) :
    K.topologicalClosure.map e.toMulEquiv.toMonoidHom = (K.map e.toMulEquiv.toMonoidHom).topologicalClosure := by
  apply SetLike.coe_injective
  rw [Subgroup.coe_map, Subgroup.topologicalClosure_coe, Subgroup.topologicalClosure_coe, Subgroup.coe_map]
  exact e.toHomeomorph.image_closure (K : Set G)

end OnePointDatumRestriction
end G
end PadicSections
