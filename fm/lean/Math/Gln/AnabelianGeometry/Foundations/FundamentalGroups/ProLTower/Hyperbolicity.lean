import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLTower.FunctionField
import Gln.AnabelianGeometry.Foundations.Valuations.PointCount.CardinalityTransfer
import Gln.AnabelianGeometry.Foundations.Valuations.ValuationSubrings.ExtensionAlongEmbedding
import Gln.AnabelianGeometry.Foundations.Curves.GenusMonotone.PrimeDegreeStep

noncomputable section

namespace PadicSections
namespace G
namespace CompositumHyperbolicity

open B HR AffineCurveCorrespondences ConstantCompositumTower CompositumPlaceCompat CompositumOrbitFinite CompositumFunctionField

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

def up (X : Cv K) (v : ValuationSubring X.F) (hv : v ≠ ⊤) : HPlace (kF (K := K) p) (CompositumWithConstants₂ p X.F) :=
  haveI := charCl (K := K) (p := p)
  ⟨(Classical.choose (ValuationSubringExtendsAlongEmbedding.exists_comap_eq (algebraMap X.F (HE.Cl K)) v)).comap
      (algebraMap (CompositumWithConstants₂ p X.F) (HE.Cl K)),
    fun d => PointFiberCount.const_mem p (CompositumWithConstants₂ p X.F) _ d, fun h => hv (by
      have e := comap_F p X.F (Classical.choose (ValuationSubringExtendsAlongEmbedding.exists_comap_eq (algebraMap X.F (HE.Cl K)) v))
      rw [Classical.choose_spec (ValuationSubringExtendsAlongEmbedding.exists_comap_eq (algebraMap X.F (HE.Cl K)) v), h] at e
      rw [e]; ext x; simp)⟩

theorem up_comap (X : Cv K) (v : ValuationSubring X.F) (hv : v ≠ ⊤) :
    (up (p := p) X v hv).1.comap (incl p X.F) = v := by
  have e := comap_F p X.F (Classical.choose (ValuationSubringExtendsAlongEmbedding.exists_comap_eq (algebraMap X.F (HE.Cl K)) v))
  rw [Classical.choose_spec (ValuationSubringExtendsAlongEmbedding.exists_comap_eq (algebraMap X.F (HE.Cl K)) v)] at e
  exact e.symm

theorem up_mem (X : Cv K) (v : ValuationSubring X.F) (hv : v ≠ ⊤) (hvS : v ∈ X.S) : up (p := p) X v hv ∈ PlacesOverExcludedSet p X :=
  ⟨Classical.choose (ValuationSubringExtendsAlongEmbedding.exists_comap_eq (algebraMap X.F (HE.Cl K)) v), rfl, by
    rw [Classical.choose_spec (ValuationSubringExtendsAlongEmbedding.exists_comap_eq (algebraMap X.F (HE.Cl K)) v)]; exact hvS⟩

theorem three_le (X : Cv K) (h3 : (3 : ℕ∞) ≤ {v | v ∈ X.S ∧ v ≠ ⊤}.encard) :
    (3 : ℕ∞) ≤ (PlacesOverExcludedSet p X).encard := by
  classical
  obtain ⟨v₁, hv₁S, hv₁⟩ : ∃ v, v ∈ X.S ∧ v ≠ ⊤ := by
    by_contra hne
    push Not at hne
    have : {v | v ∈ X.S ∧ v ≠ ⊤} = ∅ := Set.eq_empty_iff_forall_notMem.2 fun v hv => hv.2 (hne v hv.1)
    rw [this, Set.encard_empty] at h3
    exact absurd h3 (by decide)
  let f : ValuationSubring X.F → HPlace (kF (K := K) p) (CompositumWithConstants₂ p X.F) := fun v =>
    if h : v ≠ ⊤ then up X v h else up X v₁ hv₁
  refine h3.trans (Set.encard_le_encard_of_injOn (f := f) ?_ ?_)
  · intro v hv
    simp only [f, dif_pos hv.2]
    exact up_mem X v hv.2 hv.1
  · intro v hv v' hv' e
    simp only [f, dif_pos hv.2, dif_pos hv'.2] at e
    rw [← up_comap (p := p) X v hv.2, ← up_comap (p := p) X v' hv'.2, e]

theorem pHyp_of (hfin : PlacesOverExcludedFinite) : TowerExcludedSetHypothesis := by
  intro p l _ _ hpl ka K _ _ _ _ _ hK X a hOK
  obtain ⟨hX, hS, ha, hc, h3⟩ := hOK
  have hSb := hfin p l hpl ka K hK X hX hS
  refine ⟨hSb, fun g hg => ?_⟩
  have := charCl (K := K) (p := p)
  have hkF := closureConstants_kF (K := K) p
  have : IsAlgClosed (kF (K := K) p) := by rw [hkF]; infer_instance
  have hg0 : 0 ≤ g := genus_nonneg_of_isFunField (pFun p l hpl ka K hK X hX) hg
  have h3' := three_le (p := p) X h3
  rw [← hSb.cast_ncard_eq] at h3'
  have h3n : 3 ≤ (PlacesOverExcludedSet p X).ncard := by exact_mod_cast h3'
  omega

end CompositumHyperbolicity
end G
end PadicSections
