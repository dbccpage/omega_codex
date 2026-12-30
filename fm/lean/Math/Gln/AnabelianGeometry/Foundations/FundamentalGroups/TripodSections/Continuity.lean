import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TripodSections.LimitStatements
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.LimitSections.BoundedIndexSubgroups
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TripodSections.StableOpenSubgroup

noncomputable section

namespace PadicSections
namespace G

open B

variable {K : Type} [Field K] {l : ℕ}

theorem continuous_tripodProjection : Continuous (Fin0.Tpi K l) := by
  let _ : TopologicalSpace (HE.GK K × (HR.MarkedLineTower l (GenusZeroFrobeniusCriterion.a3 K) → HR.MarkedLineTower l (GenusZeroFrobeniusCriterion.a3 K))) :=
    @instTopologicalSpaceProd _ _ _ (HR.towerPointwiseTopology l (GenusZeroFrobeniusCriterion.a3 K))
  have h : Continuous (HR.towerPairEmbedding l (GenusZeroFrobeniusCriterion.a3 K)) := continuous_induced_dom
  have h2 : Continuous (fun e : Fin0.TripodPairGroup K l => (HR.towerPairEmbedding l (GenusZeroFrobeniusCriterion.a3 K) e).1) :=
    (@continuous_fst (HE.GK K) _ _ (HR.towerPointwiseTopology l (GenusZeroFrobeniusCriterion.a3 K))).comp h
  exact h2

theorem continuous_conjNormal_tripodKer
    (hcj : Continuous (fun q : Fin0.TripodPairGroup K l × (Fin0.Tpi K l).ker => q.1 * (q.2 : Fin0.TripodPairGroup K l) * q.1⁻¹))
    (e : Fin0.TripodPairGroup K l) : Continuous (MulAut.conjNormal (H := (Fin0.Tpi K l).ker) e) := by
  refine continuous_induced_rng.2 ?_
  have h := hcj.comp (continuous_const.prodMk continuous_id : Continuous
    (fun f : (Fin0.Tpi K l).ker => (e, f)))
  convert h using 1
  funext f
  exact MulAut.conjNormal_apply e f

theorem eventually_section_mul_inv_mem_openSubgroup [NumberField K] [CompactSpace (Fin0.Tpi K l).ker]
    (hcj : Continuous (fun q : Fin0.TripodPairGroup K l × (Fin0.Tpi K l).ker => q.1 * (q.2 : Fin0.TripodPairGroup K l) * q.1⁻¹))
    (x : Fin 2 → (Fin0.Tpi K l).ker) (hx : NrLE.Gen x)
    (W : Subgroup (HE.GK K)) (hW : IsOpen (W : Set (HE.GK K))) (s : W →* Fin0.TripodPairGroup K l)
    (hs : Continuous s) (hsπ : ∀ g, Fin0.Tpi K l (s g) = g) (ss : ℕ → (W →* Fin0.TripodPairGroup K l))
    (hL : Fin0.SectionsTendstoUniformly ss s) (U : Subgroup (Fin0.Tpi K l).ker) (hUn : U.Normal)
    (hUo : IsOpen (U : Set (Fin0.Tpi K l).ker)) :
    ∃ i0, ∀ i, i0 ≤ i → ∀ g, ∀ f : (Fin0.Tpi K l).ker, (f : Fin0.TripodPairGroup K l) = ss i g * (s g)⁻¹ →
      f ∈ U := by
  have hd : Dense ((Subgroup.closure (Set.range x) : Subgroup (Fin0.Tpi K l).ker) :
      Set (Fin0.Tpi K l).ker) := by
    rw [dense_iff_closure_eq, ← Subgroup.topologicalClosure_coe, hx]; rfl
  have hU'U : BoundedIndexOpenNormalInf (F := (Fin0.Tpi K l).ker) U.index ≤ U :=
    fun f hf => (mem_boundedIndexOpenNormalInf _ f).mp hf U ⟨hUn, hUo, le_rfl⟩
  have hU'o := boundedIndexOpenNormalInf_open x hd U.index
  obtain ⟨N, hNn, hNo, hNt⟩ := exists_open_normal_inter_ker_le (Fin0.Tpi K l) continuous_tripodProjection W hW s hs hsπ
    (BoundedIndexOpenNormalInf U.index) hU'o (by
      intro e f hf f' hf'
      have := boundedIndexOpenNormalInf_stable U.index (MulAut.conjNormal e) (continuous_conjNormal_tripodKer hcj e) f hf
      convert this
      apply Subtype.ext
      rw [hf', MulAut.conjNormal_apply])
  obtain ⟨i0, hi0⟩ := hL N hNn hNo
  exact ⟨i0, fun i hi g f hf => hU'U (hNt f (hf ▸ hi0 i hi g))⟩

end G
end PadicSections
