import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.VertexGaloisAction.TwistedFixedClasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.FreeSystems.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.OperatorExistence.FiniteDimension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.OpenSubgroupRank
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.PresentationsHeisenberg

namespace AbsoluteGrothendieck.ClosedSurfaceGroups.VertexGaloisAction
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProPTreeDecomposition
  AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] {D : Subgroup F} {U' : Subgroup D}

open Classical in
def subgroupExtendByZero (D : Subgroup F) (l : D → ℤ_[p]) : F → ℤ_[p] := fun x => if hx : x ∈ D then l ⟨x, hx⟩ else 0

theorem extendByZero_apply_coe (l : D → ℤ_[p]) (x : D) : subgroupExtendByZero p D l x = l x := by
  simp [subgroupExtendByZero, x.2]

theorem mem_of_mem_map_subtype {x : F} (hx : x ∈ U'.map D.subtype) : x ∈ D := by
  obtain ⟨v, -, rfl⟩ := hx
  exact v.2

theorem mk_mem_of_mem_map_subtype {x : F} (hx : x ∈ U'.map D.subtype) : (⟨x, mem_of_mem_map_subtype hx⟩ : D) ∈ U' := by
  obtain ⟨v, hv, rfl⟩ := hx
  exact hv

theorem isHom_subgroupExtendByZero (l : D → ℤ_[p]) (hl : IsHom p U' l) : IsHom p (U'.map D.subtype) (subgroupExtendByZero p D l) := by
  refine ⟨?_, fun x hx y hy => ?_⟩
  · rw [continuousOn_iff_continuous_restrict]
    have hc := continuousOn_iff_continuous_restrict.1 hl.1
    have hi : Continuous (fun x : ((U'.map D.subtype : Subgroup F) : Set F) =>
        (⟨⟨x.1, mem_of_mem_map_subtype x.2⟩, mk_mem_of_mem_map_subtype x.2⟩ : (U' : Set D))) :=
      (continuous_subtype_val.subtype_mk _).subtype_mk _
    convert hc.comp hi using 1
    funext x
    exact extendByZero_apply_coe p l ⟨x.1, mem_of_mem_map_subtype x.2⟩
  · have e1 : subgroupExtendByZero p D l (x * y) = l (⟨x, mem_of_mem_map_subtype hx⟩ * ⟨y, mem_of_mem_map_subtype hy⟩) :=
      extendByZero_apply_coe p l (⟨x, mem_of_mem_map_subtype hx⟩ * ⟨y, mem_of_mem_map_subtype hy⟩)
    have ex : subgroupExtendByZero p D l x = l ⟨x, mem_of_mem_map_subtype hx⟩ := extendByZero_apply_coe p l ⟨x, mem_of_mem_map_subtype hx⟩
    have ey : subgroupExtendByZero p D l y = l ⟨y, mem_of_mem_map_subtype hy⟩ := extendByZero_apply_coe p l ⟨y, mem_of_mem_map_subtype hy⟩
    rw [e1, ex, ey]
    exact hl.2 _ (mk_mem_of_mem_map_subtype hx) _ (mk_mem_of_mem_map_subtype hy)

theorem finiteDimensional_characters_map_subtype [IsTopologicalGroup F] [T2Space F] [CompactSpace D] (hU'c : IsClosed (U' : Set D))
    {h : ℕ} {a : Fin h → U'} (ha : FreeSys p U' h a) :
    FiniteDimensional (ZMod p) (AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂.locallyConstantHomsZMod p (U'.map D.subtype)) := by
  let e : U' ≃* U'.map D.subtype := U'.equivMapOfInjective D.subtype D.subtype_injective
  have he : (e : U' → U'.map D.subtype) = fun u => ⟨((u : D) : F), ⟨u, u.2, rfl⟩⟩ := by
    funext u
    exact Subtype.ext (Subgroup.coe_equivMapOfInjective_apply _ _ _ _)
  have hec : Continuous e := by
    rw [he]
    exact (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have : CompactSpace U' := isCompact_iff_compactSpace.1 hU'c.isCompact
  have hec' : Continuous e.symm := hec.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv)
  exact AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspClassBasis.basis_free_fin p (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspClassBasis.basis_free_map p e hec hec' a ha)
end

theorem hom_eq_sum_smul_dual_of_free {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [CompactSpace X]
    (U' : Subgroup X) (hU' : IsOpen (U' : Set X)) {h : ℕ} {a : Fin h → U'} (ha : FreeSys p U' h a)
    (l : Fin h → X → ℤ_[p]) (hl : ∀ j, IsHom p U' (l j))
    (hlv : ∀ j i, l j (a i) = if i = j then 1 else 0) (φ : U' → ℂ_[p]) (hφ : isContinuousHomToCp p U' φ) :
    φ = ∑ j, φ (a j) • fun u : U' => padicIntToPadicComplex₅ p (l j u) := by
  have hψ := fun j => isHom_padicIntToPadicComplex_comp p U' (l j) (hl j)
  have hadd : ∀ j (u v : U'), padicIntToPadicComplex₅ p (l j ((u * v : U') : X)) =
      padicIntToPadicComplex₅ p (l j u) + padicIntToPadicComplex₅ p (l j v) := fun j u v => (hψ j).2 u v
  have h0 := FreeSenOperatorExistence.th_zero_of_free U' hU' a ha (fun u => φ u - ∑ j, φ (a j) * padicIntToPadicComplex₅ p (l j u))
    ⟨hφ.1.sub (continuous_finset_sum _ fun j _ => continuous_const.mul (hψ j).1), fun u v => by
      simp only [hφ.2 u v, hadd, mul_add, Finset.sum_add_distrib]
      ring⟩
    (fun i => by simp [hlv, apply_ite, Finset.sum_ite_eq])
  funext u
  have h1 := congrFun h0 u
  simp only [Pi.zero_apply, sub_eq_zero] at h1
  rw [h1, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]

end
end AbsoluteGrothendieck.ClosedSurfaceGroups.VertexGaloisAction
