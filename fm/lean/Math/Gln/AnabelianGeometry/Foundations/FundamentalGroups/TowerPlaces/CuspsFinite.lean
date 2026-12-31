import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.CuspFibres
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Transitivity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Main

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem ptCuspC_act_mul (x y : towerGaloisGroup₂ k L A l S) (W : towerPlace k L A l S) :
    ptCuspA_act (x * y) W = ptCuspA_act x (ptCuspA_act y W) := by
  apply Subtype.ext
  ext a
  rw [ptCuspA_mem_act, ptCuspA_mem_act, ptCuspA_mem_act, ← AlgEquiv.aut_inv, mul_inv_rev,
    AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.aut_inv]

theorem ptCuspC_res_comap (N : Subgroup (towerGaloisGroup₂ k L A l S)) (W : towerPlace k L A l S) :
    (ptCuspA_res N W).comap (algebraMap L (towerLayerField N)) = W.1.comap (algebraMap L (twT k L A l S)) := by
  ext x
  rfl

theorem ptCuspC_finite (hb : twBase k L A l) (hS : S.Finite) (N : Subgroup (towerGaloisGroup₂ k L A l S))
    (hNn : N.Normal) (hNo : IsOpen (N : Set (towerGaloisGroup₂ k L A l S))) :
    {V : @HPlace k (towerLayerField N) _ _ (layerConstantAlgebra N) | ptOverS N V}.Finite := by
  letI := layerConstantAlgebra N
  obtain ⟨a, ha⟩ := (galois_towerGroup_isProL k L A l S hb).2.2.2 N hNn hNo
  haveI : N.FiniteIndex := ⟨by rw [ha]; exact pow_ne_zero _ hb.2.2.2.2.1.ne_zero⟩
  haveI : Finite (towerGaloisGroup₂ k L A l S ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  haveI : Finite S := hS.to_subtype
  have hW0 : ∀ U : S, ∃ W : towerPlace k L A l S, W.1.comap (algebraMap L (twT k L A l S)) = U.1.1 := by
    intro U
    obtain ⟨W, hW⟩ := PadicSections.K.S3SpecCut.pointExtensionExists_holds L (twT k L A l S) U.1.1
    refine ⟨⟨W, fun h => U.1.2.2 ?_, fun c => ?_⟩, hW⟩
    · rw [← hW, h]
      ext x
      simp
    · have h1 : algebraMap k L c ∈ U.1.1 := U.1.2.1 c
      rw [← hW] at h1
      exact h1
  choose W0 hW0 using hW0
  let f : S × (towerGaloisGroup₂ k L A l S ⧸ N) → ValuationSubring (towerLayerField N) :=
    fun p => ptCuspA_res N (ptCuspA_act p.2.out (W0 p.1))
  have hfin : (Set.range f).Finite := Set.finite_range f
  refine (hfin.preimage (f := fun V : HPlace k (towerLayerField N) => V.1) (Subtype.val_injective.injOn)).subset ?_
  rintro V ⟨U, hU, hVU⟩
  obtain ⟨W, hW⟩ := ptCuspB_surj N V
  have hc : (W0 ⟨U, hU⟩).1.comap (algebraMap L _) = W.1.comap (algebraMap L _) := by
    rw [hW0, ← ptCuspC_res_comap, hW, hVU]
  obtain ⟨g, hg⟩ := towerTransitiveOnPlaces_holds k L A l S hb (W0 ⟨U, hU⟩) W hc
  have hWg : W = ptCuspA_act g (W0 ⟨U, hU⟩) := Subtype.ext (by ext x; exact hg x)
  refine ⟨(⟨U, hU⟩, (g : towerGaloisGroup₂ k L A l S ⧸ N)), ?_⟩
  obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul N g
  show ptCuspA_res N (ptCuspA_act ((g : towerGaloisGroup₂ k L A l S ⧸ N).out) (W0 ⟨U, hU⟩)) = V.1
  rw [hn, ← hW, hWg]
  have e : g * (n : towerGaloisGroup₂ k L A l S) = (g * n * g⁻¹) * g := by group
  rw [e, ptCuspC_act_mul, ptCuspA_res_act N _ (hNn.conj_mem n n.2 g)]

end G
end PadicSections

end
