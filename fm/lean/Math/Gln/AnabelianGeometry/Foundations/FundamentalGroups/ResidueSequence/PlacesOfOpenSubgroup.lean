import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ResidueSequence.PrescribedOrders
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.CuspsFinite

noncomputable section

namespace PadicSections
namespace G

open B

theorem placeElement_eq_conj_one {G : Type} [Group G] (H : Subgroup G) (g w : G) :
    placeElement₂ H g w = placeElement₂ H (w * g * w⁻¹) 1 := by
  simp [placeElement₂, conj_pow]

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem place_act_eq_of_mem_stabilizer (W : towerPlace k L A l S) (z : towerGaloisGroup₂ k L A l S) (hz : z ∈ twStab W) :
    ptCuspA_act z W = W := by
  apply Subtype.ext
  ext a
  rw [ptCuspA_mem_act]
  have h := (twStab W).inv_mem hz a
  rw [AlgEquiv.aut_inv] at h
  exact h

theorem comap_place_act (g : towerGaloisGroup₂ k L A l S) (W : towerPlace k L A l S) :
    (ptCuspA_act g W).1.comap (algebraMap L (twT k L A l S)) =
      W.1.comap (algebraMap L (twT k L A l S)) := by
  ext a
  rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, ptCuspA_mem_act]
  rw [show g.symm (algebraMap L (twT k L A l S) a) = algebraMap L _ a from g.symm.commutes a]

theorem eq_place_act_of_mem_iff (W W' : towerPlace k L A l S) (g : towerGaloisGroup₂ k L A l S)
    (h : ∀ a, a ∈ W'.1 ↔ g.symm a ∈ W.1) : W' = ptCuspA_act g W :=
  Subtype.ext (by ext a; exact h a)

theorem place_restrict_act_injective (hG : IsGalois L (twT k L A l S)) {ι : Type} (gen : ι → towerGaloisGroup₂ k L A l S)
    (Wg : ι → towerPlace k L A l S)
    (hst : ∀ o, twStab (Wg o) = (Subgroup.zpowers (gen o)).topologicalClosure)
    (hsep : ∀ o o', (Wg o).1.comap (algebraMap L (twT k L A l S)) =
      (Wg o').1.comap (algebraMap L (twT k L A l S)) → o = o')
    (H : Subgroup (towerGaloisGroup₂ k L A l S)) (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S)))
    (R : Finset (ι × towerGaloisGroup₂ k L A l S)) (hR : sdReps gen H R) :
    ∀ y ∈ R, ∀ y' ∈ R, ptCuspA_res H (ptCuspA_act y.2 (Wg y.1)) =
      ptCuspA_res H (ptCuspA_act y'.2 (Wg y'.1)) → y = y' := by
  intro y hy y' hy' he
  obtain ⟨h, hh, e1⟩ := ptCuspB_fiber hG H hH _ _ he
  rw [← ptCuspC_act_mul] at e1
  have ho : y'.1 = y.1 := by
    apply hsep
    rw [← comap_place_act y'.2 (Wg y'.1), e1, comap_place_act]
  obtain ⟨o, w⟩ := y
  obtain ⟨o', w'⟩ := y'
  simp only at ho hh e1 ⊢
  subst ho
  set u := (h * w)⁻¹ * w' with hu
  have hw' : w' = h * w * u := by rw [hu]; group
  have hus : ptCuspA_act u (Wg o') = Wg o' := by
    rw [hu, ptCuspC_act_mul, e1, ← ptCuspC_act_mul, inv_mul_cancel]
    apply Subtype.ext; ext a; rw [ptCuspA_mem_act]; rfl
  have huS : u ∈ twStab (Wg o') := by
    have hi : u⁻¹ ∈ twStab (Wg o') := by
      intro a
      have := SetLike.ext_iff.1 (congrArg Subtype.val hus) a
      rw [ptCuspA_mem_act] at this
      rw [← AlgEquiv.aut_inv] at this
      exact this
    simpa using (twStab (Wg o')).inv_mem hi
  rw [hst] at huS
  exact hR.2 _ hy _ hy' ⟨rfl, h, hh, u, huS, hw'⟩

theorem place_restrict_act_surjective (hb : twBase k L A l) {ι : Type} (gen : ι → towerGaloisGroup₂ k L A l S)
    (Wg : ι → towerPlace k L A l S)
    (hst : ∀ o, twStab (Wg o) = (Subgroup.zpowers (gen o)).topologicalClosure)
    (hcov : ∀ V₀ ∈ S, ∃ o, (Wg o).1.comap (algebraMap L (twT k L A l S)) = V₀.1)
    (H : Subgroup (towerGaloisGroup₂ k L A l S)) (R : Finset (ι × towerGaloisGroup₂ k L A l S)) (hR : sdReps gen H R)
    (V : @HPlace k (towerLayerField H) _ _ (layerConstantAlgebra H)) (hV : ptOverS H V) :
    ∃ y ∈ R, ptCuspA_res H (ptCuspA_act y.2 (Wg y.1)) = V.1 := by
  obtain ⟨V₀, hV₀, hVV⟩ := hV
  obtain ⟨W', hW'⟩ := ptCuspB_surj H V
  obtain ⟨o, ho⟩ := hcov V₀ hV₀
  have hc : (Wg o).1.comap (algebraMap L _) = W'.1.comap (algebraMap L _) := by
    rw [ho, ← ptCuspC_res_comap, hW', hVV]
  obtain ⟨g, hg⟩ := towerTransitiveOnPlaces_holds k L A l S hb (Wg o) W' hc
  have e := eq_place_act_of_mem_iff (Wg o) W' g hg
  obtain ⟨y, hy, ⟨h1, h, hh, u, hu, hgu⟩⟩ := hR.1 (o, g)
  refine ⟨y, hy, ?_⟩
  rw [← hW', e]
  simp only at h1 hgu
  rw [hgu, ptCuspC_act_mul, ptCuspC_act_mul, ← h1,
    place_act_eq_of_mem_stabilizer (Wg y.1) u (by rw [hst]; exact hu), ptCuspA_res_act H h hh]

theorem liesOver_of_place_restrict_act_eq {ι : Type} (Wg : ι → towerPlace k L A l S)
    (hover : ∀ o, ∃ V₀ ∈ S, (Wg o).1.comap (algebraMap L (twT k L A l S)) = V₀.1)
    (H : Subgroup (towerGaloisGroup₂ k L A l S)) (w : towerGaloisGroup₂ k L A l S) (o : ι)
    (V : @HPlace k (towerLayerField H) _ _ (layerConstantAlgebra H)) (hV : ptCuspA_res H (ptCuspA_act w (Wg o)) = V.1) :
    ptOverS H V := by
  obtain ⟨V₀, hV₀, e⟩ := hover o
  refine ⟨V₀, hV₀, ?_⟩
  rw [← hV, ptCuspC_res_comap, comap_place_act, e]

end G
end PadicSections

end
