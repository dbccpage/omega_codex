import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.SurfaceSystems.RelationsAlongTree
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.SurfaceSystems.SystemsAndMaps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.VertexGroupPresentation.PrescribedCuspOrders

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (rel)
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag)
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Cmp Over)
open AbsoluteGrothendieck.ProfiniteNodalTheorem.VertexGroupPresentation₂

theorem exists_finite_quotient_map_ne_one {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A] [T2Space A]
    [TotallyDisconnectedSpace A] {d : A} (hd : d ≠ 1) :
    ∃ (P : Type) (_ : Group P) (_ : Finite P) (f : A →* P), IsLocallyConstant f ∧ f d ≠ 1 := by
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_compl_singleton (x := d)) hd.symm
  have : DiscreteTopology (A ⧸ N.toSubgroup) := QuotientGroup.discreteTopology N.isOpen'
  refine ⟨A ⧸ N.toSubgroup, inferInstance, N.toSubgroup.quotient_finite_of_isOpen N.isOpen', QuotientGroup.mk' _,
    (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk, fun h => ?_⟩
  exact hN ((QuotientGroup.eq_one_iff d).1 h) rfl

theorem surfaceSystem_vertexGroups_inject : VertexGroupsInject := by
  classical
  intro k n S D _ _ _ _ _ _ y α β F _ _ _ _ _ _ i t hS hV hU v
  refine (injective_iff_map_eq_one _).2 fun d hd => by_contra fun h => ?_
  obtain ⟨P, _, _, f0, f1, f2⟩ := exists_finite_quotient_map_ne_one h
  obtain ⟨f, f3, f4⟩ : ∃ f : ∀ w, D w →* P, (∀ w, IsLocallyConstant (f w)) ∧ f v d ≠ 1 := by
    refine ⟨Function.update (fun _ => 1) v f0, fun w => ?_, by rwa [Function.update_self]⟩
    by_cases e : w = v
    · subst e
      rwa [Function.update_self]
    · rw [Function.update_of_ne e]
      exact IsLocallyConstant.const _
  obtain ⟨b0, -, hb, -⟩ := exists_flag_choice_height hS
  choose Q i1 i2 b b' η hr ho using fun w : Fin (S.r + 1) =>
    prescribedCuspOrders_statement (S.gv w) (S.nv w) (Nat.card P) Nat.card_pos ((S.ev w).symm ⟨b0 w, hb w⟩).pos (hS.2.1 w)
  choose u u1 _ _ u2 using fun w => ((hV w).2 (Q w) _ _ _ (hr w)).exists
  let ρ : ∀ w, D w →* P × ∀ w, Q w := fun w => (f w).prod ((MonoidHom.mulSingle Q w).comp (u w))
  have hρ : ∀ w c, orderOf (ρ w (y w c)) = Nat.card P := fun w c => by
    obtain ⟨j, rfl⟩ := (S.ev w).surjective c
    show orderOf (f w _, MonoidHom.mulSingle Q w (u w _)) = _
    rw [Prod.orderOf_mk, orderOf_injective (MonoidHom.mulSingle Q w) (Pi.mulSingle_injective w), u2, ho]
    exact Nat.lcm_eq_right (orderOf_dvd_natCard _)
  have hs : ∀ e : Fin k, ∃ σ : Equiv.Perm (P × ∀ w, Q w),
      σ * rightTranslationHom₄ _ (ρ _ (y _ (S.fo e))) * σ⁻¹ * rightTranslationHom₄ _ (ρ _ (y _ (S.ft e))) = 1 := fun e => by
    obtain ⟨σ, hσ⟩ := exists_conj_rightTranslationHom_of_orderOf_eq (x := ρ _ (y _ (S.fo e))) (y := (ρ _ (y _ (S.ft e)))⁻¹) (by rw [orderOf_inv, hρ, hρ])
    exact ⟨σ, by rw [hσ, map_inv, inv_mul_cancel]⟩
  choose s hs using hs
  obtain ⟨⟨ψ, q⟩, -, -, m3, -⟩ := (hU.2.2 _ (fun w => (rightTranslationHom₄ _).comp (ρ w)) s
    (fun w => ((f3 w).prodMk ((u1 w).comp (MonoidHom.mulSingle Q w))).comp (rightTranslationHom₄ _)) hs).exists
  have e := m3 v d
  rw [hd, map_one, eq_comm, conj_eq_one_iff] at e
  exact f4 (congrArg Prod.fst (regularEmbedding_injective _ (e.trans (map_one _).symm)))

end AbsoluteGrothendieck.NodalCurveGraphOfGroups
