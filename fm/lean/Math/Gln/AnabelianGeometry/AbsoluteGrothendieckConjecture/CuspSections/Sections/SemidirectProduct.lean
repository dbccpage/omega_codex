import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.IntermediateStatements
namespace AbsoluteGrothendieck.TruncatedMagnusSeries.CuspSections₃
open Topology
noncomputable section

section
variable {N G : Type} [Group N] [Group G] [TopologicalSpace N] [TopologicalSpace G]
  (φ : G →* MulAut N)

instance sec_top : TopologicalSpace (N ⋊[φ] G) :=
  TopologicalSpace.induced SemidirectProduct.equivProd inferInstance

theorem sec_ind : IsInducing (SemidirectProduct.equivProd : N ⋊[φ] G → N × G) := ⟨rfl⟩

def sec_homeo : N ⋊[φ] G ≃ₜ N × G :=
  SemidirectProduct.equivProd.toHomeomorphOfIsInducing (sec_ind φ)

theorem sec_left_cont : Continuous fun g : N ⋊[φ] G => g.left :=
  continuous_fst.comp (sec_ind φ).continuous

theorem sec_right_cont : Continuous fun g : N ⋊[φ] G => g.right :=
  continuous_snd.comp (sec_ind φ).continuous

theorem sec_mk_cont {X : Type} [TopologicalSpace X] (a : X → N) (b : X → G) (ha : Continuous a)
    (hb : Continuous b) : Continuous fun x => (⟨a x, b x⟩ : N ⋊[φ] G) :=
  (sec_ind φ).continuous_iff.2 (ha.prodMk hb)

theorem sec_inl_cont : Continuous (SemidirectProduct.inl : N → N ⋊[φ] G) :=
  sec_mk_cont φ (fun n => n) (fun _ => 1) continuous_id continuous_const

theorem sec_topGrp [IsTopologicalGroup N] [IsTopologicalGroup G]
    (hA : Continuous fun q : G × N => φ q.1 q.2) : IsTopologicalGroup (N ⋊[φ] G) := by
  have hl := sec_left_cont φ
  have hr := sec_right_cont φ
  refine { continuous_mul := ?_, continuous_inv := ?_ }
  · have e : (fun q : (N ⋊[φ] G) × (N ⋊[φ] G) => q.1 * q.2) = fun q =>
        (⟨q.1.left * φ q.1.right q.2.left, q.1.right * q.2.right⟩ : N ⋊[φ] G) := by
      funext q; rfl
    rw [e]
    refine sec_mk_cont φ _ _ ((hl.comp continuous_fst).mul ?_)
      ((hr.comp continuous_fst).mul (hr.comp continuous_snd))
    exact hA.comp ((hr.comp continuous_fst).prodMk (hl.comp continuous_snd))
  · have e : (fun g : N ⋊[φ] G => g⁻¹) = fun g =>
        (⟨φ g.right⁻¹ g.left⁻¹, g.right⁻¹⟩ : N ⋊[φ] G) := by
      funext g; rfl
    rw [e]
    exact sec_mk_cont φ _ _ (hA.comp (hr.inv.prodMk hl.inv)) hr.inv

theorem sec_compact [CompactSpace N] [CompactSpace G] : CompactSpace (N ⋊[φ] G) :=
  (sec_homeo φ).symm.compactSpace

theorem sec_t2 [T2Space N] [T2Space G] : T2Space (N ⋊[φ] G) :=
  (sec_homeo φ).symm.t2Space

theorem totallyDisconnectedSpace_semidirectProduct [TotallyDisconnectedSpace N] [TotallyDisconnectedSpace G] :
    TotallyDisconnectedSpace (N ⋊[φ] G) :=
  ⟨isTotallyDisconnected_of_image (sec_homeo φ).continuous.continuousOn
    (sec_homeo φ).injective (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩

theorem sec_conj_inl (g : N ⋊[φ] G) (z : N) :
    g * SemidirectProduct.inl z * g⁻¹ = SemidirectProduct.inl (g.left * φ g.right z * g.left⁻¹) := by
  conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right g]
  rw [map_mul, map_mul, SemidirectProduct.inl_aut, map_inv, map_inv]
  group

end
end
end AbsoluteGrothendieck.TruncatedMagnusSeries.CuspSections₃
