import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.FundamentalGroupType.CupProductLemmas

namespace AbsoluteGrothendieck.NodalDataConverse
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂

theorem exists_monoidHom_of_character_zmod {F : Type} [Group F] [TopologicalSpace F] {m : ℕ} {l : F → ZMod m} (h : CurveSurfaceGroup.IsLocallyConstantCharacter m ⊤ l) :
    ∃ κ : F →* Multiplicative (ZMod m), IsLocallyConstant κ ∧ ∀ f, (κ f).toAdd = l f :=
  ⟨MonoidHom.mk' (fun f => Multiplicative.ofAdd (l f)) fun a b =>
      congrArg Multiplicative.ofAdd (h.2 a trivial b trivial),
    (h.1.comp_continuous (f := fun f : F => (⟨f, trivial⟩ : (⊤ : Subgroup F))) (continuous_id.subtype_mk _)).comp
      Multiplicative.ofAdd, fun _ => rfl⟩

theorem cupProduct_nondegenerate_graph : CupProductNondegenerateOnGraph p := by
  intro hF k n S D _ _ _ _ _ _ y α β F _ _ _ _ _ _ i t hS hV _ hU c0 l hl hne h0
  obtain ⟨κ, hκ, e⟩ := exists_monoidHom_of_character_zmod hl
  have h1 : ∀ j, κ (flagGroupGenerator y i (Sum.inr j)) = 1 := fun j => toAdd_eq_zero.1 ((e _).trans (h0 j))
  by_contra hcon
  refine hne (funext fun f => ?_)
  rw [← e, character_eq_one_of_cupForm_vanishing hF hS hV hU κ hκ h1 fun a b z s z1 z2 z3 z4 => ?_]
  · rfl
  by_contra hW
  obtain ⟨ψ, a1, a2, a3⟩ := exists_heisenberg_hom_lifting_character hF hS hV hU κ hκ h1 a b z s z1 z2 z3 z4 c0
  refine hcon ⟨fun f => (ψ f).b, fun f => (ψ f).c, ⟨hl, ⟨(a1.comp grp_Heis.b).comp_continuous continuous_subtype_val,
    fun u _ v _ => by simp only [map_mul, grp_heis_mul]⟩, a1.comp grp_Heis.c,
    fun u v => by simp only [map_mul, grp_heis_mul, a2, e]⟩, fun c => congrArg grp_Heis.b (a3 c), ?_, fun c hc => ?_⟩
  · refine (congrArg grp_Heis.c (a3 c0)).trans_ne ?_
    simp only [Pi.single_eq_same]
    exact hW
  · exact (congrArg grp_Heis.c (a3 c)).trans (Pi.single_eq_of_ne hc _)

end
end AbsoluteGrothendieck.NodalDataConverse
