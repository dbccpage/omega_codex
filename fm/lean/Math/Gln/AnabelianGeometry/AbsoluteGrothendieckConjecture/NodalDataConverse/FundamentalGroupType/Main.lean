import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.FundamentalGroupType.CharacterCount
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.ProPGroups.ProjectiveLifts
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.SurfaceGroupMarking.ProPMarking

namespace AbsoluteGrothendieck.NodalDataConverse
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open Module

theorem exists_freeSystem_finrank_characters {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (hP : PuncturedLineInertia.Proj p F)
    [Module.Finite (ZMod p) (CurveSurfaceGroup.fr_L p F)] :
    ∃ e : Fin (finrank (ZMod p) (CurveSurfaceGroup.fr_L p F)) → (⊤ : Subgroup F), FreeSys p ⊤ _ e := by
  let b := Module.finBasis (ZMod p) (CurveSurfaceGroup.fr_L p F)
  obtain ⟨x, hx⟩ := CurveSurfaceGroup.fr_dual p b
  refine ⟨_, PuncturedLineInertia.ProPGroups.projective_freeness_holds p F _ x hP (fun χ hχ hχx => ?_) fun j => ⟨characterToMonoidHom (b j), hom_lc _, fun j' =>
    congrArg Multiplicative.ofAdd (hx j' j)⟩⟩
  let f : CurveSurfaceGroup.fr_L p F := ⟨fun z => (χ z).toAdd, fun a c => by simp only [map_mul, toAdd_mul],
    hχ.comp Multiplicative.toAdd⟩
  have hc0 : ∀ j, b.repr f j = 0 := fun j => by
    have h1 := congrArg (fun g : CurveSurfaceGroup.fr_L p F => (g : F → ZMod p) (x j)) (b.sum_repr f)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hx,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h1
    rw [h1]
    exact congrArg Multiplicative.toAdd (hχx j)
  have hf0 : f = 0 := by
    rw [← b.sum_repr f]
    exact Finset.sum_eq_zero fun j _ => by rw [hc0, zero_smul]
  exact MonoidHom.ext fun z => toAdd_eq_zero.1 (congrFun (congrArg Subtype.val hf0) z)

variable {k n : ℕ} {S : NodalGraphShape k n} {D : Fin (S.r + 1) → Type} [∀ v : Fin (S.r + 1), Group (D v)]
  [∀ v : Fin (S.r + 1), TopologicalSpace (D v)] [∀ v : Fin (S.r + 1), IsTopologicalGroup (D v)]
  {F : Type} [Group F] [TopologicalSpace F] {y : ∀ v : Fin (S.r + 1), S.Fa v → D v}
  {α β : ∀ v : Fin (S.r + 1), Fin (S.gv v) → D v} {i : ∀ v : Fin (S.r + 1), D v →* F} {t : Fin k → F}

theorem finite_characters_fundamentalGroup (hV : ProPVertexGroupsMarked p y α β) (hU : IsProPFundamentalGroup p y i t) : Module.Finite (ZMod p) (CurveSurfaceGroup.fr_L p F) :=
  Module.Finite.of_injective ((generatorValuesOfCharacter (p := p) y α β i t).comp (LinearMap.inl _ _ _))
    ((generatorValuesOfCharacter_injective hV hU).comp LinearMap.inl_injective)

theorem finrank_characters_fundamentalGroup (hF : Flow_Cut) (hS : S.IsStableConnectedWithLeg) (hV : ProPVertexGroupsMarked p y α β) (hU : IsProPFundamentalGroup p y i t) :
    finrank (ZMod p) (CurveSurfaceGroup.fr_L p F) + 1 + 2 * S.r = 2 * (∑ v, S.gv v) + 2 * k + n := by
  have := finite_characters_fundamentalGroup hV hU
  have h1 := LinearMap.finrank_range_add_finrank_ker (vertexEdgeSumMap p S)
  rw [LinearMap.range_eq_top.2 (vertexEdgeSumMap_surjective hF hS), finrank_top, ← T_range hV hU,
    LinearMap.finrank_range_of_inj (generatorValuesOfCharacter_injective hV hU)] at h1
  simp only [finrank_prod, finrank_pi_fintype, finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    Fintype.card_fin, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool] at h1
  omega

theorem three_mul_vertices_le_genus_edges_legs (hS : S.IsStableConnectedWithLeg) : 3 * (S.r + 1) ≤ 2 * (∑ v, S.gv v) + 2 * k + n := by
  have h1 := sum_vertices_flags_eq_edges_add_legs (S := S) fun _ => (1 : ℕ)
  have h2 := Finset.sum_le_sum (s := Finset.univ) fun v _ => hS.2.1 v
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    Fintype.card_fin] at h1 h2
  omega

theorem graph_fundamentalGroup_type : Type_Cut p := by
  intro hF hN k n S D _ _ _ _ _ _ y α β F _ _ _ _ _ _ i t hS hV hP hU
  have := finite_characters_fundamentalGroup hV hU
  obtain ⟨e, he⟩ := exists_freeSystem_finrank_characters (projective_of_isProPFundamentalGroup hF hS hV hU)
  obtain ⟨g, α', β', x, h1, h2, h3⟩ := CurveSurfaceGroup.mk_mark p F _ n e _ hP he hS.1 (leg_character_values_of_isProPFundamentalGroup hF hS hV hU)
    (hN hF k n S D y α β F i t hS hV hP hU)
  have h4 := finrank_characters_fundamentalGroup hF hS hV hU
  have h5 := three_mul_vertices_le_genus_edges_legs hS
  exact ⟨g, α', β', x, ⟨hS.1, by omega, h3⟩, by omega, h2⟩

end
end AbsoluteGrothendieck.NodalDataConverse
