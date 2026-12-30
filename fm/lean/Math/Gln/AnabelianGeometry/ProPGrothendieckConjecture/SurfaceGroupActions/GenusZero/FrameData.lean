import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.WeightDefs

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter
open ProPGrothendieck.SurfaceGroupOuterActions.C (isBasePointData trivialModPSubgroup infinite_range_cyclotomicChar_comp)
variable {p : ℕ} [Fact p.Prime] {Γ Q E I : Type} [Group Γ] [TopologicalSpace Γ] [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E]
  (r : Γ →* padicAbsGaloisGroup p) (B : Subgroup Γ) (In : Γ → Prop) (z : I → Q) (κ : E →* MulAut Q) (π : E →* Γ)
structure isFrameData : Prop where
  odd : p ≠ 2
  pro : ProP p Q
  fr : ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ α : I → P, ∃! t : Q →* P, IsLocallyConstant t ∧ t ∘ z = α
  pt : isBasePointData r B In
  ck : Continuous fun x : E × Q => κ x.1 x.2
  c : Continuous π
  op : IsOpenMap π
  sm : ∀ e, e ∈ trivialModPSubgroup p κ
  ine : ∀ e, In (π e) → ∃ q, π q = 1 ∧ κ e = κ q
abbrev frameKernel : Subgroup E := (κ.prod (r.comp π)).ker
def frameQuotientAction : E ⧸ frameKernel r κ π →* MulAut Q := QuotientGroup.lift _ κ fun _ m => congrArg Prod.fst m
def quotientGaloisMap : E ⧸ frameKernel r κ π →* padicAbsGaloisGroup p := QuotientGroup.lift _ (r.comp π) fun _ m => congrArg Prod.snd m
variable {r B In z κ π}
omit [TopologicalSpace Γ] [TopologicalSpace Q] [TopologicalSpace E] in
theorem ext_of_quotientAction_quotientGaloisMap {x y} (a : frameQuotientAction r κ π x = frameQuotientAction r κ π y) (b : quotientGaloisMap r κ π x = quotientGaloisMap r κ π y) : x = y := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
  exact QuotientGroup.eq.2 (show (κ.prod (r.comp π)) _ = 1 by rw [map_mul, map_inv, inv_mul_eq_one]; exact Prod.ext a b)
theorem continuous_padicCyclotomicChar : Continuous (padicCyclotomicChar : padicAbsGaloisGroup p → ℤ_[p]ˣ) := Units.continuous_iff.2 ⟨padicCyclotomicChar_cont, by simp only [← map_inv]; exact padicCyclotomicChar_cont.comp continuous_inv⟩
variable [IsTopologicalGroup E] (D : isFrameData r B In z κ π)
include D
theorem continuous_quotientAction_and_galoisMap : (Continuous fun x : _ × Q => frameQuotientAction r κ π x.1 x.2) ∧ Continuous (quotientGaloisMap r κ π) :=
  ⟨(QuotientGroup.isOpenQuotientMap_mk.prodMap .id).continuous_comp_iff.1 D.ck, QuotientGroup.isOpenQuotientMap_mk.continuous_comp_iff.1 (D.pt.cr.comp D.c)⟩
variable [T2Space Q] [TotallyDisconnectedSpace Q]
theorem t2_and_totallyDisconnected_quotient : T2Space (E ⧸ frameKernel r κ π) ∧ TotallyDisconnectedSpace (E ⧸ frameKernel r κ π) := by
  let F : _ → (Q → Q) × padicAbsGaloisGroup p := fun x => (frameQuotientAction r κ π x, quotientGaloisMap r κ π x)
  have cF : Continuous F := (continuous_pi fun q => (continuous_quotientAction_and_galoisMap D).1.comp (Continuous.prodMk_left q)).prodMk (continuous_quotientAction_and_galoisMap D).2
  have iF : Function.Injective F := fun x y e => ext_of_quotientAction_quotientGaloisMap (DFunLike.coe_injective (congrArg Prod.fst e)) (congrArg Prod.snd e)
  exact ⟨.of_injective_continuous iF cF, ⟨isTotallyDisconnected_of_image cF.continuousOn iF (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩⟩
variable [IsTopologicalGroup Q] [CompactSpace Q] [CompactSpace E] [T2Space Γ] [Fintype I] [DecidableEq I] [Nontrivial I]
def quotientFrame : Fr p where
  Q := Q
  E := E ⧸ frameKernel r κ π
  J := π.ker
  I := I
  e5 := (t2_and_totallyDisconnected_quotient D).1
  e6 := (t2_and_totallyDisconnected_quotient D).2
  j4 := isCompact_iff_compactSpace.1 (isClosed_singleton.preimage D.c).isCompact
  z := z
  j := (QuotientGroup.mk' _).comp π.ker.subtype
  κ := frameQuotientAction r κ π
  G := (quotientGaloisMap r κ π).ker
  χ := padicCyclotomicChar.comp (quotientGaloisMap r κ π)
  odd := D.odd
  pro := D.pro
  fr := D.fr
  con := ⟨QuotientGroup.continuous_mk.comp continuous_subtype_val, continuous_padicCyclotomicChar.comp (continuous_quotientAction_and_galoisMap D).2, (continuous_quotientAction_and_galoisMap D).1⟩
  inn := ⟨by rw [MonoidHom.range_comp, Subgroup.range_subtype]; exact Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective _),
    by rintro _ ⟨q, rfl⟩; exact show r (π q) = 1 by rw [q.2, map_one]⟩
  geo := ⟨inferInstance, isClosed_singleton.preimage (continuous_quotientAction_and_galoisMap D).2, fun x m => show padicCyclotomicChar (quotientGaloisMap r κ π x) = 1 by rw [m, map_one], infinite_range_cyclotomicChar_comp D.odd (by
    filter_upwards [D.pt.nb _ (D.op.isOpen_range.mem_nhds ⟨1, map_one π⟩)]
    rintro _ ⟨_, ⟨e, rfl⟩, -, rfl⟩; exact ⟨e, rfl⟩)⟩
  sm := QuotientGroup.mk_surjective.forall.2 D.sm
theorem frameData_Dd_holds : IsLowerFrame (X := quotientFrame D) r B In (QuotientGroup.mk' _) π (quotientGaloisMap r κ π) :=
  ⟨D.pt, QuotientGroup.continuous_mk, D.c, (continuous_quotientAction_and_galoisMap D).2, QuotientGroup.mk_surjective, D.op, fun _ => rfl, fun _ => rfl, le_rfl,
    fun _ u v => ext_of_quotientAction_quotientGaloisMap (u.trans (map_one _).symm) (v.trans (map_one _).symm), fun q => ⟨q.1, rfl, q.2⟩, fun e m => let ⟨q, a, b⟩ := D.ine e m; ⟨⟨q, a⟩, b⟩⟩
end ProPGrothendieck.SurfaceGroupOuterActions.K
