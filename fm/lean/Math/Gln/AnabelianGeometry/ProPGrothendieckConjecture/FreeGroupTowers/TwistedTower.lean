import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.Main

noncomputable section
namespace ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
variable {k G : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group G] [TopologicalSpace G]

theorem exists_twistedTower (T : BranchedGaloisCover k G) {r : ℕ} (hT : Max T r) (s : k ≃+* k) (κ : MulAut G) (hκ : Continuous κ) :
    ∃ (U : BranchedGaloisCover k G) (e : U.KK ≃+* T.KK), Max U r ∧ (∀ c, e (algebraMap k _ c) = algebraMap k _ (s c)) ∧
      ∀ d z, e (U.af d z) = T.af (κ d) (e z) := by
  classical
  obtain ⟨n, S, hn, hS, hr, hR⟩ := hT
  have h0 := fun (M : Type) [Field M] [Algebra k M] => (gn_holds₂ k _ M n hn).1 s.symm
  let iA : Algebra k T.KK := ((algebraMap k T.KK).comp s.toRingHom).toAlgebra
  let bf := T.af.comp κ.toMonoidHom
  have hL : @ProfiniteSurfaceGroupLocal.Lin k _ _ _ _ _ _ iA bf := ⟨fun d c => T.lin.1 (κ d) (s c), fun z => (T.lin.2 z).preimage hκ⟩
  have hm : ∀ z, z ∈ @fx k _ _ _ _ iA _ bf ⊤ ↔ z ∈ @fx k _ _ _ _ T.iA _ T.af ⊤ := fun z =>
    (@mem_fixedField_iff_of_linear_action k G _ _ _ _ _ iA _ hL _ _).trans (Iff.trans
      ⟨fun h d _ => by obtain ⟨d, rfl⟩ := κ.surjective d; exact h d trivial, fun h d _ => h _ trivial⟩
      (@mem_fixedField_iff_of_linear_action k G _ _ _ _ _ T.iA _ T.lin _ _).symm)
  let φ : @fx k _ _ _ _ T.iA _ T.af ⊤ ≃+* @fx k _ _ _ _ iA _ bf ⊤ :=
    { toFun := fun z => ⟨z.1, (hm _).2 z.2⟩
      invFun := fun z => ⟨z.1, (hm _).1 z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  have hg := (h0 (@fx k _ _ _ _ iA _ bf ⊤) φ
    (fun c => Subtype.ext (congrArg (@algebraMap k T.KK _ _ T.iA) (s.apply_symm_apply c).symm)) n).2 rfl
  let F : @Place k _ T.KK _ T.iA → @Place k _ T.KK _ iA := fun O => ⟨O.1, fun c => O.2.1 (s c), O.2.2⟩
  have hR' : ∀ (O : @Place k _ T.KK _ iA) d, d ≠ 1 → ProfiniteSurfaceGroupLocal.MapsPlaceTo bf d O O → ∃ O0 ∈ S.image F, ∃ f, ProfiniteSurfaceGroupLocal.MapsPlaceTo bf f O0 O := fun O d hd h => by
    obtain ⟨O0, h0, f, hf⟩ := hR ⟨O.1, fun c => by obtain ⟨c, rfl⟩ := s.surjective c; exact O.2.1 c, O.2.2⟩ (κ d)
      (fun e => hd (κ.injective (e.trans (map_one _).symm))) h
    obtain ⟨f, rfl⟩ := κ.surjective f
    exact ⟨F O0, Finset.mem_image_of_mem F h0, f, hf⟩
  exact ⟨@BranchedGaloisCover.mk k G _ _ _ _ _ T.KK _ iA bf hL (T.inj.comp κ.injective) ⟨n, hg⟩ ⟨_, hR'⟩, RingEquiv.refl _,
    ⟨n, S.image F, hg, hS.image F, (Nat.add_le_add_left Finset.card_image_le _).trans hr, hR'⟩, fun _ => rfl, fun _ _ => rfl⟩

theorem allTowerTwist_holds : allTowerTwist := by
  rintro k _ _ _ G _ _ _ _ _ _ r T σ τ κ B K1 h ⟨T1, θ, hF, hM, rfl⟩
  obtain ⟨s, rfl⟩ := exists_ringEquiv_coe_eq_of_tower_lift (gn_holds₂ k) T h
  have hκ : Continuous κ.symm := (ga_holds₂ k G T).2.2.1 s.symm τ.symm κ.symm ∅ ⟨fun c => τ.injective (by
    rw [τ.apply_symm_apply, h.1, s.apply_symm_apply]), fun d z => τ.injective (by
    rw [τ.apply_symm_apply, h.2.1, τ.apply_symm_apply, κ.apply_symm_apply]), by simp⟩
  obtain ⟨U, e, h1, h2, h3⟩ := exists_twistedTower T1 hF s.symm κ.symm hκ
  let θ2 : U.KK →ₐ[k] T.KK := ⟨τ.toRingHom.comp (θ.toRingHom.comp e.toRingHom), fun c => by
    show τ (θ (e _)) = _
    rw [h2, θ.commutes, h.1, s.apply_symm_apply]⟩
  refine ⟨θ2.fieldRange, ⟨U, θ2, h1, fun d z => ?_, rfl⟩, fun z => ⟨?_, ?_⟩⟩
  · show τ (θ (e _)) = T.af d (τ (θ (e z)))
    rw [h3, hM, h.2.1, κ.apply_symm_apply]
  · rintro ⟨w, hw⟩
    exact ⟨e w, τ.injective hw⟩
  · rintro ⟨w, rfl⟩
    obtain ⟨w, rfl⟩ := e.surjective w
    exact ⟨w, rfl⟩

example (r : ℕ) : (∀ (T : BranchedGaloisCover k G) (K1 : IntermediateField k T.KK), Sol T r K1 → ∀ (τ : RingAut T.KK) (κ : MulAut G),
    (∀ c, τ (algebraMap k _ c) ∈ Set.range (algebraMap k T.KK)) → (∀ z d, T.af (κ d) (τ z) = τ (T.af d z)) →
    ∃ K2 : IntermediateField k T.KK, (K2 : Set T.KK) = τ '' K1 ∧ Sol T r K2) ↔ FreeSolutionsMoveAlongTwist k G r := by
  constructor
  · intro H T σ τ κ B K1 h hS
    obtain ⟨K2, e, h2⟩ := H T K1 hS τ κ (fun c => ⟨_, (h.1 c).symm⟩) fun z d => (h.2.1 d z).symm
    exact ⟨K2, h2, fun z => by rw [← SetLike.mem_coe, e, τ.injective.mem_set_image]; rfl⟩
  · intro H T K1 hS τ κ h1 h2
    choose σ hσ using h1
    obtain ⟨K2, a, b⟩ := H T σ τ κ ∅ K1 ⟨fun c => (hσ c).symm, fun d z => (h2 z d).symm, by simp⟩ hS
    refine ⟨K2, Set.ext fun z => ?_, a⟩
    obtain ⟨z, rfl⟩ := τ.surjective z
    rw [τ.injective.mem_set_image]; exact b z
end ProPGrothendieck.FreeGroupTowers
