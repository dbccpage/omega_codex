import Gln.ArtinConjecture.AllFields.GammaSpaces.Picard.ExactProduct
open CategoryTheory MonoidalCategory Limits AlgebraicTopology
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Pic
open Ch LiftTensorProduct

section
variable (R M V : Type) {N W : Type} [CommRing R] [AddCommGroup M] [Module R M] [DifferentialGrading M] [AddCommGroup V] [Module R V]
  [AddCommGroup N] [Module R N] [DifferentialGrading N] [AddCommGroup W] [Module R W]

structure Split where
  i : V →ₗ[R] M
  r : M →ₗ[R] V
  k : M →ₗ[R] M
  d_i : ∀ v, d (i v) = 0
  r_d : ∀ x, r (d x) = 0
  r_i : ∀ v, r (i v) = v
  i_r : ∀ x, x - i (r x) = d (k x) + k (d x)

variable {R M V}
namespace Split
variable (S : Split R M V) (T : Split R N W)

theorem cycle {x} (h : d x = 0) : S.i (S.r x) = x - d (S.k x) := by rw [show d (S.k x) = x - S.i (S.r x) by simp [S.i_r, h], sub_sub_cancel]

theorem apply {x} (f : M →ₗ[R] N) (c : ∀ x, d (f x) = f (d x)) (h : d x = 0) : T.r (f (S.i (S.r x))) = T.r (f x) := by
  simp [S.cycle h, ← c, T.r_d]

def along (e : V ≃ₗ[R] W) : Split R M W :=
  ⟨S.i ∘ₗ e.symm.toLinearMap, e.toLinearMap ∘ₗ S.r, S.k, fun _ => S.d_i _, by simp [S.r_d], by simp [S.r_i], by simp [S.i_r]⟩

theorem quasiIso_iff_bijective_retract_comp (f : M →ₗ[R] N) (c : ∀ x, d (f x) = f (d x)) : IsQuasiIsomorphism f ↔ Function.Bijective (T.r ∘ₗ f ∘ₗ S.i) := by
  have z (v) : d (f (S.i v)) = 0 := by simp [c, S.d_i]
  simp only [Function.Bijective, injective_iff_map_eq_zero, Function.Surjective, LinearMap.comp_apply]
  refine ⟨fun q => ⟨fun v e => ?_, fun w => ?_⟩, fun b => ⟨fun x y h e => ?_, fun y h => ?_⟩⟩
  · obtain ⟨x, e⟩ := q.inj (S.i v) _ (S.d_i v) (sub_eq_zero.1 (by rw [← T.cycle (z v), e, map_zero])).symm
    rw [← S.r_i v, ← e, S.r_d]
  · obtain ⟨x, y, h, e⟩ := q.surj _ (T.d_i w)
    exact ⟨S.r x, by simp [S.apply T f c h, e, T.r_d, T.r_i]⟩
  · exact ⟨S.k x, (sub_eq_zero.1 (by rw [← S.cycle h, b.1 (S.r x) (by rw [S.apply T f c h, ← e, T.r_d]), map_zero])).symm⟩
  · obtain ⟨v, e⟩ := b.2 (T.r y)
    replace e := congrArg T.i e
    rw [T.cycle h, T.cycle (z v)] at e
    exact ⟨S.i v, T.k (f (S.i v)) - T.k y, S.d_i v, by rw [map_sub]; linear_combination (norm := abel) e⟩

theorem d_tmul_i (hM : IsDifferentialGraded R M) (hN : IsDifferentialGraded R N) (w) : ∀ x : M, d (x ⊗ₜ[R] T.i w) = d x ⊗ₜ T.i w :=
  KunnethModels.ind hM (fun n x a => by simp [d_tmul hM hN a, T.d_i]) fun _ _ a b => by simp only [TensorProduct.add_tmul, map_add, a, b]

def tensor (hM : IsDifferentialGraded R M) (hN : IsDifferentialGraded R N) : Split R (TensorProduct R M N) (TensorProduct R V W) where
  i := TensorProduct.map S.i T.i
  r := TensorProduct.map S.r T.r
  k := TensorProduct.map S.k (T.i ∘ₗ T.r) + TensorProduct.map (sgn hM) T.k
  d_i v := by induction v <;> simp [T.d_tmul_i hM hN, S.d_i, *]
  r_d := KunnethModels.ind₂ hM hN (fun _ _ x a y _ => by rw [d_tmul hM hN a, map_add, map_zsmul]; simp [r_d]) fun _ _ a b => by simp [a, b]
  r_i v := by induction v <;> simp [r_i, *]
  i_r z := by
    simp only [LinearMap.add_apply, map_add]
    rw [add_add_add_comm, ← htpy_eq hM hN hN (f := .id) (g := T.i ∘ₗ T.r) T.i_r]
    revert z
    refine KunnethModels.ind₂ hM hN (fun _ _ x a y _ => ?_) fun _ _ a b => by simp only [map_add]; linear_combination (norm := abel) a + b
    rw [d_tmul hM hN a, map_add, map_zsmul]
    simp [T.d_tmul_i hM hN, r_d, ← TensorProduct.add_tmul, ← S.i_r, TensorProduct.sub_tmul]
end Split

theorem exists_split {K : Type} [Field K] [Module K M] (h : IsDifferentialGraded K M) : Nonempty (Σ V : ModuleCat.{0} K, Split K M V) := by
  obtain ⟨D, hD⟩ : ∃ D : M →ₗ[K] M, ∀ x, D x = d x := ⟨⟨⟨d, map_add _⟩, h.d_smul⟩, fun _ => rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : M →ₗ[K] M, ∀ x, D (k (D x)) = D x := by
    obtain ⟨s, e⟩ := D.rangeRestrict.exists_rightInverse_of_surjective D.range_rangeRestrict
    obtain ⟨k, rfl⟩ := s.exists_extend
    exact ⟨k, fun x => congrArg Subtype.val (LinearMap.congr_fun e ⟨_, x, rfl⟩)⟩
  simp only [hD] at hk
  let π : M →ₗ[K] M := (1 - D * k) * (1 - k * D)
  refine ⟨⟨.of K (LinearMap.range π), Submodule.subtype _, π.rangeRestrict, k - k * k * D, ?_, fun x => Subtype.ext ?_, ?_, fun x => ?_⟩⟩
  · rintro ⟨_, x, rfl⟩; change d (π x) = 0; simp [π, hD, hk, h.dd]
  · change π (d x) = 0; simp [π, hD, hk, h.dd]
  · rintro ⟨_, x, rfl⟩; apply Subtype.ext; change π (π x) = π x; simp [π, hD, hk, h.dd]
  · change x - π x = _; simp [π, hD, h.dd]; abel
end

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G]

variable (p) in
theorem exists_total : ∃ (h : ChainComplex (ModuleCat.{0} (ZMod p)) ℕ ⥤ ModuleCat.{0} (ZMod p)) (S : ∀ C, Split (ZMod p) (Tot C) (h.obj C)),
    h.Additive ∧ ∀ A B (f : A ⟶ B), (h.map f).hom = (S B).r ∘ₗ Tot.map f ∘ₗ (S A).i := by
  have S (C : ChainComplex (ModuleCat.{0} (ZMod p)) ℕ) : Σ V : ModuleCat.{0} (ZMod p), Split (ZMod p) (Tot C) V := (exists_split (Tot.isDifferentialGraded_tot C)).some
  refine ⟨⟨fun C => (S C).1, fun {A B} f => ModuleCat.ofHom ((S B).2.r ∘ₗ Tot.map f ∘ₗ (S A).2.i), fun _ => ?_, fun f g => ?_⟩, fun C => (S C).2,
    ⟨fun {A B f g} => ?_⟩, fun _ _ _ => rfl⟩
  · ext; simp [Split.r_i]
  · ext v
    exact (congrArg (S _).2.r (Tot.map_comp f g _)).trans
      (Split.apply _ _ _ (Tot.isHom_map g).comm (by rw [(Tot.isHom_map f).comm, Split.d_i, map_zero])).symm
  · have this (x) : Tot.map (f + g) x = Tot.map f x + Tot.map g x := by induction x using Tot.induct <;> simp [*]; abel
    ext v
    exact (congrArg (S _).2.r (this _)).trans (map_add ..)

variable [Preadditive (HomotopyCategoryOfSpectra p (SingleObj G))]

variable (p G) in
structure Total where
  h : HomotopyCategoryOfSpectra p (SingleObj G) ⥤ ModuleCat.{0} (ZMod p)
  additive : h.Additive
  reflects : h.ReflectsIsomorphisms
  S : ∀ A, Split (ZMod p) ((lc p A).M (.star G)) (h.obj ((FlatGammaDiagram.ho p _).obj A))
  map : ∀ {A B} (φ : A ⟶ B) v, h.map ((FlatGammaDiagram.ho p _).map φ) v = (S B).r (lf p φ _ ((S A).i v))

attribute [instance] Total.additive Total.reflects

variable (p G) in
theorem nonempty_total : Nonempty (Total p G) := by
  obtain ⟨t, S, _, ht⟩ := exists_total p
  have iso {A B} (f : A ⟶ B) : IsIso (t.map f) ↔ QuasiIso f := by
    rw [← Tot.totMap_quasiIso_iff, (S A).quasiIso_iff_bijective_retract_comp (S B) _ (Tot.isHom_map f).comm, ← ht, ConcreteCategory.isIso_iff_bijective]
  let ev := (evaluation (SingleObj G) GSp).obj (.star G)
  obtain ⟨h, ⟨e⟩⟩ : ∃ h, Nonempty (toHo p _ ⋙ h ≅ (ev ⋙ ch (ZMod p)) ⋙ t) := ⟨_, ⟨Localization.fac (W := stableHomologyEquivalences p _) _ (fun _ _ f w => (iso _).2 (w _)) _⟩⟩
  have a := additive_of e.symm fun _ _ => inferInstance
  have r : h.ReflectsIsomorphisms := ⟨fun φ i => by
    obtain ⟨A, B, f, a, b, -, rfl⟩ := exists_model φ
    rw [h.map_comp, h.map_comp, isIso_comp_left_iff, isIso_comp_right_iff] at i
    have := Localization.inverts (toHo p _) (stableHomologyEquivalences p _) f fun _ => (iso _).1 ((NatIso.isIso_map_iff e f).1 i)
    infer_instance⟩
  have k (F F' : FlatGammaDiagram (SingleObj G) ⥤ _) (η : F ⟶ F') (q : ∀ A, QuasiIso (η.app A)) (H) (e : H ≅ F ⋙ t) :
      ∃ S : ∀ A, Split (ZMod p) (Tot (F'.obj A)) (H.obj A), ∀ A B (φ : A ⟶ B) v, H.map φ v = (S B).r (Tot.map (F'.map φ) ((S A).i v)) := by
    have : IsIso (Functor.whiskerRight η t) := (NatTrans.isIso_iff_isIso_app _).2 fun A => (iso _).2 (q A)
    replace e := e ≪≫ asIso (Functor.whiskerRight η t)
    refine ⟨fun A => (S _).along (e.app A).symm.toLinearEquiv, fun A B φ v => ?_⟩
    rw [← NatIso.naturality_2 e φ]
    exact congrArg (e.inv.app B) (LinearMap.congr_fun (ht _ _ (F'.map φ)) (e.hom.app A v))
  obtain ⟨S, hS⟩ := k _ _ (Functor.whiskerLeft (FlatGammaDiagram.ι ⋙ ev) (Functor.whiskerRight (resolvedToUnderivedChains (ZMod p)) (alternatingFaceMapComplex _)))
    (fun A => quasiIso_resolvedToUnderivedChains _ (FlatGammaDiagram.flat A _)) (FlatGammaDiagram.ho p _ ⋙ h) (Functor.isoWhiskerLeft FlatGammaDiagram.ι e)
  exact ⟨h, a, r, S, hS _ _⟩

namespace Total
variable (T : Total p G)

theorem exists_cross (A B : FlatGammaDiagram (SingleObj G)) : ∃ e : T.h.obj ((FlatGammaDiagram.ho p _).obj A) ⊗ T.h.obj ((FlatGammaDiagram.ho p _).obj B) ≅ T.h.obj ((FlatGammaDiagram.ho p _).obj (A ⊗ B)),
    ∀ v w, e.hom (v ⊗ₜ w) = (T.S _).r (sh p A B _ ((T.S A).i v ⊗ₜ (T.S B).i w)) := by
  have q := isDiagramQuasiIso_sh p A B
  generalize sh p A B = s at q
  exact ⟨(LinearEquiv.ofBijective _ ((((T.S A).tensor (T.S B) ((lc p A).isDG _) ((lc p B).isDG _)).quasiIso_iff_bijective_retract_comp (T.S (A ⊗ B)) (SphericalLifts.lm q.1.1 _)
    (q.1.comm _)).1 (q.2 _))).toModuleIso, fun _ _ => rfl⟩

theorem cross_nat {A A' : FlatGammaDiagram (SingleObj G)} (φ : A ⟶ A') (B v w) :
    (T.S _).r (sh p A' B _ ((T.S A').i (T.h.map ((FlatGammaDiagram.ho p _).map φ) v) ⊗ₜ (T.S B).i w)) =
    T.h.map ((FlatGammaDiagram.ho p _).map (φ ▷ B)) ((T.S _).r (sh p A B _ ((T.S A).i v ⊗ₜ (T.S B).i w))) := by
  have lin {X Y : SphereSpectrum.Cx p (SingleObj G)} {f} (m : IsChainMapOverId X Y 0 f) : ∃ g : _ →ₗ[ZMod p] _, (∀ x, f (.star G) x = g x) ∧ ∀ x, d (g x) = g (d x) :=
    ⟨SphericalLifts.lm m.1 _, fun _ => rfl, m.comm _⟩
  have k (A) : ∃ g : _ →ₗ[ZMod p] _, (∀ x, sh p A B (.star G) (x ⊗ₜ (T.S B).i w) = g x) ∧ ∀ x, d (g x) = g (d x) :=
    let ⟨g, e, c⟩ := lin (isDiagramQuasiIso_sh p A B).1
    ⟨g ∘ₗ (TensorProduct.mk _ _ _).flip ((T.S B).i w), fun _ => e _, fun x => (c _).trans (congrArg g ((T.S B).d_tmul_i ((lc p A).isDG _) ((lc p B).isDG _) w x))⟩
  choose g e c using k
  obtain ⟨a, ea, ca⟩ := lin (isChainMapOverId_flat_chain_map p φ)
  obtain ⟨b, eb, cb⟩ := lin (isChainMapOverId_flat_chain_map p (φ ▷ B))
  rw [T.map, T.map, e, e, ea, eb, Split.apply _ _ _ (c A') (by rw [ca, Split.d_i, map_zero]), Split.apply _ _ _ cb (by rw [c, Split.d_i, map_zero]),
    ← e, ← e, ← ea, ← eb, ← tensorHom_id, sh_nat, lf_id_apply]

theorem kunneth [MonoidalCategory (HomotopyCategoryOfSpectra p (SingleObj G))] [(FlatGammaDiagram.ho p (SingleObj G)).Monoidal] (X) :
    Nonempty (T.h ⋙ tensorRight (T.h.obj X) ≅ tensorRight X ⋙ T.h) := by
  obtain ⟨B, ⟨i⟩, ⟨j⟩⟩ := FlatGammaDiagram.exists_right X
  choose e he using (T.exists_cross · B)
  refine ⟨Functor.isoWhiskerLeft _ ((tensoringRight _).mapIso (T.h.mapIso i.symm)) ≪≫
    Localization.liftNatIso (FlatGammaDiagram.ho p _) (FlatGammaDiagram.W p _) (FlatGammaDiagram.ho p _ ⋙ T.h ⋙ tensorRight (T.h.obj ((FlatGammaDiagram.ho p _).obj B))) (FlatGammaDiagram.ho p _ ⋙ tensorRight X ⋙ T.h) _ _
      (?_ ≪≫ Functor.isoWhiskerRight j.symm T.h ≪≫ Functor.associator ..)⟩
  refine NatIso.ofComponents e fun {A A'} φ => ModuleCat.MonoidalCategory.tensor_ext fun v w => ?_
  have := T.cross_nat φ B v w
  rw [← he, ← he] at this
  exact this

end Total

section
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] {k : Type} [Field k] {h : C ⥤ ModuleCat.{0} k} [h.ReflectsIsomorphisms]
  {K : CocommComonoid C} {V : ModuleCat.{0} k} (E : h ⋙ tensorRight V ≅ tensorRight K.X ⋙ h)
include E

theorem triv_of_homology {L} {s : K.X ⟶ L} (l) [IsIso l] (e : h.map s = h.map K.e ≫ l) : K.Triv s := by
  obtain ⟨F, hF⟩ : ∃ F : ∀ L, h.obj L ⊗ V ≅ h.obj (L ⊗ K.X), ∀ {L} (s : K.X ⟶ L), (F _).inv ≫ h.map s ▷ V ≫ (F _).hom = h.map (s ▷ K.X) :=
    ⟨E.app, fun s => NatIso.naturality_1 E s⟩
  have u : K.pr K.e (𝟙 _) = (λ_ _).inv := (Iso.comp_hom_eq_id _).1 K.m_e
  rw [CocommComonoid.Triv, ← isIso_iff_of_reflects_iso _ h, show h.map (K.pr s (𝟙 _)) = h.map (K.pr K.e (𝟙 _)) ≫ (F _).inv ≫ l ▷ V ≫ (F _).hom by
    simp [CocommComonoid.pr, ← hF, e], u]
  infer_instance

theorem reflects_of_homology [Nontrivial V] : (tensorRight K.X).ReflectsIsomorphisms := by
  refine ⟨fun f i => (isIso_iff_of_reflects_iso f h).1 ((ConcreteCategory.isIso_iff_bijective _).2 ?_)⟩
  have := (ConcreteCategory.isIso_iff_bijective _).1 ((NatIso.isIso_map_iff E f).2 (h.map_isIso ((tensorRight K.X).map f)))
  exact (Module.FaithfullyFlat.lTensor_bijective_iff_bijective k V (h.map f).hom).1 ((LinearMap.lTensor_bij_iff_rTensor_bij ..).2 this)
end

end ArtinAllFields.GammaSpaceModel.Pic
