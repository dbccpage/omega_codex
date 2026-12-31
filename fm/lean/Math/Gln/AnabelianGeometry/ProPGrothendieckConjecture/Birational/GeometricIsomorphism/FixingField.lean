import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.LineAutomorphismStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.CharacterExtension

noncomputable section
namespace ProPGrothendieck.Birational₂
open IntermediateField ProPGrothendieck.RestrictedRamification
variable {X Y : Fd} (α : X.G ≃ₜ* Y.G) (φ : X.Ω ≃ₐ[X.kb] X.Ω)
theorem a0_fin : ∃ S : Finset X.Ω, ∀ g : X.G, (∀ x ∈ S, g x = x) → ∀ a ∈ X.F, g (φ a) = φ a := by
  classical
  obtain ⟨A, e⟩ := X.fg
  refine ⟨A.image φ, fun g h => e.ge.trans ((adjoin_le_iff (T := (RingHom.eqLocusField (g.toRingEquiv.toRingHom.comp φ.toRingEquiv.toRingHom) φ.toRingEquiv.toRingHom).toIntermediateField fun c => ?_)).2
    fun a m => show g (φ a) = φ a from h _ (Finset.mem_image_of_mem _ m))⟩
  show g (φ _) = φ _
  rw [show φ (algebraMap X.L X.Ω c) = algebraMap X.L X.Ω c from φ.commutes (algebraMap X.L X.kb c)]
  exact g.commutes (algebraMap X.L X.F c)
def A0E (E : IntermediateField Y.L Y.Ω) : Prop := Y.F ≤ E ∧ ∀ g : X.G, (∀ x ∈ E, α g x = x) ↔ ∀ a ∈ X.F, g (φ a) = φ a
theorem a0_fld : ∃ E : IntermediateField Y.L Y.Ω, E.FG ∧ Algebra.trdeg Y.L E ≠ 0 ∧ Algebra.IsAlgebraic E Y.Ω ∧ A0E α φ E := by
  obtain ⟨S, h⟩ := a0_fin φ
  have : IsAlgClosure Y.F Y.Ω := ⟨inferInstance, inferInstance⟩
  have : IsGalois Y.F Y.Ω := {}
  let U : Subgroup X.G := _root_.fixingSubgroup _ (φ '' X.F)
  have u : ∀ g, g ∈ U ↔ ∀ a ∈ X.F, g (φ a) = φ a := fun g => (_root_.mem_fixingSubgroup_iff _).trans Set.forall_mem_image
  have o : IsOpen (U.comap α.symm.toMulEquiv.toMonoidHom : Set Y.G) := (Subgroup.isOpen_of_mem_nhds U (g := 1) (((Filter.eventually_all_finset S).2 fun x _ => eventually_algEquiv_apply_eq₃ 1 x).mono
    fun g a => (u g).2 (h g a))).preimage α.symm.continuous_toFun
  obtain ⟨M, hM⟩ : ∃ M : IntermediateField Y.F Y.Ω, M.fixingSubgroup = U.comap α.symm.toMulEquiv.toMonoidHom := ⟨_, InfiniteGalois.fixingSubgroup_fixedField ⟨_, Subgroup.isClosed_of_isOpen _ o⟩⟩
  have := (InfiniteGalois.isOpen_iff_finite M).1 (by rw [hM]; exact o)
  have : Algebra.EssFiniteType Y.L Y.F := essFiniteType_iff.2 Y.fg
  have f : Algebra.EssFiniteType Y.L M := .comp Y.L Y.F M
  have a : Algebra.IsAlgebraic M Y.Ω := Algebra.IsAlgebraic.tower_top (K := Y.F) M
  refine ⟨M.restrictScalars Y.L, essFiniteType_iff.1 f, fun z => Y.tr (nonpos_iff_eq_zero.1 ((trdeg_le_of_injective (IsScalarTower.toAlgHom Y.L Y.F M) (algebraMap Y.F M).injective).trans z.le)), a,
    fun x m => M.algebraMap_mem ⟨x, m⟩, fun g => (M.mem_fixingSubgroup_iff (α g)).symm.trans ?_⟩
  rw [hM, ← u]
  exact iff_of_eq (congrArg (· ∈ U) (α.symm_apply_apply g))
def A0R (s s' : Y.Ω → Y.Ω) : Prop := ∃ g h : X.G, α g = s ∧ α h = s' ∧ ∀ x, φ (g x) = h (φ x)
variable {α φ}
theorem fixingFieldRelation_symm {s s'} : A0R α φ s s' → A0R α φ.symm s' s := fun ⟨g, h, a, b, c⟩ => ⟨h, g, b, a, fun x => φ.symm_apply_eq.2 (by rw [c, φ.apply_symm_apply])⟩
theorem fixingFieldRelation_right_unique {s s' s''} : A0R α φ s s' → A0R α φ s s'' → s' = s'' := by
  rintro ⟨g, h, rfl, rfl, c⟩ ⟨g', h', a, rfl, c'⟩
  obtain rfl := α.injective (DFunLike.coe_injective a)
  rw [show h = h' from AlgEquiv.ext (φ.surjective.forall.2 fun x => (c x).symm.trans (c' x))]
theorem a0_mu {s s' t t'} : A0R α φ s s' → A0R α φ t t' → A0R α φ (s ∘ t) (s' ∘ t') := by
  rintro ⟨g, h, rfl, rfl, c⟩ ⟨g', h', rfl, rfl, c'⟩
  exact ⟨g * g', h * h', by rw [map_mul]; rfl, by rw [map_mul]; rfl, fun x => (c _).trans (congrArg h (c' x))⟩
theorem a0_map {E E' : IntermediateField Y.L Y.Ω} [Algebra.IsAlgebraic E Y.Ω] (e : A0E α φ.symm E) (e' : A0E α φ E') :
    ∃ f : (Y.Ω ≃ₐ[E] Y.Ω) → (Y.Ω ≃ₐ[E'] Y.Ω), Continuous f ∧ ∀ s : Y.Ω ≃ₐ[E] Y.Ω, A0R α φ s (f s) := by
  let r : (Y.Ω ≃ₐ[E] Y.Ω) → Y.G := fun s => .ofRingEquiv (f := s.toRingEquiv) fun x => s.commutes ⟨x, e.1 x.2⟩
  have cr : Continuous fun s => α.symm (r s) := α.symm.continuous_toFun.comp (continuous_algEquiv_of_eventually_eq₂ r eventually_algEquiv_apply_eq₃)
  let h : (Y.Ω ≃ₐ[E] Y.Ω) → X.G := fun s => .ofRingEquiv (f := (φ.symm.toRingEquiv.trans (α.symm (r s)).toRingEquiv).trans φ.toRingEquiv) fun x =>
    φ.eq_symm_apply.1 ((e.2 _).1 (fun y m => by rw [α.apply_symm_apply]; exact s.commutes ⟨y, m⟩) x x.2)
  have k : ∀ s x, φ (α.symm (r s) x) = h s (φ x) := fun s x => congrArg (fun y => φ (α.symm (r s) y)) (φ.symm_apply_apply x).symm
  have ch : Continuous fun s => α (h s) := α.continuous_toFun.comp (continuous_algEquiv_of_eventually_eq₂ h fun t z => ((cr.tendsto t).eventually (eventually_algEquiv_apply_eq₃ _ (φ.symm z))).mono fun s q => congrArg φ q)
  exact ⟨fun s => .ofRingEquiv (f := (α (h s)).toRingEquiv) fun x => (e'.2 _).2 (fun a m => (k s a).symm.trans (congrArg φ ((α.symm (r s)).commutes ⟨a, m⟩))) x x.2,
    continuous_algEquiv_of_eventually_eq₂ _ fun t z => (ch.tendsto t).eventually (eventually_algEquiv_apply_eq₃ _ z), fun s => ⟨_, _, by rw [α.apply_symm_apply]; rfl, rfl, k s⟩⟩
theorem a0_holds : A0 := by
  intro X Y α _ py kp φ
  obtain ⟨E, f1, d, _, e⟩ := a0_fld α φ.symm
  obtain ⟨E', f2, -, _, e'⟩ := a0_fld α φ
  obtain ⟨f, cf, hf⟩ := a0_map e e'
  obtain ⟨b, cb, hb⟩ := a0_map (φ := φ.symm) e' e
  have bf : ∀ s, b (f s) = s := fun s => DFunLike.coe_injective (fixingFieldRelation_right_unique (hb _) (fixingFieldRelation_symm (hf s)))
  have ge : ∀ g h : X.G, (∀ x, φ (g x) = h (φ x)) → h⁻¹ * g ∈ Ge X.F := fun g h c => (_root_.mem_fixingSubgroup_iff _).2 fun x (a : IsAlgebraic X.L x) => h.symm_apply_eq.2 (by
    have := c x
    rwa [show φ x = x from φ.commutes ⟨x, mem_algebraicClosure_iff.2 a⟩, show φ (g x) = g x from φ.commutes ⟨_, mem_algebraicClosure_iff.2 (a.algHom (g.restrictScalars X.L).toAlgHom)⟩] at this)
  obtain ⟨θ, t1, t2⟩ := py Y.Ω Y.Ω E' E .refl ⟨⟨⟨b, f, fun s => DFunLike.coe_injective (fixingFieldRelation_right_unique (hf _) (fixingFieldRelation_symm (hb s))), bf⟩,
    fun s t => DFunLike.coe_injective (fixingFieldRelation_right_unique (hb (s * t)) (a0_mu (hb s) (hb t) :) :)⟩, cb, cf⟩ f2 f1 d fun s x y q => by
      obtain ⟨g, h, u, v, c⟩ := fixingFieldRelation_symm (hb s)
      have := (_root_.mem_fixingSubgroup_iff _).1 ((kp _).2 (ge g h c)) x (mem_algebraicClosure_iff.1 x.2)
      rw [map_mul, map_inv] at this
      exact q.trans ((congrFun u _).symm.trans (((α h).symm_apply_eq.1 this).trans (congrFun v _)))
  obtain ⟨S, hS⟩ := a0_fin φ.symm
  refine ⟨.ofRingEquiv (f := θ) t1, S, fun g m o => ?_⟩
  let s : Y.Ω ≃ₐ[E] Y.Ω := .ofRingEquiv (f := (α g).toRingEquiv) fun x => (e.2 g).2 (hS g o) x x.2
  obtain ⟨g', h, u, v, c⟩ := hf s
  obtain rfl : g' = g := α.injective (DFunLike.coe_injective u)
  refine ⟨h, by simpa using mul_mem m (inv_mem (ge _ h c)), c, fun x => ?_⟩
  have : θ (b (f s) x) = _ := t2 (f s) x
  rwa [bf, ← v] at this
end ProPGrothendieck.Birational₂
