import Gln.ArtinConjecture.AllFields.GammaSpaces.TwistedChains.BaseChange
import Gln.ArtinConjecture.AllFields.GammaSpaces.SphericalWittVectors.RadicalIdeals
open CategoryTheory Limits HomologicalComplex
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Twist

variable {R R' ι A : Type} [CommRing R] [CommRing R'] [CommGroup A] {r : R →+* R'} {𝒞 : Type*} [Category* 𝒞]

theorem exists_uni (F : 𝒞 ⥤ ModuleChainComplex R) (T : ι → (F ⟶ F)) (χ : ι → R') (P : ∀ (M : ModuleCat.{0} R) (N : ModuleCat.{0} R'), (M →ₛₗ[r] N) → Prop)
    (h : ∀ X n, ∃ (N : ModuleCat.{0} R') (π : (F.obj X).X n →ₛₗ[r] N), IsCo (fun a x => ((T a).app X).f n x) χ π ∧ P _ _ π) :
    ∃ (G : 𝒞 ⥤ ModuleChainComplex R') (π : Uni r F G (fun a => (T a).app) χ), ∀ X n, P _ _ ((π.app X).f n) := by
  choose N π h hP using h
  have ex {X Y : 𝒞} {i j} (g : (F.obj X).X i ⟶ (F.obj Y).X j) (c : ∀ a x, g (((T a).app X).f i x) = ((T a).app Y).f j (g x)) :
      ∃ g' : N X i ⟶ N Y j, ∀ x, g' (π X i x) = π Y j (g x) := by
    obtain ⟨g', e⟩ := (h X i).lift _ ((π Y j).comp g.hom) fun a x => (congrArg (π Y j) (c a x)).trans ((h Y j).act a _)
    exact ⟨ModuleCat.ofHom g', e⟩
  have ext {X : 𝒞} {i V} {a b : N X i ⟶ V} (e : ∀ x, a (π X i x) = b (π X i x)) : a = b :=
    ConcreteCategory.hom_ext _ _ ((h X i).ext a.hom b.hom e)
  choose d hd using fun X i j => ex ((F.obj X).d i j) fun a => d_f _ i j
  choose m hm using fun X Y (f : X ⟶ Y) i => ex ((F.map f).f i) fun a x => congrArg (·.f i x) ((T a).naturality f).symm
  let G : 𝒞 ⥤ ModuleChainComplex R' :=
    { obj X := ⟨N X, d X, fun i j e => ext (by simp [hd, (F.obj X).shape i j e]), fun i j k _ _ => ext (by simp [hd, d_d])⟩
      map f := ⟨m _ _ f, fun i j _ => ext (by simp [hd, hm, d_f])⟩
      map_id X := hom_ext _ _ fun i => ext (by simp [hm])
      map_comp f g := hom_ext _ _ fun i => ext (by simp [hm]) }
  exact ⟨G, ⟨fun X => ⟨π X, hd X⟩, hm _ _, h⟩, hP⟩

abbrev Coinv (r : R →+* R') (F : 𝒞 ⥤ ModuleChainComplex R) (G : 𝒞 ⥤ ModuleChainComplex R') (T : A →* End F) (χ : A →* R') := Uni r F G (fun a => (T a).app) χ

theorem exists_groupRing (F : 𝒞 ⥤ ModuleChainComplex R) (T : A →* End F) : ∃ (G : 𝒞 ⥤ ModuleChainComplex (MonoidAlgebra R A))
    (π : Coinv (algebraMap _ _) F G T (MonoidAlgebra.of R A)), ∀ X n, Function.Bijective ((π.app X).f n) := by
  have key (M : ModuleCat.{0} R) (ρ : Representation R A M) : ∃ (N : ModuleCat.{0} (MonoidAlgebra R A))
      (π : M →ₛₗ[algebraMap R (MonoidAlgebra R A)] N), IsCo (fun a x => ρ a x) (MonoidAlgebra.of R A) π ∧ Function.Bijective π := by
    refine ⟨.of _ ρ.asModule, ⟨ρ.asModuleEquiv.symm.toAddHom, ρ.asModuleEquiv_symm_map_smul⟩, ⟨ρ.asModuleEquiv_symm_map_rho,
      eq_top_iff.2 fun x _ => Submodule.subset_span ⟨x, rfl⟩, fun N _ _ g hg => ?_⟩, Function.bijective_id⟩
    have (l : MonoidAlgebra R A) (x : M) : g (ρ.asAlgebraHom l x) = l • g x := by
      refine l.induction_on (motive := fun l => g (ρ.asAlgebraHom l x) = l • g x) (fun a => ?_) (fun a b ha hb => ?_) fun c a ha => ?_
      · rw [ρ.asAlgebraHom_of, hg]
      · simp [ha, hb, add_smul]
      · rw [map_smul, LinearMap.smul_apply, map_smulₛₗ, ha, Algebra.smul_def, mul_smul]
    exact ⟨⟨g.toAddHom, this⟩, fun _ => rfl⟩
  exact exists_uni F (fun a => T a) _ (fun _ _ π => Function.Bijective π) fun X n =>
    key _ ((ModuleCat.endRingEquiv _).toMonoidHom.comp ((((evaluation _ _).obj X ⋙ eval _ _ n).mapEnd F).comp T))

structure IsLoc (S : Submonoid R) {M : ModuleCat.{0} R} {N : ModuleCat.{0} R'} (π : M →ₛₗ[r] N) : Prop where
  surj : ∀ y, ∃ s ∈ S, ∃ x, π x = r s • y
  inj : ∀ x, π x = 0 → ∃ s ∈ S, s • x = 0

theorem SMap.isLocalization_homology_map {S : Submonoid R} {C : ModuleChainComplex R} {D : ModuleChainComplex R'} (u : SMap r C D) (h : ∀ n, IsLoc S (u.f n)) (n : ℕ) : IsLoc S (u.hmg n) := by
  refine ⟨fun k => ?_, fun k e => ?_⟩
  · obtain ⟨y, b⟩ := Cls.of_class k
    obtain ⟨s, hs, x, e⟩ := (h n).surj y
    obtain ⟨t, ht, e'⟩ := (h _).inj (C.d n (n - 1) x) (by rw [← u.comm, e, map_smul, b.cycle, smul_zero])
    obtain ⟨l, a⟩ := Cls.of_cycle (x := t • x) (by rwa [map_smul])
    exact ⟨t * s, mul_mem ht hs, l, (u.cls a).unique (b.smul _) (by simp [e, mul_smul])⟩
  · obtain ⟨x, a⟩ := Cls.of_class k
    obtain ⟨y, hy⟩ := (u.cls a).eq_zero_iff.1 e
    obtain ⟨s, hs, z, e⟩ := (h _).surj y
    obtain ⟨t, ht, e'⟩ := (h _).inj (C.d _ n z - s • x) (by simp [← u.comm, e, hy])
    exact ⟨t * s, mul_mem ht hs, (a.smul _).eq_zero_iff.2 ⟨t • z, by simpa only [map_smul, smul_sub, sub_eq_zero, mul_smul] using e'⟩⟩

theorem exists_loc (F : 𝒞 ⥤ ModuleChainComplex R) (S : Submonoid R) : ∃ (G : 𝒞 ⥤ ModuleChainComplex (_root_.Localization S)) (π : ComplexFunctorBaseChange (algebraMap _ _) F G),
    ∀ X n, IsLoc S ((π.app X).hmg n) := by
  obtain ⟨G, π, h⟩ := exists_uni (r := algebraMap R (_root_.Localization S)) F Empty.elim Empty.elim (fun _ _ π => IsLoc S π) fun X n => by
    let f := LocalizedModule.mkLinearMap S ((F.obj X).X n)
    have b := IsLocalizedModule.isBaseChange S (_root_.Localization S) f
    refine ⟨.of _ (LocalizedModule S ((F.obj X).X n)), ⟨f.toAddHom, fun a x => (f.map_smul a x).trans (algebraMap_smul _ a _).symm⟩,
      ⟨fun a => a.elim, Submodule.eq_top_iff'.2 fun y => ?_, fun N _ _ g _ => ?_⟩, fun y => ?_, fun x e => ?_⟩
    · exact b.inductionOn y (fun x => Submodule.subset_span ⟨x, rfl⟩) (fun _ _ => Submodule.smul_mem _ _) fun _ _ => add_mem
    · let := Module.compHom N (algebraMap R (_root_.Localization S))
      have : IsScalarTower R (_root_.Localization S) N := .of_algebraMap_smul fun _ _ => rfl
      exact ⟨b.lift ⟨g.toAddHom, g.map_smulₛₗ⟩, b.lift_eq _⟩
    · obtain ⟨⟨x, s⟩, e⟩ := IsLocalizedModule.surj S f y
      exact ⟨s, s.2, x, e.symm.trans (algebraMap_smul (_root_.Localization S) s.1 y).symm⟩
    · obtain ⟨s, e⟩ := (IsLocalizedModule.eq_zero_iff S f).1 e
      exact ⟨s, s.2, e⟩
  exact ⟨G, ⟨π.app, π.nat, fun X n => by unfold IsBC; convert π.isCo X n⟩, fun X => SMap.isLocalization_homology_map _ (h X)⟩

variable {F : 𝒞 ⥤ ModuleChainComplex R} {G : 𝒞 ⥤ ModuleChainComplex R'} {T : ι → ∀ X, F.obj X ⟶ F.obj X} {χ : ι → R'} {X Y : 𝒞}

theorem Uni.semilinear_homology_naturality (π : Uni r F G T χ) (f : X ⟶ Y) (n h) :
    homologyMap (G.map f) n ((π.app X).hmg n h) = (π.app Y).hmg n (homologyMap (F.map f) n h) :=
  (Cls.of_class h).elim fun x a => (((π.app X).cls a).map _).unique ((π.app Y).cls (a.map _)) (π.nat f n x)

theorem Uni.semilinear_homology_action (π : Uni r F G T χ) (c : ι) (n h) : (π.app X).hmg n (homologyMap (T c X) n h) = χ c • (π.app X).hmg n h :=
  (Cls.of_class h).elim fun x a => ((π.app X).cls (a.map _)).unique (((π.app X).cls a).smul _) ((π.isCo X n).act c x)

theorem Uni.quasiIso_of_isLoc (π : Uni r F G T χ) {S : Submonoid R} (u : ∀ s ∈ S, IsUnit (r s)) (h : ∀ X n, IsLoc S ((π.app X).hmg n))
    (f : X ⟶ Y) (hf : QuasiIso (F.map f)) : QuasiIso (G.map f) := by
  simp only [quasiIso_iff, quasiIsoAt_iff_isIso_homologyMap, ConcreteCategory.isIso_iff_bijective] at hf ⊢
  refine fun n => ⟨(injective_iff_map_eq_zero _).2 fun y hy => ?_, fun y => ?_⟩
  · obtain ⟨s, hs, x, e⟩ := (h X n).surj y
    obtain ⟨t, ht, e'⟩ := (h Y n).inj (homologyMap (F.map f) n x) (by rw [← π.semilinear_homology_naturality, e, map_smul, hy, smul_zero])
    have : t • x = 0 := (hf n).1 (by rwa [map_smul, map_zero])
    rw [← (u s hs).smul_eq_zero, ← e, ← (u t ht).smul_eq_zero, ← map_smulₛₗ, this, map_zero]
  · obtain ⟨s, hs, x, e⟩ := (h Y n).surj y
    obtain ⟨x, rfl⟩ := (hf n).2 x
    obtain ⟨v, hv⟩ := (u s hs).exists_left_inv
    exact ⟨v • (π.app X).hmg n x, by rw [map_smul, π.semilinear_homology_naturality, e, smul_smul, hv, one_smul]⟩

variable {p : ℕ} [hp : Fact p.Prime] [IsReduced R] [IsReduced R']

theorem SMap.quasiIso_of_perfect {C : ModuleChainComplex R} {D : ModuleChainComplex R'} (u : SMap r C D) (b : ∀ n, IsBC (u.f n)) (_ : ∀ n, Module.Free R (C.X n))
    (hr : Function.Surjective r) (h0 : (p : R) = 0) (root : ∀ x : R, ∃ y, y ^ p = x) (k : ∀ n (h : C.homology n) a, r a = 0 → a • h = 0) :
    u.IsSemilinearQuasiIso := by
  have k' (n) : Witt.Kills (RingHom.ker r) ⊥ (C.d (n + 1) n).hom (C.d n (n - 1)).hom := fun a ha x hx => by
    obtain ⟨h, c⟩ := Cls.of_cycle (x := x) (by simpa using hx)
    exact ((c.smul a).eq_zero_iff.1 (k n h a ha)).imp fun y e => by simp [← e]
  have z : (C.d 0 (0 - 1)).hom = 0 := LinearMap.ext d_zero
  have := Witt.acyc_of_kills (p := p) (J := ⊥) (I := RingHom.ker r) (L := fun n => C.X n) (fun n => (C.d (n + 1) n).hom)
    ⟨Ideal.isRadical_bot, h0, fun x => (root x).imp fun y e => by simp [e]⟩ (Ideal.isRadical_bot.comap r) bot_le (fun _ => .projective)
    (fun n => d_d C _ _ _) (z ▸ k' 0) fun n => k' (n + 1)
  have (n : ℕ) : Witt.Acyc (RingHom.ker r) ⊥ (C.d (n + 1) n).hom (C.d n (n - 1)).hom := by
    cases n
    exacts [z ▸ this.1, this.2 _]
  refine u.semilinear_quasiIso_of_surjective (fun n => (b n).surjective hr) fun n x e hx => ?_
  obtain ⟨y, hy, e⟩ := this n x (((b n).eq_zero_iff x).1 e) (by simpa using hx)
  exact ⟨y, ((b _).eq_zero_iff y).2 hy, Eq.symm (by simpa [sub_eq_zero] using e)⟩

theorem SMap.of_perfect_loc {Q : Type} [CommRing Q] [Algebra R Q] [IsLocalization ((IsUnit.submonoid R').comap r) Q] [IsReduced Q]
    {ψ : Q →+* R'} (hψ : ∀ x, ψ (algebraMap R Q x) = r x) {C : ModuleChainComplex R} {L : ModuleChainComplex Q} {D : ModuleChainComplex R'} (l : SMap (algebraMap R Q) C L)
    (hl : ∀ n, IsLoc ((IsUnit.submonoid R').comap r) (l.hmg n)) (u : SMap ψ L D) (b : ∀ n, IsBC (u.f n)) (fr : ∀ n, Module.Free Q (L.X n))
    (hr : Function.Surjective r) (h0 : (p : R) = 0) (root : ∀ x : R, ∃ y, y ^ p = x) (k : ∀ n (h : C.homology n) a, r a = 0 → a • h = 0) :
    l.IsSemilinearQuasiIso ∧ u.IsSemilinearQuasiIso := by
  let S := (IsUnit.submonoid R').comap r
  have inv (s) (hs : s ∈ S) (n) : ∃ v : R, ∀ h : C.homology n, v • s • h = h := by
    obtain ⟨v, hv⟩ := IsUnit.exists_left_inv (a := r s) hs
    obtain ⟨v, rfl⟩ := hr v
    exact ⟨v, fun h => by simpa [sub_smul, mul_smul, sub_eq_zero] using k n h (v * s - 1) (by simp [hv])⟩
  have q : l.IsSemilinearQuasiIso := fun n => by
    refine ⟨(injective_iff_map_eq_zero _).2 fun x e => ?_, fun y => ?_⟩
    · obtain ⟨s, hs, e⟩ := (hl n).inj x e
      obtain ⟨v, hv⟩ := inv s hs n
      rw [← hv x, e, smul_zero]
    · obtain ⟨s, hs, x, e⟩ := (hl n).surj y
      obtain ⟨v, hv⟩ := inv s hs n
      exact ⟨v • x, (IsLocalization.map_units Q (⟨s, hs⟩ : S)).smul_left_cancel.1 (by rw [← map_smulₛₗ, smul_comm, hv, e])⟩
  refine ⟨q, u.quasiIso_of_perfect (p := p) b fr (fun y => (hr y).elim fun x e => ⟨_, (hψ x).trans e⟩)
    (by rw [← map_natCast (algebraMap R Q), h0, map_zero]) (fun x => ?_) fun n h a ha => ?_⟩
  · obtain ⟨x, ⟨s, hs⟩, rfl⟩ := IsLocalization.exists_mk'_eq S x
    obtain ⟨⟨x, rfl⟩, s, rfl⟩ := And.intro (root x) (root s)
    exact ⟨IsLocalization.mk' Q x (⟨s, (isUnit_pow_iff hp.out.ne_zero).1 (map_pow r s p ▸ hs)⟩ : S), (IsLocalization.mk'_pow ..).symm⟩
  · obtain ⟨h, rfl⟩ := (q n).2 h
    obtain ⟨⟨x, s⟩, e⟩ := IsLocalization.surj S a
    rw [← (IsLocalization.map_units Q s).smul_eq_zero, smul_smul, mul_comm, e, ← map_smulₛₗ,
      k n h _ (by rw [← hψ, ← e, map_mul, ha, zero_mul]), map_zero]

end ArtinAllFields.GammaSpaceModel.Twist
