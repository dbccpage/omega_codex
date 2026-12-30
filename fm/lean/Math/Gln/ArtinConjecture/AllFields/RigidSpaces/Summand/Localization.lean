import Gln.ArtinConjecture.AllFields.RigidSpaces.ChangeOfCoefficients
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinAllFields.OperatorCalculus.OperatorSummand
open CategoryTheory HomologicalComplex

variable {A R S : Type} [CommRing A] [CommRing R] [CommRing S] {x : A →+* R} {Y Y' : Cx A} {Z Z' Z'' : Cx R} {i : ℤ}

def H (f : Z ⟶ Z') (i : ℤ) : Z.homology i →ₗ[R] Z'.homology i := (homologyMap f i).hom

theorem H_comp (f : Z ⟶ Z') (g : Z' ⟶ Z'') (c) : H (f ≫ g) i c = H g i (H f i c) := by simp [H, homologyMap_comp]

theorem H_id (c) : H (𝟙 Z) i c = c := by simp [H]

def Cls (Z : Cx R) (y : Z.X i) (c : Z.homology i) : Prop := ∃ u, (Z.iCycles i).hom u = y ∧ (Z.homologyπ i).hom u = c

theorem exists_cls (c : Z.homology i) : ∃ y, Cls Z y c :=
  let ⟨u, h⟩ := (ModuleCat.epi_iff_surjective (Z.homologyπ i)).1 inferInstance c
  ⟨_, u, rfl, h⟩

section
variable {y y' : Z.X i} {c c' : Z.homology i}

theorem cls_of_d (h : (Z.d i (i + 1)).hom y = 0) : ∃ c, Cls Z y c :=
  let ⟨u, h⟩ := (ShortComplex.moduleCat_exact_iff _).1
    ((ShortComplex.mk _ _ (Z.iCycles_d i (i + 1))).exact_of_f_is_kernel (Z.cyclesIsKernel i (i + 1) (by simp))) y h
  ⟨_, u, h, rfl⟩

theorem Cls.d (h : Cls Z y c) (j) : (Z.d i j).hom y = 0 := by
  obtain ⟨u, rfl, -⟩ := h
  exact congr($(Z.iCycles_d i j).hom u)

theorem cls_d (Z : Cx R) (i) {j} (b : Z.X j) : Cls Z ((Z.d j i).hom b) 0 :=
  ⟨(Z.toCycles j i).hom b, congr($(Z.toCycles_i j i).hom b), congr($(Z.toCycles_comp_homologyπ j i).hom b)⟩

theorem Cls.exists_d (h : Cls Z y 0) {j} (e : j + 1 = i) : ∃ b, (Z.d j i).hom b = y := by
  obtain ⟨u, rfl, h⟩ := h
  obtain ⟨b, rfl⟩ := (ShortComplex.moduleCat_exact_iff _).1 ((ShortComplex.mk _ _ (Z.toCycles_comp_homologyπ j i)).exact_of_g_is_cokernel
    (Z.homologyIsCokernel j i (by simp [← e]))) u h
  exact ⟨b, congr($(Z.toCycles_i j i).hom b).symm⟩

theorem Cls.unique (h : Cls Z y c) (h' : Cls Z y' c') (e : y = y') : c = c' := by
  obtain ⟨u, rfl, rfl⟩ := h
  obtain ⟨u', rfl, rfl⟩ := h'
  rw [(ModuleCat.mono_iff_injective (Z.iCycles i)).1 inferInstance e]

theorem Cls.map (h : Cls Z y c) (f : Z ⟶ Z') : Cls Z' ((f.f i).hom y) (H f i c) := by
  obtain ⟨u, rfl, rfl⟩ := h
  exact ⟨(cyclesMap f i).hom u, congr($(cyclesMap_i f i).hom u), congr($(homologyπ_naturality f i).hom u).symm⟩

theorem Cls.sub (h : Cls Z y c) (h' : Cls Z y' c') : Cls Z (y - y') (c - c') := by
  obtain ⟨u, rfl, rfl⟩ := h
  obtain ⟨u', rfl, rfl⟩ := h'
  exact ⟨u - u', map_sub _ _ _, map_sub _ _ _⟩

theorem Cls.smul (h : Cls Z y c) (r : R) : Cls Z (r • y) (r • c) := by
  obtain ⟨u, rfl, rfl⟩ := h
  exact ⟨r • u, map_smul _ _ _, map_smul _ _ _⟩

theorem Cls.sum {ι : Type} [Fintype ι] {y : ι → Z.X i} {c : ι → Z.homology i} (h : ∀ k, Cls Z (y k) (c k)) :
    Cls Z (∑ k, y k) (∑ k, c k) := by
  choose u a b using h
  exact ⟨∑ k, u k, by simp only [map_sum, a], by simp only [map_sum, b]⟩

end

theorem H_smul (r : R) (f : Z ⟶ Z') (c) : H (r • f) i c = r • H f i c :=
  let ⟨_, h⟩ := exists_cls c
  (h.map _).unique ((h.map f).smul r) rfl

theorem comm_apply (f : Z ⟶ Z') (j) (y : Z.X i) : (Z'.d i j).hom ((f.f i).hom y) = (f.f j).hom ((Z.d i j).hom y) :=
  congr($(f.comm i j).hom y)

def Thru (f : Z ⟶ Z') (w : Z ⟶ Z) (w' : Z' ⟶ Z') (i : ℤ) : Prop :=
  (∀ y, (Z.d i (i + 1)).hom y = 0 → (f.f i).hom y = 0 → ∀ j, j + 1 = i → ∃ u, (f.f j).hom u = 0 ∧ (w.f i).hom y = (Z.d j i).hom u) ∧
  ∀ y y', (Z'.d i (i + 1)).hom y' = (f.f _).hom y → ∃ u b, (w'.f i).hom y' - (Z'.d (i - 1) i).hom b = (f.f i).hom u

theorem Thru.cone {f : Z ⟶ Z'} {w v w' v'} (h : Thru f w w' i) (k : Thru f v v' (i + 1)) (c₀ : w ≫ f = f ≫ w') (c : v ≫ f = f ≫ v') (y y')
    (d : (Z.d (i + 1) (i + 1 + 1)).hom y = 0) (e : (Z'.d i (i + 1)).hom y' = (f.f _).hom y) :
    ∃ u b, ((w ≫ v).f _).hom y = (Z.d i _).hom u ∧ ((w' ≫ v').f i).hom y' - (Z'.d (i - 1) i).hom b = (f.f i).hom u := by
  obtain ⟨u, b, hu⟩ := h.2 y y' e
  obtain ⟨t, t0, ht⟩ := k.1 ((w.f _).hom y - (Z.d i _).hom u) (by rw [map_sub, comm_apply, d, (cls_d Z _ u).d]; simp) (by
    rw [map_sub, ← comm_apply f, ← hu, map_sub, (cls_d Z' _ b).d, comm_apply, e, sub_zero, sub_eq_zero]
    exact congr(($(c₀).f _).hom y)) i rfl
  refine ⟨(v.f i).hom u + t, (v'.f _).hom b, ?_, ?_⟩
  · rw [map_add, ← ht, comm_apply, map_sub, add_sub_cancel]; rfl
  · have : (f.f i).hom ((v.f i).hom u) = (v'.f i).hom ((f.f i).hom u) := congr(($(c).f i).hom u)
    rw [map_add, t0, add_zero, this, ← hu, map_sub, comm_apply]; rfl

section
variable {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [Module R M] [Module R N] [Module R P]

structure Loc (f : M →ₗ[R] N) (z : Module.End R M) (z' : Module.End R N) : Prop where
  comm : ∀ c, f (z c) = z' (f c)
  surj : ∀ c', ∃ (n : ℕ) (c : M), (z' ^ n) c' = f c
  inj : ∀ c, f c = 0 → ∃ n : ℕ, (z ^ n) c = 0

theorem pow_comm {f : M →ₗ[R] N} {z : Module.End R M} {z' : Module.End R N} (h : ∀ c, f (z c) = z' (f c)) (n : ℕ) (c) :
    f ((z ^ n) c) = (z' ^ n) (f c) := by
  rw [Module.End.pow_apply, Module.End.pow_apply]
  exact Function.Semiconj.iterate_right h n c

theorem Loc.comp {f : M →ₗ[R] N} {g : N →ₗ[R] P} {z z'} {z'' : Module.End R P} (h : Loc f z z') (b : Function.Bijective g)
    (e : ∀ c, g (z' c) = z'' (g c)) : Loc (g ∘ₗ f) z z'' where
  comm c := by simp [h.comm, e]
  surj := b.2.forall.2 fun c' => let ⟨n, c, k⟩ := h.surj c'; ⟨n, c, by rw [← pow_comm e, k]; rfl⟩
  inj c k := h.inj c (b.1 (k.trans g.map_zero.symm))

theorem Loc.nil {f : M →ₗ[R] N} {z z'} (h : Loc f z z') {n : ℕ} {c} (e : (z' ^ n) (f c) = 0) : ∃ n : ℕ, (z ^ n) c = 0 :=
  let ⟨m, k⟩ := h.inj _ ((pow_comm h.comm n c).trans e)
  ⟨m + n, by rwa [pow_add]⟩

end

def CoefficientHomologyMap (C : Coeff x) (i : ℤ) (f : Y ⟶ Y') : (C.cx.obj Y).homology i →ₗ[R] (C.cx.obj Y').homology i := H (C.cx.map f) i

section
variable (C : Coeff x)

theorem HC_comp {Y'' : Cx A} (f : Y ⟶ Y') (g : Y' ⟶ Y'') (c) : CoefficientHomologyMap C i (f ≫ g) c = CoefficientHomologyMap C i g (CoefficientHomologyMap C i f c) := by
  rw [CoefficientHomologyMap, Functor.map_comp, H_comp]; rfl

theorem HC_id (c) : CoefficientHomologyMap C i (𝟙 Y) c = c := by rw [CoefficientHomologyMap, C.cx.map_id, H_id]

theorem HC_add (f g : Y ⟶ Y') : CoefficientHomologyMap C i (f + g) = CoefficientHomologyMap C i f + CoefficientHomologyMap C i g := by
  rw [CoefficientHomologyMap, C.cx.map_add, H, homologyMap_add]; rfl

theorem HC_sub (f g : Y ⟶ Y') : CoefficientHomologyMap C i (f - g) = CoefficientHomologyMap C i f - CoefficientHomologyMap C i g := by
  rw [CoefficientHomologyMap, C.cx.map_sub, H, homologyMap_sub]; rfl

theorem HC_htpy {f g : Y ⟶ Y'} (h : Htpy f g) : CoefficientHomologyMap C i f = CoefficientHomologyMap C i g :=
  congr($((C.F.mapHomotopy h.some).homologyMap_eq i).hom)

theorem HC_bijective {f : Y ⟶ Y'} (h : homotopyEquivalences _ _ f) : Function.Bijective (CoefficientHomologyMap C i f) := by
  obtain ⟨e, rfl⟩ := h
  exact ((C.F.mapHomotopyEquiv e).toHomologyIso i).toLinearEquiv.bijective

variable (i) in
def rep : End Y →+* Module.End R ((C.cx.obj Y).homology i) :=
  .mk' ⟨⟨CoefficientHomologyMap C i, LinearMap.ext (HC_id C)⟩, fun f g => LinearMap.ext (HC_comp C g f)⟩ (HC_add C)

theorem HC_pow (z : End Y) (n : ℕ) : CoefficientHomologyMap C i (z ^ n : End Y) = CoefficientHomologyMap C i z ^ n := map_pow (rep i C) z n

theorem map_eq_zero {M N : ModuleCat A} {f : M ⟶ N} (h : f ∈ RingHom.ker x • (⊤ : Submodule A (M ⟶ N))) : C.F.map f = 0 :=
  Submodule.smul_induction_on h (fun a e f _ => by rw [C.smul, RingHom.mem_ker.1 e, zero_smul])
    fun f g a b => by rw [C.F.map_add, a, b, add_zero]

theorem eq_of_mem {f : Y ⟶ Y'} {h : A} {a : Y.X i ⟶ Y'.X (i - 1)} {b : Y.X (i + 1) ⟶ Y'.X i} {F}
    (e : h • f.f i - a ≫ Y'.d _ _ - Y.d _ _ ≫ b - F ∈ RingHom.ker x • (⊤ : Submodule A (Y.X i ⟶ Y'.X i))) (y : (C.cx.obj Y).X i) :
    ((C.cx.map f).f i).hom (x h • y) - ((C.cx.obj Y').d (i - 1) i).hom ((C.F.map a).hom y) =
      (C.F.map F).hom y + (C.F.map b).hom (((C.cx.obj Y).d i (i + 1)).hom y) := by
  have := map_eq_zero C e
  rw [C.F.map_sub, sub_eq_zero, C.F.map_sub, sub_eq_iff_eq_add, C.F.map_sub, C.smul, C.F.map_comp, C.F.map_comp] at this
  rw [map_smul]
  exact congr($(this).hom y)

theorem HC_null {f : Y ⟶ Y'} (h : RankAt x f i 0) (c) : CoefficientHomologyMap C i f c = 0 := by
  obtain ⟨h, u, a, b, s, t, e⟩ := h
  obtain ⟨c, rfl⟩ := u.smul_bijective.2 c
  obtain ⟨y, hy⟩ := exists_cls c
  have := eq_of_mem C e y
  rw [hy.d, map_zero, add_zero, show s = 0 from ModuleCat.hom_ext (Subsingleton.elim _ _), Limits.zero_comp, C.F.map_zero] at this
  exact ((hy.smul _).map _).unique (cls_d _ _ _) (sub_eq_zero.1 this)

end

structure Cmp (C D : Coeff x) where
  θ : C.F ⟶ D.F
  iso : IsIso (θ.app (.of A A))

namespace Cmp
variable {C D : Coeff x} (T : Cmp C D)

def app (Y : Cx A) : C.cx.obj Y ⟶ D.cx.obj Y := (NatTrans.mapHomologicalComplex T.θ _).app Y

theorem nat (f : Y ⟶ Y') : C.cx.map f ≫ T.app Y' = T.app Y ≫ D.cx.map f := (NatTrans.mapHomologicalComplex T.θ _).naturality f

def comp {g : R →+* S} (E : Coeff g) : Cmp (C.comp E) (D.comp E) :=
  ⟨Functor.whiskerRight T.θ E.F, have := T.iso; E.F.map_isIso (T.θ.app _)⟩

theorem back {M N : ModuleCat A} {r : ℕ} (s : M ⟶ .of A (Fin r → A)) (t : ModuleCat.of A (Fin r → A) ⟶ N) :
    ∃ ρ, T.θ.app M ≫ ρ = C.F.map (s ≫ t) ∧ ρ ≫ T.θ.app N = D.F.map (s ≫ t) := by
  have := T.iso
  obtain ⟨p, q, e⟩ : ∃ (p : Fin r → (M ⟶ .of A A)) (q : Fin r → (ModuleCat.of A A ⟶ N)), s ≫ t = ∑ k, p k ≫ q k := by
    refine ⟨fun k => s ≫ ModuleCat.ofHom (.proj k), fun k => ModuleCat.ofHom (.single A (fun _ => A) k) ≫ t, ?_⟩
    ext y
    simp [← map_sum, Finset.univ_sum_single]
  refine ⟨∑ k, D.F.map (p k) ≫ inv (T.θ.app _) ≫ C.F.map (q k), ?_, ?_⟩
  · rw [e, C.F.map_sum, Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [← T.θ.naturality_assoc, IsIso.hom_inv_id_assoc, C.F.map_comp]
  · rw [e, D.F.map_sum, Preadditive.sum_comp]
    simp

instance isIso (M : ModuleCat A) [Module.Free A M] [Module.Finite A M] : IsIso (T.θ.app M) := by
  obtain ⟨r, t, s, -, -, e⟩ := Module.Finite.exists_comp_eq_id_of_projective A M
  obtain ⟨ρ, h⟩ := T.back (M := M) (N := M) (ModuleCat.ofHom s) (ModuleCat.ofHom t)
  rw [show ModuleCat.ofHom s ≫ ModuleCat.ofHom t = 𝟙 M from ModuleCat.hom_ext e, C.F.map_id, D.F.map_id] at h
  exact ⟨ρ, h⟩

instance [∀ i, Module.Free A (Y.X i)] [∀ i, Module.Finite A (Y.X i)] : IsIso (T.app Y) :=
  have : ∀ i, IsIso ((T.app Y).f i) := fun i => T.isIso (Y.X i)
  Hom.isIso_of_components _

theorem thru {w : Y ⟶ Y} {r} (h : RankAt x w i r) : Thru (T.app Y) (C.cx.map w) (D.cx.map w) i := by
  obtain ⟨h, u, a, b, s, t, e⟩ := h
  obtain ⟨ρ, e₁, e₂⟩ := T.back s t
  have nat {i j} (a : Y.X i ⟶ Y.X j) (y) : ((T.app Y).f j).hom ((C.F.map a).hom y) = (D.F.map a).hom (((T.app Y).f i).hom y) :=
    congr($(T.θ.naturality a).hom y)
  obtain ⟨v, hv⟩ := u.exists_right_inv
  refine ⟨fun y d k j hj => ?_, fun y y' d => ?_⟩
  · obtain rfl : j = i - 1 := by omega
    have k' : ((T.app Y).f i).hom (v • y) = 0 := by rw [map_smul, k, smul_zero]
    have d' : ((C.cx.obj Y).d i (i + 1)).hom (v • y) = 0 := by rw [map_smul, d, smul_zero]
    have := eq_of_mem C e (v • y)
    rw [smul_smul, hv, one_smul, d', map_zero, add_zero, ← e₁] at this
    exact ⟨_, by rw [nat, k', map_zero], sub_eq_zero.1 (this.trans ((congrArg ρ.hom k').trans (map_zero _)))⟩
  · have d' : ((D.cx.obj Y).d i (i + 1)).hom (v • y') = ((T.app Y).f _).hom (v • y) := by rw [map_smul, d, map_smul]
    have := eq_of_mem D e (v • y')
    rw [smul_smul, hv, one_smul, d', ← nat, ← e₂] at this
    exact ⟨_, _, this.trans (map_add ((T.app Y).f i).hom _ _).symm⟩

theorem loc {z : End Y} (h : Riesz x z) (i : ℤ) : Loc (H (T.app Y) i) (CoefficientHomologyMap C i z) (CoefficientHomologyMap D i z) := by
  choose n hn using h
  have cone i := (T.thru (hn i).1.choose_spec).cone (T.thru (hn (i + 1)).1.choose_spec) (T.nat _) (T.nat _)
  have e (E : Coeff x) (a b : ℕ) (c) : (CoefficientHomologyMap E i z ^ (b + a)) c = H (E.cx.map (z ^ a : End Y) ≫ E.cx.map (z ^ b : End Y)) i c := by
    rw [pow_add, ← HC_pow, ← HC_pow, H_comp]; rfl
  refine ⟨fun c => by rw [CoefficientHomologyMap, CoefficientHomologyMap, ← H_comp, ← H_comp, T.nat], fun c' => ?_, fun c k => ?_⟩
  · obtain ⟨y', hy⟩ := exists_cls c'
    obtain ⟨u, b, d, k⟩ := cone i 0 y' (map_zero _) (by rw [hy.d, map_zero])
    obtain ⟨c, hc⟩ := cls_of_d (d.symm.trans (map_zero _))
    exact ⟨_, c, (e D _ _ _).trans ((sub_zero _).symm.trans (((hy.map _).sub (cls_d _ _ b)).unique (hc.map _) k))⟩
  · obtain ⟨i, rfl⟩ : ∃ j, j + 1 = i := ⟨i - 1, by omega⟩
    obtain ⟨y, hy⟩ := exists_cls c
    obtain ⟨y', d⟩ := (k ▸ hy.map (T.app Y)).exists_d rfl
    obtain ⟨u, -, d, -⟩ := cone i y y' (hy.d _) d
    exact ⟨_, (e C _ _ _).trans ((hy.map _).unique (cls_d _ _ u) d)⟩

end Cmp

theorem nonempty_cmp (C : Coeff x) : Nonempty (Cmp (tens x) C) := by
  let _ := x.toAlgebra
  obtain ⟨e⟩ := C.unit
  let p {M : ModuleCat A} (y : M) : ModuleCat.of A A ⟶ M := ModuleCat.ofHom (.toSpanSingleton A M y)
  have (M : ModuleCat A) : ∃ η : TensorProduct A R M →ₗ[R] C.F.obj M, ∀ y, η (1 ⊗ₜ y) = (C.F.map (p y)).hom (e.inv.hom 1) := by
    let _ := Module.compHom (C.F.obj M) x
    have : IsScalarTower A R (C.F.obj M) := .of_algebraMap_smul fun _ _ => rfl
    refine ⟨LinearMap.liftBaseChange R ⟨⟨fun y => (C.F.map (p y)).hom (e.inv.hom 1), fun y y' => ?_⟩, fun a y => ?_⟩, fun y => one_smul R _⟩
    · rw [show p (y + y') = p y + p y' by ext; simp [p], C.F.map_add]; rfl
    · dsimp only
      rw [show p (a • y) = a • p y by ext; simp [p], C.smul]; rfl
  choose η h using this
  refine ⟨⟨fun M => ModuleCat.ofHom (η M), fun M N f => ModuleCat.hom_ext ?_⟩, (ConcreteCategory.isIso_iff_bijective _).2 ?_⟩
  · change η N ∘ₗ f.hom.baseChange R = (C.F.map f).hom ∘ₗ η M
    refine (TensorProduct.isBaseChange A M R).algHom_ext _ _ fun y => ?_
    change η N (1 ⊗ₜ f.hom y) = (C.F.map f).hom (η M (1 ⊗ₜ y))
    rw [h, h, show p (f.hom y) = p y ≫ f by ext; simp [p], C.F.map_comp]; rfl
  · have : η (.of A A) = (TensorProduct.AlgebraTensorModule.rid A R R ≪≫ₗ e.symm.toLinearEquiv).toLinearMap := by
      refine (LinearMap.cancel_right (g := (TensorProduct.AlgebraTensorModule.rid A R R).symm.toLinearMap) (LinearEquiv.surjective _)).1
        (LinearMap.ext_ring ?_)
      change η _ (1 ⊗ₜ 1) = e.inv.hom ((1 : A) • (1 : R))
      rw [h, one_smul, show p (M := .of A A) 1 = 𝟙 _ by ext; simp [p], C.F.map_id]; rfl
    change Function.Bijective (η _)
    rw [this]
    exact LinearEquiv.bijective _

end ArtinAllFields.OperatorCalculus.OperatorSummand
