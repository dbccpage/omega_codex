import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Comparison.Defs
import Gln.ArtinConjecture.SolubleLayers.Algebra.Cech.Hartogs
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.StrictSystems.Homotopies

noncomputable section
namespace ArtinSoluble.R.ModelComparison₂
open Function ArtinSoluble.Cech
variable {S a b c a' b' c' : Type} [CommRing S] [Fintype a] [Fintype b] [Fintype c] [Fintype a'] [Fintype b'] [Fintype c']
  {v : S} {f : Fin 5 → S}

namespace HartogsMatrixComplex
variable {M M' : Type} [AddCommGroup M] [Module S M] [AddCommGroup M'] [Module S M'] (P : ThreeTermMatrixComplex v a b c) {P' : ThreeTermMatrixComplex v a' b' c'}

theorem mulVec_map₂ (g : M →ₗ[S] M') (D : Matrix b a S) (x : a → M) : mvec D (g ∘ x) = g ∘ mvec D x := by ext; simp [mvec]
theorem mem_all (y : c → M) : y ∈ supp S (fun _ => True) M := fun _ h => (h trivial).elim
theorem kill (v : S) (x : S ⧸ Ideal.span {v}) : v • x = 0 := by simp [Algebra.smul_def]

theorem projMod (e : M ≃ₗ[S] (c → S ⧸ Ideal.span {v})) : T2.ProjMod v M := by
  intro V W _ _ _ _ π g hV h
  obtain ⟨l, hl⟩ := T2.ProjMod.of_projective (u := v) (S ⧸ Ideal.span {v}) (c → S ⧸ Ideal.span {v}) Ideal.Quotient.mk_surjective
    (fun _ h => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h)) V W π (g ∘ₗ e.symm.toLinearMap) hV fun _ => h _
  exact ⟨l ∘ₗ e.toLinearMap, by simp [hl]⟩

variable (M) in
@[reducible] def obj (Θ : c → Prop) : ℕ → ModuleCat.{0} S
  | 0 => .of S (a → M)
  | 1 => .of S (P.pre Θ M)
  | 2 => .of S (supp S Θ M)
  | _ + 3 => .of S Unit

@[reducible] def cx (Θ : c → Prop) (hM : ∀ x : M, v • x = 0) : Cx S where
  X n := obj M P Θ n
  d | 0 => (matVecLin M P.D0).codRestrict (P.pre Θ M) fun x k _ => congrFun (P.dd hM x) k
    | 1 => (matVecLin M P.D1).restrict (p := P.pre Θ M) (q := supp S Θ M) fun _ h => h
    | _ + 2 => 0
  dd | 0, x => Subtype.ext (P.dd hM x) | _ + 1, _ => rfl

def coeff {Θ Θ' : c → Prop} (hM : ∀ x : M, v • x = 0) (hM' : ∀ x : M', v • x = 0) (g : M →ₗ[S] M') (h : ∀ k, Θ k → Θ' k) :
    Cx.Hom (cx P Θ hM) (cx P Θ' hM') where
  f | 0 => g.compLeft a
    | 1 => (g.compLeft b).restrict (p := P.pre Θ M) (q := P.pre Θ' M') fun x hx k hk =>
      (congrFun (mulVec_map₂ g P.D1 x) k).trans ((congrArg g (hx k (mt (h k) hk))).trans g.map_zero)
    | 2 => (g.compLeft c).restrict (p := supp S Θ M) (q := supp S Θ' M') fun _ hx k hk =>
      (congrArg g (hx k (mt (h k) hk))).trans g.map_zero
    | _ + 3 => 0
  comm | 0, x => Subtype.ext (mulVec_map₂ g _ x) | 1, x => Subtype.ext (mulVec_map₂ g _ x.1) | _ + 2, _ => rfl

variable {P} in
def hom {Θ Θ'} (hM : ∀ x : M, v • x = 0) (φ : P.Hom P') (h : ∀ y ∈ supp S Θ M, mvec φ.φ2 y ∈ supp S Θ' M) :
    Cx.Hom (cx P Θ hM) (cx P' Θ' hM) where
  f | 0 => matVecLin M φ.φ0
    | 1 => (matVecLin M φ.φ1).restrict (p := P.pre Θ M) (q := P'.pre Θ' M) fun x hx k hk =>
      (congrFun (φ.comm1 hM x) k).trans (h _ hx k hk)
    | 2 => (matVecLin M φ.φ2).restrict h
    | _ + 3 => 0
  comm | 0, x => Subtype.ext (φ.comm0 hM x) | 1, x => Subtype.ext (φ.comm1 hM x.1) | _ + 2, _ => rfl

theorem terms (n) : ∃ (ι : Type) (_ : Finite ι) (e : ∀ {M : Type} [AddCommGroup M] [Module S M] (hM : ∀ x : M, v • x = 0),
    (cx P (fun _ => True) hM).X n ≃ₗ[S] (ι → M)), ∀ {M M' : Type} [AddCommGroup M] [Module S M] [AddCommGroup M']
      [Module S M'] hM hM' (g : M →ₗ[S] M'),
      (e hM').toLinearMap ∘ₗ (coeff P hM hM' g fun _ h => h).f n = g.compLeft ι ∘ₗ (e hM).toLinearMap :=
  match n with
  | 0 => ⟨a, inferInstance, fun _ => .refl _ _, fun _ _ _ => rfl⟩
  | 1 => ⟨b, inferInstance, fun {M} _ _ _ => .ofTop (P.pre _ M) (eq_top_iff.2 fun _ _ => mem_all (S := S) _), fun _ _ _ => rfl⟩
  | 2 => ⟨c, inferInstance, fun {M} _ _ _ => .ofTop (supp S _ M) (eq_top_iff.2 fun _ _ => mem_all (S := S) _), fun _ _ _ => rfl⟩
  | _ + 3 => ⟨Empty, inferInstance, fun _ => .ofSubsingleton Unit _, fun _ _ _ => Subsingleton.elim _ _⟩

variable (f) {Θ : Face → c → Prop} {Θ' : Face → c' → Prop}

@[reducible] def cube (m : Monotone Θ) : Cube S Face where
  obj I := cx P (Θ I) (onFace_kill v f I)
  res h := coeff P _ _ (locRes _ f h) (m h)
  res_res h h'
    | 0, _ => funext fun _ => locRes_locRes f h h' _
    | 1, _ | 2, _ => Subtype.ext (funext fun _ => locRes_locRes f h h' _)
    | _ + 3, _ => rfl

abbrev full : Cube S Face := cube f P (monotone_const (c := fun _ => True))
abbrev glob : Cx S := cx P (fun _ => True) (kill v)

theorem cech_kill (m : Monotone Θ) (n) (x : (cech (cube f P m)).X n) : v • x = 0 := by
  have (I : Face) : ∀ n (x : ((cube f P m).obj I).X n), v • x = 0
    | 0, _ => funext fun _ => onFace_kill v f I _
    | 1, _ | 2, _ => Subtype.ext (funext fun _ => onFace_kill v f I _)
    | _ + 3, _ => rfl
  exact cech_ext fun k => by rw [map_smul, map_zero]; exact this _ _ _

def aug : Map (Cech.const (glob P)) (full f P) where
  app I := coeff P _ _ (LocalizedModule.mkLinearMap _ _) fun _ h => h
  nat h
    | 0, _ => funext fun _ => locRes_mk f h _ _
    | 1, _ | 2, _ => Subtype.ext (funext fun _ => locRes_mk f h _ _)
    | _ + 3, _ => rfl

def inc (m : Monotone Θ) : Map (cube f P m) (full f P) where
  app _ := coeff P _ _ .id fun _ _ => trivial
  nat _ | 0, _ | 1, _ | 2, _ | _ + 3, _ => rfl

variable {P} in
def map (m : Monotone Θ) (m' : Monotone Θ') (φ : P.Hom P')
    (h : ∀ I, ∀ y ∈ supp S (Θ I) (OnFace v f I), mvec φ.φ2 y ∈ supp S (Θ' I) _) : Map (cube f P m) (cube f P' m') where
  app I := hom _ φ (h I)
  nat l
    | 0, x => (mulVec_map₂ (locRes _ f l) _ x).symm
    | 1, x | 2, x => Subtype.ext (mulVec_map₂ (locRes _ f l) _ x.1).symm
    | _ + 3, _ => rfl

variable {f} in
theorem aug_bij (hd : Deep f (S ⧸ Ideal.span {v})) (n) (hn : n ≤ 3) : Bijective ((aug f P).lift.H n) := by
  refine hartogs_lift (f := f) _ (fun n => ?_) (fun I n t ht => ?_) (fun I => .of_terms fun n => ?_) hn <;>
    obtain ⟨ι, _, e, he⟩ := terms P n
  · exact (Depth.pi fun _ : ι => hd).congr (e _)
  · have := (e (onFace_kill v f I)).symm.bijective.comp ((smul_bijective ht).comp_left.comp (e (onFace_kill v f I)).bijective)
    convert this using 1
    exact funext fun x => (LinearEquiv.eq_symm_apply _).2 (map_smul _ t x)
  · have : BijAt (mon f I) ((LocalizedModule.mkLinearMap (mon f I) (S ⧸ Ideal.span {v})).compLeft ι) := by
      have h : IsLocalizedModule (mon f I) ((LocalizedModule.mkLinearMap (mon f I) (S ⧸ Ideal.span {v})).compLeft ι) :=
        IsLocalizedModule.pi (mon f I) fun _ : ι => LocalizedModule.mkLinearMap (mon f I) (S ⧸ Ideal.span {v})
      exact ⟨fun x hx => ((IsLocalizedModule.eq_zero_iff (mon f I) _).1 hx).elim fun t e => ⟨t, t.2, e⟩,
        fun y => (h.surj y).elim fun x e => ⟨x.2, x.2.2, x.1, e.symm⟩⟩
    have := (BijAt.of_bijective (e (kill v)).bijective).comp_iff_right.2 this
    rw [← he _ (onFace_kill v f I)] at this
    exact (BijAt.of_bijective (e _).bijective).comp_iff_left.1 this

@[reducible] def res (h : Injective (matVecLin (S ⧸ Ideal.span {v}) P.D0)) : (T2.ofComplex₂ (glob P)).Res where
  P0 := a → S ⧸ Ideal.span {v}
  P1 := b → S ⧸ Ideal.span {v}
  P2 := c → S ⧸ Ideal.span {v}
  d0 := matVecLin _ P.D0
  d1 := matVecLin _ P.D1
  a1 := Submodule.mkQ _ ∘ₗ LinearMap.id.codRestrict (P.pre _ _) fun _ => mem_all (S := S) _
  a2 := (LinearMap.id.codRestrict (supp S _ _) mem_all).codRestrict _ fun _ => rfl
  dd := P.dd (kill v)
  a1_d0 x := (Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩
  comm _ := rfl
  inj := h
  ex1 _ _ e := ((Submodule.Quotient.mk_eq_zero _).1 e).imp fun _ => congrArg Subtype.val
  ex2 _ := by rintro ⟨y⟩ e; exact ⟨y.1, (congrArg (·.1.1) e).symm, rfl⟩
  surj z := ⟨z.1.1, 0, by rw [map_zero, add_zero]; rfl⟩

end HartogsMatrixComplex

namespace Cmp
open HartogsMatrixComplex
variable {P : ThreeTermMatrixComplex v a b c} {P' : ThreeTermMatrixComplex v a' b' c'} {Θ : Face → c → Prop} {Θ' : Face → c' → Prop} {X X' : Cube S Face}
  (C : Cmp f P Θ X)
include C

theorem monotone : Monotone Θ := fun _ _ => C.mono

def quo : Map (cube f P C.monotone) X where
  app I :=
    { f | 0 => 0 | 1 => C.c1 I | 2 => C.c2 I | _ + 3 => 0
      comm | 0, x => (map_zero _).trans ((C.ker I _).2 ⟨x, rfl⟩).symm
           | 1, x => C.comm I x
           | n + 2, _ => (C.triv I (n + 3) (by omega) (by omega)).elim _ _ }
  nat h
    | 0, _ | _ + 3, _ => map_zero _
    | 1, x => C.res1 h x _ fun _ => rfl
    | 2, x => C.res2 h x _ fun _ => rfl

theorem quo_bij (n) : Bijective (C.quo.cech.H n) := by
  refine Map.bijective_cech (fun I n => (T2.bijective_H_iff _ _).2 ?_) n
  match n with
  | 0 =>
    exact ⟨fun x h _ => C.inj I x (congrArg Subtype.val h),
      fun y _ => ⟨0, map_zero _, (C.triv I 0 (by omega) (by omega)).elim _ 0⟩⟩
  | 1 =>
    refine ⟨fun x _ ⟨y, hy⟩ => ((C.ker I x).1 (hy.symm.trans ?_)).imp fun _ h => Subtype.ext h,
      (C.surj1 I).forall.2 fun x h => ⟨x, (map_eq_zero_iff _ (C.bij2 I).1).1 ((C.comm I x).symm.trans h), 0,
        (map_zero _).trans (sub_self _).symm⟩⟩
    rw [(C.triv I 0 (by omega) (by omega)).elim y 0, map_zero]
  | 2 =>
    exact ⟨fun x _ h => ((C.surj1 I).exists.1 h).imp fun y e => (C.bij2 I).1 ((C.comm I y).symm.trans e),
      (C.bij2 I).2.forall.2 fun x _ => ⟨x, rfl, 0, (map_zero _).trans (sub_self _).symm⟩⟩
  | n + 3 => exact ⟨fun _ _ _ => ⟨0, rfl⟩, fun y _ => ⟨0, rfl, 0, (C.triv I (n + 3) (by omega) (by omega)).elim _ _⟩⟩

theorem inc_bij (n) : Bijective ((inc f P C.monotone).cech.H n) := by
  refine Map.bijective_cech (fun I n => (T2.bijective_H_iff _ _).2 ?_) n
  match n with
  | 0 => exact ⟨fun _ _ h => h, fun y h => ⟨y, Subtype.ext (Subtype.ext_iff.1 h :), sub_self y⟩⟩
  | 1 =>
    refine ⟨fun x _ ⟨y, hy⟩ => ⟨y, Subtype.ext (Subtype.ext_iff.1 hy :)⟩, fun y h => ?_⟩
    have h := Subtype.ext_iff.1 h
    exact ⟨⟨y.1, fun k _ => congrFun h k⟩, Subtype.ext h, 0, (map_zero _).trans (sub_self y).symm⟩
  | 2 =>
    refine ⟨fun x _ ⟨y, hy⟩ => ?_, fun y _ => ?_⟩
    · have h := Subtype.ext_iff.1 hy
      exact ⟨⟨y.1, fun k hk => (congrFun h k).trans (x.2 k hk)⟩, Subtype.ext h⟩
    · obtain ⟨x, hx⟩ := C.onto I (-y.1)
      exact ⟨⟨mvec P.D1 x + y.1, fun k hk => by simp [hx k hk]⟩, rfl, ⟨x, mem_all (S := S) _⟩,
        Subtype.ext (add_sub_cancel_right (mvec P.D1 x) y.1).symm⟩
  | n + 3 => exact ⟨fun _ _ _ => ⟨0, rfl⟩, fun y _ => ⟨0, rfl, 0, rfl⟩⟩

theorem cech_zero (x : (cech X).X 0) : x = 0 :=
  cech_ext fun k => have := k.deg_le; (C.triv _ _ (by omega) (by omega)).elim _ _

variable (hd : Deep f (S ⧸ Ideal.span {v}))
include hd

def equivH (n) (hn : n ≤ 3) : (glob P).H n ≃ₗ[S] (cech X).H n :=
  .ofBijective _ (aug_bij P hd n hn) ≪≫ₗ (LinearEquiv.ofBijective _ (C.inc_bij n)).symm ≪≫ₗ .ofBijective _ (C.quo_bij n)

theorem D0_inj : Injective (matVecLin (S ⧸ Ideal.span {v}) P.D0) := (injective_iff_map_eq_zero _).2 fun x h => by
  obtain ⟨y, _, e⟩ := Cx.cls_surj _ (C.equivH hd 0 (by omega) ((glob P).cls (n := 0) x (Subtype.ext h)))
  exact (glob P).cls_eq_zero.1 ((LinearEquiv.map_eq_zero_iff _).1 (e.symm.trans ((Cx.cls_eq_zero _).2 (C.cech_zero y))))

theorem exact3 (x) (h : (cech X).d 3 x = 0) : ∃ y, (cech X).d 2 y = x := by
  obtain ⟨y, _, e⟩ := Cx.cls_surj _ ((C.equivH hd 3 le_rfl).symm ((cech X).cls x h))
  exact (cech X).cls_eq_zero.1 ((LinearEquiv.map_eq_zero_iff _).1 (e.symm.trans ((Cx.cls_eq_zero _).2 ⟨0, rfl⟩)))

omit hd in
theorem quasiIso_cech_inc : (T2.ofHom (inc f P C.monotone).cech).IsQuasiIso := T2.ofHom_quasiIso (C.inc_bij 1) (C.inc_bij 2)

theorem exists_lift : ∃ l, ((T2.ofHom (inc f P C.monotone).cech).comp l).Homotopic₂ (T2.ofHom (aug f P).lift) := by
  refine C.quasiIso_cech_inc.exists_homotopic_lift (u := v) (HartogsMatrixComplex.projMod (c := c) ?_) (fun z => Subtype.ext (cech_kill f P _ _ _)) ?_ _
  · exact .ofTop _ (eq_top_iff.2 fun _ _ => rfl) ≪≫ₗ .ofTop (supp S _ _) (eq_top_iff.2 fun _ _ => mem_all (S := S) _)
  · rintro ⟨x⟩
    exact congrArg (Submodule.mkQ _) (cech_kill f P _ 1 x)

def toTrunc : (T2.ofComplex₂ (glob P)).Hom (trunc (cech X)) :=
  ((T2.toTrunc C.cech_zero).comp (T2.ofHom C.quo.cech)).comp (C.exists_lift hd).choose

theorem toTrunc_quasiIso : (C.toTrunc hd).IsQuasiIso :=
  ((T2.toTrunc_quasiIso_of_eq_zero _).comp (T2.ofHom_quasiIso (C.quo_bij 1) (C.quo_bij 2))).comp <| C.quasiIso_cech_inc.of_comp <|
    (C.exists_lift hd).choose_spec.qis (T2.ofHom_quasiIso (aug_bij P hd 1 (by omega)) (aug_bij P hd 2 (by omega)))

abbrev toRes : (trunc (cech X)).Res := (HartogsMatrixComplex.res P (C.D0_inj hd)).push (C.toTrunc_quasiIso hd)

theorem isModel : (C.toRes hd).IsModel v :=
  ⟨fun _ => funext fun _ => kill v _, fun _ => funext fun _ => kill v _, HartogsMatrixComplex.projMod (.refl _ _), HartogsMatrixComplex.projMod (.refl _ _)⟩

variable {C} {C' : Cmp f P' Θ' X'} {φ : P.Hom P'} {ψ : Map X X'}

theorem Over.htp (o : C.Over C' φ ψ) :
    ((C'.toTrunc hd).comp (T2.ofHom (hom (kill v) φ fun _ _ => mem_all (S := S) _))).Homotopic₂ ((truncMap ψ.cech).comp (C.toTrunc hd)) := by
  let A : Map (full f P) (full f P') := HartogsMatrixComplex.map f _ _ φ fun _ _ _ => mem_all (S := S) _
  let B := HartogsMatrixComplex.map f C.monotone C'.monotone φ fun I y hy => (o.e2 I ⟨y, hy⟩).elim fun x h => h.2 ▸ x.2
  refine T2.Hom.Homotopic₂.zigzag (α := T2.ofHom A.cech) (β := T2.ofHom B.cech) C'.quasiIso_cech_inc (C.exists_lift hd).choose_spec
    (C'.exists_lift hd).choose_spec (T2.ofHom_sq fun n x => Map.cech_lift _ _ _ _ _ fun I => ?_)
    (T2.ofHom_sq fun _ => cech_sq fun I n x => ?_) ?_
  · match n, x with
    | 0, x => exact mulVec_map₂ (LocalizedModule.mkLinearMap _ _) _ x
    | 1, x | 2, x => exact Subtype.ext (mulVec_map₂ (LocalizedModule.mkLinearMap _ _) _ x.1)
    | _ + 3, _ => rfl
  · match n, x with
    | 0, _ | 1, _ | 2, _ | _ + 3, _ => rfl
  · have e n x : C'.quo.cech.f n (B.cech.f n x) = ψ.cech.f n (C.quo.cech.f n x) := cech_sq (x := x) fun I n x =>
      match n, x with
      | 0, _ | _ + 3, _ => (map_zero _).symm
      | 1, x => (o.e1 I x).elim fun _ h => (congrArg (C'.c1 I) (Subtype.ext h.2.symm)).trans h.1
      | 2, x => (o.e2 I x).elim fun _ h => (congrArg (C'.c2 I) (Subtype.ext h.2.symm)).trans h.1
    exact T2.Hom.ext (by rintro ⟨x⟩; exact e 1 x) fun x => Subtype.ext (e 2 x.1)

def Over.toOver (o : C.Over C' φ ψ) : T2.Over (truncMap ψ.cech) (C.toRes hd) (C'.toRes hd) where
  φ0 := matVecLin _ φ.φ0
  φ1 := matVecLin _ φ.φ1
  φ2 := matVecLin _ φ.φ2
  comm0 := φ.comm0 (kill v)
  comm1 := φ.comm1 (kill v)
  h := (o.htp hd).choose ∘ₗ (HartogsMatrixComplex.res P (C.D0_inj hd)).a2
  e1 x := (o.htp hd).choose_spec.1 ((HartogsMatrixComplex.res P (C.D0_inj hd)).a1 x)
  e2 x := (o.htp hd).choose_spec.2 ((HartogsMatrixComplex.res P (C.D0_inj hd)).a2 x)

end Cmp
end ArtinSoluble.R.ModelComparison₂
