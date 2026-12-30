import Gln.ArtinConjecture.AllFields.EveryField.Operators.Duality.HeckeOperators
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Epsilon
noncomputable section
open scoped Classical TensorProduct
open Matrix Function Topology
namespace ArtinAllFields.EF.Op.DualOperator
open Ch _root_.ArtinAllFields.Cx Lc
attribute [-simp] coe_units_inv
open Sh (Oper)
open Sh.ExactFreeChains
variable {p N : ℕ} [Fact p.Prime] {K R R' W W' W'' : Type} [Field K] [NumberField K] [CommRing R] [CommRing R'] [AddCommGroup W] [Module R W]
  [AddCommGroup W'] [Module R W'] [AddCommGroup W''] [Module R W''] {X : Side p K} {S : Set (Pl K)} {χ ψ : (Af K)ˣ →* Rˣ} {π π' π'' : Submodule R (GA K N → W)}

theorem map_then {Φ : OrdinaryCoefficientSystem N K R W} {Ψ : OrdinaryCoefficientSystem N K R W'} {Θ : OrdinaryCoefficientSystem N K R W''} {f g} (v : Φ.Valid) (a : Φ.IsMap Ψ id id f) (b : Ψ.IsMap Θ id id g) (k : _ → _)
    (e : ∀ s, s ≠ [] → ∀ x ∈ Φ.sub s, k x = g (f x)) : Φ.IsMap Θ id id k ∧ ∀ x, Ψ.map Θ id g (Φ.map Ψ id f x) = Φ.map Θ id k x := by
  have su (s n x m) : f x ∈ Ψ.sub s := s.map_id ▸ a.sub s n x m
  have c : Φ.IsMap Θ id id k := by
    refine ⟨fun γ i => (a.act γ i).trans (b.act γ i), fun s n => ⟨fun x m y l => ?_, fun r x m => ?_⟩, fun γ s n x m => ?_,
      fun s n x m => e s n x m ▸ b.sub s n _ (su s n x m), fun s n x m z => e s n x m ▸ b.null s n _ (su s n x m) (s.map_id ▸ a.null s n x m z)⟩
    · rw [e s n _ (add_mem m l), e s n x m, e s n y l, (a.lin s n).add x m y l, (b.lin s n).add _ (su s n x m) _ (su s n y l)]
    · rw [e s n _ (Submodule.smul_mem _ r m), e s n x m, (a.lin s n).smul r x m, (b.lin s n).smul r _ (su s n x m)]
    · rw [e _ (by simpa) _ (v.sub_act γ s x m), e s n x m, a.eqv γ s n x m]; exact b.eqv γ s n _ (su s n x m)
  refine ⟨c, LinearMap.congr_fun (f := _ ∘ₗ _) (Sys.hom_ext fun s n x m => ?_)⟩
  rw [LinearMap.comp_apply, a.map_of m, List.map_id, b.map_of (su s n x m), c.map_of m, e s n x m]

variable (X χ) in
def tf : (GA K N → W) → GA K N → W := X.twist fun z => (χ z : R)
theorem twistFun_apply (f : GA K N → W) (a) : tf X χ f a = χ (X.cls a) • f a := rfl
@[simp] theorem twistFun_twistFun (f : GA K N → W) : tf X χ (tf X ψ f) = tf X (χ * ψ) f := funext fun _ => smul_smul ..
@[simp] theorem twistFun_one (f : GA K N → W) : tf X (1 : (Af K)ˣ →* Rˣ) f = f := funext fun _ => one_smul R _
theorem twistFun_inv_twistFun (f : GA K N → W) : tf X χ⁻¹ (tf X χ f) = f := funext fun _ => inv_smul_smul (χ _) _
theorem tf_tf_inv_cancel (f : GA K N → W) : tf X χ (tf X χ⁻¹ f) = f := twistFun_inv_twistFun (χ := χ⁻¹) f

variable (X S χ π π') in
structure IsCoeffTwist : Prop where
  cls : IsClassFn S χ
  mem : ∀ f, tf X χ f ∈ coef S (cong p K N) π' ↔ f ∈ coef S (cong p K N) π

def scale {Y : Type} (u : Y → Rˣ) : (Y → W) ≃ₗ[R] Y → W := .piCongrRight fun y => .smulOfUnit (u y)
@[simp] theorem scale_apply {Y : Type} (u : Y → Rˣ) (f : Y → W) : scale u f = fun y => u y • f y := rfl

variable (X S χ π) in
def tsub : Submodule R (GA K N → W) := π.comap (scale fun a => (χ (X.cls (part S a)))⁻¹).toLinearMap
theorem mem_tsub {f} : f ∈ tsub X S χ π ↔ (fun a => (χ (X.cls (part S a)))⁻¹ • f a) ∈ π := .rfl

theorem near_one (c : IsClassFn S χ) : ∀ᶠ x : GA K N in 𝓝 1, χ (X.cls x) = 1 := by simpa using (c.smooth.comp_continuous (continuous_cls (N := N) X)).eventually_eq 1
theorem cong_one (c : IsClassFn S χ) {u} (m : u ∈ cong p K N) : χ (X.cls (part Sᶜ u)) = 1 := by simpa [cls_part] using c.unram 1 _ (isSUnit_cls X S m)

variable (X π) in
theorem tw_tsub (c : IsClassFn S χ) : IsCoeffTwist X S χ π (tsub X S χ π) := by
  refine ⟨c, fun f => and_congr (forall_congr' fun x => ?_) (and_congr (forall₃_congr fun u m a => by simp [twistFun_apply, cong_one c m])
    (and_congr (Filter.eventually_congr ((near_one (X := X) c).mono fun x e => by simp [twistFun_apply, e])) (by simp [twistFun_apply, smul_eq_zero_iff_eq])))⟩
  rw [← π.smul_mem_iff' (χ (X.cls x))]
  simp [mem_tsub, twistFun_apply, smul_smul, Pi.smul_def]

namespace IsCoeffTwist
variable (t : IsCoeffTwist X S χ π π')
include t

theorem symm : IsCoeffTwist X S χ⁻¹ π' π := ⟨⟨t.cls.smooth.inv, fun x u => congrArg Inv.inv (t.cls.princ x u), fun x u m => congrArg Inv.inv (t.cls.unram x u m)⟩,
  fun f => by rw [← t.mem, tf_tf_inv_cancel]⟩

theorem trans (k : IsCoeffTwist X S ψ π' π'') : IsCoeffTwist X S (ψ * χ) π π'' := ⟨⟨k.cls.smooth.mul t.cls.smooth, fun x u => congrArg₂ (· * ·) (k.cls.princ x u) (t.cls.princ x u),
  fun x u m => congrArg₂ (· * ·) (k.cls.unram x u m) (t.cls.unram x u m)⟩, fun f => by rw [← twistFun_twistFun, k.mem, t.mem]⟩

theorem dual : IsCoeffTwist X S χ⁻¹ (fn rfl π) (fn rfl π') := ⟨t.symm.cls, fun f => by
  rw [← fn_coef, ← fn_coef, mem_fn, mem_fn, ← t.mem, funext (twistFun_apply (χ := χ) _)]; simp [twistFun_apply]⟩

theorem sys (A) : (X.sys (coef S (cong p K N) π) A).IsMap (X.sys (coef S (cong p K N) π') A) id id (tf X χ) := by
  have e (u) : χ (princ u) = 1 := by simpa using t.cls.princ 1 u
  exact ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => funext fun _ => smul_add .., fun r _ _ => funext fun _ => smul_comm _ r _⟩,
    fun γ _ _ f _ => funext fun a => by simp [twistFun_apply, X.cls_emb, e], fun _ _ f => (t.mem f).2, by simp +contextual [twistFun_apply]⟩

theorem rel (A₀ A) : (X.rel (coef S (cong p K N) π) A₀ A).IsMap (X.rel (coef S (cong p K N) π') A₀ A) id id (tf X χ) :=
  have k := t.sys A
  ⟨k.act, fun s n => ⟨fun _ a _ b => (k.lin s n).add _ a.1 _ b.1, fun r _ a => (k.lin s n).smul r _ a.1⟩, fun γ s n f m => k.eqv γ s n f m.1,
    fun s n f m => ⟨k.sub s n f m.1, (t.sys A₀).null s n f m.1 m.2⟩, fun s n f m => k.null s n f m.1⟩
end IsCoeffTwist

theorem map_twistFun_inv_map_twistFun {Φ Ψ : OrdinaryCoefficientSystem N K R W} (v : Φ.Valid) (a : Φ.IsMap Ψ id id (tf X χ)) (b : Ψ.IsMap Φ id id (tf X χ⁻¹)) (x) :
    Ψ.map Φ id (tf X χ⁻¹) (Φ.map Ψ id (tf X χ) x) = x :=
  have ⟨k, e⟩ := map_then v a b id fun _ _ f _ => (twistFun_inv_twistFun f).symm
  (e x).trans (LinearMap.congr_fun (g := .id) (Sys.hom_ext fun s _ f m => by rw [k.map_of m]; simp) x)

variable (χ) in
abbrev tc (C : X.Coef N R S) : X.Coef N R S := ⟨C.W, tsub X S χ C.π, C.A, C.supp⟩

variable (c : IsClassFn S χ) (C : X.Coef N R S)

def te : (sy C).Ch ≃ₗ[R] (sy (tc χ C)).Ch :=
  ⟨Sys.map _ _ id (tf X χ), Sys.map _ _ id (tf X χ⁻¹), map_twistFun_inv_map_twistFun X.valid_sys ((tw_tsub X _ c).sys _) ((tw_tsub X _ c).symm.sys _),
    map_twistFun_inv_map_twistFun (χ := χ⁻¹) X.valid_sys ((tw_tsub X _ c).symm.sys _) ((tw_tsub X _ c).sys _)⟩

theorem isHom_twistEquiv : IsHom 0 (te c C) ∧ IsHom 0 (te c C).symm :=
  ⟨((tw_tsub X _ c).sys _).isHom X.valid_sys X.valid_sys, ((tw_tsub X _ c).symm.sys _).isHom X.valid_sys X.valid_sys⟩

theorem twistEquiv_of {s f} (m : f ∈ (sy C).sub s) : te c C ((sy C).of s f) = (sy (tc χ C)).of s (tf X χ f) := (((tw_tsub X _ c).sys _).map_of m).trans (by rw [List.map_id])

def tt : Fam N R X S →ₐ[R] Fam N R X S := Pi.algHom _ _ fun C => ((te c C).symm.conjAlgEquiv R).toAlgHom.comp (Pi.evalAlgHom _ _ (tc χ C))
theorem tt_apply (H : Fam N R X S) (x) : tt c H C x = (te c C).symm (H (tc χ C) (te c C x)) := rfl

theorem tt_comm {H : Fam N R X S} (nat : IsNat H) {C' : X.Coef N R S} {F} (k : (sy C).IsMap (sy C') id id F) (φ)
    (e : ∀ s, s ≠ [] → ∀ f ∈ (sy C).sub s, locOp S φ (tf X χ f) = F f) (x) : (sy C).map (sy C') id F (tt c H C x) = H C' ((sy C).map (sy C') id F x) := by
  obtain ⟨m, (b : ∀ x, (sy C).map (sy C') id F ((te c C).symm x) = _)⟩ := map_then X.valid_sys ((tw_tsub X C.π c).symm.sys C.A) k (locOp S φ)
    fun s n f m => by rw [← e s n _ (((tw_tsub X C.π c).symm.mem f).2 m), tf_tf_inv_cancel]
  obtain ⟨x, rfl⟩ := (te c C).symm.surjective x
  rw [tt_apply, LinearEquiv.apply_symm_apply, b, b]
  exact (LinearMap.congr_fun (nat (tc χ C) C' _ m m) _).symm

theorem isNat_tt {H : Fam N R X S} (nat : IsNat H) : IsNat (tt c H) := fun C C' φ k _ => LinearMap.ext fun x => by
  obtain ⟨m, (b : ∀ x, te c C' _ = _)⟩ := map_then X.valid_sys k ((tw_tsub X C'.π c).sys C'.A) _ fun _ _ _ _ => rfl
  rw [LinearMap.comp_apply, LinearMap.comp_apply, tt_apply c C', LinearEquiv.symm_apply_eq, b, b]
  refine (tt_comm c C nat (C' := tc χ C') m (fun g => φ fun a => (χ (X.cls (part S a)))⁻¹ • g a) (fun s n f l => funext fun y => ?_) x).symm
  exact .trans (congrArg φ (funext fun a => by simp [twistFun_apply, smul_smul, ← Units.smul_def])) (congrFun ((k.lin s n).smul (χ (X.cls y)) f l) y)

theorem ch_of_twistFamily (Z : Oper N R X S) : (Oper.of X S (tt c Z.ch)).ch = tt c Z.ch :=
  Oper.chainMap_of (fun C => (isHom_twistEquiv c C).2.comp ((Z.isHom_zero_operator_ch (tc χ C)).comp (isHom_twistEquiv c C).1)) (isNat_tt c Z.isNat_operator_ch)

variable [Algebra ℤ_[p] R]

variable (p K R) in
def ep (j : ℤ) : (Af K)ˣ →* Rˣ := (zpowGroupHom j).comp (eps p .univ R)
theorem ep_apply_eq_eps_pow (j x) : ep p K R j x = eps p .univ R x ^ j := rfl
theorem epsPow_mul (i j) : ep p K R i * ep p K R j = ep p K R (i + j) := MonoidHom.ext fun _ => (_root_.zpow_add ..).symm
theorem ep_inv_eq_ep_neg (j) : (ep p K R j)⁻¹ = ep p K R (-j) := MonoidHom.ext fun _ => (_root_.zpow_neg ..).symm

theorem isClassFn_epsPow (X : Side p K) (lev : IsLev p S) (nil : IsNilpotent (p : R)) (j) : IsClassFn S (ep p K R j) := by
  have tc := X.totallyComplex
  refine ⟨(eps_smooth _ nil tc).comp (· ^ j), fun x u => ?_, fun x u m => by simp [ep_apply_eq_eps_pow, eps_unit _ _ lev.2 m tc]⟩
  have : eps p .univ R (princ u) = 1 := by simpa [eps] using eps_princ (p := p) (R := R) .univ u tc
  simp [ep_apply_eq_eps_pow, this]

end Op.DualOperator
namespace Sh.Oper
open Ch _root_.ArtinAllFields.Cx ExactFreeChains _root_.ArtinAllFields.EF.Op.DualOperator
variable {p N : ℕ} [Fact p.Prime] {K R R' W : Type} [Field K] [NumberField K] [CommRing R] [CommRing R'] [AddCommGroup W] [Module R W] {X : Side p K} {S T : Set (Pl K)}
  {χ ψ : (Af K)ˣ →* Rˣ}

def twistBy (χ : (Af K)ˣ →* Rˣ) : Oper N R X S →ₐ[R] Oper N R X S := if c : IsClassFn S χ then
  { toFun Z := Oper.of X S (tt c Z.ch)
    map_one' := injective_operator_ch (by rw [ch_of_twistFamily]; simp only [map_one])
    map_zero' := injective_operator_ch (by rw [ch_of_twistFamily]; simp only [map_zero])
    map_mul' _ _ := injective_operator_ch (by rw [ch_of_twistFamily]; simp only [map_mul, ch_of_twistFamily])
    map_add' _ _ := injective_operator_ch (by rw [ch_of_twistFamily]; simp only [map_add, ch_of_twistFamily])
    commutes' _ := injective_operator_ch (by rw [ch_of_twistFamily]; simp only [AlgHom.commutes]) } else .id _ _

variable (Z : Oper N R X S)
theorem ch_twistBy_eq_tt (c : IsClassFn S χ) : (twistBy χ Z).ch = tt c Z.ch := by rw [twistBy, dif_pos c]; exact ch_of_twistFamily c Z

theorem map_twistBy (C : X.Coef N R S) {π} (t : IsCoeffTwist X S χ C.π π) (x) :
    (sy C).map _ id (tf X χ) ((twistBy χ Z).ch C x) = Z.ch ⟨C.W, π, C.A, C.supp⟩ ((sy C).map _ id (tf X χ) x) := by
  rw [ch_twistBy_eq_tt Z t.cls]
  exact tt_comm t.cls C Z.isNat_operator_ch (C' := ⟨C.W, π, C.A, C.supp⟩) (t.sys _) (· 1) (fun _ _ _ _ => by ext; simp [locOp]) x

theorem twistBy_eq {Z Z' : Oper N R X S} (H : ∀ C : X.Coef N R S, ∃ π, IsCoeffTwist X S χ C.π π ∧
    ∀ x, (sy C).map _ id (tf X χ) (Z'.ch C x) = Z.ch ⟨C.W, π, C.A, C.supp⟩ ((sy C).map _ id (tf X χ) x)) : twistBy χ Z = Z' :=
  injective_operator_ch <| funext fun C => LinearMap.ext fun x => (H C).elim fun _ ⟨t, e⟩ =>
    LeftInverse.injective (map_twistFun_inv_map_twistFun X.valid_sys (t.sys C.A) (t.symm.sys _)) ((Z.map_twistBy C t x).trans (e x).symm)

theorem twistBy_mul (a : IsClassFn S ψ) (c : IsClassFn S χ) : twistBy (ψ * χ) Z = twistBy χ (twistBy ψ Z) := twistBy_eq fun C => by
  have t := tw_tsub X C.π c
  have u := tw_tsub X (tsub X S χ C.π) a
  have e := (map_then X.valid_sys (t.sys C.A) (u.sys _) _ fun _ _ f _ => (twistFun_twistFun f).symm).2
  exact ⟨_, t.trans u, fun x => by rw [← e, ← e, map_twistBy _ C t]; exact Z.map_twistBy (tc χ C) u _⟩

theorem twistBy_one : twistBy 1 Z = Z := twistBy_eq fun C => by
  have t : IsCoeffTwist X S 1 C.π C.π := ⟨⟨.const 1, fun _ _ => rfl, fun _ _ _ => rfl⟩, fun f => by rw [twistFun_one]⟩
  have i : (sy C).map (sy C) id (tf X (1 : (Af K)ˣ →* Rˣ)) = .id := Sys.hom_ext fun s _ f m => ((t.sys _).map_of m).trans (by simp)
  exact ⟨_, t, fun x => (LinearMap.congr_fun i _).trans (congrArg (Z.ch C) (LinearMap.congr_fun i x).symm)⟩

theorem twistBy_dual (c : IsClassFn S χ) : twistBy χ Z.dual = (twistBy χ⁻¹ Z).dual := twistBy_eq fun C => by
  have t := tw_tsub X C.π c
  have e := (map_dual (dualSystem_eq_system_dualCoef C) (dualSystem_eq_system_dualCoef (tc χ C)) (t.sys C.A) (F' := tf X χ⁻¹) (by simp [twistFun_apply])).2
  refine ⟨_, t, fun x => (bijective_D (dualSystem_eq_system_dualCoef (tc χ C))).1 ((e _).trans (.trans ?_ (Z.D_dual (tc χ C) (dualSystem_eq_system_dualCoef _) _).symm))⟩
  rw [e, D_dual _ C (dualSystem_eq_system_dualCoef C)]
  exact Z.map_twistBy (cf C) t.dual _

theorem Null.twistBy {Z : Oper N R X S} (h : Z.Null) : (twistBy χ Z).Null := by
  by_cases c : IsClassFn S χ
  swap; · rwa [Oper.twistBy, dif_neg c]
  obtain ⟨H, nat, k⟩ := Z.null_iff.1 h
  refine (null_iff _).2 ⟨tt c H, isNat_tt c nat, fun C => ?_⟩
  obtain ⟨a, b⟩ := isHom_twistEquiv c C
  refine ⟨fun n x m => ?_, fun x => ?_⟩
  · rw [tt_apply, show n + 1 = n + 0 + 1 + 0 by simp]; exact b.deg ((k (tc χ C)).1 (a.deg m))
  · rw [ch_twistBy_eq_tt Z c, tt_apply c C Z.ch, (k (tc χ C)).2, map_add, a.comm, ← b.comm]; rfl

theorem Over.twistBy {Z : Oper N R X S} {φ : R →+* R'} {Z' : Oper N R' X T} (h : Z.Over φ Z') {ψ : (Af K)ˣ →* R'ˣ} (c : IsClassFn S χ) (c' : IsClassFn T ψ)
    (e : ∀ x, φ (χ x) = ψ x) : (twistBy χ Z).Over φ (twistBy ψ Z') := by
  rw [over_iff_chainMap_over] at h ⊢
  intro C C' w k x
  have t := tw_tsub X C.π c
  have o (f : GA K N → C.W) : w ∘ tf X χ f = tf X ψ (w ∘ f) := funext fun _ => (w.map_smulₛₗ _ _).trans (congrArg (· • _) (e _))
  have a : IsChange w (sy (tc χ C)) (sy (tc ψ C')) := ⟨rfl, k.eqv, fun s f m => by
    rw [← tf_tf_inv_cancel (X := X) (χ := χ) f, o]; exact ((tw_tsub X _ c').mem _).2 (k.sub s _ ((t.symm.mem f).2 m)), k.null⟩
  have b : ∀ x, te c' C' (change w (sy C) (sy C') x) = change w (sy (tc χ C)) (sy (tc ψ C')) (te c C x) :=
    Sys.Ch.ind (fun s f m => by rw [k.of m, twistEquiv_of c C m, twistEquiv_of c' C' (k.sub s f m), a.of (s := s) ((t.mem f).2 m), o]) fun _ _ a b => by simp only [map_add, a, b]
  rw [ch_twistBy_eq_tt Z c, ch_twistBy_eq_tt Z' c', tt_apply c', LinearEquiv.symm_apply_eq, b, b, tt_apply c, LinearEquiv.apply_symm_apply]
  exact h (tc χ C) (tc ψ C') w a _

theorem twistBy_hecke (lev : IsLev p S) (c : IsClassFn S χ) (v i) :
    twistBy χ ((χ (unif v) : R) ^ i • Oper.hecke X S v i : Oper N R X S) = Oper.hecke X S v i := by
  by_cases hv : v ∈ S; · simp [Oper.hecke, hv]
  refine injective_operator_ch (funext fun C => Sys.hom_ext fun s _ f m => ?_)
  have m' := ((tw_tsub X C.π c).mem f).2 m
  rw [ch_twistBy_eq_tt _ c, tt_apply, LinearEquiv.symm_apply_eq, map_smul, ch_hecke_eq_hecke_sy lev hv, Pi.smul_apply, LinearMap.smul_apply, twistEquiv_of c C m]
  beta_reduce
  rw [hecke_of lev hv C _ m, hecke_of lev hv (tc χ C) _ (s := s) m', twistEquiv_of c C (s := s) (HeckeOperators.heckeP_mem lev hv m)]
  exact (((sy (tc χ C)).isCo_of.lin s).smul _ _ (HeckeOperators.heckeP_mem lev hv m')).symm.trans (congrArg _ (X.twist_heckeP lev hv c i f).symm)

variable [Algebra ℤ_[p] R] [Algebra ℤ_[p] R']

def flip : Oper N R X S →ₐ[R] Oper N R X S := dual.comp (twistBy (ep p K R (1 - N)))
theorem flip_eq : Z.flip = (twistBy (ep p K R (1 - N)) Z).dual := rfl

theorem flip_comm (C : X.Coef N R S) {π A} (a) (k : Supp (N := N) rfl X C.A A) (t : IsCoeffTwist X S (ep p K R (1 - N)) (fn rfl C.π) π) (x) :
    let F := (X.sys (coef S (cong p K N) (fn rfl C.π)) A).map (X.sys (coef S (cong p K N) π) A) id (tf X (ep p K R (1 - N))) ∘ₗ D rfl (sy C) _
    F (Z.flip.ch C x) = Z.ch ⟨C.W, π, A, a⟩ (F x) := by
  simp only [LinearMap.comp_apply]
  rw [flip_eq, D_dual _ C (π := fn rfl C.π) (a := a) (sys_sys k)]
  exact Z.map_twistBy ⟨C.W, fn rfl C.π, A, a⟩ t _

theorem Null.flip {Z : Oper N R X S} (h : Z.Null) : Z.flip.Null := h.twistBy.dual

variable (lev : IsLev p S) (nil : IsNilpotent (p : R))
include lev nil

theorem flip_flip : Z.flip.flip = Z := by
  have c := isClassFn_epsPow X lev nil
  rw [flip_eq, flip_eq, twistBy_dual _ (c _), dual_dual, ep_inv_eq_ep_neg, ← twistBy_mul _ (c _) (c _), epsPow_mul, add_neg_cancel,
    show ep p K R 0 = 1 from MonoidHom.ext fun _ => zpow_zero _, twistBy_one]

theorem Over.flip {Z : Oper N R X S} {φ : R →+* R'} {Z' : Oper N R' X T} (h : Z.Over φ Z') (lev' : IsLev p T) : Z.flip.Over φ Z'.flip := by
  refine (h.twistBy (isClassFn_epsPow X lev nil _) (isClassFn_epsPow X lev' (by simpa using nil.map φ) _) fun x => ?_).dual
  have e (a : ℤ_[p]) : φ (algebraMap _ R a) = algebraMap _ R' a := by
    obtain ⟨n, z⟩ := nil
    obtain ⟨b, e⟩ := Ideal.mem_span_singleton.1 (a.appr_spec n)
    rw [eq_add_of_sub_eq e]
    simp [z, show (p : R') ^ n = 0 by simpa using congrArg φ z]
  rw [ep_apply_eq_eps_pow, ep_apply_eq_eps_pow, ← show Units.map φ.toMonoidHom (eps p .univ R x) = eps p .univ R' x from Units.ext (e _), ← map_zpow (Units.map φ.toMonoidHom)]; rfl

theorem push_flip (φ : R →+* R') (lev' : IsLev p T) (le : T ⊆ S) : Z.flip.push φ T = (Z.push φ T).flip :=
  push_eq φ le _ ((over_iff_chainMap_over ..).1 (Over.flip lev nil ((over_iff_chainMap_over ..).2 (Z.ov_ch_push_ch φ le)) lev'))

theorem flip_hecke (v) {i} (le : i ≤ N) : (Oper.hecke X S v i : Oper N R X S).flip * Oper.hecke X S v N = Oper.hecke X S v (N - i) := by
  by_cases hv : v ∈ S; · simp [Oper.hecke, hv]
  rw [← ((ep p K R (1 - N) (unif v)).isUnit.pow i).smul_left_cancel, ← smul_mul_assoc, ← map_smul, flip_eq, twistBy_hecke lev (isClassFn_epsPow X lev nil _), dual_hecke lev v le]
  congr 1
  rcases N with _ | N; · simp [Nat.le_zero.1 le]
  have e : ((eps p .univ R (unif v))⁻¹ : Rˣ) = (Ideal.absNorm v.asIdeal : R) := Units.inv_eq_of_mul_eq_one_right <| by
    simpa only [mul_comm] using eps_unif (p := p) (R := R) .univ (fun m => hv (lev.2 m)) trivial X.totallyComplex
  rw [ep_apply_eq_eps_pow, show (1 - (N + 1 : ℕ) : ℤ) = -N by omega, _root_.zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, e, pow_mul']; rfl

end ArtinAllFields.EF.Sh.Oper
