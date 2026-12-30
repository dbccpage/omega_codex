import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Inflation.DirectLimit
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Representability.FlatComplexes
noncomputable section
namespace ArtinSoluble.R
open Lift Function LinearMap TensorProduct
variable {A : Type} [CommRing A] {G : Type} [Group G] {ι : Type} [Preorder ι] {E E' : Type}
  [AddCommGroup E] [Module A E] [AddCommGroup E'] [Module A E']

namespace Cplx
variable (X : Cplx A G ι) {Y : Cplx A G ι} (T : Dir ι) {L : ι}

def coefficientMapH0 (f : E →ₗ[A] E') : (X.tensor E).d0.ker.Hom (X.tensor E').d0.ker where
  app L := (h0 (X.d0.app L)).map f
  app_res _ x := Subtype.ext (rl _ f x.1).symm
  app_ρ _ x := Subtype.ext (rl _ f x.1).symm

theorem coefficientMapH0_val (f : E →ₗ[A] E') (x) : ((X.coefficientMapH0 f).app L x).1 = f.lTensor _ x.1 := rfl

def coefficientMapLimitH0 : (E →ₗ[A] E') →ₗ[A] (X.tensor E).V T →ₗ[A] (X.tensor E').V T where
  toFun f := (X.coefficientMapH0 f).lim T
  map_add' f g := LinearMap.ext fun v => Sys.lim_induction v fun L hL x => by
    rw [LinearMap.add_apply, Sys.Hom.lim_of _ hL, Sys.Hom.lim_of _ hL, Sys.Hom.lim_of _ hL, ← map_add]
    exact congrArg _ (Subtype.ext (LinearMap.congr_fun (lTensor_add _ f g) x.1))
  map_smul' a f := LinearMap.ext fun v => Sys.lim_induction v fun L hL x => by
    rw [LinearMap.smul_apply, Sys.Hom.lim_of _ hL, Sys.Hom.lim_of _ hL, ← map_smul]
    exact congrArg _ (Subtype.ext (LinearMap.congr_fun (lTensor_smul _ a f) x.1))

variable {T} in
theorem coefficientMapLimitH0_of (f : E →ₗ[A] E') (hL : L ∈ T.set) (x) :
    X.coefficientMapLimitH0 T f ((X.tensor E).d0.ker.of T L x) = (X.tensor E').d0.ker.of T L ((X.coefficientMapH0 f).app L x) :=
  (X.coefficientMapH0 f).lim_of hL x

theorem coefficientMapLimitH0_action (f : E →ₗ[A] E') (g v) : X.coefficientMapLimitH0 T f ((X.tensor E).ρV T g v) = (X.tensor E').ρV T g (X.coefficientMapLimitH0 T f v) :=
  (X.coefficientMapH0 f).lim_ρ g v

@[reducible] def fn : Fn A where
  obj E _ _ := ModuleCat.of A ((X.tensor E).V T)
  map := X.coefficientMapLimitH0 T
  map_id v := Sys.lim_induction v fun L hL x => by
    rw [coefficientMapLimitH0_of _ _ hL]; exact congrArg _ (Subtype.ext (lTensor_id_apply _ _ x.1))
  map_map f g v := Sys.lim_induction v fun L hL x => by
    rw [coefficientMapLimitH0_of _ _ hL, coefficientMapLimitH0_of _ _ hL, coefficientMapLimitH0_of _ _ hL]
    exact congrArg _ (Subtype.ext (lTensor_comp_apply _ g f x.1).symm)

@[reducible] def fnρ (g : G) : (X.fn T).Hom (X.fn T) :=
  ⟨fun E _ _ => (X.tensor E).ρV T g, fun f v => (X.coefficientMapLimitH0_action T f g v).symm⟩

variable {X} in
@[reducible] def Hom.fn (φ : X.Hom Y) (T : Dir ι) : (X.fn T).Hom (Y.fn T) where
  app E _ _ := (φ.tensor E).z0.lim T
  nat f v := Sys.lim_induction v fun L hL x => by
    change Sys.Hom.lim T _ (X.coefficientMapLimitH0 T f _) = Y.coefficientMapLimitH0 T f _
    rw [coefficientMapLimitH0_of _ _ hL, Sys.Hom.lim_of _ hL, Sys.Hom.lim_of _ hL, coefficientMapLimitH0_of _ _ hL]
    exact congrArg _ (Subtype.ext (rl _ f x.1))

variable {T} in
@[reducible] def subtowerFunctorHom {T' : Dir ι} (h : T.set ⊆ T'.set) : (X.fn T).Hom (X.fn T') where
  app E _ _ := (X.tensor E).d0.ker.subtowerLimitMap h
  nat f v := ((X.coefficientMapH0 f).lim_subtowerLimitMap h v).symm

theorem fn_isExact {J : Ideal A} (𝔫 : Ideal A) (f0 : ∀ L, Module.Flat A (X.C0.obj L))
    (f1 : ∀ L, Module.Flat A (X.C1.obj L)) (f2 : ∀ L, Module.Flat A (X.C2.obj L))
    (ac : ∀ (E : Type) [AddCommGroup E] [Module A E], Kills J E → (X.tensor E).Acyclic T) :
    (X.fn T).IsExact J 𝔫 where
  half f g _ hf hg e v hv := by
    obtain ⟨L, hL, x, hx, rfl⟩ := (X.coefficientMapH0 g).exists_of_lim_eq_zero hv
    obtain ⟨y, hy⟩ := (lTensor_exact _ e hg x.1).1 (congrArg Subtype.val hx)
    have : (X.d0.app L).rTensor _ y = 0 :=
      Module.Flat.lTensor_preserves_injective_linearMap f hf (by rw [← rl, hy, map_zero]; exact x.2)
    exact ⟨_, (X.coefficientMapLimitH0_of f hL ⟨y, this⟩).trans (congrArg _ (Subtype.ext hy))⟩
  mono f _ hf := (X.coefficientMapH0 f).lim_injective fun L x y h =>
    Subtype.ext (Module.Flat.lTensor_preserves_injective_linearMap f hf (congrArg Subtype.val h))
  epi {E E'} _ _ _ _ g k hg v := Sys.lim_induction v fun L hL x => by
    obtain ⟨y, hy⟩ := lTensor_surjective _ hg x.1
    have e := fun M [AddCommGroup M] [Module A M] => lTensor_exact (M : Type) (exact_subtype_ker_map g) hg
    obtain ⟨z, hz⟩ := (e _ ((X.d0.app L).rTensor _ y)).1 (by rw [← rl, hy]; exact x.2)
    have : (X.d1.app L).rTensor _ z = 0 :=
      Module.Flat.lTensor_preserves_injective_linearMap _ (ker g).injective_subtype
        (by rw [← rl, hz, map_zero]; exact (X.tensor E).dd y)
    obtain ⟨L', hL', l, w, hw⟩ := ac _ (k.sub (ker g)) L hL z this
    have hw : (X.d0.app L').rTensor _ w = (X.C1.res l).rTensor _ z := hw
    have : (X.d0.app L').rTensor E ((X.C0.res l).rTensor E y - (ker g).subtype.lTensor _ w) = 0 := by
      rw [map_sub, rl, hw, ← rl, hz, sub_eq_zero]; exact (X.tensor E).d0.app_res l y
    refine ⟨_, (X.coefficientMapLimitH0_of g hL' ⟨_, this⟩).trans (Eq.trans (congrArg _ (Subtype.ext ?_)) (Sys.of_res _ hL hL' l x))⟩
    rw [coefficientMapH0_val, map_sub, (e _).apply_apply_eq_zero, sub_zero, ← rl, hy]; rfl
  finitary κ v := Sys.lim_induction v fun L hL x => by
    classical
    have : ∀ y : X.C0.obj L ⊗[A] (κ →₀ A ⧸ 𝔫), ∀ᶠ s : Finset κ in Filter.atTop,
        ∑ i ∈ s, (Finsupp.lsingle i).lTensor _ ((Finsupp.lapply i).lTensor _ y) = y := fun y => by
      induction y with
      | zero => simp
      | add a b ha hb => filter_upwards [ha, hb] with s h h'; simp only [map_add, Finset.sum_add_distrib, h, h']
      | tmul a f =>
        filter_upwards [Filter.eventually_ge_atTop f.support] with s hs
        simp only [lTensor_tmul, ← tmul_sum, Finsupp.lsingle_apply, Finsupp.lapply_apply]
        rw [← f.sum_of_support_subset hs _ (by simp), f.sum_single]
    obtain ⟨s, hs⟩ := (this x.1).exists
    refine ⟨s, (Finset.sum_congr rfl fun i _ =>
      (congrArg (X.coefficientMapLimitH0 T _) (X.coefficientMapLimitH0_of _ hL x)).trans (X.coefficientMapLimitH0_of _ hL _)).trans ?_⟩
    rw [← map_sum]
    exact congrArg _ (Subtype.ext ((Submodule.coe_sum _ _ _).trans hs))

end Cplx
end ArtinSoluble.R
