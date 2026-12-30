import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisationType
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ThetaGroups.AdaptedFrame
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.NilpotentThickenings.Isomorphism
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.Basic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Flatness.FlatOfSurjectiveComposition
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.QuasiFinite.FiniteOfProperFiniteFibres
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Flatness.FactorThroughClosedGenericFibre
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RationalPoints.MorphismExtGeometricPoints
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.GluingOfCocycle
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped TensorProduct
noncomputable section
namespace UnitaryShimuraModels
abbrev SmallScheme₄ : Type 1 := Scheme.{0}
abbrev Sp (R : Type) [CommRing R] : SmallScheme₄ := Spec (CommRingCat.of R)
abbrev spm {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) : Sp S ⟶ Sp R :=
  Spec.map (CommRingCat.ofHom φ)

structure AbS (R : Type) [CommRing R] (g : ℕ) : Type 1 where
  A : SmallScheme₄
  f : A ⟶ Sp R
  L : RelativeGroupLaw R f
  comm : L.IsCommutative
  bundle : AbelianSchemePropertyBundle R f
  dim : ∀ s : ↥(Sp R), topologicalKrullDim ↥(f.base ⁻¹' {s}) = g

namespace AbS
variable {R : Type} [CommRing R] {g g' g'' : ℕ}
def Pt (X : AbS R g) {T : SmallScheme₄} (t : T ⟶ Sp R) : Type := SchemeHomOver t X.f
instance (X : AbS R g) {T : SmallScheme₄} (t : T ⟶ Sp R) : AddCommGroup (X.Pt t) where
  add x y := X.L.mul t x y
  zero := X.L.one t
  neg x := X.L.inv t x
  add_assoc := X.L.mul_assoc t
  zero_add := X.L.one_mul t
  add_zero := X.L.mul_one t
  neg_add_cancel := X.L.inv_mul_cancel t
  add_comm := X.comm t
  nsmul n x := X.L.nsmul t n x
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := @zsmulRec _ ⟨X.L.one t⟩ ⟨X.L.mul t⟩ ⟨X.L.inv t⟩ (fun n x => X.L.nsmul t n x)
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
def Pt.res (X : AbS R g) {T T' : SmallScheme₄} {t : T ⟶ Sp R} {t' : T' ⟶ Sp R} (ψ : T' ⟶ T) (h : ψ ≫ t = t') :
    X.Pt t →+ X.Pt t' :=
  AddMonoidHom.mk' (fun x => GoodReductionJacobian.schemeHomOverComp ψ h x)
    fun x y => X.L.mul_natural t t' ψ h x y
abbrev P (X : AbS R g) (T : Type) [CommRing T] [Algebra R T] : Type := X.Pt (spm (algebraMap R T))
def P.map (X : AbS R g) {T T' : Type} [CommRing T] [Algebra R T] [CommRing T'] [Algebra R T']
    (h : T →ₐ[R] T') : X.P T →+ X.P T' :=
  Pt.res X (spm h.toRingHom) (by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2; exact h.comp_algebraMap)
def IsHom (X : AbS R g) (Y : AbS R g') (m : Y.Pt X.f) : Prop :=
  ∀ {T : SmallScheme₄} (t : T ⟶ Sp R) (x y : X.Pt t),
    Pt.res Y (x + y).1 (x + y).2 m = Pt.res Y x.1 x.2 m + Pt.res Y y.1 y.2 m
def Hom (X : AbS R g) (Y : AbS R g') : AddSubgroup (Y.Pt X.f) where
  carrier := {m | IsHom X Y m}
  zero_mem' := fun t x y => by simp
  add_mem' := fun {a b} ha hb T t x y => by
    simp only [map_add, ha t x y, hb t x y]; abel
  neg_mem' := fun {a} ha T t x y => by simp only [map_neg, ha t x y]; abel
variable {X : AbS R g} {Y : AbS R g'} {Z : AbS R g''}
abbrev Hom.m (φ : Hom X Y) : X.A ⟶ Y.A := φ.1.1
theorem Hom.over (φ : Hom X Y) : Hom.m φ ≫ Y.f = X.f := φ.1.2
def Hom.app (φ : Hom X Y) {T : SmallScheme₄} (t : T ⟶ Sp R) : X.Pt t →+ Y.Pt t :=
  AddMonoidHom.mk' (fun x => Pt.res Y x.1 x.2 φ.1) fun x y => φ.2 t x y
@[simp] theorem Hom.app_val (φ : Hom X Y) {T : SmallScheme₄} (t : T ⟶ Sp R) (x : X.Pt t) :
    (Hom.app φ t x).1 = x.1 ≫ Hom.m φ := rfl
@[simp] theorem Pt.res_val {T T' : SmallScheme₄} {t : T ⟶ Sp R} {t' : T' ⟶ Sp R} (ψ : T' ⟶ T) (h : ψ ≫ t = t')
    (x : X.Pt t) : (Pt.res X ψ h x).1 = ψ ≫ x.1 := rfl
theorem Hom.ext' {φ ψ : Hom X Y} (h : Hom.m φ = Hom.m ψ) : φ = ψ := Subtype.ext (Subtype.ext h)
theorem Hom.add_app (φ ψ : Hom X Y) {T : SmallScheme₄} (t : T ⟶ Sp R) (x : X.Pt t) :
    Hom.app (φ + ψ) t x = Hom.app φ t x + Hom.app ψ t x := map_add (Pt.res Y x.1 x.2) φ.1 ψ.1
theorem Hom.app_res (φ : Hom X Y) {T T' : SmallScheme₄} {t : T ⟶ Sp R} {t' : T' ⟶ Sp R} (ψ : T' ⟶ T)
    (h : ψ ≫ t = t') (x : X.Pt t) : Hom.app φ t' (Pt.res X ψ h x) = Pt.res Y ψ h (Hom.app φ t x) :=
  Subtype.ext (Category.assoc _ _ _)
def Hom.comp (ψ : Hom Y Z) (φ : Hom X Y) : Hom X Z :=
  ⟨Hom.app ψ X.f φ.1, fun t x y => by
    rw [← Hom.app_res, ← Hom.app_res, ← Hom.app_res, φ.2 t x y, map_add]⟩
@[simp] theorem Hom.comp_m (ψ : Hom Y Z) (φ : Hom X Y) : Hom.m (Hom.comp ψ φ) = Hom.m φ ≫ Hom.m ψ := rfl
theorem Hom.comp_app (ψ : Hom Y Z) (φ : Hom X Y) {T : SmallScheme₄} (t : T ⟶ Sp R) (x : X.Pt t) :
    Hom.app (Hom.comp ψ φ) t x = Hom.app ψ t (Hom.app φ t x) := Subtype.ext (Category.assoc _ _ _).symm
def Hom.id (X : AbS R g) : Hom X X := ⟨⟨𝟙 X.A, Category.id_comp _⟩, fun t x y => by
  have h : ∀ z : X.Pt t, Pt.res X z.1 z.2 ⟨𝟙 X.A, Category.id_comp _⟩ = z :=
    fun z => Subtype.ext (Category.comp_id _)
  rw [h, h, h]⟩
def End (X : AbS R g) : Type := Hom X X
instance : Ring (End X) :=
  { (inferInstance : AddCommGroup (Hom X X)) with
    mul φ ψ := Hom.comp φ ψ
    one := Hom.id X
    mul_assoc := fun _ _ _ => Hom.ext' (Category.assoc _ _ _).symm
    one_mul := fun _ => Hom.ext' (Category.comp_id _)
    mul_one := fun _ => Hom.ext' (Category.id_comp _)
    left_distrib := fun a b c => Subtype.ext (map_add (Hom.app a X.f) b.1 c.1)
    right_distrib := fun a b c => Subtype.ext (Hom.add_app a b X.f c.1)
    zero_mul := fun a => Subtype.ext (map_zero (Pt.res X a.1.1 a.1.2))
    mul_zero := fun a => Subtype.ext (map_zero (Hom.app a X.f)) }
abbrev End.h (φ : End X) : Hom X X := φ

structure IsBC {R' : Type} [CommRing R'] (φ : R →+* R') (X : AbS R g) (X' : AbS R' g)
    (gA : X'.A ⟶ X.A) : Prop where
  pb : IsPullback gA X'.f X.f (spm φ)
  add : ∀ {T : SmallScheme₄} (t' : T ⟶ Sp R') (x y : X'.Pt t'), (x + y).1 ≫ gA =
    (X.L.mul (t' ≫ spm φ) ⟨x.1 ≫ gA, by rw [Category.assoc, pb.w, ← Category.assoc, x.2]⟩
      ⟨y.1 ≫ gA, by rw [Category.assoc, pb.w, ← Category.assoc, y.2]⟩).1

structure Lie (X : AbS R g) : Type 1 where
  V : Type
  [addCommGroup₂ : AddCommGroup V]
  [mod : Module R V]
  [fin : Module.Finite R V]
  [proj : Module.Projective R V]
  τ : ∀ (T : Type) [CommRing T] [Algebra R T] (I : Ideal T), I * I = ⊥ → (I ⊗[R] V →+ X.P T)
  inj : ∀ (T : Type) [CommRing T] [Algebra R T] (I : Ideal T) (h : I * I = ⊥), Function.Injective (τ T I h)
  range : ∀ (T : Type) [CommRing T] [Algebra R T] (I : Ideal T) (h : I * I = ⊥) (x : X.P T),
    x ∈ (τ T I h).range ↔ P.map X (Ideal.Quotient.mkₐ R I) x = 0
  nat : ∀ (T T' : Type) [CommRing T] [Algebra R T] [CommRing T'] [Algebra R T'] (u : T →ₐ[R] T')
    (I : Ideal T) (I' : Ideal T') (h : I * I = ⊥) (h' : I' * I' = ⊥) (a : I) (a' : I') (v : V),
    u a = a' → P.map X u (τ T I h (a ⊗ₜ v)) = τ T' I' h' (a' ⊗ₜ v)
attribute [instance] Lie.addCommGroup₂ Lie.mod Lie.fin Lie.proj
def Lie.IsDifferentialOf (d : Lie X) (d' : Lie Y) (φ : Hom X Y) (D : d.V →ₗ[R] d'.V) : Prop :=
  ∀ (T : Type) [CommRing T] [Algebra R T] (I : Ideal T) (h : I * I = ⊥) (a : I) (v : d.V),
    Hom.app φ _ (d.τ T I h (a ⊗ₜ v)) = d'.τ T I h (a ⊗ₜ D v)

abbrev pb {A B : SmallScheme₄} (m : A ⟶ B) (M : B.Modules) : A.Modules := (Scheme.Modules.pullback m).obj M
abbrev LocallyIsomorphicOnBase (X : AbS R g) (M M' : X.A.Modules) : Prop := Polarisation.LocIsoOnBase X.f M M'
def SameCl (X : AbS R g) (M M' : X.A.Modules) : Prop :=
  Polarisation.LocIsoOnBase (pullback.fst X.f X.f ≫ X.f) (Polarisation.mumfordBundle X.f X.L M)
    (Polarisation.mumfordBundle X.f X.L M')
def MemPolarisationKernel (X : AbS R g) (M : X.A.Modules) {T : Type} [CommRing T] [Algebra R T] (x : X.P T) : Prop :=
  Polarisation.MemKernel X.f X.L M _ x
end AbS
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryShimuraModels.AbelianSchemeRigidity

theorem ext_of_std {X Y S X' : Scheme.{0}} (f g : X ⟶ Y) (s : Y ⟶ S) [IsSeparated s]
    (hs : f ≫ s = g ≫ s) (h : X' ⟶ X) [IsSchemeTheoreticallyDominant h] (hh : h ≫ f = h ≫ g) :
    f = g := by
  let i := pullback.snd (pullback.diagonal s) (pullback.lift f g hs)
  let j : X' ⟶ pullback (pullback.diagonal s) (pullback.lift f g hs) :=
    pullback.lift (h ≫ f) h (by
      apply pullback.hom_ext <;> simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd,
        pullback.diagonal_fst, pullback.diagonal_snd, Category.comp_id, hh])
  have hE : j ≫ i = h := pullback.lift_snd _ _ _
  have : IsIso i := by
    rw [IsClosedImmersion.isIso_iff_ker_eq_bot, eq_bot_iff]
    calc i.ker ≤ (j ≫ i).ker := Scheme.Hom.le_ker_comp _ _
      _ = ⊥ := by rw [hE]; exact h.ker_eq_bot
  have h1 := pullback.condition (f := pullback.diagonal s) (g := pullback.lift f g hs)
  have e1 := congrArg (· ≫ pullback.fst s s) h1
  have e2 := congrArg (· ≫ pullback.snd s s) h1
  simp only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd, pullback.lift_fst,
    pullback.lift_snd, Category.comp_id] at e1 e2
  exact (cancel_epi i).1 (e1.symm.trans e2)

theorem std_spec {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (hφ : Function.Injective φ) :
    IsSchemeTheoreticallyDominant (Spec.map (CommRingCat.ofHom φ)) := by
  rw [isSchemeTheoreticallyDominant_iff]
  refine Scheme.IdealSheafData.ext_of_isAffine ?_
  rw [Scheme.Hom.ker_apply]
  simp only [Scheme.IdealSheafData.ideal_bot, Pi.bot_apply]
  rw [← RingHom.injective_iff_ker_eq_bot]
  have e : (Spec.map (CommRingCat.ofHom φ)).app ⊤ = (Scheme.ΓSpecIso (CommRingCat.of R)).hom ≫
      CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso (CommRingCat.of R')).inv := by
    rw [← Scheme.ΓSpecIso_naturality_assoc, Iso.hom_inv_id, Category.comp_id]
  rw [e]
  exact ((Scheme.ΓSpecIso (CommRingCat.of R')).commRingCatIsoToRingEquiv.symm.injective).comp
    (hφ.comp (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv.injective)

open AbS in
theorem rigid_inj {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (hφ : Function.Injective φ)
    {g g' : ℕ} (X : AbS R g) (X' : AbS R' g) (gX : X'.A ⟶ X.A) (Y : AbS R g') (u : Hom X Y)
    (hb : IsBC φ X X' gX) (h : gX ≫ Hom.m u = gX ≫ Hom.m (0 : Hom X Y)) : u = 0 := by
  have := X.bundle.smooth
  have := Y.bundle.proper
  have : IsSchemeTheoreticallyDominant (spm φ) := std_spec φ hφ
  have : IsSchemeTheoreticallyDominant gX := IsSchemeTheoreticallyDominant.of_isPullback hb.pb.flip
  exact Hom.ext' (ext_of_std _ _ Y.f (by rw [Hom.over, Hom.over]) gX h)

open AbS in
theorem rigid_iso {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') {g : ℕ}
    (X Y : AbS R g) (X' Y' : AbS R' g) (gX : X'.A ⟶ X.A) (gY : Y'.A ⟶ Y.A) (u : Hom X Y)
    (u' : Hom X' Y') (hX : IsBC φ X X' gX) (hY : IsBC φ Y Y' gY) (hs : Function.Surjective φ)
    (hn : IsNilpotent (RingHom.ker φ)) (hu : Hom.m u' ≫ gY = gX ≫ Hom.m u) (hi : IsIso (Hom.m u')) :
    IsIso (Hom.m u) := by
  have := X.bundle.smooth
  have := Y.bundle.smooth
  exact isIso_of_isPullback_of_isIso_of_isNilpotent_ker R R' φ hs hn X.f Y.f (Hom.m u) (Hom.over u)
    X'.f Y'.f gX hX.pb gY hY.pb (Hom.m u') hu (Hom.over u')

end UnitaryShimuraModels.AbelianSchemeRigidity
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
noncomputable section
namespace UnitaryShimuraModels.AbelianSchemeRigidity
open AbS

theorem mul_congr' {R : Type} [CommRing R] {A : SmallScheme₄} {f : A ⟶ Sp R} (L : RelativeGroupLaw R f)
    {T : SmallScheme₄} {t t' : T ⟶ Sp R} (e : t = t') (x y : SchemeHomOver t f) (x' y' : SchemeHomOver t' f)
    (hx : x.1 = x'.1) (hy : y.1 = y'.1) : (L.mul t x y).1 = (L.mul t' x' y').1 := by
  subst e
  rw [Subtype.ext hx, Subtype.ext hy]

theorem specMap_comp₂₉ {R S U : Type} [CommRing R] [CommRing S] [CommRing U] (φ : R →+* S) (ψ : S →+* U) :
    spm (ψ.comp φ) = spm ψ ≫ spm φ := by
  rw [spm, spm, spm, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

variable {R S U : Type} [CommRing R] [CommRing S] [CommRing U] {g : ℕ}

theorem IsBC.comp' {φ : R →+* S} {ψ : S →+* U} {X : AbS R g} {X' : AbS S g} {X'' : AbS U g}
    {a : X'.A ⟶ X.A} {b : X''.A ⟶ X'.A} (ha : IsBC φ X X' a) (hb : IsBC ψ X' X'' b) :
    IsBC (ψ.comp φ) X X'' (b ≫ a) where
  pb := by rw [specMap_comp₂₉]; exact hb.pb.paste_horiz ha.pb
  add := by
    intro T t x y
    rw [← Category.assoc, hb.add t x y]
    refine (ha.add (t ≫ spm ψ) ⟨x.1 ≫ b, by rw [Category.assoc, hb.pb.w, ← Category.assoc, x.2]⟩
      ⟨y.1 ≫ b, by rw [Category.assoc, hb.pb.w, ← Category.assoc, y.2]⟩).trans ?_
    exact mul_congr' X.L (by rw [specMap_comp₂₉, Category.assoc]) _ _ _ _ (Category.assoc _ _ _)
      (Category.assoc _ _ _)

theorem IsBC.cancel {α : S →+* U} {j : U →+* R} {X' : AbS S g} {XL : AbS U g} {XΩ : AbS R g}
    {c : XL.A ⟶ X'.A} {k : XΩ.A ⟶ X'.A} (b : XΩ.A ⟶ XL.A) (hc : IsBC α X' XL c)
    (hk : IsBC (j.comp α) X' XΩ k) (hbc : b ≫ c = k) (hbf : b ≫ XL.f = XΩ.f ≫ spm j) :
    IsBC j XL XΩ b where
  pb := by
    have h := hk.pb
    rw [← hbc, specMap_comp₂₉] at h
    exact IsPullback.of_right h hbf hc.pb
  add := by
    intro T t x y
    apply hc.pb.hom_ext
    · have e1 : (x + y).1 ≫ b ≫ c = (x + y).1 ≫ k := by rw [hbc]
      refine e1.trans ((hk.add t x y).trans ?_)
      refine Eq.trans ?_ (hc.add (t ≫ spm j) ⟨x.1 ≫ b, by rw [Category.assoc, hbf, ← Category.assoc, x.2]⟩
        ⟨y.1 ≫ b, by rw [Category.assoc, hbf, ← Category.assoc, y.2]⟩).symm
      exact mul_congr' X'.L (by rw [specMap_comp₂₉, Category.assoc]) _ _ _ _
        (by simp only [Category.assoc, hbc]) (by simp only [Category.assoc, hbc])
    · have hp : (x + y).1 ≫ XΩ.f = t := (x + y).2
      have e2 : (x + y).1 ≫ b ≫ XL.f = t ≫ spm j := by rw [hbf, ← Category.assoc, hp]
      exact e2.trans (XL.L.mul _ _ _).2.symm

end UnitaryShimuraModels.AbelianSchemeRigidity
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
noncomputable section
namespace UnitaryShimuraModels.AbelianSchemeRigidity
open AbS

section
variable {O Ω L : Type} [CommRing O] [Field Ω] [Field L] [Algebra O Ω] {T : Subalgebra O Ω}
  {j : L →+* Ω} {jT : T →+* L} {g : ℕ} {X : AbS O g} {XL : AbS L g} {aX : XL.A ⟶ X.A}

def toT (hXL : IsBC (jT.comp (algebraMap O T)) X XL aX) :
    XL.A ⟶ pullback X.f (spm (algebraMap O T)) :=
  pullback.lift aX (XL.f ≫ spm jT) (by rw [hXL.pb.w, specMap_comp₂₉, Category.assoc])

theorem toT_fst (hXL : IsBC (jT.comp (algebraMap O T)) X XL aX) :
    toT hXL ≫ pullback.fst _ _ = aX := pullback.lift_fst _ _ _
theorem toT_snd (hXL : IsBC (jT.comp (algebraMap O T)) X XL aX) :
    toT hXL ≫ pullback.snd _ _ = XL.f ≫ spm jT := pullback.lift_snd _ _ _
end

section
variable {O Ω L : Type} [CommRing O] [Field Ω] [Field L] [Algebra O Ω] {T : Subalgebra O Ω}
  {j : L →+* Ω} {jT : T →+* L} {g g' : ℕ} {X : AbS O g} {XL : AbS L g} {aX : XL.A ⟶ X.A}
  {Y : AbS O g'} {YL : AbS L g'} {aY : YL.A ⟶ Y.A}

def descendedMorphism (hXL : IsBC (jT.comp (algebraMap O T)) X XL aX) (hYL : IsBC (jT.comp (algebraMap O T)) Y YL aY)
    (g₀ : pullback X.f (spm (algebraMap O T)) ⟶ pullback Y.f (spm (algebraMap O T)))
    (hg₀ : g₀ ≫ pullback.snd _ _ = pullback.snd _ _) : XL.A ⟶ YL.A :=
  hYL.pb.lift (toT hXL ≫ g₀ ≫ pullback.fst _ _) XL.f (by
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc g₀, hg₀, ← Category.assoc,
      toT_snd, specMap_comp₂₉, Category.assoc])

theorem descendedMorphism_fst (hXL : IsBC (jT.comp (algebraMap O T)) X XL aX)
    (hYL : IsBC (jT.comp (algebraMap O T)) Y YL aY)
    (g₀ : pullback X.f (spm (algebraMap O T)) ⟶ pullback Y.f (spm (algebraMap O T)))
    (hg₀ : g₀ ≫ pullback.snd _ _ = pullback.snd _ _) :
    descendedMorphism hXL hYL g₀ hg₀ ≫ aY = toT hXL ≫ g₀ ≫ pullback.fst _ _ := hYL.pb.lift_fst _ _ _
theorem descendedMorphism_snd (hXL : IsBC (jT.comp (algebraMap O T)) X XL aX)
    (hYL : IsBC (jT.comp (algebraMap O T)) Y YL aY)
    (g₀ : pullback X.f (spm (algebraMap O T)) ⟶ pullback Y.f (spm (algebraMap O T)))
    (hg₀ : g₀ ≫ pullback.snd _ _ = pullback.snd _ _) :
    descendedMorphism hXL hYL g₀ hg₀ ≫ YL.f = XL.f := hYL.pb.lift_snd _ _ _

theorem descendedMorphism_rel {XΩ : AbS Ω g} {YΩ : AbS Ω g'} {gX : XΩ.A ⟶ X.A} {gY : YΩ.A ⟶ Y.A}
    (hX : IsBC (algebraMap O Ω) X XΩ gX) (hY : IsBC (algebraMap O Ω) Y YΩ gY) (u : Hom XΩ YΩ)
    (hjT : j.comp jT = T.val.toRingHom)
    (hXL : IsBC (jT.comp (algebraMap O T)) X XL aX) (hYL : IsBC (jT.comp (algebraMap O T)) Y YL aY)
    {bX : XΩ.A ⟶ XL.A} {bY : YΩ.A ⟶ YL.A} (hbX : IsBC j XL XΩ bX) (hbY : IsBC j YL YΩ bY)
    (ebX : bX ≫ aX = gX) (ebY : bY ≫ aY = gY)
    (g₀ : pullback X.f (spm (algebraMap O T)) ⟶ pullback Y.f (spm (algebraMap O T)))
    (hg₀ : g₀ ≫ pullback.snd _ _ = pullback.snd _ _)
    (hq : ∀ (q₁ : pullback X.f (spm (algebraMap O Ω)) ⟶ pullback X.f (spm (algebraMap O T)))
      (q₂ : pullback Y.f (spm (algebraMap O Ω)) ⟶ pullback Y.f (spm (algebraMap O T))),
      q₁ ≫ pullback.fst _ _ = pullback.fst _ _ →
      q₁ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom T.val.toRingHom) →
      q₂ ≫ pullback.fst _ _ = pullback.fst _ _ →
      q₂ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom T.val.toRingHom) →
      q₁ ≫ g₀ = (hX.pb.isoPullback.inv ≫ Hom.m u ≫ hY.pb.isoPullback.hom) ≫ q₂) :
    Hom.m u ≫ bY = bX ≫ descendedMorphism hXL hYL g₀ hg₀ := by
  have c1 : ∀ {n : ℕ} {Z : AbS O n} {ZΩ : AbS Ω n} {ZL : AbS L n} {gZ : ZΩ.A ⟶ Z.A} {aZ : ZL.A ⟶ Z.A}
      {bZ : ZΩ.A ⟶ ZL.A} (hZ : IsBC (algebraMap O Ω) Z ZΩ gZ)
      (hZL : IsBC (jT.comp (algebraMap O T)) Z ZL aZ) (hbZ : IsBC j ZL ZΩ bZ) (ebZ : bZ ≫ aZ = gZ),
      (hZ.pb.isoPullback.inv ≫ bZ ≫ toT hZL) ≫ pullback.fst _ _ = pullback.fst _ _ ∧
      (hZ.pb.isoPullback.inv ≫ bZ ≫ toT hZL) ≫ pullback.snd _ _ =
        pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom T.val.toRingHom) := by
    intro n Z ZΩ ZL gZ aZ bZ hZ hZL hbZ ebZ
    constructor
    · rw [Category.assoc, Category.assoc, toT_fst, ebZ, hZ.pb.isoPullback_inv_fst]
    · rw [Category.assoc, Category.assoc, toT_snd, ← Category.assoc bZ, hbZ.pb.w, Category.assoc,
        ← specMap_comp₂₉, hjT, ← Category.assoc, hZ.pb.isoPullback_inv_snd]
  obtain ⟨hx1, hx2⟩ := c1 hX hXL hbX ebX
  obtain ⟨hy1, hy2⟩ := c1 hY hYL hbY ebY
  have key := congrArg (hX.pb.isoPullback.hom ≫ ·) (hq _ _ hx1 hx2 hy1 hy2)
  simp only [Category.assoc, Iso.hom_inv_id_assoc] at key
  apply hYL.pb.hom_ext
  · have k3 := congrArg (· ≫ pullback.fst Y.f (spm (algebraMap O T))) key
    simp only [Category.assoc, toT_fst] at k3
    simp only [Category.assoc, descendedMorphism_fst]
    exact k3.symm
  · simp only [Category.assoc, descendedMorphism_snd]
    rw [hbY.pb.w, ← Category.assoc, Hom.over, hbX.pb.w]
end

theorem isHom_descend {L Ω : Type} [Field L] [Field Ω] (j : L →+* Ω) {g g' : ℕ} {XL : AbS L g}
    {YL : AbS L g'} {XΩ : AbS Ω g} {YΩ : AbS Ω g'} {bX : XΩ.A ⟶ XL.A} {bY : YΩ.A ⟶ YL.A}
    (hbX : IsBC j XL XΩ bX) (hbY : IsBC j YL YΩ bY) (m : YL.Pt XL.f) (u : Hom XΩ YΩ)
    (hu : Hom.m u ≫ bY = bX ≫ m.1) : IsHom XL YL m := by
  intro T t x y
  apply Subtype.ext
  show (x + y).1 ≫ m.1 = (YL.L.mul t ⟨x.1 ≫ m.1, by rw [Category.assoc, m.2, x.2]⟩
    ⟨y.1 ≫ m.1, by rw [Category.assoc, m.2, y.2]⟩).1
  have : IsSchemeTheoreticallyDominant (spm j) := std_spec j j.injective
  have : IsSchemeTheoreticallyDominant (pullback.fst t (spm j)) :=
    IsSchemeTheoreticallyDominant.of_isPullback (IsPullback.of_hasPullback t (spm j)).flip
  have := YL.bundle.proper
  refine ext_of_std _ _ YL.f ?_ (pullback.fst t (spm j)) ?_
  · have hp : (x + y).1 ≫ XL.f = t := (x + y).2
    have hm : m.1 ≫ YL.f = XL.f := m.2
    rw [Category.assoc]
    exact (congrArg ((x + y).1 ≫ ·) hm).trans (hp.trans (YL.L.mul _ _ _).2.symm)
  · let xΩ : XΩ.Pt (pullback.snd t (spm j)) := ⟨hbX.pb.lift (pullback.fst t (spm j) ≫ x.1)
      (pullback.snd t (spm j)) (by rw [Category.assoc, x.2, pullback.condition]), hbX.pb.lift_snd _ _ _⟩
    let yΩ : XΩ.Pt (pullback.snd t (spm j)) := ⟨hbX.pb.lift (pullback.fst t (spm j) ≫ y.1)
      (pullback.snd t (spm j)) (by rw [Category.assoc, y.2, pullback.condition]), hbX.pb.lift_snd _ _ _⟩
    have e1 := congrArg Subtype.val (map_add (Pt.res XL (pullback.fst t (spm j)) rfl) x y)
    have e2 := hbX.add _ xΩ yΩ
    have e3 := congrArg Subtype.val (u.2 _ xΩ yΩ)
    have e4 := hbY.add _ (Hom.app u _ xΩ) (Hom.app u _ yΩ)
    let xm : YL.Pt t := ⟨x.1 ≫ m.1, by rw [Category.assoc, m.2, x.2]⟩
    let ym : YL.Pt t := ⟨y.1 ≫ m.1, by rw [Category.assoc, m.2, y.2]⟩
    have e5 := congrArg Subtype.val (map_add (Pt.res YL (pullback.fst t (spm j)) rfl) xm ym)
    have A : pullback.fst t (spm j) ≫ (x + y).1 = (xΩ + yΩ).1 ≫ bX :=
      e1.trans ((mul_congr' XL.L pullback.condition _ _ _ _ (hbX.pb.lift_fst _ _ _).symm
        (hbX.pb.lift_fst _ _ _).symm).trans e2.symm)
    have C : (xΩ + yΩ).1 ≫ Hom.m u ≫ bY = (Hom.app u _ xΩ + Hom.app u _ yΩ).1 ≫ bY := by
      rw [← Category.assoc]; exact congrArg (· ≫ bY) e3
    rw [← Category.assoc, A, Category.assoc, ← hu, C, e4]
    refine Eq.trans ?_ e5.symm
    refine mul_congr' YL.L pullback.condition.symm _ _ _ _ ?_ ?_
    · show (xΩ.1 ≫ Hom.m u) ≫ bY = pullback.fst t (spm j) ≫ x.1 ≫ m.1
      rw [Category.assoc, hu, ← Category.assoc, hbX.pb.lift_fst, Category.assoc]
    · show (yΩ.1 ≫ Hom.m u) ≫ bY = pullback.fst t (spm j) ≫ y.1 ≫ m.1
      rw [Category.assoc, hu, ← Category.assoc, hbX.pb.lift_fst, Category.assoc]

end UnitaryShimuraModels.AbelianSchemeRigidity
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped TensorProduct
noncomputable section
namespace UnitaryShimuraModels
attribute [local instance] MvPolynomial.gradedAlgebra in
abbrev PP (R : Type) [CommRing R] (m : ℕ) : SmallScheme₄ := Proj (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R)
def IsFiniteOverQuasiProjective {R : Type} [CommRing R] {X : SmallScheme₄} (f : X ⟶ Sp R) : Prop :=
  ∃ (m : ℕ) (M : SmallScheme₄) (h : X ⟶ M) (j : M ⟶ PP R m), IsFinite h ∧ IsImmersion j ∧ QuasiCompact j ∧
    h ≫ j ≫ ProjSpace.π R m = f
def IsProj {R : Type} [CommRing R] {X : SmallScheme₄} (f : X ⟶ Sp R) : Prop :=
  ∃ (m : ℕ) (i : X ⟶ PP R m), IsFinite i ∧ i ≫ ProjSpace.π R m = f

def Val : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
  [Finite (ResidueField O)] (X : SmallScheme₄) (f : X ⟶ Sp O), IsFiniteOverQuasiProjective f → Flat f →
  (∀ (O' : Type) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [CharZero O']
    [Finite (ResidueField O')] [IsAdicComplete (maximalIdeal O') O'] (φ : O →+* O') [IsLocalHom φ]
    (x : Sp (FractionRing O') ⟶ X), x ≫ f = spm ((algebraMap O' _).comp φ) →
    ∃ (O'' : Type) (_ : CommRing O'') (_ : IsDomain O'') (_ : IsLocalRing O'') (ψ : O' →+* O'') (_ : IsLocalHom ψ)
      (χ : FractionRing O' →+* FractionRing O'') (y : Sp O'' ⟶ X),
      χ.comp (algebraMap O' _) = (algebraMap O'' _).comp ψ ∧ y ≫ f = spm (ψ.comp φ) ∧
      spm (algebraMap O'' (FractionRing O'')) ≫ y = spm χ ≫ x) → IsProj f
def SpecialPointIsReduction : Prop := ∀ (O Ω : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Ω]
  [IsAlgClosed Ω] [CharZero Ω] [Algebra O Ω] [FaithfulSMul O Ω] [Algebra.IsAlgebraic O Ω]
  (𝒪 : ValuationSubring Ω) (ι : O →+* 𝒪) [IsLocalHom ι], 𝒪.subtype.comp ι = algebraMap O Ω →
  ∀ (Y : SmallScheme₄) (f : Y ⟶ Sp O) [LocallyOfFiniteType f] (z : Sp (ResidueField 𝒪) ⟶ Y),
  z ≫ f = spm ((residue 𝒪).comp ι) →
  (∃ y : Y, y ⤳ z.base (closedPoint _) ∧ (f.base y).asIdeal = ⊥) →
  ∃ y : Sp 𝒪 ⟶ Y, y ≫ f = spm ι ∧ spm (residue 𝒪) ≫ y = z
def FlatClosureGenericFibre : Prop := ∀ (R K : Type) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K],
  (∀ (M S : SmallScheme₄) (f : M ⟶ Sp R) [QuasiCompact f] [LocallyOfFiniteType f] (fS : S ⟶ Sp K) (j₀ : S ⟶ M)
    (h : j₀ ≫ f = fS ≫ spm (algebraMap R K)), IsClosedImmersion (pullback.lift j₀ fS h) →
    ∃ (X : SmallScheme₄) (c : X ⟶ M) (j : S ⟶ X), IsClosedImmersion c ∧ j ≫ c = j₀ ∧
      IsPullback j fS (c ≫ f) (spm (algebraMap R K)) ∧ Flat (c ≫ f)) ∧
  ∀ (X S : SmallScheme₄) (f : X ⟶ Sp R) [Flat f] (fS : S ⟶ Sp K) (j : S ⟶ X), IsPullback j fS f (spm (algebraMap R K)) →
    (∀ (W : SmallScheme₄) (c : W ⟶ X) [IsClosedImmersion c], (∃ s : S ⟶ W, s ≫ c = j) → IsIso c) ∧
    (∀ x : X, ∃ y : X, y ⤳ x ∧ (f.base y).asIdeal = ⊥) ∧ (IsReduced S → IsReduced X) ∧
    ∀ U : X.Opens, IsAffineOpen U → Function.Injective (algebraMap Γ(X, U)
      (Localization (Submonoid.map (((Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ U le_top).hom)
        (nonZeroDivisors R))))
def SmoothCrit : Prop := ∀ (O K k : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Finite (ResidueField O)] [Field K] [Algebra O K] [IsFractionRing O K] [Field k] [IsAlgClosed k]
  (ρ : O →+* k) [IsLocalHom ρ] (n : ℕ) (X S : SmallScheme₄) (f : X ⟶ Sp O) [Flat f] [IsProper f] (fS : S ⟶ Sp K)
  (j : S ⟶ X), IsPullback j fS f (spm (algebraMap O K)) →
  (∀ Z ∈ irreducibleComponents S, (n : WithBot ℕ∞) ≤ topologicalKrullDim Z) →
  (∀ (W : Type) [AddCommGroup W] [Module k W] [Module kᵐᵒᵖ W] [IsCentralScalar k W] [Module.Finite k W]
    (x : Sp (TrivSqZeroExt k W) ⟶ X), x ≫ f = spm ((algebraMap k _).comp ρ) → n < Module.finrank k W →
    ∃ l : W →ₗ[k] k, l ≠ 0 ∧ spm (TrivSqZeroExt.map l).toRingHom ≫ x =
      spm (TrivSqZeroExt.map (0 : W →ₗ[k] k)).toRingHom ≫ x) →
  SmoothOfRelativeDimension n f
def FinCrit : Prop := ∀ (O K k : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field K] [IsAlgClosed K] (σ : O →+* K) [Field k] [IsAlgClosed k] (ρ : O →+* k) [IsLocalHom ρ]
  (X Y : SmallScheme₄) (c : X ⟶ Y) (f : Y ⟶ Sp O) [IsProper c] [LocallyOfFiniteType f], Function.Injective σ →
  (∀ y : Sp K ⟶ Y, y ≫ f = spm σ → {x : Sp K ⟶ X | x ≫ c = y}.Finite) →
  (∀ y : Sp k ⟶ Y, y ≫ f = spm ρ → {x : Sp k ⟶ X | x ≫ c = y}.Finite) → IsFinite c
def EtTrick : Prop := ∀ (X₃ X₂ X₁ X₀ : SmallScheme₄) (α : X₃ ⟶ X₂) (β : X₂ ⟶ X₁) (γ : X₁ ⟶ X₀)
  [IsLocallyNoetherian X₀] [LocallyOfFiniteType α] [LocallyOfFiniteType β] [LocallyOfFiniteType γ],
  Surjective α → Surjective β → Etale (α ≫ β) → Etale (β ≫ γ) → Etale γ
def Glue : Prop := ∀ (k Ω : Type) [Field k] [CharZero k] [Field Ω] [IsAlgClosed Ω] (σ : k →+* Ω) (X Y : SmallScheme₄)
  (f : X ⟶ Sp k) (f' : Y ⟶ Sp k) [LocallyOfFiniteType f] [LocallyOfFiniteType f'] [IsReduced X],
  (IsSeparated f' → ∀ a b : X ⟶ Y, a ≫ f' = f → b ≫ f' = f →
    (∀ x : Sp Ω ⟶ X, x ≫ f = spm σ → x ≫ a = x ≫ b) → a = b) ∧
  (IsSeparated f' → ∀ F : (Sp Ω ⟶ X) → (Sp Ω ⟶ Y),
    (∀ x : X, ∃ (U : X.Opens) (a : (U : SmallScheme₄) ⟶ Y), x ∈ U ∧ a ≫ f' = U.ι ≫ f ∧
      ∀ p : Sp Ω ⟶ (U : SmallScheme₄), p ≫ U.ι ≫ f = spm σ → p ≫ a = F (p ≫ U.ι)) →
    ∃ a : X ⟶ Y, a ≫ f' = f ∧ ∀ p : Sp Ω ⟶ X, p ≫ f = spm σ → p ≫ a = F p) ∧
  ∀ c : Y ⟶ X, c ≫ f = f' → IsProper c → Mono c →
    (∀ x : Sp Ω ⟶ X, x ≫ f = spm σ → ∃ y, y ≫ c = x) → IsIso c

structure Coc (X : SmallScheme₄) where
  I : Type
  [fin : Fintype I]
  U : I → X.Opens
  aff : ∀ i, IsAffineOpen (U i)
  cov : ⨆ i, U i = ⊤
  c : ∀ i j, Γ(X, U i ⊓ U j)ˣ
  coc : ∀ i j l, X.presheaf.map (homOfLE (inf_le_left : (U i ⊓ U j) ⊓ U l ≤ _)).op (c i j : Γ(X, U i ⊓ U j)) *
      X.presheaf.map (homOfLE (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
        (U i ⊓ U j) ⊓ U l ≤ U j ⊓ U l)).op (c j l : Γ(X, U j ⊓ U l)) =
    X.presheaf.map (homOfLE (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
        (U i ⊓ U j) ⊓ U l ≤ U i ⊓ U l)).op (c i l : Γ(X, U i ⊓ U l))
attribute [instance] Coc.fin
def Coc.Sec {X Y : SmallScheme₄} (ω : Coc X) (a : Y ⟶ X) (m : ℕ) (s : ∀ i, Γ(Y, a ⁻¹ᵁ ω.U i)) : Prop := ∀ i j,
  Y.presheaf.map (homOfLE (a.preimage_mono inf_le_left)).op (s i) =
    a.app (ω.U i ⊓ ω.U j) (ω.c i j : Γ(X, ω.U i ⊓ ω.U j)) ^ m *
      Y.presheaf.map (homOfLE (a.preimage_mono inf_le_right)).op (s j)
def Coc.nz {X Y : SmallScheme₄} (ω : Coc X) (a : Y ⟶ X) (s : ∀ i, Γ(Y, a ⁻¹ᵁ ω.U i)) : Y.Opens :=
  ⨆ i, Y.basicOpen (s i)
def Coc.Ample {X Y : SmallScheme₄} (ω : Coc X) (a : Y ⟶ X) : Prop :=
  ∃ (m r : ℕ) (s : Fin r → ∀ i, Γ(Y, a ⁻¹ᵁ ω.U i)), 0 < m ∧ (∀ l, ω.Sec a m (s l)) ∧
    (∀ l, IsAffineOpen (ω.nz a (s l))) ∧ ⨆ l, ω.nz a (s l) = ⊤
def AmpleSpread : Prop :=
  (∀ (R K Ω : Type) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K] [Field Ω]
    (σ : K →+* Ω) (X S Y : SmallScheme₄) (f : X ⟶ Sp R) [Flat f] [QuasiCompact f] [IsSeparated f] [LocallyOfFiniteType f]
    (fS : S ⟶ Sp K) [IsProper fS] (j : S ⟶ X) (g : Y ⟶ Sp Ω) (a : Y ⟶ X) (ω : Coc X),
    IsPullback j fS f (spm (algebraMap R K)) → IsPullback a g f (spm (σ.comp (algebraMap R K))) → ω.Ample a →
    ∃ r : R, r ≠ 0 ∧ ∀ (k : Type) [Field k] (ρ : R →+* k), ρ r ≠ 0 →
      ∀ (Z : SmallScheme₄) (h : Z ⟶ Sp k) (b : Z ⟶ X), IsPullback b h f (spm ρ) → ω.Ample b) ∧
  ∀ (k : Type) [Field k] (X Z : SmallScheme₄) (h : Z ⟶ Sp k) [IsProper h] (b : Z ⟶ X) (ω : Coc X) (m : ℕ)
    (s : ∀ i, Γ(Z, b ⁻¹ᵁ ω.U i)), IsAffineHom b → ω.Ample b → 0 < m → ω.Sec b m s → IsAffineOpen (ω.nz b s)

def NormPow : Prop := ∀ (Z : Type) [CommRing Z] [IsDomain Z] [Module.Free ℤ Z] [Module.Finite ℤ Z]
  (deg : Z → ℤ) (e : ℕ) (ι : Type) [Fintype ι] (b : Module.Basis ι ℤ Z) (P : MvPolynomial ι ℚ),
  P.IsHomogeneous e → (∀ z, (deg z : ℚ) = MvPolynomial.eval (fun i => (b.repr z i : ℚ)) P) →
  deg 1 = 1 → (∀ z z', z ≠ 0 → z' ≠ 0 → deg (z * z') = deg z * deg z') →
  ∀ z, deg z ^ Module.finrank ℤ Z = Algebra.norm ℤ z ^ e
def DivSub : Prop := ∀ (O E : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)] [Field E] [Algebra O E] [IsFractionRing O E]
  (N : ℕ) (ϖ : O) (T : Submodule O (Fin N → E)), Irreducible ϖ →
  (∀ y : Fin N → O, (fun i => algebraMap O E (y i)) ∈ T) → (∀ y ∈ T, ∃ y' ∈ T, ∃ z : Fin N → O,
    y = ϖ • y' + fun i => algebraMap O E (z i)) →
  ∃ W : Submodule E (Fin N → E), (∀ y, y ∈ W ↔ ∀ c : E, c • y ∈ T) ∧
    (∀ y, y ∈ T ↔ ∃ y' ∈ W, ∃ z : Fin N → O, y = y' + fun i => algebraMap O E (z i)) ∧
    Nat.card {y : Fin N → ResidueField O // ∃ z : Fin N → O, (∀ i, residue O (z i) = y i) ∧
      (fun i => algebraMap O E (z i) / algebraMap O E ϖ) ∈ T} =
      Nat.card (ResidueField O) ^ Module.finrank E W
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryShimuraModels
namespace ValuativeTestSquares

theorem finite_of_closed {X M P : SmallScheme₄} (h : X ⟶ M) (j : M ⟶ P) [IsFinite h] [IsImmersion j]
    [QuasiCompact j] (hc : IsClosed (Set.range (h ≫ j).base)) : IsFinite (h ≫ j) := by
  have : LocallyQuasiFinite (h ≫ j) := inferInstance
  suffices IsProper (h ≫ j) from IsFinite.of_isProper_of_locallyQuasiFinite _
  have hUC : UniversallyClosed (h ≫ j) := by
    refine UniversallyClosed.of_valuativeCriterion _ fun S => ?_
    have hmem : ∀ q, S.i₂.base q ∈ j.coborderRange := by
      intro q
      have h0 : S.i₂.base (closedPoint S.R) ∈ Set.range (h ≫ j).base := by
        refine ((IsLocalRing.specializes_closedPoint
          ((Spec.map (CommRingCat.ofHom (algebraMap S.R S.K))).base (closedPoint S.K))).map
          S.i₂.continuous).mem_closed hc ?_
        exact ⟨S.i₁.base (closedPoint S.K),
          congrArg (fun φ : Spec (.of S.K) ⟶ P => φ.base (closedPoint S.K)) S.commSq.w⟩
      obtain ⟨x, hx⟩ := h0
      have hU : (h ≫ j).base x ∈ j.coborderRange := by
        have e := congrArg (fun φ : M ⟶ P => φ.base (h.base x)) j.liftCoborder_ι
        show j.base (h.base x) ∈ (j.coborderRange : Set P)
        rw [← e, ← Scheme.Opens.range_ι]
        exact ⟨_, rfl⟩
      exact ((IsLocalRing.specializes_closedPoint q).map S.i₂.continuous).mem_open j.coborderRange.isOpen (hx ▸ hU)
    have hrng : Set.range S.i₂.base ⊆ Set.range j.coborderRange.ι.base := by
      rintro _ ⟨q, rfl⟩; rw [Scheme.Opens.range_ι]; exact hmem q
    let i₂' : Spec (.of S.R) ⟶ j.coborderRange := IsOpenImmersion.lift j.coborderRange.ι S.i₂ hrng
    have hw : S.i₁ ≫ (h ≫ j.liftCoborder) = Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) ≫ i₂' := by
      rw [← cancel_mono j.coborderRange.ι]
      simp only [Category.assoc, Scheme.Hom.liftCoborder_ι, i₂']
      rw [IsOpenImmersion.lift_fac]
      exact S.commSq.w
    let S' : ValuativeCommSq (h ≫ j.liftCoborder) := ⟨S.R, S.K, S.i₁, i₂', ⟨hw⟩⟩
    have hE : (ValuativeCriterion.Existence ⊓ @QuasiCompact) (h ≫ j.liftCoborder) := by
      rw [← UniversallyClosed.eq_valuativeCriterion]; infer_instance
    obtain ⟨⟨l⟩⟩ := hE.1 S'
    refine ⟨⟨⟨l.l, l.fac_left, ?_⟩⟩⟩
    have e1 : l.l ≫ h ≫ j = (l.l ≫ h ≫ j.liftCoborder) ≫ j.coborderRange.ι := by
      simp only [Category.assoc, Scheme.Hom.liftCoborder_ι]
    rw [e1, l.fac_right]
    exact IsOpenImmersion.lift_fac _ _ _
  constructor

theorem specMap_comp_specMap_eq₂ {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (a : A →+* B) (b : B →+* C) :
    spm b ≫ spm a = spm (b.comp a) := by
  simp only [spm, ← Spec.map_comp]; rfl

theorem mem_range_of_lift {O O' O'' : Type} [CommRing O] [CommRing O'] [IsDomain O'] [CommRing O'']
    [IsDomain O''] [IsLocalRing O'] [IsLocalRing O''] {X P : SmallScheme₄} (c : X ⟶ P) (π : P ⟶ Sp O)
    [IsSeparated π] (φ : O →+* O') (x : Sp (FractionRing O') ⟶ X) (i₂ : Sp O' ⟶ P)
    (hx : x ≫ c = spm (algebraMap O' _) ≫ i₂) (hi : i₂ ≫ π = spm φ)
    (ψ : O' →+* O'') [IsLocalHom ψ] (χ : FractionRing O' →+* FractionRing O'') (y : Sp O'' ⟶ X)
    (h1 : χ.comp (algebraMap O' _) = (algebraMap O'' _).comp ψ) (h2 : y ≫ c ≫ π = spm (ψ.comp φ))
    (h3 : spm (algebraMap O'' (FractionRing O'')) ≫ y = spm χ ≫ x) :
    i₂.base (closedPoint O') ∈ Set.range c.base := by
  have : IsDominant (spm (algebraMap O'' (FractionRing O''))) :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr (by
      show RingHom.ker (algebraMap O'' (FractionRing O'')) ≤ _
      rw [(RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective O'' (FractionRing O''))]
      exact bot_le)⟩
  have heq : y ≫ c = spm ψ ≫ i₂ := by
    refine ext_of_isDominant_of_isSeparated π ?_ (spm (algebraMap O'' (FractionRing O''))) ?_
    · rw [Category.assoc, h2, Category.assoc, hi, specMap_comp_specMap_eq₂]
    · rw [← Category.assoc, h3, Category.assoc, hx, ← Category.assoc, ← Category.assoc, specMap_comp_specMap_eq₂,
        specMap_comp_specMap_eq₂, h1]
  refine ⟨y.base (closedPoint O''), ?_⟩
  have := congrArg (fun g : Sp O'' ⟶ P => g.base (closedPoint O'')) heq
  exact this.trans (congrArg i₂.base (IsLocalRing.comap_closedPoint ψ))

theorem exists_closedPt {X M P : SmallScheme₄} [CompactSpace P] (h : X ⟶ M) (j : M ⟶ P) [IsFinite h]
    [IsImmersion j] (hn : ¬ IsClosed (Set.range (h ≫ j).base)) :
    ∃ z ∈ closure (Set.range (h ≫ j).base), z ∉ Set.range (h ≫ j).base ∧ IsClosed {z} := by
  set T := Set.range (h ≫ j).base
  let c' := h ≫ j.liftCoborder
  have hc'j : c' ≫ j.coborderRange.ι = h ≫ j := by simp [c', Scheme.Hom.liftCoborder_ι]
  have hT : T = j.coborderRange.ι.base '' Set.range c'.base := by
    rw [← Set.range_comp]; show Set.range (h ≫ j).base = _; rw [← hc'j]; rfl
  have hTU : T ⊆ (j.coborderRange : Set P) := by
    rw [hT, ← Scheme.Opens.range_ι]; exact Set.image_subset_range _ _
  have hcl : IsClosed (Set.range c'.base) := by
    rw [← Set.image_univ]; exact c'.isClosedMap _ isClosed_univ
  have hsub : closure T ∩ (j.coborderRange : Set P) ⊆ T := by
    rintro z ⟨hz, hzU⟩
    rw [← Scheme.Opens.range_ι] at hzU
    obtain ⟨z', rfl⟩ := hzU
    have : z' ∈ closure (j.coborderRange.ι.base ⁻¹' T) :=
      j.coborderRange.ι.isOpenEmbedding.isOpenMap.preimage_closure_subset_closure_preimage hz
    rw [hT, Set.preimage_image_eq _ j.coborderRange.ι.isOpenEmbedding.injective,
      hcl.closure_eq] at this
    rw [hT]; exact ⟨z', this, rfl⟩
  have hne : (closure T \ (j.coborderRange : Set P)).Nonempty := by
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hem
    exact hn (closure_subset_iff_isClosed.mp fun z hz => hsub ⟨hz, hem hz⟩)
  obtain ⟨z, ⟨hz, hzU⟩, hzc⟩ :=
    (isClosed_closure.sdiff j.coborderRange.isOpen).exists_closed_singleton hne
  exact ⟨z, hz, fun h' => hzU (hTU h'), hzc⟩

def ClosedRng : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
  [Finite (ResidueField O)] (X : SmallScheme₄) (f : X ⟶ Sp O) (m : ℕ) (M : SmallScheme₄) (h : X ⟶ M) (j : M ⟶ PP O m),
  IsFinite h → IsImmersion j → QuasiCompact j → h ≫ j ≫ ProjSpace.π O m = f → Flat f →
  (∀ (O' : Type) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [CharZero O']
    [Finite (ResidueField O')] [IsAdicComplete (maximalIdeal O') O'] (φ : O →+* O') [IsLocalHom φ]
    (x : Sp (FractionRing O') ⟶ X), x ≫ f = spm ((algebraMap O' _).comp φ) →
    ∃ (O'' : Type) (_ : CommRing O'') (_ : IsDomain O'') (_ : IsLocalRing O'') (ψ : O' →+* O'') (_ : IsLocalHom ψ)
      (χ : FractionRing O' →+* FractionRing O'') (y : Sp O'' ⟶ X),
      χ.comp (algebraMap O' _) = (algebraMap O'' _).comp ψ ∧ y ≫ f = spm (ψ.comp φ) ∧
      spm (algebraMap O'' (FractionRing O'')) ≫ y = spm χ ≫ x) →
  IsClosed (Set.range (h ≫ j).base)

theorem Val_of (hC : ClosedRng) : Val := by
  intro O _ _ _ _ _ X f ⟨m, M, h, j, hh, hj, hjq, e⟩ hfl H
  exact ⟨m, h ≫ j, @finite_of_closed _ _ _ h j hh hj hjq (hC O X f m M h j hh hj hjq e hfl H),
    by rw [Category.assoc]; exact e⟩

def ExistsDvrAtClosurePoint : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
  [Finite (ResidueField O)] (X : SmallScheme₄) (f : X ⟶ Sp O) (m : ℕ) (M : SmallScheme₄) (h : X ⟶ M) (j : M ⟶ PP O m),
  IsFinite h → IsImmersion j → QuasiCompact j → h ≫ j ≫ ProjSpace.π O m = f → Flat f →
  ∀ z, z ∈ closure (Set.range (h ≫ j).base) → z ∉ Set.range (h ≫ j).base → IsClosed {z} →
  ∃ (O' : Type) (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O') (_ : CharZero O')
    (_ : Finite (ResidueField O')) (_ : IsAdicComplete (maximalIdeal O') O') (φ : O →+* O')
    (_ : IsLocalHom φ) (x : Sp (FractionRing O') ⟶ X) (i₂ : Sp O' ⟶ PP O m),
    x ≫ f = spm ((algebraMap O' _).comp φ) ∧ x ≫ h ≫ j = spm (algebraMap O' _) ≫ i₂ ∧
    i₂ ≫ ProjSpace.π O m = spm φ ∧ i₂.base (closedPoint O') = z

theorem ClosedRng_of (hD : ExistsDvrAtClosurePoint) : ClosedRng := by
  intro O _ _ _ _ _ X f m M h j hh hj hjq e hfl H
  by_contra hn
  have : CompactSpace (PP O m) := ⟨by
    simpa using QuasiCompact.isCompact_preimage (f := ProjSpace.π O m) _ isOpen_univ isCompact_univ⟩
  obtain ⟨z, hzc, hzT, hzcl⟩ := exists_closedPt h j hn
  obtain ⟨O', _, _, _, _, _, _, φ, _, x, i₂, e1, e2, e3, e4⟩ :=
    hD O X f m M h j hh hj hjq e hfl z hzc hzT hzcl
  obtain ⟨O'', _, _, _, ψ, _, χ, y, h1, h2, h3⟩ := H O' φ x e1
  apply hzT
  rw [← e4]
  refine mem_range_of_lift (h ≫ j) (ProjSpace.π O m) φ x i₂ e2 e3 ψ χ y
    h1 ?_ h3
  rw [Category.assoc h, e, h2]

def ImmediateSpecialisation : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
  [Finite (ResidueField O)] (X : SmallScheme₄) (f : X ⟶ Sp O) (m : ℕ) (M : SmallScheme₄) (h : X ⟶ M) (j : M ⟶ PP O m),
  IsFinite h → IsImmersion j → QuasiCompact j → h ≫ j ≫ ProjSpace.π O m = f → Flat f →
  ∀ z, z ∈ closure (Set.range (h ≫ j).base) → z ∉ Set.range (h ≫ j).base → IsClosed {z} →
  ∃ x₀ : X, (h ≫ j).base x₀ ⤳ z ∧ (h ≫ j).base x₀ ≠ z ∧ (f.base x₀).asIdeal = ⊥ ∧
    ∀ v, (h ≫ j).base x₀ ⤳ v → v ⤳ z → v = (h ≫ j).base x₀ ∨ v = z

def DvrOfImmediateSpecialisation : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
  [Finite (ResidueField O)] (X : SmallScheme₄) (f : X ⟶ Sp O) (m : ℕ) (M : SmallScheme₄) (h : X ⟶ M) (j : M ⟶ PP O m),
  IsFinite h → IsImmersion j → QuasiCompact j → h ≫ j ≫ ProjSpace.π O m = f → Flat f →
  ∀ z, IsClosed {z} → ∀ x₀ : X, (h ≫ j).base x₀ ⤳ z → (h ≫ j).base x₀ ≠ z → (f.base x₀).asIdeal = ⊥ →
  (∀ v, (h ≫ j).base x₀ ⤳ v → v ⤳ z → v = (h ≫ j).base x₀ ∨ v = z) →
  ∃ (O' : Type) (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O') (_ : CharZero O')
    (_ : Finite (ResidueField O')) (_ : IsAdicComplete (maximalIdeal O') O') (φ : O →+* O')
    (_ : IsLocalHom φ) (x : Sp (FractionRing O') ⟶ X) (i₂ : Sp O' ⟶ PP O m),
    x ≫ f = spm ((algebraMap O' _).comp φ) ∧ x ≫ h ≫ j = spm (algebraMap O' _) ≫ i₂ ∧
    i₂ ≫ ProjSpace.π O m = spm φ ∧ i₂.base (closedPoint O') = z

theorem existsDvrAtClosurePoint_of (h1 : ImmediateSpecialisation) (h2 : DvrOfImmediateSpecialisation) : ExistsDvrAtClosurePoint := by
  intro O _ _ _ _ _ X f m M h j hh hj hjq e hfl z hzc hzT hzcl
  obtain ⟨x₀, a, b, c, d⟩ := h1 O X f m M h j hh hj hjq e hfl z hzc hzT hzcl
  exact h2 O X f m M h j hh hj hjq e hfl z hzcl x₀ a b c d

end ValuativeTestSquares

theorem val_of_immediateSpecialisation (h1 : ValuativeTestSquares.ImmediateSpecialisation) (h2 : ValuativeTestSquares.DvrOfImmediateSpecialisation) : UnitaryShimuraModels.Val :=
  ValuativeTestSquares.Val_of (ValuativeTestSquares.ClosedRng_of (ValuativeTestSquares.existsDvrAtClosurePoint_of h1 h2))

end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryShimuraModels
namespace ValuativeTestSquares

theorem etale_of_comp_of_etale_surj {X₃ X₁ X₀ : SmallScheme₄} (u : X₃ ⟶ X₁) (γ : X₁ ⟶ X₀)
    [IsLocallyNoetherian X₀] [LocallyOfFiniteType γ] [Etale u] [Surjective u] [Etale (u ≫ γ)]
    (hΔ : LocallyOfFinitePresentation (pullback.diagonal γ)) : Etale γ := by
  have hfl : Flat γ := Flat.of_comp_of_flat_of_surjective u γ
  have h1 : Flat (u ≫ pullback.diagonal γ) := by
    rw [pullback.comp_diagonal]
    have : Flat (pullback.map (u ≫ γ) (u ≫ γ) γ γ u u (𝟙 X₀) (by simp) (by simp)) :=
      MorphismProperty.pullbackMap (P := @Flat) (inferInstanceAs (Flat u)) (inferInstanceAs (Flat u))
        rfl rfl
    infer_instance
  have : Flat (pullback.diagonal γ) := Flat.of_comp_of_flat_of_surjective u _
  have : IsOpenImmersion (pullback.diagonal γ) := IsOpenImmersion.of_flat_of_mono _
  have : LocallyOfFinitePresentation γ := inferInstance
  exact Etale.of_formallyUnramified_of_flat γ

end ValuativeTestSquares

theorem etTrick_holds : UnitaryShimuraModels.EtTrick := by
  intro X₃ X₂ X₁ X₀ α β γ _ _ _ _ hα hβ h1 h2
  have : FormallyUnramified β := FormallyUnramified.of_comp β γ
  have : Etale α := Etale.of_comp α β
  have : Surjective (α ≫ β) := ⟨hβ.1.comp hα.1⟩
  have : Etale ((α ≫ β) ≫ γ) := by rw [Category.assoc]; infer_instance
  have : IsLocallyNoetherian X₁ := LocallyOfFiniteType.isLocallyNoetherian γ
  have : LocallyOfFiniteType (pullback.diagonal γ) :=
    locallyOfFiniteType_of_comp (pullback.diagonal γ) (pullback.fst γ γ)
  exact ValuativeTestSquares.etale_of_comp_of_etale_surj (α ≫ β) γ inferInstance

end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing NeronModelInfra
noncomputable section
namespace UnitaryShimuraModels
namespace ValuativeTestSquares

def GeomPt : Prop := ∀ (O K : Type) [CommRing O] [Field K] [IsAlgClosed K] (σ : O →+* K) (Y : SmallScheme₄)
  (f : Y ⟶ Sp O) [LocallyOfFiniteType f] (Z : Set Y), IsClosed Z → ∀ y ∈ Z,
  (f.base y).asIdeal = RingHom.ker σ → ∃ yb : Sp K ⟶ Y, yb ≫ f = spm σ ∧ ∀ p, yb.base p ∈ Z

theorem quasiFiniteAt_of_finite_fibre {X Y : SmallScheme₄} (c : X ⟶ Y) [LocallyOfFiniteType c] (x : X)
    (h : (c ⁻¹' {c x}).Finite) : c.QuasiFiniteAt x := by
  have : Finite (c ⁻¹' {c x}) := h.to_subtype
  have : Finite (c.fiber (c x)) := (c.fiberHomeo (c x)).finite_iff.mpr ‹_›
  exact Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mpr (isOpen_discrete _)

theorem finite_fibre {K : Type} [Field K] [IsAlgClosed K] {X Y : SmallScheme₄} (c : X ⟶ Y) [IsProper c]
    (yb : Sp K ⟶ Y) (h : {x : Sp K ⟶ X | x ≫ c = yb}.Finite) (p : Sp K) :
    (c ⁻¹' {yb.base p}).Finite := by
  have hq : IsFinite (pullback.snd c yb) := by
    refine isFinite_of_isProper_of_finite_setOf_comp_eq (k := K) (𝟙 _) (pullback.snd c yb)
      (pullback.snd c yb) (Category.comp_id _) fun x => ?_
    refine (h.preimage (f := fun y : SchemeHomOver (𝟙 (Sp K)) (pullback.snd c yb) =>
      y.1 ≫ pullback.fst c yb) ?_).subset ?_
    · intro y _ y' _ e
      apply Subtype.ext
      apply pullback.hom_ext e
      rw [y.2, y'.2]
    · intro y _
      show (y.1 ≫ pullback.fst c yb) ≫ c = yb
      rw [Category.assoc, pullback.condition, ← Category.assoc, y.2, Category.id_comp]
  have hP : (Set.univ : Set ↥(show SmallScheme₄ from pullback c yb)).Finite := by
    have := (pullback.snd c yb).finite_preimage_singleton p
    refine this.subset fun z _ => ?_
    show (pullback.snd c yb).base z = p
    exact Subsingleton.elim _ _
  have hr : c ⁻¹' {yb.base p} ⊆ Set.range (pullback.fst c yb) := by
    rw [Scheme.Pullback.range_fst]
    intro x hx; exact ⟨p, hx.symm⟩
  refine ((hP.image (pullback.fst c yb)).subset ?_)
  intro x hx; obtain ⟨z, hz⟩ := hr hx; exact ⟨z, trivial, hz⟩

theorem geomPt : GeomPt := by
  intro O K _ _ _ σ Y f _ Z hZ y hyZ hy
  classical
  rcases hsφ : Scheme.SpecToEquivOfField K (Sp O) (spm σ) with ⟨s', φ⟩
  have hσd : spm σ = Spec.map φ ≫ (Sp O).fromSpecResidueField s' := by
    have := (Scheme.SpecToEquivOfField K (Sp O)).symm_apply_apply (spm σ)
    rw [hsφ] at this; exact this.symm
  have hs : s' = f.base y := by
    have h1 : s' = (spm σ).base (IsLocalRing.closedPoint K) := by
      exact (congrArg Sigma.fst hsφ).symm.trans rfl
    rw [h1]; apply PrimeSpectrum.ext
    show Ideal.comap σ (IsLocalRing.maximalIdeal K) = _
    rw [IsLocalRing.maximalIdeal_eq_bot, hy]; rfl
  subst hs
  have hZf : IsClosed (⇑(f.fiberι (f y)) ⁻¹' Z) := hZ.preimage (f.fiberι (f y)).continuous
  have hne : (⇑(f.fiberι (f y)) ⁻¹' Z).Nonempty :=
    ⟨f.asFiber y, by simp only [Set.mem_preimage, Scheme.Hom.fiberι_asFiber, hyZ]⟩
  obtain ⟨p, hpZ, hpc⟩ := nonempty_inter_closedPoints hne hZf.isLocallyClosed
  have hlft : LocallyOfFiniteType ((f.fiber (f y)).fromSpecResidueField p) :=
    isClosed_singleton_iff_locallyOfFiniteType.mp hpc
  have : LocallyOfFiniteType (f.fiberToSpecResidueField (f y)) :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd _ _))
  obtain ⟨θ, hθ⟩ := Spec.map_surjective
    ((f.fiber (f y)).fromSpecResidueField p ≫ f.fiberToSpecResidueField (f y))
  have : LocallyOfFiniteType (Spec.map θ) := hθ ▸ inferInstance
  have hft : θ.hom.FiniteType := HasRingHomProperty.Spec_iff.mp this
  let := θ.hom.toAlgebra
  have : Algebra.FiniteType _ _ := hft
  have := finite_of_finite_type_of_isJacobsonRing ((Sp O).residueField (f y))
    ((f.fiber (f y)).residueField p)
  let := φ.hom.toAlgebra
  let ψ : (f.fiber (f y)).residueField p →ₐ[(Sp O).residueField (f y)] K := IsAlgClosed.lift
  have hψ : θ ≫ CommRingCat.ofHom ψ.toRingHom = φ :=
    CommRingCat.hom_ext (RingHom.ext fun a => ψ.commutes a)
  refine ⟨Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ (f.fiber (f y)).fromSpecResidueField p ≫
    f.fiberι (f y), ?_, ?_⟩
  · rw [hσd, Category.assoc, Category.assoc, f.fiber_fac, ← Category.assoc
      ((f.fiber (f y)).fromSpecResidueField p), ← hθ, ← Category.assoc, ← Spec.map_comp]
    exact congrArg (Spec.map · ≫ Scheme.fromSpecResidueField (Sp O) (f y)) hψ
  · intro q
    have hp : (f.fiber (f y)).fromSpecResidueField p (Spec.map (CommRingCat.ofHom ψ.toRingHom) q) = p := by
      have := Set.mem_range_self (f := (f.fiber (f y)).fromSpecResidueField p)
        (Spec.map (CommRingCat.ofHom ψ.toRingHom) q)
      rwa [Scheme.range_fromSpecResidueField] at this
    simp only [Scheme.Hom.comp_apply, hp]
    exact hpZ

theorem ker_local {O k : Type} [CommRing O] [IsLocalRing O] [Field k] (ρ : O →+* k) [IsLocalHom ρ] :
    RingHom.ker ρ = maximalIdeal O := by
  apply le_antisymm
  · intro a ha
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu; have := hu.map ρ; rw [RingHom.mem_ker.mp ha] at this; exact not_isUnit_zero this
  · intro a ha
    rw [RingHom.mem_ker]
    by_contra hne
    exact (mem_maximalIdeal _ |>.mp ha) (isUnit_of_map_unit ρ a (Ne.isUnit hne))

theorem FinCrit_of (hG : GeomPt) : FinCrit := by
  intro O K k _ _ _ _ _ σ _ _ ρ _ X Y c f _ _ hσ hK hk
  suffices LocallyQuasiFinite c from IsFinite.of_isProper_of_locallyQuasiFinite c
  rw [← Scheme.Hom.quasiFiniteLocus_eq_top_iff]
  by_contra hne
  obtain ⟨x, hx⟩ : ∃ x, x ∉ c.quasiFiniteLocus := by
    by_contra h; push Not at h; exact hne (eq_top_iff.mpr fun x _ => h x)
  let Z : Set Y := c.base '' (c.quasiFiniteLocus : Set X)ᶜ
  have hZ : IsClosed Z := c.isClosedMap _ c.quasiFiniteLocus.isOpen.isClosed_compl
  have key : ∀ y ∈ Z, ¬ (c ⁻¹' {y}).Finite := by
    rintro _ ⟨x', hx', rfl⟩ hfin
    exact hx' (quasiFiniteAt_of_finite_fibre c x' hfin)
  have hy : c.base x ∈ Z := ⟨x, hx, rfl⟩
  rcases eq_or_ne (f.base (c.base x)).asIdeal ⊥ with h0 | h0
  · obtain ⟨yb, hyb, hZb⟩ := hG O K σ Y f Z hZ _ hy (by rw [h0, (RingHom.injective_iff_ker_eq_bot σ).mp hσ])
    let p : Sp K := IsLocalRing.closedPoint K
    exact key _ (hZb p) (finite_fibre c yb (hK yb hyb) p)
  · have hm : (f.base (c.base x)).asIdeal = RingHom.ker ρ := by
      rw [ker_local]
      exact ((f.base (c.base x)).isPrime.isMaximal h0).eq_of_le (maximalIdeal.isMaximal O).ne_top
        (le_maximalIdeal (f.base (c.base x)).isPrime.ne_top)
    obtain ⟨yb, hyb, hZb⟩ := hG O k ρ Y f Z hZ _ hy hm
    let p : Sp k := IsLocalRing.closedPoint k
    exact key _ (hZb p) (finite_fibre c yb (hk yb hyb) p)

end ValuativeTestSquares

theorem finCrit_holds : UnitaryShimuraModels.FinCrit := ValuativeTestSquares.FinCrit_of ValuativeTestSquares.geomPt

end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryShimuraModels
namespace SpecialisationLifting

def SpecLAff : Prop := ∀ (O Ω : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Ω]
  [IsAlgClosed Ω] [CharZero Ω] [Algebra O Ω] [FaithfulSMul O Ω] [Algebra.IsAlgebraic O Ω]
  (𝒪 : ValuationSubring Ω) (ι : O →+* 𝒪) [IsLocalHom ι], 𝒪.subtype.comp ι = algebraMap O Ω →
  ∀ (A : Type) [CommRing A] [Algebra O A] [Algebra.FiniteType O A] (z : Sp (ResidueField 𝒪) ⟶ Sp A),
  z ≫ spm (algebraMap O A) = spm ((residue 𝒪).comp ι) →
  (∃ y : Sp A, y ⤳ z.base (closedPoint _) ∧ ((spm (algebraMap O A)).base y).asIdeal = ⊥) →
  ∃ y : Sp 𝒪 ⟶ Sp A, y ≫ spm (algebraMap O A) = spm ι ∧ spm (residue 𝒪) ≫ y = z

theorem specialPointIsReduction_of_affine (H : SpecLAff) : SpecialPointIsReduction := by
  intro O Ω _ _ _ _ _ _ _ _ _ 𝒪 ι _ hι Y f _ z hz hy0
  obtain ⟨y, hy, hfy⟩ := hy0
  obtain ⟨_, ⟨U, hU, rfl⟩, hz₀, -⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (z.base (closedPoint (ResidueField 𝒪)))) isOpen_univ
  have hU' : IsAffineOpen U := hU
  let g : Spec Γ(Y, U) ⟶ Sp O := hU'.fromSpec ≫ f
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective g
  let _ : Algebra O Γ(Y, U) := ψ.hom.toAlgebra
  have hg : spm (algebraMap O Γ(Y, U)) = g := hψ
  have hlft : LocallyOfFiniteType (Spec.map ψ) := by rw [hψ]; infer_instance
  have : Algebra.FiniteType O Γ(Y, U) := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hlft
  have hzU : Set.range z.base ⊆ (U : Set Y) := by
    rintro _ ⟨t, rfl⟩; rw [Subsingleton.elim t (closedPoint _)]; exact hz₀
  let zU := IsOpenImmersion.lift (Scheme.Opens.ι (X := Y) U) z (by simpa using hzU)
  have hzU' : zU ≫ (Scheme.Opens.ι (X := Y) U) = z := IsOpenImmersion.lift_fac _ _ _
  let z' := zU ≫ hU'.isoSpec.hom
  have hz' : z' ≫ hU'.fromSpec = z := by
    simp only [z', Category.assoc, hU'.isoSpec_hom_fromSpec, hzU']
  have hyU : y ∈ U := hy.mem_open U.isOpen hz₀
  have hsp : (⟨y, hyU⟩ : (U : SmallScheme₄)) ⤳ zU.base (closedPoint _) := by
    refine ((Scheme.Opens.ι (X := Y) U).isOpenEmbedding.isInducing.specializes_iff).mp ?_
    show y ⤳ (zU ≫ (Scheme.Opens.ι (X := Y) U)).base (closedPoint _)
    rw [hzU']; exact hy
  have hyy : (hU'.isoSpec.hom ≫ hU'.fromSpec).base ⟨y, hyU⟩ = y := by
    rw [hU'.isoSpec_hom_fromSpec]; rfl
  obtain ⟨y'', h1, h2⟩ := H O Ω 𝒪 ι hι Γ(Y, U) z' (by rw [hg, ← Category.assoc, hz', hz])
    ⟨hU'.isoSpec.hom.base ⟨y, hyU⟩, hsp.map hU'.isoSpec.hom.continuous, by
      rw [hg]; show ((f.base ((hU'.isoSpec.hom ≫ hU'.fromSpec).base ⟨y, hyU⟩))).asIdeal = ⊥
      rw [hyy]; exact hfy⟩
  refine ⟨y'' ≫ hU'.fromSpec, ?_, ?_⟩
  · rw [Category.assoc]; change y'' ≫ g = _; rw [← hg]; exact h1
  · rw [← Category.assoc, h2, hz']

end SpecialisationLifting
end UnitaryShimuraModels
end
end
section
open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped TensorProduct
noncomputable section
namespace UnitaryShimuraModels
namespace SpecialisationLifting

theorem core (O Ω : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Ω] [IsAlgClosed Ω]
    (𝒪 : ValuationSubring Ω) (ι : O →+* 𝒪) (hιi : Function.Injective ι)
    (A : Type) [CommRing A] [IsDomain A] [Algebra O A] [Algebra.IsAlgebraic O A]
    (hinj : Function.Injective (algebraMap O A))
    (χ : A →+* ResidueField 𝒪) (hχ : χ.comp (algebraMap O A) = (residue 𝒪).comp ι) :
    ∃ ψ : A →+* 𝒪, ψ.comp (algebraMap O A) = ι ∧ (residue 𝒪).comp ψ = χ := by
  let _ : Algebra O 𝒪 := ι.toAlgebra
  have : FaithfulSMul O 𝒪 := (faithfulSMul_iff_algebraMap_injective O 𝒪).mpr hιi
  let _ : Algebra O (ResidueField 𝒪) := ((residue 𝒪).comp ι).toAlgebra
  have : IsScalarTower O 𝒪 (ResidueField 𝒪) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let g : A →ₐ[O] ResidueField 𝒪 := { χ with commutes' := fun r => RingHom.congr_fun hχ r }
  let Tχ : 𝒪 ⊗[O] A →ₐ[𝒪] ResidueField 𝒪 :=
    Algebra.TensorProduct.lift (Algebra.ofId 𝒪 _) g (fun _ _ => Commute.all _ _)
  let P := RingHom.ker Tχ.toRingHom
  have hP1 : ∀ o : 𝒪, algebraMap 𝒪 (𝒪 ⊗[O] A) o ∈ P ↔ o ∈ maximalIdeal 𝒪 := by
    intro o
    simp only [P, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]
    exact (residue_eq_zero_iff o)
  have : P.IsPrime := RingHom.ker_isPrime _
  have : P.LiesOver (maximalIdeal 𝒪) := ⟨by ext o; rw [Ideal.mem_comap, hP1]⟩
  have : Module.Flat O A := by
    have : Module.IsTorsionFree O A := ⟨fun r hr a b hab => by
      simp only [Algebra.smul_def] at hab
      exact mul_left_cancel₀ ((map_ne_zero_iff _ hinj).mpr hr.ne_zero) hab⟩
    infer_instance
  obtain ⟨P₀, hP₀P, hP₀p, hP₀l⟩ :=
    Ideal.exists_ideal_le_liesOver_of_le (p := ⊥) (q := maximalIdeal 𝒪) P bot_le
  have hker : ∀ o : 𝒪, algebraMap 𝒪 (𝒪 ⊗[O] A) o ∈ P₀ ↔ o = 0 := by
    intro o
    have h := hP₀l.over
    constructor
    · intro h'
      have h2 : o ∈ P₀.under 𝒪 := h'
      rw [← h] at h2; exact h2
    · rintro rfl; simp
  let D := (𝒪 ⊗[O] A) ⧸ P₀
  have : IsDomain D := Ideal.Quotient.isDomain P₀
  have hDinj : Function.Injective (algebraMap 𝒪 D) := by
    rw [injective_iff_map_eq_zero]; intro o ho
    rw [IsScalarTower.algebraMap_apply 𝒪 (𝒪 ⊗[O] A) D, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem] at ho
    exact (hker o).mp ho
  have : FaithfulSMul 𝒪 D := (faithfulSMul_iff_algebraMap_injective 𝒪 D).mpr hDinj
  have : Module.IsTorsionFree 𝒪 D := ⟨fun r hr a b hab => by
    simp only [Algebra.smul_def] at hab
    exact mul_left_cancel₀ ((map_ne_zero_iff _ hDinj).mpr hr.ne_zero) hab⟩
  have : Algebra.IsAlgebraic 𝒪 D := ⟨fun y => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact (Algebra.IsAlgebraic.isAlgebraic x).algHom (Ideal.Quotient.mkₐ 𝒪 P₀)⟩
  let ε : D →ₐ[𝒪] Ω := IsAlgClosed.lift
  have hεi : Function.Injective ε := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hne
    apply Ideal.comap_ne_bot_of_algebraic_mem hne (show x ∈ RingHom.ker ε.toRingHom from hx)
      (Algebra.IsAlgebraic.isAlgebraic (R := 𝒪) x)
    ext o
    simp [Ideal.mem_comap, RingHom.mem_ker]
  let E : 𝒪 ⊗[O] A →+* Ω := ε.toRingHom.comp (Ideal.Quotient.mk P₀)
  have hEo : ∀ o : 𝒪, E (algebraMap 𝒪 _ o) = (o : Ω) := fun o => by
    simp only [E, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    rw [← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_apply, ε.commutes]; rfl
  have hE0 : ∀ t, E t = 0 → t ∈ P := fun t ht => by
    apply hP₀P
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact hεi (by simpa [E] using ht)
  have hTo : ∀ o : 𝒪, Tχ (algebraMap 𝒪 _ o) = residue 𝒪 o := fun o => Tχ.commutes o
  have hmul : ∀ (u : 𝒪) (t : 𝒪 ⊗[O] A), E (algebraMap 𝒪 _ u * t) = (u : Ω) * E t := fun u t => by
    rw [map_mul, hEo]
  have hPne : (1 : 𝒪 ⊗[O] A) ∉ P := fun h => by
    have := RingHom.mem_ker.mp h; rw [map_one] at this; exact one_ne_zero this
  have hmem : ∀ t, E t ∈ 𝒪 := by
    intro t
    by_contra h
    have ht0 : E t ≠ 0 := fun h0 => h (h0 ▸ 𝒪.zero_mem)
    have hu : (E t)⁻¹ ∈ 𝒪 := (𝒪.mem_or_inv_mem (E t)).resolve_left h
    let u : 𝒪 := ⟨(E t)⁻¹, hu⟩
    have hnu : u ∈ maximalIdeal 𝒪 := by
      rw [mem_maximalIdeal, mem_nonunits_iff]
      intro hunit
      apply h
      have hv : (E t)⁻¹ * ((hunit.unit⁻¹ : 𝒪ˣ) : 𝒪).1 = 1 := congrArg Subtype.val hunit.mul_val_inv
      rw [inv_mul_eq_one₀ ht0] at hv
      rw [hv]; exact ((hunit.unit⁻¹ : 𝒪ˣ) : 𝒪).2
    have hs : algebraMap 𝒪 _ u * t - 1 ∈ P := hE0 _ (by
      rw [map_sub, hmul, map_one]; simp [u, ht0])
    have h5 := RingHom.mem_ker.mp hs
    simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_sub, map_mul, map_one, hTo,
      (residue_eq_zero_iff u).mpr hnu, zero_mul, zero_sub, neg_eq_zero] at h5
    exact one_ne_zero h5
  have hmax : ∀ t ∈ P, (⟨E t, hmem t⟩ : 𝒪) ∈ maximalIdeal 𝒪 := by
    intro t ht
    by_contra hn
    rw [mem_maximalIdeal, mem_nonunits_iff, not_not] at hn
    apply hPne
    have h1 : algebraMap 𝒪 _ (hn.unit⁻¹ : 𝒪ˣ).1 * t - 1 ∈ P := hE0 _ (by
      rw [map_sub, hmul, map_one, sub_eq_zero]
      exact congrArg Subtype.val hn.val_inv_mul)
    have h2 : algebraMap 𝒪 _ (hn.unit⁻¹ : 𝒪ˣ).1 * t ∈ P := P.mul_mem_left _ ht
    simpa using P.sub_mem h2 h1
  let ψ₀ : 𝒪 ⊗[O] A →+* 𝒪 := E.codRestrict 𝒪 hmem
  refine ⟨ψ₀.comp (Algebra.TensorProduct.includeRight : A →ₐ[O] 𝒪 ⊗[O] A).toRingHom, ?_, ?_⟩
  · refine RingHom.ext fun r => Subtype.ext ?_
    have e : (Algebra.TensorProduct.includeRight : A →ₐ[O] 𝒪 ⊗[O] A) (algebraMap O A r) =
        algebraMap 𝒪 (𝒪 ⊗[O] A) (ι r) := by
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply O 𝒪]; rfl
    show E ((Algebra.TensorProduct.includeRight : A →ₐ[O] 𝒪 ⊗[O] A) (algebraMap O A r)) = _
    rw [e, hEo]
  · refine RingHom.ext fun a => ?_
    obtain ⟨o, ho⟩ := residue_surjective (R := 𝒪) (χ a)
    have htT : Tχ ((1 : 𝒪) ⊗ₜ[O] a) = χ a := by simp [Tχ, g]
    have hw : (1 : 𝒪) ⊗ₜ[O] a - algebraMap 𝒪 _ o ∈ P := by
      rw [RingHom.mem_ker]
      simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_sub, htT, hTo, ho, sub_self]
    have h3 : (⟨E ((1 : 𝒪) ⊗ₜ[O] a - algebraMap 𝒪 _ o), hmem _⟩ : 𝒪) =
        ψ₀ ((1 : 𝒪) ⊗ₜ[O] a) - o := Subtype.ext (by simp only [map_sub, hEo]; rfl)
    have h4 := (residue_eq_zero_iff _).mpr (hmax _ hw)
    rw [h3, map_sub, sub_eq_zero] at h4
    show residue 𝒪 (ψ₀ ((1 : 𝒪) ⊗ₜ[O] a)) = χ a
    rw [h4, ho]

end SpecialisationLifting
end UnitaryShimuraModels
end
end
section
open CategoryTheory AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryShimuraModels
namespace SpecialisationLifting

def GenDense : Prop := ∀ (O Ω : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Ω]
  [IsAlgClosed Ω] [CharZero Ω] [Algebra O Ω] [FaithfulSMul O Ω] [Algebra.IsAlgebraic O Ω]
  (𝒪 : ValuationSubring Ω) (ι : O →+* 𝒪) [IsLocalHom ι], 𝒪.subtype.comp ι = algebraMap O Ω →
  ∀ (A : Type) [CommRing A] [Algebra O A] [Algebra.FiniteType O A] (χ : A →+* ResidueField 𝒪),
  χ.comp (algebraMap O A) = (residue 𝒪).comp ι → ∀ 𝔭 : Ideal A, 𝔭.IsPrime → 𝔭 ≤ RingHom.ker χ →
  𝔭.comap (algebraMap O A) = ⊥ → ∃ 𝔭' : Ideal A, 𝔭'.IsPrime ∧ 𝔭' ≤ RingHom.ker χ ∧
    𝔭'.comap (algebraMap O A) = ⊥ ∧ Algebra.IsAlgebraic O (A ⧸ 𝔭')

theorem specLAff_of_genDense (H : GenDense) : SpecLAff := by
  intro O Ω _ _ _ _ _ _ _ _ _ 𝒪 ι _ hι A _ _ _ z hz hy0
  obtain ⟨y, hy, hfy⟩ := hy0
  obtain ⟨χ', rfl⟩ := Spec.map_surjective z
  have hχ : χ'.hom.comp (algebraMap O A) = (residue 𝒪).comp ι := by
    have : CommRingCat.ofHom (algebraMap O A) ≫ χ' = CommRingCat.ofHom ((residue 𝒪).comp ι) := by
      apply Spec.map_injective; rw [Spec.map_comp]; exact hz
    exact congrArg CommRingCat.Hom.hom this
  have hle : y.asIdeal ≤ RingHom.ker χ'.hom := by
    have := (PrimeSpectrum.le_iff_specializes _ _).mpr hy
    intro a ha
    rw [RingHom.mem_ker]
    have ha' : χ'.hom a ∈ (closedPoint (ResidueField 𝒪)).asIdeal := this ha
    have ha'' : χ'.hom a ∈ maximalIdeal (ResidueField 𝒪) := ha'
    rwa [maximalIdeal_eq_bot, Ideal.mem_bot] at ha''
  obtain ⟨𝔭', h𝔭p, h𝔭le, h𝔭c, h𝔭a⟩ := H O Ω 𝒪 ι hι A χ'.hom hχ y.asIdeal y.2 hle hfy
  have hιi : Function.Injective ι := by
    have : Function.Injective (𝒪.subtype.comp ι) := by
      rw [hι]; exact FaithfulSMul.algebraMap_injective O Ω
    exact fun a b hab => this (by rw [RingHom.comp_apply, RingHom.comp_apply, hab])
  have hinj : Function.Injective (algebraMap O (A ⧸ 𝔭')) := by
    rw [injective_iff_map_eq_zero]; intro r hr
    rw [IsScalarTower.algebraMap_apply O A (A ⧸ 𝔭'), Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem] at hr
    have : r ∈ 𝔭'.comap (algebraMap O A) := hr
    rwa [h𝔭c, Ideal.mem_bot] at this
  let χ'' : A ⧸ 𝔭' →+* ResidueField 𝒪 := Ideal.Quotient.lift 𝔭' χ'.hom (fun a ha => h𝔭le ha)
  obtain ⟨ψ, hψ1, hψ2⟩ := core O Ω 𝒪 ι hιi (A ⧸ 𝔭') hinj χ'' (RingHom.ext fun r => RingHom.congr_fun hχ r)
  refine ⟨Spec.map (CommRingCat.ofHom (ψ.comp (Ideal.Quotient.mk 𝔭'))), ?_, ?_⟩
  · rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← hψ1]
  · rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 1
    ext a; exact RingHom.congr_fun hψ2 (Ideal.Quotient.mk 𝔭' a)

end SpecialisationLifting

theorem specialPointIsReduction_of_genDense (H : SpecialisationLifting.GenDense) : SpecialPointIsReduction :=
  SpecialisationLifting.specialPointIsReduction_of_affine (SpecialisationLifting.specLAff_of_genDense H)

end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryShimuraModels
namespace SpecialisationLifting

theorem exists_specializes_generic_of_flat (R : Type) [CommRing R] [IsDomain R] (X : SmallScheme₄) (f : X ⟶ Sp R) [Flat f] (x : X) :
    ∃ y : X, y ⤳ x ∧ (f.base y).asIdeal = ⊥ := by
  have h : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) ⤳ f.base x :=
    (PrimeSpectrum.le_iff_specializes _ _).mp bot_le
  obtain ⟨y, hy, hfy⟩ := Flat.generalizingMap f h
  exact ⟨y, hy, by rw [hfy]⟩

theorem injective_algebraMap_localization_nonZeroDivisors (R : Type) [CommRing R] [IsDomain R] (X : SmallScheme₄) (f : X ⟶ Sp R) [Flat f] (U : X.Opens)
    (hU : IsAffineOpen U) : Function.Injective (algebraMap Γ(X, U)
      (Localization (Submonoid.map (((Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ U le_top).hom)
        (nonZeroDivisors R)))) := by
  have hfl : (f.appLE ⊤ U le_top).hom.Flat :=
    HasRingHomProperty.appLE (P := @Flat) f inferInstance ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ le_top
  have hi : ((Scheme.ΓSpecIso (.of R)).inv).hom.Flat :=
    RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso _)
  have hφ : (((Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ U le_top).hom).Flat := by
    rw [CommRingCat.hom_comp]; exact RingHom.Flat.comp hi hfl
  let _ := (((Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ U le_top).hom).toAlgebra
  have : Module.Flat R Γ(X, U) := hφ
  refine IsLocalization.injective (M := Submonoid.map (((Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ U le_top).hom)
    (nonZeroDivisors R)) _ ?_
  rintro _ ⟨r, hr, rfl⟩
  have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := Γ(X, U)) hr
  refine mem_nonZeroDivisors_iff_right.mpr fun x hx => hreg ?_
  simp only [Algebra.smul_def, mul_zero]
  rw [mul_comm]; exact hx

end SpecialisationLifting
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryShimuraModels
namespace SpecialisationLifting

theorem isSchemeTheoreticallyDominant_spm_fractionRing (R K : Type) [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K] :
    IsSchemeTheoreticallyDominant (spm (algebraMap R K)) := by
  have : IsDominant (spm (algebraMap R K)) := by
    rw [isDominant_iff]
    intro p
    have h0 : (spm (algebraMap R K)).base (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K) =
        (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) := by
      apply PrimeSpectrum.ext; exact Ideal.comap_bot_of_injective _ (IsFractionRing.injective R K)
    have hs : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) ⤳ p :=
      (PrimeSpectrum.le_iff_specializes _ _).mp bot_le
    exact closure_mono (t := Set.range (spm (algebraMap R K)).base)
      (Set.singleton_subset_iff.mpr (Set.mem_range.mpr ⟨_, h0⟩)) hs.mem_closure
  exact .of_isDominant _

theorem algebraMap_sections_localization_nonZeroDivisors (R K : Type) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (X S : SmallScheme₄) (f : X ⟶ Sp R) [Flat f] (fS : S ⟶ Sp K) (j : S ⟶ X)
    (hpb : IsPullback j fS f (spm (algebraMap R K))) :
    (∀ (W : SmallScheme₄) (c : W ⟶ X) [IsClosedImmersion c], (∃ s : S ⟶ W, s ≫ c = j) → IsIso c) ∧
    (∀ x : X, ∃ y : X, y ⤳ x ∧ (f.base y).asIdeal = ⊥) ∧ (IsReduced S → IsReduced X) ∧
    ∀ U : X.Opens, IsAffineOpen U → Function.Injective (algebraMap Γ(X, U)
      (Localization (Submonoid.map (((Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ U le_top).hom)
        (nonZeroDivisors R)))) := by
  have : IsSchemeTheoreticallyDominant (spm (algebraMap R K)) := isSchemeTheoreticallyDominant_spm_fractionRing R K
  have hjd : IsSchemeTheoreticallyDominant j := .of_isPullback hpb.flip
  have hjq : QuasiCompact j := MorphismProperty.of_isPullback (P := @QuasiCompact) hpb.flip inferInstance
  refine ⟨?_, exists_specializes_generic_of_flat R X f, fun _ => IsSchemeTheoreticallyDominant.isReduced j, injective_algebraMap_localization_nonZeroDivisors R X f⟩
  rintro W c _ ⟨s, hs⟩
  obtain ⟨ψ, hψ, -⟩ := existsUnique_comp_eq_of_isClosedImmersion_of_flat_of_genericFibre_comp_eq K f c (𝟙 X)
    (hpb.isoPullback.inv ≫ s) (by rw [Category.assoc, hs, IsPullback.isoPullback_inv_fst, Category.comp_id])
  have : IsSplitEpi c := IsSplitEpi.mk' ⟨ψ, hψ⟩
  exact isIso_of_mono_of_isSplitEpi c

end SpecialisationLifting
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryShimuraModels
namespace SpecialisationLifting

theorem toImage_std {X Y : SmallScheme₄} (g : X ⟶ Y) [QuasiCompact g] : IsSchemeTheoreticallyDominant g.toImage := by
  refine ⟨Scheme.IdealSheafData.ext_of_iSup_eq_top
    (fun U : Y.affineOpens => ⟨g.imageι ⁻¹ᵁ U.1, U.2.preimage g.imageι⟩) ?_ fun U => ?_⟩
  · have h1 : ⨆ U : Y.affineOpens, g.imageι ⁻¹ᵁ U.1 = g.imageι ⁻¹ᵁ (⨆ U : Y.affineOpens, U.1) := by
      rw [Scheme.Hom.preimage_iSup]
    simp only [h1, iSup_affineOpens_eq_top, Scheme.Hom.preimage_top]
  · rw [Scheme.Hom.ker_apply, Scheme.IdealSheafData.ideal_bot]
    exact (RingHom.injective_iff_ker_eq_bot _).mp (g.toImage_app_injective U)

theorem flat_of_dom (R K : Type) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] (X S : SmallScheme₄) (g : X ⟶ Sp R) (fS : S ⟶ Sp K) (j : S ⟶ X)
    [IsSchemeTheoreticallyDominant j] [QuasiCompact j] (hjg : j ≫ g = fS ≫ spm (algebraMap R K)) :
    Flat g := by
  refine HasRingHomProperty.of_iSup_eq_top (P := @Flat) (fun V : X.affineOpens => V)
    (iSup_affineOpens_eq_top X) fun V => ?_
  have e2 : ∀ (t t' : S ⟶ Sp R), t = t' → ∀ (W : S.Opens) e e', t.appLE ⊤ W e = t'.appLE ⊤ W e' := by
    rintro t _ rfl W e e'; rfl
  have key : ∀ r : R, r ≠ 0 → IsUnit ((j.app V.1).hom
      (((Scheme.ΓSpecIso (.of R)).inv ≫ g.appLE ⊤ V.1 le_top).hom r)) := by
    intro r hr
    have E : g.appLE ⊤ V.1 le_top ≫ j.app V.1 =
        (spm (algebraMap R K)).appTop ≫ fS.appLE ⊤ (j ⁻¹ᵁ V.1) le_top := by
      calc g.appLE ⊤ V.1 le_top ≫ j.app V.1
            = g.appLE ⊤ V.1 le_top ≫ j.appLE V.1 (j ⁻¹ᵁ V.1) le_rfl := by rw [Scheme.Hom.app_eq_appLE]
        _ = (j ≫ g).appLE ⊤ (j ⁻¹ᵁ V.1) le_top := Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _
        _ = (fS ≫ spm (algebraMap R K)).appLE ⊤ (j ⁻¹ᵁ V.1) le_top := e2 _ _ hjg _ _ _
        _ = _ := Scheme.Hom.comp_appLE _ _ _ _ _
    have hx : ((Scheme.ΓSpecIso (.of R)).inv ≫ (spm (algebraMap R K)).appTop).hom r =
        (Scheme.ΓSpecIso (.of K)).inv.hom (algebraMap R K r) := by
      rw [← Scheme.ΓSpecIso_inv_naturality]; rfl
    have h1 : (j.app V.1).hom (((Scheme.ΓSpecIso (.of R)).inv ≫ g.appLE ⊤ V.1 le_top).hom r) =
        (fS.appLE ⊤ (j ⁻¹ᵁ V.1) le_top).hom
          (((Scheme.ΓSpecIso (.of R)).inv ≫ (spm (algebraMap R K)).appTop).hom r) := by
      rw [← CommRingCat.comp_apply, Category.assoc, E]; rfl
    rw [h1, hx]
    have hK : IsUnit (algebraMap R K r) :=
      isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hr)
    exact (hK.map _).map _
  let φ := ((Scheme.ΓSpecIso (.of R)).inv ≫ g.appLE ⊤ V.1 le_top).hom
  suffices hφ : φ.Flat by
    have e3 : g.appLE ⊤ V.1 le_top =
        (Scheme.ΓSpecIso (.of R)).hom ≫ ((Scheme.ΓSpecIso (.of R)).inv ≫ g.appLE ⊤ V.1 le_top) := by
      simp
    rw [e3, CommRingCat.hom_comp]
    exact RingHom.Flat.comp (RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso _)) hφ
  let _ := φ.toAlgebra
  have : Module.IsTorsionFree R Γ(X, V.1) := ⟨fun r hr a b hab => by
    apply Scheme.Hom.app_injective j V.1
    have hu := key r hr.ne_zero
    have h2 := congrArg (j.app V.1).hom hab
    simp only [Algebra.smul_def, map_mul] at h2
    exact hu.mul_left_cancel h2⟩
  exact (inferInstance : Module.Flat R Γ(X, V.1))

end SpecialisationLifting
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryShimuraModels
namespace SpecialisationLifting

theorem specMap_fractionRing_mono (R K : Type) [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K] :
    Mono (spm (algebraMap R K)) := by
  have := IsPreimmersion.of_isLocalization (R := R) (S := K) (nonZeroDivisors R)
  infer_instance

theorem flat_spm_fractionRing (R K : Type) [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K] :
    Flat (spm (algebraMap R K)) := by
  rw [HasRingHomProperty.Spec_iff (P := @Flat)]
  exact RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat K (nonZeroDivisors R))

theorem exists_flat_closure (R K : Type) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (M S : SmallScheme₄) (f : M ⟶ Sp R) (fS : S ⟶ Sp K) (j₀ : S ⟶ M)
    (h : j₀ ≫ f = fS ≫ spm (algebraMap R K)) (hci : IsClosedImmersion (pullback.lift j₀ fS h)) :
    ∃ (X : SmallScheme₄) (c : X ⟶ M) (j : S ⟶ X), IsClosedImmersion c ∧ j ≫ c = j₀ ∧
      IsPullback j fS (c ≫ f) (spm (algebraMap R K)) ∧ Flat (c ≫ f) := by
  have hmono : Mono (spm (algebraMap R K)) := specMap_fractionRing_mono R K
  have hflat : Flat (spm (algebraMap R K)) := flat_spm_fractionRing R K
  have hq : QuasiCompact j₀ := by
    rw [← pullback.lift_fst j₀ fS h]; infer_instance
  have hjd := toImage_std j₀
  have hjg : j₀.toImage ≫ j₀.imageι ≫ f = fS ≫ spm (algebraMap R K) := by
    rw [← Category.assoc, Scheme.Hom.toImage_imageι, h]
  refine ⟨j₀.image, j₀.imageι, j₀.toImage, inferInstance, j₀.toImage_imageι, ?_,
    flat_of_dom R K _ S _ fS j₀.toImage hjg⟩
  let u := pullback.lift j₀.toImage fS hjg
  let m := pullback.fst (j₀.imageι ≫ f) (spm (algebraMap R K))
  have hum : u ≫ m = j₀.toImage := pullback.lift_fst _ _ _
  have hsq : IsPullback (𝟙 S) u j₀.toImage m := by
    refine ⟨⟨by rw [Category.id_comp, hum]⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => s.fst)
      (fun s => Category.comp_id _) (fun s => ?_) (fun s l h1 _ => by simpa using h1)⟩⟩
    rw [← cancel_mono m, Category.assoc, hum]; exact s.condition
  have hud : IsSchemeTheoreticallyDominant u := .of_isPullback hsq
  let mp := pullback.map (j₀.imageι ≫ f) (spm (algebraMap R K)) f (spm (algebraMap R K)) j₀.imageι (𝟙 _)
    (𝟙 _) (by simp) (by simp)
  have hump : u ≫ mp = pullback.lift j₀ fS h := by
    apply pullback.hom_ext
    · simp only [u, mp, pullback.map, Category.assoc]
      erw [pullback.lift_fst, pullback.lift_fst_assoc, Scheme.Hom.toImage_imageι, pullback.lift_fst]
    · simp only [u, mp, pullback.map, Category.assoc]
      erw [pullback.lift_snd, pullback.lift_snd]; erw [pullback.lift_snd]
  have : Mono mp := ⟨fun a b hab => by
    apply pullback.hom_ext
    · rw [← cancel_mono j₀.imageι, Category.assoc, Category.assoc]
      have := congrArg (· ≫ pullback.fst f (spm (algebraMap R K))) hab
      simp only [mp, pullback.map, Category.assoc] at this
      erw [pullback.lift_fst] at this
      exact this
    · have := congrArg (· ≫ pullback.snd f (spm (algebraMap R K))) hab
      simp only [mp, pullback.map, Category.assoc] at this
      erw [pullback.lift_snd] at this
      simp only [Category.comp_id] at this
      exact this⟩
  have : IsClosedImmersion (u ≫ mp) := hump ▸ hci
  have : IsClosedImmersion u := IsClosedImmersion.of_comp u mp
  have : IsIso u := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr (Scheme.Hom.ker_eq_bot u)
  exact IsPullback.of_iso_pullback ⟨hjg⟩ (asIso u) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

end SpecialisationLifting
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryShimuraModels

theorem clos_holds : FlatClosureGenericFibre := by
  intro R K _ _ _ _ _
  exact ⟨fun M S f _ _ fS j₀ h hci => SpecialisationLifting.exists_flat_closure R K M S f fS j₀ h hci,
    fun X S f _ fS j hpb => SpecialisationLifting.algebraMap_sections_localization_nonZeroDivisors R K X S f fS j hpb⟩

end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryShimuraModels
namespace SpecialisationLifting

theorem closedPt_mem_range {k Ω : Type} [Field k] [Field Ω] [IsAlgClosed Ω] (σ : k →+* Ω) {X Y : SmallScheme₄}
    (f : X ⟶ Sp k) [LocallyOfFiniteType f] [JacobsonSpace X] (c : Y ⟶ X)
    (hs : ∀ x : Sp Ω ⟶ X, x ≫ f = spm σ → ∃ y, y ≫ c = x) (x : X) (hx : IsClosed ({x} : Set X)) :
    x ∈ Set.range c.base := by
  have : IsClosedImmersion (X.fromSpecResidueField x) := isClosed_singleton_iff_isClosedImmersion.mp hx
  have hfin : IsFinite (X.fromSpecResidueField x ≫ f) :=
    (isFinite_iff_locallyOfFiniteType_of_jacobsonSpace).mpr inferInstance
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (X.fromSpecResidueField x ≫ f)
  rw [← hψ, IsFinite.SpecMap_iff] at hfin
  let _ := ψ.hom.toAlgebra
  let _ := σ.toAlgebra
  have : Module.Finite k (X.residueField x) := hfin
  let φ : X.residueField x →ₐ[k] Ω := IsAlgClosed.lift
  obtain ⟨y, hy⟩ := hs (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ X.fromSpecResidueField x) (by
    rw [Category.assoc, ← hψ, ← Spec.map_comp]; congr 1; ext1; exact φ.comp_algebraMap)
  refine ⟨y.base (IsLocalRing.closedPoint Ω), ?_⟩
  have h1 : (y ≫ c).base (IsLocalRing.closedPoint Ω) ∈ Set.range (X.fromSpecResidueField x).base := by
    rw [hy]; exact ⟨_, rfl⟩
  rw [Scheme.range_fromSpecResidueField] at h1
  exact h1

theorem glue_iso (k Ω : Type) [Field k] [Field Ω] [IsAlgClosed Ω] (σ : k →+* Ω) (X Y : SmallScheme₄)
    (f : X ⟶ Sp k) [LocallyOfFiniteType f] [IsReduced X] (c : Y ⟶ X) (hc : IsProper c) (hm : Mono c)
    (hs : ∀ x : Sp Ω ⟶ X, x ≫ f = spm σ → ∃ y, y ≫ c = x) : IsIso c := by
  have : IsFinite c := IsFinite.of_isProper_of_locallyQuasiFinite c
  have : IsClosedImmersion c := (IsClosedImmersion.iff_isFinite_and_mono c).mpr ⟨‹_›, ‹_›⟩
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  have : Surjective c := by
    constructor
    have hZ : IsClosed (Set.range c.base) := c.isClosedEmbedding.isClosed_range
    have hsub : closedPoints X ⊆ Set.range c.base := fun x hx => closedPt_mem_range σ f c hs x hx
    have := closure_minimal hsub hZ
    rw [closure_closedPoints] at this
    exact fun x => this (Set.mem_univ x)
  exact isIso_of_isClosedImmersion_of_surjective c

end SpecialisationLifting
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryShimuraModels
namespace SpecialisationLifting

def ExtP (k Ω : Type) [Field k] [Field Ω] (σ : k →+* Ω) : Prop :=
  ∀ (X Y : SmallScheme₄) (f : X ⟶ Sp k) (f' : Y ⟶ Sp k) [LocallyOfFiniteType f] [IsReduced X],
  IsSeparated f' → ∀ a b : X ⟶ Y, a ≫ f' = f → b ≫ f' = f →
    (∀ x : Sp Ω ⟶ X, x ≫ f = spm σ → x ≫ a = x ≫ b) → a = b

theorem glue_glue {k Ω : Type} [Field k] [Field Ω] {σ : k →+* Ω} (hE : ExtP k Ω σ) (X Y : SmallScheme₄)
    (f : X ⟶ Sp k) (f' : Y ⟶ Sp k) [LocallyOfFiniteType f] [IsReduced X] (hs : IsSeparated f')
    (F : (Sp Ω ⟶ X) → (Sp Ω ⟶ Y))
    (hloc : ∀ x : X, ∃ (U : X.Opens) (a : (U : SmallScheme₄) ⟶ Y), x ∈ U ∧ a ≫ f' = U.ι ≫ f ∧
      ∀ p : Sp Ω ⟶ (U : SmallScheme₄), p ≫ U.ι ≫ f = spm σ → p ≫ a = F (p ≫ U.ι)) :
    ∃ a : X ⟶ Y, a ≫ f' = f ∧ ∀ p : Sp Ω ⟶ X, p ≫ f = spm σ → p ≫ a = F p := by
  choose U a hxU hov hF using hloc
  let 𝒰 : X.OpenCover := {
    I₀ := X, X i := (U i), f i := (U i).ι,
    mem₀ := by
      rw [Scheme.presieve₀_mem_precoverage_iff]
      refine ⟨fun x ↦ ⟨x, by simpa using hxU x⟩, inferInstance⟩ }
  have hc : ∀ x y, pullback.fst (𝒰.f x) (𝒰.f y) ≫ a x = pullback.snd _ _ ≫ a y := by
    intro x y
    have e1 : pullback.fst (𝒰.f x) (𝒰.f y) ≫ (U x).ι = pullback.snd (𝒰.f x) (𝒰.f y) ≫ (U y).ι :=
      pullback.condition
    have : IsReduced (pullback (𝒰.f x) (𝒰.f y)) :=
      isReduced_of_isOpenImmersion (pullback.fst (𝒰.f x) (𝒰.f y) ≫ (U x).ι)
    refine hE _ Y (pullback.fst (𝒰.f x) (𝒰.f y) ≫ (U x).ι ≫ f) f' hs _ _ ?_ ?_ ?_
    · rw [Category.assoc, hov]
    · rw [Category.assoc, hov, ← Category.assoc, ← e1, Category.assoc]
    · intro p hp
      have h1 := hF x (p ≫ pullback.fst _ _) (by simpa only [Category.assoc] using hp)
      have h2 := hF y (p ≫ pullback.snd _ _) (by
        rw [Category.assoc, ← Category.assoc _ (U y).ι, ← e1]; simpa only [Category.assoc] using hp)
      simp only [Category.assoc] at h1 h2 ⊢
      rw [h1, h2, e1]
  refine ⟨𝒰.glueMorphisms a hc, ?_, ?_⟩
  · refine 𝒰.hom_ext _ _ fun x => ?_
    rw [Scheme.Cover.ι_glueMorphisms_assoc]; exact hov x
  · intro p hp
    let q := p.base (IsLocalRing.closedPoint Ω)
    have hr : Set.range p.base ⊆ (U q : Set X) := by
      rintro _ ⟨t, rfl⟩
      rw [Subsingleton.elim t (IsLocalRing.closedPoint Ω)]; exact hxU q
    let l := IsOpenImmersion.lift (U q).ι p (by simpa using hr)
    have hl : l ≫ (U q).ι = p := IsOpenImmersion.lift_fac _ _ _
    have h3 := hF q l (by rw [← Category.assoc, hl, hp])
    rw [hl] at h3
    calc p ≫ 𝒰.glueMorphisms a hc = l ≫ (𝒰.f q ≫ 𝒰.glueMorphisms a hc) := by
          rw [← Category.assoc]; exact congrArg (· ≫ _) hl.symm
      _ = l ≫ a q := congrArg (l ≫ ·) (Scheme.Cover.ι_glueMorphisms 𝒰 a hc q)
      _ = F p := h3

end SpecialisationLifting
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryShimuraModels
namespace SpecialisationLifting

theorem glue_ext (k Ω : Type) [Field k] [Field Ω] [IsAlgClosed Ω] (σ : k →+* Ω) : ExtP k Ω σ := by
  intro X Y f f' _ _ hs a b ha hb h
  have : LocallyOfFinitePresentation f :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  exact ext_of_forall_geometricPoint_comp_eq_of_flat σ σ.injective f f' ha hb h

end SpecialisationLifting

theorem glue_holds₂ : Glue := by
  intro k Ω _ _ _ _ σ X Y f f' _ _ _
  refine ⟨fun hs a b ha hb h => SpecialisationLifting.glue_ext k Ω σ X Y f f' hs a b ha hb h,
    fun hs F hloc => SpecialisationLifting.glue_glue (SpecialisationLifting.glue_ext k Ω σ) X Y f f' hs F hloc,
    fun c _ hp hm hsurj => SpecialisationLifting.glue_iso k Ω σ X Y f c hp hm hsurj⟩

end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Scheme.Modules Scheme.Modules.GlueOfCocycle
noncomputable section
namespace UnitaryShimuraModels.AmpleSpreading
variable {X Z : SmallScheme₄} (ω : Coc X) (b : Z ⟶ X)

theorem app_restrict_eq_restrict_app {A B : X.Opens} (h : B ≤ A) (x : Γ(X, A)) :
    b.app B (rO h x) = rO (b.preimage_mono h) (b.app A x) := by
  exact (CategoryTheory.ConcreteCategory.congr_hom (b.naturality (homOfLE h).op) x)

theorem c_refl (i : ω.I) : (ω.c i i : Γ(X, ω.U i ⊓ ω.U i)) = 1 := by
  have h := ω.coc i i i
  have hb := (restrict_bijective_of_le_of_le (X := X) (inf_le_left : (ω.U i ⊓ ω.U i) ⊓ ω.U i ≤ ω.U i ⊓ ω.U i)
    (le_inf le_rfl inf_le_left)).1
  have e : rO (inf_le_left : (ω.U i ⊓ ω.U i) ⊓ ω.U i ≤ ω.U i ⊓ ω.U i) (ω.c i i : Γ(X, _)) *
      rO (inf_le_left : (ω.U i ⊓ ω.U i) ⊓ ω.U i ≤ ω.U i ⊓ ω.U i) (ω.c i i : Γ(X, _)) =
      rO (inf_le_left : (ω.U i ⊓ ω.U i) ⊓ ω.U i ≤ ω.U i ⊓ ω.U i) (ω.c i i : Γ(X, _)) := h
  rw [← map_mul] at e
  have e2 := hb e
  have e3 := congrArg (· * ((ω.c i i)⁻¹ : Γ(X, ω.U i ⊓ ω.U i)ˣ).val) e2
  simpa [mul_assoc] using e3

def cu (n : ℕ) (i j : ω.I) : Γ(Z, b ⁻¹ᵁ ω.U i ⊓ b ⁻¹ᵁ ω.U j) :=
  b.app (ω.U i ⊓ ω.U j) ((ω.c i j : Γ(X, ω.U i ⊓ ω.U j)) ^ n)

theorem app_map {A B : X.Opens} (h : B ≤ A) (x : Γ(X, A)) :
    b.app B (X.presheaf.map (homOfLE h).op x) = rO (b.preimage_mono h) (b.app A x) := app_restrict_eq_restrict_app b h x

def pullbackPowerUnitCocycle (n : ℕ) : UnitCocycle (fun i => b ⁻¹ᵁ ω.U i) where
  u := cu ω b n
  refl i := by simp only [cu, c_refl, one_pow, map_one]; rfl
  cocycle i j l := by
    have h := congrArg (fun x => (b.app _ x) ^ n) (ω.coc i j l)
    simp only [map_mul, mul_pow, app_map] at h
    simp only [← map_pow] at h
    simp only [cu]
    exact h

theorem rO_compatible_of_sec {n : ℕ} {s : ∀ i, Γ(Z, b ⁻¹ᵁ ω.U i)} (hs : ω.Sec b n s) (T : Z.Opens) (i j : ω.I) :
    rO (GlueOfCocycle.inf_inf_le_inf_left (U := fun i => b ⁻¹ᵁ ω.U i) T i j) (rO (inf_le_right : T ⊓ b ⁻¹ᵁ ω.U i ≤ b ⁻¹ᵁ ω.U i) (s i)) =
      rO (GlueOfCocycle.inf_inf_le_overlap (U := fun i => b ⁻¹ᵁ ω.U i) T i j) ((pullbackPowerUnitCocycle ω b n).u i j) *
        rO (GlueOfCocycle.inf_inf_le_inf_right (U := fun i => b ⁻¹ᵁ ω.U i) T i j) (rO (inf_le_right : T ⊓ b ⁻¹ᵁ ω.U j ≤ b ⁻¹ᵁ ω.U j) (s j)) := by
  have h := congrArg (rO (inf_le_right : T ⊓ (b ⁻¹ᵁ ω.U i ⊓ b ⁻¹ᵁ ω.U j) ≤ b ⁻¹ᵁ (ω.U i ⊓ ω.U j))) (hs i j)
  erw [map_mul] at h
  erw [restrictionMap_restrictionMap, restrictionMap_restrictionMap] at h
  erw [restrictionMap_restrictionMap, restrictionMap_restrictionMap]
  simp only [pullbackPowerUnitCocycle, cu]
  erw [map_pow]
  exact h

def gluedSection {n : ℕ} (s : ∀ i, Γ(Z, b ⁻¹ᵁ ω.U i)) (hs : ω.Sec b n s) : Γ(glueOfCocycle (pullbackPowerUnitCocycle ω b n), ⊤) :=
  glueMk _ ⊤ (fun i => rO (inf_le_right : ⊤ ⊓ b ⁻¹ᵁ ω.U i ≤ b ⁻¹ᵁ ω.U i) (s i)) (rO_compatible_of_sec ω b hs ⊤)

end UnitaryShimuraModels.AmpleSpreading
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Scheme.Modules.GlueOfCocycle
noncomputable section
namespace UnitaryShimuraModels.AmpleSpreading

theorem nz_comp {X Y Y' : SmallScheme₄} (ω : Coc X) (c : Y ⟶ X) (g : Y' ⟶ Y) (s : ∀ i, Γ(Y, c ⁻¹ᵁ ω.U i)) :
    ω.nz (g ≫ c) (fun i => g.app _ (s i)) = g ⁻¹ᵁ ω.nz c s := by
  simp only [Coc.nz, Scheme.Hom.preimage_iSup, Scheme.preimage_basicOpen]
  rfl

theorem sec_comp {X Y Y' : SmallScheme₄} (ω : Coc X) (c : Y ⟶ X) (g : Y' ⟶ Y) {m : ℕ} {s : ∀ i, Γ(Y, c ⁻¹ᵁ ω.U i)}
    (hs : ω.Sec c m s) : ω.Sec (g ≫ c) m (fun i => g.app _ (s i)) := by
  intro i j
  have h := congrArg (g.app _) (hs i j)
  rw [map_mul, map_pow] at h
  erw [app_restrict_eq_restrict_app g, app_restrict_eq_restrict_app g] at h
  exact h

theorem ample_comp {X Y Y' : SmallScheme₄} (ω : Coc X) (c : Y ⟶ X) (g : Y' ⟶ Y) [IsAffineHom g]
    (hA : ω.Ample c) : ω.Ample (g ≫ c) := by
  obtain ⟨m, r, s, hm, hsec, isAffineOpen_coverInter, hcov⟩ := hA
  refine ⟨m, r, fun l i => g.app _ (s l i), hm, fun l => sec_comp ω c g (hsec l), fun l => ?_, ?_⟩
  · rw [nz_comp]; exact (isAffineOpen_coverInter l).preimage g
  · simp only [nz_comp]; rw [← Scheme.Hom.preimage_iSup, hcov, Scheme.Hom.preimage_top]

end UnitaryShimuraModels.AmpleSpreading
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Scheme.Modules Scheme.Modules.GlueOfCocycle
noncomputable section
namespace UnitaryShimuraModels.AmpleSpreading
variable {X Z : SmallScheme₄} (ω : Coc X) (b : Z ⟶ X)

theorem cov_pre : ⨆ i, b ⁻¹ᵁ ω.U i = ⊤ := by
  rw [← Scheme.Hom.preimage_iSup, ω.cov, Scheme.Hom.preimage_top]

theorem le_basicOpen {n : ℕ} {s : ∀ i, Γ(Z, b ⁻¹ᵁ ω.U i)} (hs : ω.Sec b n s) (i : ω.I) :
    b ⁻¹ᵁ ω.U i ⊓ ω.nz b s ≤ Z.basicOpen (s i) := by
  intro z ⟨hzi, hz⟩
  simp only [Coc.nz, SetLike.mem_coe, TopologicalSpace.Opens.mem_iSup] at hz
  obtain ⟨j, hj⟩ := hz
  have hzj : z ∈ b ⁻¹ᵁ ω.U j := Z.basicOpen_le (s j) hj
  have e := congrArg Z.basicOpen (hs i j)
  rw [Scheme.basicOpen_mul, Scheme.basicOpen_res, Scheme.basicOpen_res,
    Scheme.basicOpen_of_isUnit _ (((ω.c i j).isUnit.map (b.app (ω.U i ⊓ ω.U j)).hom).pow n)] at e
  have : z ∈ b ⁻¹ᵁ (ω.U i ⊓ ω.U j) ⊓ Z.basicOpen (s j) := ⟨⟨hzi, hzj⟩, hj⟩
  have h2 : z ∈ b ⁻¹ᵁ (ω.U i ⊓ ω.U j) ⊓ (b ⁻¹ᵁ (ω.U i ⊓ ω.U j) ⊓ Z.basicOpen (s j)) := ⟨this.1, this⟩
  rw [← e] at h2
  exact h2.2

theorem isUnit_res {n : ℕ} {s : ∀ i, Γ(Z, b ⁻¹ᵁ ω.U i)} (hs : ω.Sec b n s) (i : ω.I) {W : Z.Opens}
    (hW : W ≤ b ⁻¹ᵁ ω.U i ⊓ ω.nz b s) (h' : W ≤ b ⁻¹ᵁ ω.U i) : IsUnit (rO h' (s i)) := by
  have h1 : W ≤ Z.basicOpen (s i) := hW.trans (le_basicOpen ω b hs i)
  have := (Z.toRingedSpace.isUnit_res_basicOpen (s i)).map (rO h1)
  erw [restrictionMap_restrictionMap] at this
  exact this

end UnitaryShimuraModels.AmpleSpreading
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Scheme.Modules Scheme.Modules.GlueOfCocycle
noncomputable section
namespace UnitaryShimuraModels.AmpleSpreading
variable {X Z : SmallScheme₄} (ω : Coc X) (b : Z ⟶ X)

theorem comp_res {n : ℕ} {s : ∀ i, Γ(Z, b ⁻¹ᵁ ω.U i)} (hs : ω.Sec b n s) (W : Z.Opens) (k : ω.I) :
    glueComponent (pullbackPowerUnitCocycle ω b n) W k
      ((glueOfCocycle (pullbackPowerUnitCocycle ω b n)).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (gluedSection ω b s hs)) =
      rO (inf_le_right : W ⊓ b ⁻¹ᵁ ω.U k ≤ b ⁻¹ᵁ ω.U k) (s k) :=
  restrictionMap_restrictionMap _ _ _

theorem cover_le (W : Z.Opens) : W ≤ ⨆ k, W ⊓ b ⁻¹ᵁ ω.U k := by
  rw [← inf_iSup_eq, cov_pre, inf_top_eq]

theorem frame_inj {n : ℕ} {s : ∀ i, Γ(Z, b ⁻¹ᵁ ω.U i)} (hs : ω.Sec b n s) (W : Z.Opens)
    (hW : W ≤ ω.nz b s) : Function.Injective fun g : Γ(Z, W) =>
      g • ((glueOfCocycle (pullbackPowerUnitCocycle ω b n)).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (gluedSection ω b s hs)) := by
  intro g g' hgg
  apply Z.sheaf.eq_of_locally_eq' (fun k => W ⊓ b ⁻¹ᵁ ω.U k) W (fun k => homOfLE inf_le_left)
    (cover_le ω b W)
  intro k
  have h := congrArg (glueComponent (pullbackPowerUnitCocycle ω b n) W k) hgg
  simp only [glueComponent_smul, comp_res] at h
  exact (isUnit_res ω b hs k (le_inf inf_le_right (inf_le_left.trans hW)) inf_le_right).mul_left_injective h

theorem mul_inv_eq_mul_inv_of_common_factor {R : Type} [CommRing R] (Pk Pl Tk Tl U Tk' Tl' : R) (e1 : Pk = U * Pl)
    (e2 : Tk = U * Tl) (i1 : Tk * Tk' = 1) (i2 : Tl * Tl' = 1) : Pk * Tk' = Pl * Tl' := by
  linear_combination Tk' * e1 - U * Pl * Tk' * i2 - Pl * Tl' * Tk' * e2 + Pl * Tl' * i1

theorem frame_surj {n : ℕ} {s : ∀ i, Γ(Z, b ⁻¹ᵁ ω.U i)} (hs : ω.Sec b n s) (W : Z.Opens)
    (hW : W ≤ ω.nz b s) : Function.Surjective fun g : Γ(Z, W) =>
      g • ((glueOfCocycle (pullbackPowerUnitCocycle ω b n)).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (gluedSection ω b s hs)) := by
  intro p
  have ut : ∀ k, IsUnit (rO (inf_le_right : W ⊓ b ⁻¹ᵁ ω.U k ≤ b ⁻¹ᵁ ω.U k) (s k)) := fun k =>
    isUnit_res ω b hs k (le_inf inf_le_right (inf_le_left.trans hW)) inf_le_right
  let hk : ∀ k, Γ(Z, W ⊓ b ⁻¹ᵁ ω.U k) := fun k =>
    glueComponent (pullbackPowerUnitCocycle ω b n) W k p * ((ut k).unit⁻¹ : Γ(Z, W ⊓ b ⁻¹ᵁ ω.U k)ˣ)
  have compat : TopCat.Presheaf.IsCompatible Z.sheaf.1 (fun k => W ⊓ b ⁻¹ᵁ ω.U k) hk := by
    intro k l
    have hA : (W ⊓ b ⁻¹ᵁ ω.U k) ⊓ (W ⊓ b ⁻¹ᵁ ω.U l) ≤ W ⊓ (b ⁻¹ᵁ ω.U k ⊓ b ⁻¹ᵁ ω.U l) :=
      le_inf (inf_le_left.trans inf_le_left) (le_inf (inf_le_left.trans inf_le_right)
        (inf_le_right.trans inf_le_right))
    have e1 := congrArg (rO hA) (glueComponent_transition (pullbackPowerUnitCocycle ω b n) W k l p)
    have e2 := congrArg (rO hA) (glueComponent_transition (pullbackPowerUnitCocycle ω b n) W k l
      ((glueOfCocycle (pullbackPowerUnitCocycle ω b n)).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (gluedSection ω b s hs)))
    rw [comp_res, comp_res] at e2
    simp only [map_mul, restrictionMap_restrictionMap] at e1 e2
    have i1 := congrArg (rO (inf_le_left : (W ⊓ b ⁻¹ᵁ ω.U k) ⊓ (W ⊓ b ⁻¹ᵁ ω.U l) ≤ _)) (ut k).mul_val_inv
    have i2 := congrArg (rO (inf_le_right : (W ⊓ b ⁻¹ᵁ ω.U k) ⊓ (W ⊓ b ⁻¹ᵁ ω.U l) ≤ _)) (ut l).mul_val_inv
    rw [map_mul, map_one] at i1 i2
    rw [restrictionMap_restrictionMap] at i1 i2
    change rO _ (hk k) = rO _ (hk l)
    simp only [hk, map_mul]
    exact mul_inv_eq_mul_inv_of_common_factor _ _ _ _ _ _ _ e1 e2 i1 i2
  obtain ⟨g, hg, -⟩ := Z.sheaf.existsUnique_gluing' (fun k => W ⊓ b ⁻¹ᵁ ω.U k) W
    (fun k => homOfLE inf_le_left) (cover_le ω b W) hk compat
  refine ⟨g, glue_ext _ fun k => ?_⟩
  show rO (inf_le_left : W ⊓ b ⁻¹ᵁ ω.U k ≤ W) g * glueComponent (pullbackPowerUnitCocycle ω b n) W k
    ((glueOfCocycle (pullbackPowerUnitCocycle ω b n)).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (gluedSection ω b s hs)) = _
  rw [comp_res]
  have := hg k
  change rO inf_le_left g = hk k at this
  rw [this]
  simp only [hk, mul_assoc, IsUnit.val_inv_mul, mul_one]

end UnitaryShimuraModels.AmpleSpreading
end
end
