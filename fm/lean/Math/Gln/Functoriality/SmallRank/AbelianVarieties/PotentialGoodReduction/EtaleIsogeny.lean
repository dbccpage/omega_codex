import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.CentralDegrees
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.AbelianSchemes
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.GoodReduction
import Mathlib
import Gln.Functoriality.SmallRank.ModuliSpaces.PELDatum.Form
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.ShimuraDatum
import Gln.Functoriality.SmallRank.ModuliSpaces.PELDatum.Statements
import Gln.Functoriality.SmallRank.AbelianVarieties.PotentialGoodReduction.FibrewiseSmoothness
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.DegreeNormPower
import Gln.Functoriality.SmallRank.ModuliSpaces.PELDatum.AdelicIdempotents
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped TensorProduct
noncomputable section
namespace Crystallinity.TangentVectorsAtUnit
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.Lie

def dnE (κ : Type) [Field κ] : DualNumber κ ≃ₐ[κ] Ex κ κ where
  toFun x := ⟨x.fst, x.snd⟩
  invFun y := TrivSqZeroExt.inl y.a + TrivSqZeroExt.inr y.m
  left_inv x := by ext <;> simp
  right_inv y := by ext <;> simp
  map_mul' x y := by
    ext
    · simp
    · simp [add_comm, mul_comm]
  map_add' x y := by ext <;> simp
  commutes' r := by ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]

variable {κ : Type} [Field κ] {a : ℕ} (X : AbS κ a)

def IsTangentAtUnit (x : Sp (DualNumber κ) ⟶ X.A) : Prop :=
  x ≫ X.f = spm ((algebraMap κ (DualNumber κ)).comp (RingHom.id κ)) ∧
    spm (TrivSqZeroExt.fstHom κ κ κ).toRingHom ≫ x = (X.L.one (spm (RingHom.id κ))).1

theorem tan_iff (x : X.P (DualNumber κ)) :
    IsTangentAtUnit X x.1 ↔ P.map X (TrivSqZeroExt.fstHom κ κ κ) x = 0 :=
  ⟨fun h => Subtype.ext h.2, fun h => ⟨by simpa using x.2, congrArg Subtype.val h⟩⟩

theorem surj_D (d : X.Lie) (φ : Hom X X) (D : d.V →ₗ[κ] d.V) (hD : Lie.IsDifferentialOf d d φ D)
    (hT : ∀ x, IsTangentAtUnit X x → ∃ y, IsTangentAtUnit X y ∧ y ≫ Hom.m φ = x) : Function.Surjective D := by
  intro v
  let e := dnE κ
  let x' : X.P (Ex κ κ) := tS d κ (1 ⊗ₜ v)
  let x : X.P (DualNumber κ) := P.map X e.symm.toAlgHom x'
  have hfe : (TrivSqZeroExt.fstHom κ κ κ).comp e.symm.toAlgHom = Ex.fst κ κ κ := by
    exact AlgHom.ext fun y => by simp [e, dnE]
  have hef : (Ex.fst κ κ κ).comp e.toAlgHom = TrivSqZeroExt.fstHom κ κ κ := by
    exact AlgHom.ext fun y => rfl
  have hx : P.map X (TrivSqZeroExt.fstHom κ κ κ) x = 0 := by
    rw [map_map, hfe]
    exact (exists_tS_eq_iff_map_fst_eq_zero d κ x').1 ⟨_, rfl⟩
  obtain ⟨y, hy, hyx⟩ := hT x.1 ((tan_iff X x).2 hx)
  let py : X.P (DualNumber κ) := ⟨y, by simpa using hy.1⟩
  have hpy := (tan_iff X py).1 hy
  let y' : X.P (Ex κ κ) := P.map X e.toAlgHom py
  have hy' : P.map X (Ex.fst κ κ κ) y' = 0 := by
    rw [map_map, hef]; exact hpy
  obtain ⟨z, hz⟩ := (exists_tS_eq_iff_map_fst_eq_zero d κ y').2 hy'
  have happ : Hom.app φ _ y' = x' := by
    have h1 : Hom.app φ _ py = x := Subtype.ext hyx
    rw [app_map, h1, map_map]
    have : e.toAlgHom.comp e.symm.toAlgHom = AlgHom.id κ _ := AlgHom.ext fun y => e.apply_symm_apply y
    rw [this, map_id]
  let w : d.V := TensorProduct.lid κ _ z
  have hzw : z = 1 ⊗ₜ w := by
    rw [← TensorProduct.lid_symm_apply, LinearEquiv.symm_apply_apply]
  have h2 : tS d κ (1 ⊗ₜ D w) = tS d κ (1 ⊗ₜ v) := by
    have h3 := hD (Ex κ κ) (Ex.J κ κ) Ex.J_sq (Ex.jE κ κ 1) w
    rw [tS_tmul_eq_tau_tmul, ← h3, ← tS_tmul_eq_tau_tmul, ← hzw, hz]
    exact happ
  refine ⟨w, ?_⟩
  have h4 := congrArg (TensorProduct.lid κ d.V) (tangentPoint_injective d κ h2)
  simpa using h4

theorem core (d : X.Lie) (φ : Hom X X) (D : d.V →ₗ[κ] d.V) (hD : Lie.IsDifferentialOf d d φ D)
    (hi : Function.Injective D) {T T' : Type} [CommRing T] [CommRing T'] [Algebra κ T] [Algebra κ T']
    (u : T →ₐ[κ] T') (hu : Function.Surjective u) (hk : RingHom.ker u.toRingHom ^ 2 = ⊥) (x y : X.P T)
    (hr : P.map X u x = P.map X u y) (hφ : Hom.app φ _ x = Hom.app φ _ y) : x = y := by
  let I : Ideal T := RingHom.ker u.toRingHom
  have h : I * I = ⊥ := by rw [← pow_two]; exact hk
  have hw : P.map X (Ideal.Quotient.mkₐ κ I) (x - y) = 0 := by
    refine (map_mk_iff u hu I (fun t => Iff.rfl) (x - y)).2 ?_
    rw [map_sub, hr, sub_self]
  obtain ⟨z, hz⟩ := (d.range T I h (x - y)).2 hw
  have hnat : ∀ z : I ⊗[κ] d.V, Hom.app φ _ (d.τ T I h z) = d.τ T I h (D.lTensor I z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp [hp, hq]
    | tmul p v => exact hD T I h p v
  have h0 : d.τ T I h (D.lTensor I z) = d.τ T I h 0 := by
    rw [← hnat, hz, map_sub, hφ, sub_self, map_zero]
  have h1 : D.lTensor I z = D.lTensor I 0 := by
    rw [map_zero]; exact d.inj T I h h0
  have h2 := Module.Flat.lTensor_preserves_injective_linearMap (M := I) D hi h1
  rw [h2, map_zero] at hz
  exact (sub_eq_zero.1 hz.symm)

theorem fu (d : X.Lie) (φ : Hom X X) (D : d.V →ₗ[κ] d.V) (hD : Lie.IsDifferentialOf d d φ D)
    (hi : Function.Injective D) : FormallyUnramified (Hom.m φ) := by
  refine FormallyUnramified.of_hom_ext _ (fun R' S' ψ hs hk g₁ g₂ hred hcomp => ?_)
  let ρ : κ →+* R' := (Spec.preimage (g₁ ≫ X.f)).hom
  letI : Algebra κ R' := ρ.toAlgebra
  letI : Algebra κ S' := (ψ.hom.comp ρ).toAlgebra
  have h1 : g₁ ≫ X.f = spm (algebraMap κ R') := (Spec.map_preimage _).symm
  have h2 : g₂ ≫ X.f = spm (algebraMap κ R') := by
    rw [← h1, ← Hom.over φ, ← Category.assoc, ← Category.assoc, hcomp]
  let u : R' →ₐ[κ] S' := { ψ.hom with commutes' := fun _ => rfl }
  let x₁ : X.P R' := ⟨g₁, h1⟩
  let x₂ : X.P R' := ⟨g₂, h2⟩
  have := core X d φ D hD hi u hs hk x₁ x₂ (Subtype.ext hred) (Subtype.ext hcomp)
  exact congrArg Subtype.val this

variable [IsAlgClosed κ]
theorem etale_ker_of_tan (β : End X) (hT : ∀ x, IsTangentAtUnit X x → ∃ y, IsTangentAtUnit X y ∧ y ≫ Hom.m (End.h β) = x) :
    Etale (X.L.endKerStr (End.h β).1) := by
  obtain ⟨⟨d⟩, -⟩ := lieEx_holds κ a X
  obtain ⟨D, hD, -⟩ := lieD_holds κ a a X X d d (End.h β)
  have hi : Function.Injective D := LinearMap.injective_iff_surjective.mpr (surj_D X d _ D hD hT)
  have := X.bundle.smooth
  haveI : FormallyUnramified (End.h β).1.1 := fu X d _ D hD hi
  haveI : LocallyOfFiniteType ((End.h β).1.1 ≫ X.f) := by rw [(End.h β).1.2]; infer_instance
  haveI : LocallyOfFiniteType (End.h β).1.1 := locallyOfFiniteType_of_comp _ X.f
  haveI : FormallyUnramified (X.L.endKerStr (End.h β).1) := MorphismProperty.pullback_snd _ _ inferInstance
  haveI : LocallyOfFiniteType (X.L.endKerStr (End.h β).1) := MorphismProperty.pullback_snd _ _ inferInstance
  haveI : LocallyOfFinitePresentation (X.L.endKerStr (End.h β).1) :=
    UnitaryShimuraModels.SpecialisationDegrees.locallyOfFinitePresentation_of_field κ _
  haveI : Flat (X.L.endKerStr (End.h β).1) := inferInstance
  exact Etale.of_formallyUnramified_of_flat _

theorem card_ker_of_tan (β : End X) (hT : ∀ x, IsTangentAtUnit X x → ∃ y, IsTangentAtUnit X y ∧ y ≫ Hom.m (End.h β) = x) :
    Finite {x : SchemeHomOver (𝟙 (Sp κ)) X.f // schemeHomOverComp x (End.h β).1 = X.L.one (𝟙 (Sp κ))} ∧
    Nat.card {x : SchemeHomOver (𝟙 (Sp κ)) X.f // schemeHomOverComp x (End.h β).1 = X.L.one (𝟙 (Sp κ))} =
      X.L.endDegree (End.h β).1 := by
  haveI := etale_ker_of_tan X β hT
  haveI := X.bundle.proper
  exact (RelativeGroupLaw.isFinite_endKerStr_and_natCard_eq_endDegree_of_etale κ X.f X.L (End.h β).1).2
end Crystallinity.TangentVectorsAtUnit
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped TensorProduct
noncomputable section
namespace Crystallinity.NeronModelTangent
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.Lie UnitaryShimuraModels.GoodReductionCriterion₂
variable {R : Type} [CommRing R] {B : SmallScheme₄} {gB : B ⟶ Sp R} (L : RelativeGroupLaw R gB) (hc : L.IsCommutative)
abbrev PP (T : Type) [CommRing T] [Algebra R T] : Type := AdditivePoints L hc (spm (algebraMap R T))
section
variable {T T' T'' : Type} [CommRing T] [Algebra R T] [CommRing T'] [Algebra R T'] [CommRing T''] [Algebra R T'']
def pm (u : T →ₐ[R] T') : PP L hc T →+ PP L hc T' :=
  AdditivePoints.res L hc (spm u.toRingHom) (by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2; exact u.comp_algebraMap)
variable {L hc}
theorem pointsMap_val (u : T →ₐ[R] T') (x : PP L hc T) : (pm L hc u x).1 = spm u.toRingHom ≫ x.1 := rfl
theorem pointsMap_pointsMap (u : T →ₐ[R] T') (w : T' →ₐ[R] T'') (x : PP L hc T) :
    pm L hc w (pm L hc u x) = pm L hc (w.comp u) x := by
  apply Subtype.ext
  rw [pointsMap_val, pointsMap_val, pointsMap_val, ← Category.assoc, ← Spec.map_comp]; rfl
theorem pointsMap_id (x : PP L hc T) : pm L hc (AlgHom.id R T) x = x := by
  apply Subtype.ext
  rw [pointsMap_val]
  have : spm (AlgHom.id R T).toRingHom = 𝟙 _ := Spec.map_id _
  rw [this, Category.id_comp]
theorem ex_alg (j : PP L hc T) (x : PP L hc T') (l : Sp T' ⟶ Sp T) (hl : l ≫ j.1 = x.1) :
    ∃ h : T →ₐ[R] T', pm L hc h j = x := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective l
  have h1 : Spec.map (CommRingCat.ofHom (algebraMap R T) ≫ φ) = spm (algebraMap R T') := by
    rw [Spec.map_comp, ← x.2, ← hl, Category.assoc, j.2]
  have h2 := Spec.map_injective h1
  exact ⟨⟨φ.hom, fun r => congrArg (fun k => k.hom r) h2⟩, Subtype.ext hl⟩
theorem inj_alg (j : PP L hc T) [Mono j.1] (h h' : T →ₐ[R] T') (H : pm L hc h j = pm L hc h' j) : h = h' := by
  have h1 : spm h.toRingHom = spm h'.toRingHom := (cancel_mono j.1).1 (congrArg Subtype.val H)
  exact AlgHom.ext fun b => congrArg (fun k => k.hom b) (Spec.map_injective h1)
variable {O : Type} [Ring O] {act : O → SchemeHomOver gB gB} (ha : Ac L act)
variable (hc) in
def ap (b : O) (T : Type) [CommRing T] [Algebra R T] : PP L hc T →+ PP L hc T :=
  AddMonoidHom.mk' (fun x => ⟨x.1 ≫ (act b).1, by rw [Category.assoc, (act b).2, x.2]⟩)
    fun x y => Subtype.ext (ha.hm b _ x y _ _ rfl rfl)
theorem ap_val (b : O) (x : PP L hc T) : (ap hc ha b T x).1 = x.1 ≫ (act b).1 := rfl
theorem pm_ap_eq_ap_pm (b : O) (u : T →ₐ[R] T') (x : PP L hc T) : pm L hc u (ap hc ha b T x) = ap hc ha b T' (pm L hc u x) :=
  Subtype.ext (Category.assoc _ _ _).symm
theorem ap_one (x : PP L hc T) : ap hc ha 1 T x = x := Subtype.ext (by rw [ap_val, ha.one, Category.comp_id])
theorem ap_mul (b b' : O) (x : PP L hc T) : ap hc ha (b * b') T x = ap hc ha b T (ap hc ha b' T x) :=
  Subtype.ext (by rw [ap_val, ap_val, ap_val, ha.mul, Category.assoc])
theorem ap_add (b b' : O) (x : PP L hc T) : ap hc ha (b + b') T x = ap hc ha b T x + ap hc ha b' T x :=
  Subtype.ext (by rw [ap_val, ha.add]; exact comp_mul L _ _ _ rfl rfl)
def Fr (b c : O) (δ γ : T →ₐ[R] T) (x : PP L hc T) : PP L hc T :=
  ap hc ha b T (ap hc ha c T x - pm L hc γ x) - pm L hc δ (ap hc ha c T x - pm L hc γ x)
theorem pm_Fr_eq_Fr_pm (b c : O) {δ γ : T →ₐ[R] T} {δ' γ' : T' →ₐ[R] T'} (u : T →ₐ[R] T') (h : u.comp δ = δ'.comp u)
    (h' : u.comp γ = γ'.comp u) (x : PP L hc T) : pm L hc u (Fr ha b c δ γ x) = Fr ha b c δ' γ' (pm L hc u x) := by
  have e : ∀ y, pm L hc u (pm L hc δ y) = pm L hc δ' (pm L hc u y) := fun y => by rw [pointsMap_pointsMap, pointsMap_pointsMap, h]
  have e' : ∀ y, pm L hc u (pm L hc γ y) = pm L hc γ' (pm L hc u y) := fun y => by rw [pointsMap_pointsMap, pointsMap_pointsMap, h']
  rw [Fr, Fr, map_sub, pm_ap_eq_ap_pm, e, map_sub (pm L hc u), pm_ap_eq_ap_pm, e']
end
theorem ex_chart [IsLocalRing R] [Smooth gB] : ∃ (C : Type) (_ : CommRing C) (_ : Algebra R C) (j : PP L hc C)
    (e : C →ₐ[R] R), IsOpenImmersion j.1 ∧ Algebra.FormallySmooth R C ∧ pm L hc e j = 0 := by
  let z := (0 : PP L hc R).1
  obtain ⟨C₀, j₀, _, p, hp⟩ : ∃ (C₀ : CommRingCat.{0}) (j₀ : Spec C₀ ⟶ B) (_ : IsOpenImmersion j₀)
      (p : Spec C₀), j₀ p = z (IsLocalRing.closedPoint R) := by
    obtain ⟨p, hp⟩ := B.affineOpenCover.covers (z (IsLocalRing.closedPoint R))
    exact ⟨_, B.affineOpenCover.f _, inferInstance, p, hp⟩
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (j₀ ≫ gB)
  have h1 : Smooth (j₀ ≫ gB) := inferInstance
  rw [← hφ] at h1
  have H := (HasRingHomProperty.Spec_iff (P := @Smooth)).1 h1
  let : Algebra R C₀ := φ.hom.toAlgebra
  have : Algebra.Smooth R C₀ := H
  let j : PP L hc C₀ := ⟨j₀, hφ.symm⟩
  have hr : Set.range z ⊆ Set.range j₀ := by
    rintro _ ⟨q, rfl⟩
    exact ((IsLocalRing.specializes_closedPoint q).map z.continuous).mem_open
      j₀.isOpenEmbedding.isOpen_range ⟨p, hp⟩
  obtain ⟨e, he⟩ := ex_alg j 0 (IsOpenImmersion.lift j₀ z hr) (IsOpenImmersion.lift_fac _ _ _)
  exact ⟨C₀, inferInstance, inferInstance, j, e, ‹_›, inferInstance, he⟩
variable {L hc}
variable {S M : Type} [CommRing S] [Algebra R S] [AddCommGroup M] [Module S M]
theorem fac {C : Type} [CommRing C] [Algebra R C] {j : PP L hc C} [IsOpenImmersion j.1] {e : C →ₐ[R] R}
    (he : pm L hc e j = 0) (y : PP L hc (Ex S M)) (hy : pm L hc (Ex.fst R S M) y = 0) :
    ∃ h : C →ₐ[R] Ex S M, pm L hc h j = y ∧ ∀ c, (h c).a = algebraMap R S (e c) := by
  have h0 : pm L hc ((Algebra.ofId R S).comp e) j = 0 := by rw [← pointsMap_pointsMap, he, map_zero]
  have hy' : spm (Ex.fst R S M).toRingHom ≫ y.1 = spm ((Algebra.ofId R S).comp e).toRingHom ≫ j.1 :=
    congrArg Subtype.val (hy.trans h0.symm)
  have hr : Set.range y.1 ⊆ Set.range j.1 := by
    rintro _ ⟨p, rfl⟩
    have hs := (PrimeSpectrum.isHomeomorph_comap (Ex.fst R S M).toRingHom
      (fun s => ⟨1, one_pos, ⟨s, 0⟩, by simp⟩) (fun z hz => ⟨2, by
        rw [sq]; exact sq0 Ex.J_sq ⟨z, hz⟩ ⟨z, hz⟩⟩)).surjective
    obtain ⟨q, rfl⟩ := hs p
    exact ⟨spm ((Algebra.ofId R S).comp e).toRingHom q, (congrArg (fun k => k q) hy').symm⟩
  obtain ⟨h, rfl⟩ := ex_alg j y (IsOpenImmersion.lift j.1 y.1 hr) (IsOpenImmersion.lift_fac _ _ _)
  rw [pointsMap_pointsMap] at hy
  exact ⟨h, rfl, DFunLike.congr_fun (inj_alg j _ _ (hy.trans h0.symm))⟩
variable (R M) in
abbrev sc (s : S) : Ex S M →ₐ[R] Ex S M := Ex.map R (s • LinearMap.id)
theorem fst_sc (s : S) (x : PP L hc (Ex S M)) :
    pm L hc (Ex.fst R S M) (pm L hc (sc R M s) x) = pm L hc (Ex.fst R S M) x := by
  rw [pointsMap_pointsMap]; congr 2; ext; simp
theorem sc_zero (x : PP L hc (Ex S M)) (hx : pm L hc (Ex.fst R S M) x = 0) : pm L hc (sc R M (0 : S)) x = 0 := by
  have : sc R M (0 : S) = (IsScalarTower.toAlgHom R S (Ex S M)).comp (Ex.fst R S M) := by ext <;> simp
  rw [this, ← pointsMap_pointsMap, hx, map_zero]
theorem sc_sc (s t : S) (h : s * t = 1) (x : PP L hc (Ex S M)) :
    pm L hc (sc R M s) (pm L hc (sc R M t) x) = x := by
  have : (sc R M s).comp (sc R M t) = AlgHom.id R _ := by ext <;> simp [smul_smul, mul_comm t, h]
  rw [pointsMap_pointsMap, this, pointsMap_id]
variable [Module R M] [IsScalarTower R S M]
def up {N : Type} [AddCommGroup N] [Module R N] (S : Type) [CommRing S] [Algebra R S] [Module S M]
    [IsScalarTower R S M] (φ : N →ₗ[R] M) : Ex R N →ₐ[R] Ex S M where
  toFun x := ⟨algebraMap R S x.a, φ x.m⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_mul' x y := by ext <;> simp
  map_add' x y := by ext <;> simp
  commutes' r := by ext <;> simp
variable {N : Type} [AddCommGroup N] [Module R N]
@[simp] theorem up_a (φ : N →ₗ[R] M) (x : Ex R N) : (up S φ x).a = algebraMap R S x.a := rfl
@[simp] theorem up_m (φ : N →ₗ[R] M) (x : Ex R N) : (up S φ x).m = φ x.m := rfl
theorem up_sc (φ : N →ₗ[R] M) (r : R) : (up S φ).comp (sc R N r) = (sc R M (algebraMap R S r)).comp (up S φ) := by
  refine AlgHom.ext fun x => ?_
  ext <;> simp
theorem fst_up (φ : N →ₗ[R] M) (y : PP L hc (Ex R N)) (hy : pm L hc (Ex.fst R R N) y = 0) :
    pm L hc (Ex.fst R S M) (pm L hc (up S φ) y) = 0 := by
  have : (Ex.fst R S M).comp (up S φ) = (Algebra.ofId R S).comp (Ex.fst R R N) := AlgHom.ext fun _ => rfl
  rw [pointsMap_pointsMap, this, ← pointsMap_pointsMap, hy, map_zero]
variable [IsLocalRing R] [Smooth gB]
theorem up_surj (φ : N →ₗ[R] M) (hφ : Function.Surjective φ) (x : PP L hc (Ex S M))
    (hx : pm L hc (Ex.fst R S M) x = 0) :
    ∃ y : PP L hc (Ex R N), pm L hc (Ex.fst R R N) y = 0 ∧ pm L hc (up S φ) y = x := by
  obtain ⟨C, _, _, j, e, _, _, he⟩ := ex_chart L hc
  obtain ⟨h, rfl, hh⟩ := fac he x hx
  let h' : C →ₐ[R] Ex R M :=
    { toFun c := ⟨e c, (h c).m⟩
      map_one' := by ext <;> simp
      map_zero' := by ext <;> simp
      map_mul' x y := by ext <;> simp [hh]
      map_add' x y := by ext <;> simp
      commutes' r := by ext <;> simp }
  have hs : Function.Surjective (Ex.map R φ : Ex R N →ₐ[R] Ex R M) := fun z => by
    obtain ⟨n, hn⟩ := hφ z.m
    exact ⟨⟨z.a, n⟩, by ext <;> simp [hn]⟩
  have hn : IsNilpotent (RingHom.ker (Ex.map R φ : Ex R N →ₐ[R] Ex R M).toRingHom) := ⟨2, by
    have : RingHom.ker (Ex.map R φ : Ex R N →ₐ[R] Ex R M).toRingHom ≤ Ex.J R N := fun z hz => by
      simpa [Ex.mem_J] using congrArg Ex.a hz
    rw [sq]; exact eq_bot_iff.2 ((Ideal.mul_mono this this).trans Ex.J_sq.le)⟩
  let g := Algebra.FormallySmooth.liftOfSurjective h' _ hs hn
  have hg : ∀ c, Ex.map R φ (g c) = h' c := Algebra.FormallySmooth.liftOfSurjective_apply h' _ hs hn
  have g1 : ∀ c, (g c).a = e c := fun c => (Ex.map_a φ _).symm.trans (congrArg Ex.a (hg c))
  have g2 : ∀ c, φ (g c).m = (h c).m := fun c => (Ex.map_m φ _).symm.trans (congrArg Ex.m (hg c))
  refine ⟨pm L hc g j, ?_, ?_⟩
  · rw [pointsMap_pointsMap, ← he]; congr 2; exact AlgHom.ext g1
  · rw [pointsMap_pointsMap]; congr 2; ext <;> simp [g1, g2, hh]
theorem up_inj (φ : N →ₗ[R] M) (hφ : Function.Injective φ) (y : PP L hc (Ex R N))
    (hy : pm L hc (Ex.fst R R N) y = 0) (h0 : pm L hc (up S φ) y = 0) : y = 0 := by
  obtain ⟨C, _, _, j, e, _, _, he⟩ := ex_chart L hc
  obtain ⟨h, rfl, hh⟩ := fac he y hy
  have h1 : ∀ (T : Type) [CommRing T] [Algebra R T], pm L hc ((Algebra.ofId R T).comp e) j = 0 := fun T _ _ => by
    rw [← pointsMap_pointsMap, he, map_zero]
  rw [pointsMap_pointsMap, ← h1] at h0
  have h2 := DFunLike.congr_fun (inj_alg j _ _ h0)
  rw [← h1]; congr 2
  ext c
  · simp [hh]
  · apply hφ; simpa using congrArg Ex.m (h2 c)
end Crystallinity.NeronModelTangent
end
end
section
noncomputable section
namespace Crystallinity.TorsionNonDivisibility
section top
variable {W : Type} [Ring W]

def HasPowerTimesCongruenceForm (R : Subring W) (A E : W) (C : ℕ) (y : W) : Prop :=
  ∃ h ∈ R, ∃ r ∈ R, y * h = A ^ C * (E + A * r)

theorem HasPowerTimesCongruenceForm.succ {R : Subring W} {A E y : W} {C : ℕ} (hA : A ∈ R) (hc : ∀ x, A * x = x * A)
    (h : HasPowerTimesCongruenceForm R A E C y) : HasPowerTimesCongruenceForm R A E (C + 1) y := by
  obtain ⟨g, hg, r, hr, e⟩ := h
  refine ⟨A * g, mul_mem hA hg, r, hr, ?_⟩
  rw [hc g, ← mul_assoc, e, ← hc, pow_succ', mul_assoc]

theorem HasPowerTimesCongruenceForm.mono {R : Subring W} {A E y : W} {C D : ℕ} (hA : A ∈ R) (hc : ∀ x, A * x = x * A)
    (h : HasPowerTimesCongruenceForm R A E C y) (hD : C ≤ D) : HasPowerTimesCongruenceForm R A E D y := by
  induction D, hD using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact ih.succ hA hc

theorem unif [TopologicalSpace W] [IsTopologicalRing W] {R : Subring W} (ho : IsOpen (R : Set W))
    (hk : IsCompact (R : Set W)) {A A' E : W} (hA : A ∈ R) (hc : ∀ x, A * x = x * A)
    (hAA : A * A' = 1) {G : Set W} (hG : IsOpen G)
    (h : ∀ y ∈ R, y ∈ G ∨ ∃ C, HasPowerTimesCongruenceForm R A E C y) : ∃ C, ∀ y ∈ R, y ∈ G ∨ HasPowerTimesCongruenceForm R A E C y := by
  have hpow : ∀ n : ℕ, A ^ n * A' ^ n = 1 := fun n => by
    rw [← (show Commute A A' from hc A').mul_pow, hAA, one_pow]
  let U : ℕ → Set W := fun n => G ∪ {y | y ∈ R ∧ HasPowerTimesCongruenceForm R A E n y}
  have hU : ∀ n, IsOpen (U n) := fun n => by
    refine isOpen_iff_mem_nhds.2 fun y hy => ?_
    rcases hy with hy | ⟨hyR, g, hg, r, hr, e⟩
    · exact Filter.mem_of_superset (hG.mem_nhds hy) fun _ h => Or.inl h
    · have hT : IsOpen ((fun y' => A' ^ (n + 1) * (y' - y)) ⁻¹' (R : Set W)) :=
        ho.preimage (by fun_prop)
      refine Filter.mem_of_superset (hT.mem_nhds (by simp [zero_mem])) fun y' ht => Or.inr ?_
      have ht' : A' ^ (n + 1) * (y' - y) ∈ R := ht
      set t := A' ^ (n + 1) * (y' - y) with htd
      have e1 : y' = y + A ^ (n + 1) * t := by
        rw [htd, ← mul_assoc, hpow]; simp
      refine ⟨e1 ▸ add_mem hyR (mul_mem (pow_mem hA _) ht'), g, hg, r + t * g,
        add_mem hr (mul_mem ht' hg), ?_⟩
      rw [e1, add_mul, e, mul_add A, mul_add (A ^ n), pow_succ]
      simp only [mul_add, mul_assoc, add_assoc]
  obtain ⟨t, ht⟩ := hk.elim_finite_subcover U hU fun y hy => by
    rcases h y hy with h1 | ⟨C, h2⟩
    · exact Set.mem_iUnion.2 ⟨0, Or.inl h1⟩
    · exact Set.mem_iUnion.2 ⟨C, Or.inr ⟨hy, h2⟩⟩
  refine ⟨t.sup id, fun y hy => ?_⟩
  obtain ⟨i, hi, h1⟩ := Set.mem_iUnion₂.1 (ht hy)
  rcases h1 with h1 | ⟨-, h2⟩
  · exact Or.inl h1
  · exact Or.inr (h2.mono hA hc (Finset.le_sup (f := id) hi))

theorem fin_alg {R : Subring W} {A P E y h r t₀ r₀ : W} (C J : ℕ) (hA : A ∈ R)
    (hc : ∀ x, A * x = x * A) (hcP : ∀ x, P * x = x * P) (hh : h ∈ R) (hr : r ∈ R) (ht : t₀ ∈ R) (hr₀ : r₀ ∈ R)
    (e : y * h = A ^ C * (E + A * r)) (hE : 1 - E = A ^ J * t₀ + P ^ J * r₀) :
    ∃ h' ∈ R, ∃ t ∈ R, ∃ r' ∈ R, y * h' = A ^ C + A ^ J * t + P ^ J * r' := by
  have cA : ∀ (n : ℕ) (x : W), Commute (A ^ n) x := fun n x => Commute.pow_left (hc x) n
  have cP : ∀ (n : ℕ) (x : W), Commute (P ^ n) x := fun n x => Commute.pow_left (hcP x) n
  set v : W := -(A * r) with hv
  set u : W := ∑ i ∈ Finset.range J, v ^ i with hu
  have hvR : v ∈ R := neg_mem (mul_mem hA hr)
  have huR : u ∈ R := sum_mem fun i _ => pow_mem hvR i
  have h1 : (1 - v) * u = 1 - v ^ J := mul_neg_geom_sum v J
  have h2 : v ^ J = A ^ J * (-r) ^ J := by
    rw [hv, ← mul_neg, (show Commute A (-r) from hc _).mul_pow]
  have hE' : E = 1 - (A ^ J * t₀ + P ^ J * r₀) := by rw [← hE]; abel
  refine ⟨h * u, mul_mem hh huR, -(A ^ C * (-r) ^ J) - A ^ C * t₀ * u,
    sub_mem (neg_mem (mul_mem (pow_mem hA _) (pow_mem (neg_mem hr) _)))
      (mul_mem (mul_mem (pow_mem hA _) ht) huR), -(A ^ C * r₀ * u),
    neg_mem (mul_mem (mul_mem (pow_mem hA _) hr₀) huR), ?_⟩
  have h3 : E + A * r = (1 - v) - (A ^ J * t₀ + P ^ J * r₀) := by rw [hE', hv]; abel
  rw [← mul_assoc, e, h3, mul_assoc, sub_mul, h1, h2, mul_sub, mul_sub, mul_one, add_mul, mul_add]
  have a1 : A ^ C * (A ^ J * (-r) ^ J) = A ^ J * (A ^ C * (-r) ^ J) := (cA C _).left_comm _
  have a2 : A ^ C * (A ^ J * t₀ * u) = A ^ J * (A ^ C * t₀ * u) := by
    rw [mul_assoc (A ^ J), (cA C _).left_comm, mul_assoc]
  have a3 : A ^ C * (P ^ J * r₀ * u) = P ^ J * (A ^ C * r₀ * u) := by
    rw [mul_assoc (P ^ J), ((cP J _).symm).left_comm, mul_assoc]
  rw [a1, a2, a3]
  noncomm_ring
end top
end Crystallinity.TorsionNonDivisibility
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace Crystallinity.TorsionNonDivisibility
open UnitaryShimuraModels UnitarySimilitudeShimura UnitaryShimuraModels.PELDatumExistence UnitaryShimuraModels.PELDatumLattice UnitaryShimuraModels.PELDivisionPlaceModule
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k} {φ₀ : Qb →+* ℂ} {D : Dat k}

def LatticeRightOrder (b : Br (B := B) D C E₀ φ₀) : Subring (Ad k ⊗[k] B) where
  carrier := {y | ∀ x ∈ DatumAdelicLattice b, x * y ∈ DatumAdelicLattice b}
  one_mem' x hx := by simpa using hx
  mul_mem' {a c} ha hc x hx := by rw [← mul_assoc]; exact hc _ (ha _ hx)
  zero_mem' x _ := by rw [mul_zero]; exact zero_mem _
  add_mem' {a c} ha hc x hx := by rw [mul_add]; exact add_mem (ha _ hx) (hc _ hx)
  neg_mem' {a} ha x hx := by rw [mul_neg]; exact neg_mem (ha _ hx)

def io (b : Br (B := B) D C E₀ φ₀) (o : D.O) : Ad k ⊗[k] B := 1 ⊗ₜ[k] (b.eO o).unop

def ab (c : D.Z) : Ad k := algebraMap k (Ad k) ((D.τ c : 𝓞 k) : k)


variable (b : Br (B := B) D C E₀ φ₀)

theorem compactOpen_latticeRightOrder : IsCompactOpenSubgroup₃ (LatticeRightOrder b).toAddSubgroup := by
  obtain ⟨M, hM, h1⟩ := (algebraDatum_adelicLattice_aux b).exists_nsmul_mul_mem
  obtain ⟨M', hM', h2⟩ := (algebraDatum_adelicLattice_aux b).den 1
  refine (algebraDatum_adelicLattice_aux b).of_cmp (M := M * M') (by positivity) (fun y hy => ?_) (fun y hy => ?_)
  · change _ ∈ LatticeRightOrder b
    rw [mul_comm, mul_smul]
    refine nsmul_mem (fun x hx => ?_) _
    rw [mul_smul_comm]; exact h1 x hx y hy
  · rw [mul_smul]
    refine nsmul_mem ?_ _
    have := hy _ h2
    rwa [smul_mul_assoc, one_mul] at this

theorem scal_mem {z : Ad k} (hz : z ∈ LatticeStabilisingAdeles b) : (algebraMap (Ad k) (Ad k ⊗[k] B)) z ∈ LatticeRightOrder b := fun x hx => by
  rw [← Algebra.commutes, ← Algebra.smul_def]; exact hz x hx

theorem orderEmbed_mem_latticeRightOrder (o : D.O) : io b o ∈ LatticeRightOrder b := fun _ hx => datumAdelicLattice_mul_eO_mem b o hx
theorem orderEmbed_mul_rev (o o' : D.O) : io b (o * o') = io b o' * io b o := by
  simp [io, map_mul, MulOpposite.unop_mul, Algebra.TensorProduct.tmul_mul_tmul]
theorem orderEmbed_sub (o o' : D.O) : io b (o - o') = io b o - io b o' := by
  simp [io, map_sub, TensorProduct.tmul_sub]
theorem orderEmbed_one : io b 1 = 1 := by simp [io, Algebra.TensorProduct.one_def]
theorem orderEmbed_pow (o : D.O) (n : ℕ) : io b (o ^ n) = io b o ^ n := by
  induction n with
  | zero => simp [orderEmbed_one]
  | succ n ih => rw [pow_succ', orderEmbed_mul_rev, ih, pow_succ]
theorem io_coe_Z_eq_algebraMap_ab (z : D.Z) : io b (z : D.O) = (algebraMap (Ad k) (Ad k ⊗[k] B)) (ab z) := by
  have := mul_alg (B := B) ((D.τ z : 𝓞 k) : k) 1
  rw [one_mul] at this
  rw [io, b.orderEmbedding_center, this, ab, Algebra.smul_def, mul_one]
theorem io_coe_Z_mul_comm (z : D.Z) (x : Ad k ⊗[k] B) : io b (z : D.O) * x = x * io b (z : D.O) := by
  rw [io_coe_Z_eq_algebraMap_ab]; exact Algebra.commutes _ _

theorem div_n (hS : Sat b) {n : ℕ} (hn : 0 < n) (x : D.O) {r} (hr : r ∈ LatticeRightOrder b) (e : io b x = n • r) :
    ∃ x', x = (n : D.O) * x' := by
  have h1 : (1 : Ad k) ⊗ₜ[k] (((n : k)⁻¹ • (b.eO x).unop : B)) = r := by
    rw [TensorProduct.tmul_smul]
    change (n : k)⁻¹ • io b x = r
    rw [e, inv_nsmul hn]
  obtain ⟨o, ho⟩ := exists_eO_of_stabilises_datumAdelicLattice b hS _ (fun y hy => by rw [h1]; exact hr y hy)
  refine ⟨o, b.integersEquivInjective ?_⟩
  apply MulOpposite.unop_injective
  have hn' : (n : k) ≠ 0 := by exact_mod_cast hn.ne'
  rw [map_mul, MulOpposite.unop_mul, ho, map_natCast, MulOpposite.unop_natCast, smul_mul_assoc,
    ← (Nat.cast_commute n _).eq, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul k, smul_smul,
    inv_mul_cancel₀ hn', one_smul]

theorem latticeRightOrder_approx (hS : Sat b) {y} (hy : y ∈ LatticeRightOrder b) {n : ℕ} (hn : 0 < n) :
    ∃ o z, z ∈ LatticeRightOrder b ∧ y = io b o + n • z := by
  obtain ⟨β, z, hz, e⟩ := (compactOpen_latticeRightOrder b).approx y hn
  have hz' : z ∈ LatticeRightOrder b := hz
  have hβ : (1 : Ad k) ⊗ₜ[k] β ∈ LatticeRightOrder b := by
    have : (1 : Ad k) ⊗ₜ[k] β = y - n • z := by rw [e]; abel
    rw [this]; exact sub_mem hy (nsmul_mem hz' n)
  obtain ⟨o, rfl⟩ := exists_eO_of_stabilises_datumAdelicLattice b hS β (fun x hx => hβ x hx)
  exact ⟨o, z, hz', e⟩

theorem comb (hS : Sat b) {p : ℕ} (hp : 0 < p) (c : D.Z) {K J : ℕ} {x : D.O} {t r} (ht : t ∈ LatticeRightOrder b) (hr : r ∈ LatticeRightOrder b)
    (e : io b x = io b (c : D.O) ^ K * t + (p : Ad k ⊗[k] B) ^ J * r) :
    ∃ b₁ b₂ : D.O, x = (c : D.O) ^ K * b₁ + (p : D.O) ^ J * b₂ := by
  have hpJ : 0 < p ^ J := by positivity
  obtain ⟨b₁, t', ht', rfl⟩ := latticeRightOrder_approx b hS ht hpJ
  have hcA : Commute (io b (c : D.O) ^ K) (io b b₁) := Commute.pow_left (io_coe_Z_mul_comm b c _) K
  have hcP : Commute (io b (c : D.O) ^ K) ((p : Ad k ⊗[k] B) ^ J) :=
    (Commute.pow_left (Nat.cast_commute p _) J).symm
  have hm : io b (c : D.O) ^ K * t' + r ∈ LatticeRightOrder b := add_mem (mul_mem (pow_mem (orderEmbed_mem_latticeRightOrder b _) _) ht') hr
  obtain ⟨b₂, e2⟩ := div_n b hS hpJ (x - (c : D.O) ^ K * b₁) hm (by
    rw [orderEmbed_sub, orderEmbed_mul_rev, orderEmbed_pow, e, nsmul_eq_mul, nsmul_eq_mul, mul_add, hcA.eq, Nat.cast_pow, ← mul_assoc _ _ t',
      hcP.eq, mul_add, mul_assoc]
    abel)
  refine ⟨b₁, b₂, ?_⟩
  rw [sub_eq_iff_eq_add'] at e2
  rw [e2, Nat.cast_pow]

structure Hy (b : Br (B := B) D C E₀ φ₀) (s : Pl k) (p : ℕ) (c : D.Z) (S w : Ad k) : Prop where
  prime : p.Prime
  hl : (p : 𝓞 k) ∈ s.asIdeal
  stab : Stab b s
  S_mem : S ∈ LatticeStabilisingAdeles b
  w_mem : w ∈ LatticeStabilisingAdeles b
  c_eq : ab c = (1 - singleTerm₂ s 1) + p * S
  ce : ab c * singleTerm₂ s 1 = p * w * singleTerm₂ s 1
  ne : ((D.τ c : 𝓞 k) : k) ≠ 0

variable {b} {s : Pl k} {p : ℕ} {c : D.Z} {S w : Ad k}

theorem dec (H : Hy b s p c S w) (n : ℕ) : ∃ t ∈ LatticeRightOrder b, ∃ r ∈ LatticeRightOrder b,
    1 - (algebraMap (Ad k) (Ad k ⊗[k] B)) (singleTerm₂ s (1 : Ew k s)) = io b (c : D.O) ^ n * t + (p : Ad k ⊗[k] B) ^ n * r := by
  set e := singleTerm₂ s (1 : Ew k s) with he
  have hee : e * e = e := e_idem s
  have heR : e ∈ LatticeStabilisingAdeles b := stab_R b H.stab (by simp)
  let S' : LatticeStabilisingAdeles b := ⟨S, H.S_mem⟩
  have co : IsCoprime (1 + (p : LatticeStabilisingAdeles b) * S') (p : LatticeStabilisingAdeles b) := ⟨1, -S', by ring⟩
  obtain ⟨P, Q, hPQ⟩ := co.pow (m := n) (n := n)
  have hPQ' : (P : Ad k) * (1 + (p : Ad k) * S) ^ n + (Q : Ad k) * (p : Ad k) ^ n = 1 := by
    have := congrArg (Subtype.val) hPQ
    simpa [S'] using this
  have h3 : (1 - e) * ab c = (1 - e) * (1 + p * S) := by
    rw [H.c_eq]; linear_combination (1 : Ad k) * hee
  have h4 := pow_idem h3 n
  have h5 : (1 - e) = (P * (1 - e)) * ab c ^ n + (Q * (1 - e)) * (p : Ad k) ^ n := by
    linear_combination (-(1 - e)) * hPQ' - P * h4
  have he' : (1 - e) ∈ LatticeStabilisingAdeles b := sub_mem (one_mem _) heR
  refine ⟨(algebraMap (Ad k) (Ad k ⊗[k] B)) (P * (1 - e)), scal_mem b (mul_mem P.2 he'), (algebraMap (Ad k) (Ad k ⊗[k] B)) (Q * (1 - e)), scal_mem b (mul_mem Q.2 he'), ?_⟩
  have : 1 - (algebraMap (Ad k) (Ad k ⊗[k] B)) e = (algebraMap (Ad k) (Ad k ⊗[k] B)) (ab c ^ n * (P * (1 - e)) + (p : Ad k) ^ n * (Q * (1 - e))) := by
    rw [← map_one (algebraMap (Ad k) (Ad k ⊗[k] B)), ← map_sub]; congr 1; linear_combination h5
  rw [this, io_coe_Z_eq_algebraMap_ab, map_add, map_mul, map_mul _ _ (Q * (1 - e)), map_pow, map_pow, map_natCast]

theorem pow_e (H : Hy b s p c S w) (x : Ad k ⊗[k] B) : ∃ m : ℕ, (algebraMap (Ad k) (Ad k ⊗[k] B)) (ab c ^ m * singleTerm₂ s (1 : Ew k s)) * x ∈ LatticeRightOrder b := by
  obtain ⟨N, hN, hx⟩ := (compactOpen_latticeRightOrder b).den x
  have hx' : N • x ∈ LatticeRightOrder b := hx
  obtain ⟨a, m, hm, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN.ne' p H.prime.ne_one
  refine ⟨a, ?_⟩
  have hv : Valued.v ((m : Ew k s)⁻¹) ≤ 1 := by
    rw [map_inv₀, nat_ne (not_mem H.prime H.hl hm)]; simp
  have hm0 : (m : Ew k s) ≠ 0 := fun e0 => by
    have := nat_ne (k := k) (u := s) (not_mem H.prime H.hl hm)
    rw [e0] at this; simp at this
  have hq := stab_R b H.stab hv
  have hq' : singleTerm₂ s ((m : Ew k s)⁻¹) * (m : Ad k) = singleTerm₂ s 1 := by
    rw [single_adele_mul]
    congr 1
    have hc : ((m : Ad k) s) = (m : Ew k s) := map_natCast (ev s) m
    rw [hc, inv_mul_cancel₀ hm0]
  have h1 : ∀ a : ℕ, ab c ^ a * singleTerm₂ s (1 : Ew k s) = w ^ a * (p : Ad k) ^ a * singleTerm₂ s 1 := fun a => by
    have hee : singleTerm₂ s (1 : Ew k s) * singleTerm₂ s 1 = singleTerm₂ s 1 := e_idem s
    induction a with
    | zero => simp
    | succ a ih => linear_combination ab c * ih + w ^ a * (p : Ad k) ^ a * H.ce
  have key : ab c ^ a * singleTerm₂ s (1 : Ew k s) = (w ^ a * singleTerm₂ s ((m : Ew k s)⁻¹)) * (N : Ad k) := by
    rw [h1, ← hq', e]
    push_cast
    ring
  rw [key, map_mul, map_natCast, mul_assoc, ← nsmul_eq_mul]
  exact mul_mem (scal_mem b (mul_mem (pow_mem H.w_mem a) hq)) hx'

end Crystallinity.TorsionNonDivisibility
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace Crystallinity.TorsionNonDivisibility
open UnitaryShimuraModels UnitarySimilitudeShimura UnitaryShimuraModels.PELDatumExistence UnitaryShimuraModels.PELDatumLattice UnitaryShimuraModels.PELDivisionPlaceModule
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k} {φ₀ : Qb →+* ℂ} {D : Dat k}
variable {b : Br (B := B) D C E₀ φ₀} {s : Pl k} {p : ℕ} {c : D.Z} {S w : Ad k}

theorem inv_pf (hS : Sat b) (hd : ∀ x : LocalAlgebraAt B s, x ≠ 0 → IsUnit x) (H : Hy b s p c S w) :
    ∃ C : ℕ, ∀ (J : ℕ) (o : D.O), (∃ b₁ b₂ : D.O, o = (c : D.O) * b₁ + (p : D.O) ^ J * b₂) ∨
      ∃ b' b₁ b₂ : D.O, b' * o = (c : D.O) ^ C + (c : D.O) ^ J * b₁ + (p : D.O) ^ J * b₂ := by
  set A := io b (c : D.O) with hAd
  set E : Ad k ⊗[k] B := (algebraMap (Ad k) (Ad k ⊗[k] B)) (singleTerm₂ s (1 : Ew k s)) with hEd
  set A' : Ad k ⊗[k] B := (algebraMap (Ad k) (Ad k ⊗[k] B)) (algebraMap k (Ad k) ((D.τ c : 𝓞 k) : k)⁻¹) with hA'd
  set P : Ad k ⊗[k] B := (p : Ad k ⊗[k] B) with hPd
  have hA : A ∈ LatticeRightOrder b := orderEmbed_mem_latticeRightOrder b _
  have hP : P ∈ LatticeRightOrder b := natCast_mem _ _
  have hc : ∀ x, A * x = x * A := io_coe_Z_mul_comm b c
  have hcP : ∀ x, P * x = x * P := fun x => (Nat.cast_commute p x).eq
  have hAA : A * A' = 1 := by
    rw [hAd, io_coe_Z_eq_algebraMap_ab, hA'd, ab, ← map_mul, ← map_mul, mul_inv_cancel₀ H.ne, map_one, map_one]
  have hp0 : 0 < p := H.prime.pos
  have hG : IsOpen {y : Ad k ⊗[k] B | A' * (E * y) ∈ LatticeRightOrder b} :=
    (compactOpen_latticeRightOrder b).opn.preimage (continuous_const.mul (continuous_const.mul continuous_id))
  have ptw : ∀ y ∈ LatticeRightOrder b, y ∈ {y : Ad k ⊗[k] B | A' * (E * y) ∈ LatticeRightOrder b} ∨ ∃ C, HasPowerTimesCongruenceForm (LatticeRightOrder b) A E C y := fun y hy => by
    by_cases hg : pr B s y = 0
    · left
      have h1 := singleAdelicAlgebra_eq s y
      rw [hg, map_zero, Algebra.smul_def] at h1
      change A' * (E * y) ∈ LatticeRightOrder b
      rw [← h1, mul_zero]
      exact zero_mem _
    · right
      obtain ⟨u, hu⟩ := hd _ hg
      have hgx : pr B s y * ((u⁻¹ : (LocalAlgebraAt B s)ˣ) : LocalAlgebraAt B s) = 1 := by rw [← hu]; simp
      obtain ⟨m, hm⟩ := pow_e H (singleAdelicAlgebra s ((u⁻¹ : (LocalAlgebraAt B s)ˣ) : LocalAlgebraAt B s))
      refine ⟨m, _, hm, 0, zero_mem _, ?_⟩
      have h1 : y * singleAdelicAlgebra s ((u⁻¹ : (LocalAlgebraAt B s)ˣ) : LocalAlgebraAt B s) = E := by
        have h2 := singleAdelicAlgebra_eq s (1 : Ad k ⊗[k] B)
        rw [map_one, Algebra.smul_def, mul_one] at h2
        rw [mul_singleAdelicAlgebra, hgx, h2]
      have h2 : E * E = E := by rw [hEd, ← map_mul, e_idem]
      rw [← mul_assoc, ← Algebra.commutes, mul_assoc, h1, mul_zero, add_zero, map_mul, mul_assoc, ← hEd, h2,
        hAd, io_coe_Z_eq_algebraMap_ab, map_pow]
  obtain ⟨C₀, hC⟩ := unif (R := LatticeRightOrder b) (compactOpen_latticeRightOrder b).opn (compactOpen_latticeRightOrder b).cpt hA hc hAA hG ptw
  refine ⟨C₀, fun J o => ?_⟩
  have hy := orderEmbed_mem_latticeRightOrder b o
  have hpJ : 0 < p ^ J := by positivity
  rcases hC _ hy with hGo | ⟨h, hh, r, hr, e⟩
  · left
    obtain ⟨t₀, ht₀, r₀, hr₀, e1⟩ := dec H (J + 1)
    have hz : A' * (E * io b o) ∈ LatticeRightOrder b := hGo
    have e2 : E * io b o = A * (A' * (E * io b o)) := by rw [← mul_assoc, hAA, one_mul]
    obtain ⟨b₁, b₂, e3⟩ := comb b hS hp0 c (K := 1) (J := J) (x := o)
      (t := A' * (E * io b o) + A ^ J * t₀ * io b o) (r := P * r₀ * io b o)
      (add_mem hz (mul_mem (mul_mem (pow_mem hA _) ht₀) hy)) (mul_mem (mul_mem hP hr₀) hy) (by
        have e4 : io b o = E * io b o + (1 - E) * io b o := by noncomm_ring
        rw [← hAd, ← hPd, pow_one]
        conv_lhs => rw [e4, e2, e1]
        rw [← hAd, ← hPd, pow_succ' A, pow_succ P]
        simp only [mul_add, add_mul, mul_assoc, add_assoc])
    exact ⟨b₁, b₂, by rw [e3, pow_one]⟩
  · right
    obtain ⟨t₀, ht₀, r₀, hr₀, e1⟩ := dec H J
    obtain ⟨h', hh', t, ht, r', hr', e2⟩ := fin_alg C₀ J hA hc hcP hh hr ht₀ hr₀ e e1
    obtain ⟨b', h'', hh'', e3⟩ := latticeRightOrder_approx b hS hh' hpJ
    obtain ⟨b₁, b₂, e4⟩ := comb b hS hp0 c (K := J) (J := J) (x := b' * o - (c : D.O) ^ C₀)
      (t := t) (r := r' - io b o * h'') ht (sub_mem hr' (mul_mem hy hh'')) (by
        have e5 : io b o * io b b' = A ^ C₀ + A ^ J * t + P ^ J * (r' - io b o * h'') := by
          have h3 := e2
          rw [e3, mul_add, nsmul_eq_mul, Nat.cast_pow, ← hPd, ← mul_assoc (io b o), ← (Commute.pow_left (hcP _) J).eq,
            mul_assoc] at h3
          rw [mul_sub, ← sub_eq_zero]
          rw [← sub_eq_zero] at h3
          rw [← h3]
          abel
        rw [orderEmbed_sub, orderEmbed_mul_rev, orderEmbed_pow, e5, ← hAd, ← hPd]
        abel)
    refine ⟨b', b₁, b₂, ?_⟩
    rw [sub_eq_iff_eq_add'] at e4
    rw [e4, add_assoc]

end Crystallinity.TorsionNonDivisibility
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField IsDedekindDomain IsLocalRing
noncomputable section
namespace Crystallinity
open UnitaryShimuraModels UnitaryShimuraModels.AbS
def Tan {R κ : Type} [CommRing R] [Field κ] {G : SmallScheme₄} {f : G ⟶ Sp R} (L : RelativeGroupLaw R f) (ρ : R →+* κ)
    (x : Sp (DualNumber κ) ⟶ G) : Prop :=
  x ≫ f = spm ((algebraMap κ (DualNumber κ)).comp ρ) ∧
    spm (TrivSqZeroExt.fstHom κ κ κ).toRingHom ≫ x = (L.one (spm ρ)).1
def IsTangentSurjective {R κ : Type} [CommRing R] [Field κ] {G G' : SmallScheme₄} {f : G ⟶ Sp R} {f' : G' ⟶ Sp R} (L : RelativeGroupLaw R f)
    (L' : RelativeGroupLaw R f') (ρ : R →+* κ) (a : G ⟶ G') : Prop :=
  ∀ x, Tan L' ρ x → ∃ y, Tan L ρ y ∧ y ≫ a = x
structure IsDivisionOrderCompletion {k : Type} [Field k] [NumberField k] (D : Dat k) (p : ℕ) (c : D.Z) : Prop where
  ne : c ≠ 0
  dvd : (p : ℤ) ∣ Algebra.norm ℤ c
  inv : ∃ C : ℕ, ∀ (J : ℕ) (b : D.O), (∃ b₁ b₂ : D.O, b = (c : D.O) * b₁ + (p : D.O) ^ J * b₂) ∨
    ∃ b' b₁ b₂ : D.O, b' * b = (c : D.O) ^ C + (c : D.O) ^ J * b₁ + (p : D.O) ^ J * b₂
def EtKer : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (a : ℕ) (X : AbS κ a) (β : End X),
  IsTangentSurjective X.L X.L (RingHom.id κ) (Hom.m (End.h β)) →
  Finite {x : X.Pt (𝟙 (Sp κ)) // Hom.app (End.h β) _ x = 0} ∧
    Nat.card {x : X.Pt (𝟙 (Sp κ)) // Hom.app (End.h β) _ x = 0} = X.L.endDegree (End.h β).1
def TanLift : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (G N A : SmallScheme₄) (f : G ⟶ Sp κ) (i : N ⟶ G) (fA : A ⟶ Sp κ)
  (L : RelativeGroupLaw κ f) (LN : RelativeGroupLaw κ (i ≫ f)) (LA : RelativeGroupLaw κ fA) (q : SchemeHomOver f fA)
  (g h a : ℕ) [IsSeparated f] [QuasiCompact f] [SmoothOfRelativeDimension g f] [SmoothOfRelativeDimension h (i ≫ f)]
  [SmoothOfRelativeDimension a fA] [IsClosedImmersion i] [Surjective q.1] [Flat q.1] [QuasiCompact q.1],
  L.IsCommutative → AbelianSchemePropertyBundle κ fA → g = h + a →
  (∀ {T : SmallScheme₄} (t : T ⟶ Sp κ) (x y : SchemeHomOver t f), NeronModelInfra.schemeHomOverComp (L.mul t x y) q =
    LA.mul t (NeronModelInfra.schemeHomOverComp x q) (NeronModelInfra.schemeHomOverComp y q)) →
  (∀ {T : SmallScheme₄} (t : T ⟶ Sp κ) (x : SchemeHomOver t f), NeronModelInfra.schemeHomOverComp x q = LA.one t ↔
    ∃ y : SchemeHomOver t (i ≫ f), NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) = x) →
  IsTangentSurjective L LA (RingHom.id κ) q.1
def Cnt : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (p : ℕ) (c : D.Z) (M : Type) [AddCommGroup M]
  [Module D.O M] (a : ℕ), p.Prime → IsDivisionOrderCompletion D p c → 0 < a → (∀ x : M, ∃ y, (c : D.O) • y = x) →
  (∀ n : ℕ, Finite {x : M // (c : D.O) ^ n • x = 0} ∧
    Nat.card {x : M // (c : D.O) ^ n • x = 0} ^ Module.finrank ℤ D.Z = (Algebra.norm ℤ (c ^ n)).natAbs ^ (2 * a)) →
  D.g ≤ a
def SPp : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (p : ℕ) (c : D.Z) (κ : Type) [Field κ]
  [IsAlgClosed κ] (G : SmallScheme₄) (f : G ⟶ Sp κ) [IsSeparated f] [QuasiCompact f] [ConnectedSpace G]
  [SmoothOfRelativeDimension D.g f] (L : RelativeGroupLaw κ f) (hc : L.IsCommutative) (act : D.O → SchemeHomOver f f)
  (m : ℕ) (x : GoodReductionCriterion₂.AdditivePoints L hc (𝟙 _)), p.Prime → IsDivisionOrderCompletion D p c → GoodReductionCriterion₂.Ac L act → IsTangentSurjective L L (RingHom.id κ) (act c).1 →
  (m : κ) ≠ 0 → x ≠ 0 → m • x = 0 → IsProper f
def Kol : Prop := ∀ (M Γ : Type) [AddCommGroup M] [Group Γ] [DistribMulAction Γ M] (l d : ℕ) (H : Subgroup Γ), l.Prime → 0 < d →
  (∀ n : ℕ, Nat.card (Submodule.torsionBy ℤ M ((l ^ n : ℕ) : ℤ)) = (l ^ n) ^ d) →
  (∀ τ ∈ H, ∃ N : ℕ, ∀ (n : ℕ) (x : M), l ^ n • x = 0 → (fun y => τ • y - y)^[N] x = 0) →
  {x : M | (∃ n : ℕ, l ^ n • x = 0) ∧ ∀ τ ∈ H, τ • x = x}.Infinite
def NeronEtaleOnSmoothModelOfKottwitzCondition : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (w : FinitePlace₂ k) (l : Loc D w) (c : D.Z) (R K κ : Type)
  [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] [Field κ]
  (ρ : R →+* κ) (s₀ : 𝓞 k →+* R) (X : AbS K D.g) (ι : D.O →+* End X) (B : SmallScheme₄) (gB : B ⟶ Sp R) [Smooth gB]
  [IsSeparated gB] [QuasiCompact gB] (LB : RelativeGroupLaw R gB) (q : X.A ⟶ B) (act : D.O → SchemeHomOver gB gB),
  LB.IsCommutative → IsPullback q X.f gB (spm (algebraMap R K)) → GoodReductionCriterion₂.IsAdditiveOnPoints LB X.L q → GoodReductionCriterion₂.Ac LB act →
  (∀ b, q ≫ (act b).1 = Hom.m (End.h (ι b)) ≫ q) → (∀ a ∈ maximalIdeal R, ρ a = 0) → l.LiesOverPlace₃ s₀ → l.EtC c →
  KottwitzCondition₂ D ((algebraMap R K).comp s₀) X ι → IsTangentSurjective LB LB ρ (act c).1
def GoodRedE : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (w : FinitePlace₂ k) (l : Loc D w) (c : D.Z) (O : Type)
  [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] [Finite (ResidueField O)]
  [IsAdicComplete (maximalIdeal O) O] (K Ω : Type) [Field K] [Algebra O K] [IsFractionRing O K] [Field Ω]
  [Algebra K Ω] [IsAlgClosure K Ω] (s₀ : 𝓞 k →+* O) (X : AbS K D.g) (ι : D.O →+* End X),
  IsDivisionOrderCompletion D l.p c → l.EtC c → l.LiesOverPlace₃ s₀ → KottwitzCondition₂ D ((algebraMap O K).comp s₀) X ι →
  ∃ (K' : IntermediateField K Ω) (_ : FiniteDimensional K K') (O' : Subring K')
    (_ : IsDiscreteValuationRing O') (_ : IsFractionRing O' K') (φ : O →+* O') (_ : IsLocalHom φ)
    (Y : AbS O' D.g) (X' : AbS K' D.g) (gX : X'.A ⟶ X.A) (gY : X'.A ⟶ Y.A),
    O'.subtype.comp φ = (algebraMap K K').comp (algebraMap O K) ∧ IsBC (algebraMap K K') X X' gX ∧
    IsBC O'.subtype Y X' gY
def ShProjE : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (w : FinitePlace₂ k) (l : Loc D w) (c : D.Z) (i : Lev D)
  (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] [Finite (ResidueField O)]
  (s₀ : 𝓞 k →+* O) (S : Sh i s₀), Function.Injective s₀ → i.Ok s₀ → IsDivisionOrderCompletion D l.p c → l.EtC c → l.LiesOverPlace₃ s₀ → IsProj S.f
section
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
def DivisionPlaceOverPrime : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B] (C : AdConj k) (S : Finset (Pl k)) (φ₀ : Qb →+* ℂ) (D : Dat k)
  (b : Br (B := B) D C E₀ φ₀) (w : Pl k) (l : Loc D w) (ψ : Spl B D.N w) (s : Pl k), UnitarySimilitudeShimura.Base k E₀ → 1 < D.N →
  Datum B D.N C S → PELDatumExistence.Sat b → (∀ u, conjPlace k u ≠ u → PELDatumExistence.Stab b u) → UnitarySimilitudeShimura.SplitE E₀ w → b.IsLoc l ψ → s ∈ S →
  (l.p : 𝓞 k) ∈ s.asIdeal → ∃ c : D.Z, IsDivisionOrderCompletion D l.p c ∧ l.EtC c
def ShVarE : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) [NeZero N] (C : AdConj k)
  (S : Finset (Pl k)), UnitarySimilitudeShimura.Base k E₀ → UnitarySimilitudeShimura.Unr k → Odd N → 1 < N → Datum B N C S → ∃ (I : UnitarySimilitudeShimura.Inf k B N) (T : UnitarySimilitudeShimura.Tower C I),
  (∀ (w : Pl k) (ψ : Spl B N w) (K₁ : Subgroup (UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)), UnitarySimilitudeShimura.SplitE E₀ w →
    IsOpen (K₁ : Set (UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)) → IsCompact (K₁ : Set (UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)) → UnitarySimilitudeShimura.GoodAt E₀ K₁ ψ →
    ∃ K ≤ K₁, T.sm K ∧ UnitarySimilitudeShimura.GoodAt E₀ K ψ ∧ Nonempty (UnitarySimilitudeShimura.Model T E₀ K ψ)) ∧
  ∀ K, T.sm K → (∃ R : Finset (Pl k), ∀ w ∉ R, ∀ ψ : Spl B N w, UnitarySimilitudeShimura.SplitE E₀ w → UnitarySimilitudeShimura.GoodAt E₀ K ψ →
      Nonempty (UnitarySimilitudeShimura.Model T E₀ K ψ)) ∧
    ∀ R : Finset (Pl k), ∃ w ∉ R, ∃ ψ : Spl B N w, UnitarySimilitudeShimura.SplitE E₀ w ∧ UnitarySimilitudeShimura.GoodAt E₀ K ψ ∧
      ∃ M : UnitarySimilitudeShimura.Model T E₀ K ψ, M.Aff
def GaloisRepAtSplitPlaces : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) (C : AdConj k) (S : Finset (Pl k))
  (π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → Fin 1 → ℂ)) (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ),
  UnitarySimilitudeShimura.Base k E₀ → UnitarySimilitudeShimura.Unr k → Odd N → 1 < N → Datum B N C S → Const (RationalPoints B C) (UnitarySimilitudeShimura.tr1 _) π → UnitarySimilitudeShimura.MultOne C (UnitarySimilitudeShimura.tr1 _) π →
  UnitarySimilitudeShimura.Gen C N (UnitarySimilitudeShimura.tr1 _) π →
  ∃ r : Rep N (Ol l), IsRep (Gal k) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r) ∧ UnitarySimilitudeShimura.IsConjugateSelfDual k r ∧
    ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w) (ψ : Spl B N w) (H : Polynomial ℂ), UnitarySimilitudeShimura.SplitE E₀ w → UnitarySimilitudeShimura.HasHeckePolynomialAt C (UnitarySimilitudeShimura.tr1 _) π ψ H →
      ((l : Zb) ∉ v.P → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r H) ∧ ((l : Zb) ∈ v.P → UnitarySimilitudeShimura.CrisBox (N - 1) k v.P r)
end
end Crystallinity
end
end
section
noncomputable section
namespace Crystallinity
open UnitaryShimuraModels
namespace KolchinFixedTorsion
variable {k : Type} [Field k] [NumberField k] (D : Dat k)

theorem centerOrder_moduleFinite : Module.Finite ℤ D.Z :=
  Module.Finite.of_injective ((Subring.center D.O).subtype.toAddMonoidHom.toIntLinearMap) Subtype.val_injective

theorem centerOrder_moduleFree : Module.Free ℤ D.Z := by
  haveI := centerOrder_moduleFinite D
  haveI : Module.IsTorsionFree ℤ D.Z :=
    Function.Injective.moduleIsTorsionFree (fun z : D.Z => (z : D.O)) Subtype.val_injective (fun r x => by simp)
  exact Module.free_of_finite_type_torsion_free'

theorem det_mulLeft_pow_eq_norm_pow (z : D.Z) : LinearMap.det (LinearMap.mulLeft ℤ (z : D.O)) ^ Module.finrank ℤ D.Z =
    Algebra.norm ℤ z ^ (2 * D.g) := by
  classical
  haveI := centerOrder_moduleFinite D
  haveI := centerOrder_moduleFree D
  let b := Module.Free.chooseBasis ℤ D.Z
  let bO := Module.Free.chooseBasis ℤ D.O
  let T : D.Z →ₗ[ℤ] Matrix _ _ ℤ := (LinearMap.toMatrix bO bO).toLinearMap ∘ₗ (LinearMap.mul ℤ D.O) ∘ₗ
    (Subring.center D.O).subtype.toAddMonoidHom.toIntLinearMap
  have eT : ∀ z, T z = ∑ i, b.repr z i • T (b i) := fun z => by
    conv_lhs => rw [← b.sum_repr z]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul T _ _
  obtain ⟨P, hP, hev⟩ := exists_poly (fun i => T (b i))
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ D.O) = 2 * D.g := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, D.rk]
  rw [hcard] at hP
  refine normPow_holds D.Z (fun z => LinearMap.det (LinearMap.mulLeft ℤ (z : D.O))) (2 * D.g) _ b P hP ?_ ?_ ?_ z
  · intro z
    rw [← hev (fun i => b.repr z i), ← eT z]
    show ((LinearMap.det (LinearMap.mulLeft ℤ (z : D.O)) : ℤ) : ℚ) = _
    rw [← LinearMap.det_toMatrix bO]
    rfl
  · simp
  · intro z z' _ _
    show LinearMap.det (LinearMap.mulLeft ℤ ((z : D.O) * (z' : D.O))) = _
    rw [LinearMap.mulLeft_mul, LinearMap.det_comp]

end KolchinFixedTorsion

theorem cnt : Cnt := by
  intro k _ _ D p c M _ _ a hp hD ha hdiv hcnt
  haveI := Fact.mk hp
  haveI := KolchinFixedTorsion.centerOrder_moduleFinite D
  haveI := KolchinFixedTorsion.centerOrder_moduleFree D
  have hc : ∀ b : D.O, (c : D.O) * b = b * (c : D.O) := fun b => (Subring.mem_center_iff.1 c.2 b).symm
  have hc0 : (c : D.O) ≠ 0 := fun h => hD.ne (Subtype.ext h)
  have hfin : ∀ n, Finite (KolchinFixedTorsion.PowerTorsionSubgroup M (c : D.O) n) := fun n => (hcnt n).1
  have hT : ∀ n, Nat.card (KolchinFixedTorsion.PowerTorsionSubgroup M (c : D.O) n) ^ Module.finrank ℤ D.Z =
      (Algebra.norm ℤ (c ^ n)).natAbs ^ (2 * a) := fun n => (hcnt n).2
  have hN0 : (Algebra.norm ℤ c).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (Algebra.norm_ne_zero_iff.2 hD.ne)
  have hpN : p ∣ (Algebra.norm ℤ c).natAbs := Int.natCast_dvd.1 hD.dvd
  have hp1 : p ∣ Nat.card (KolchinFixedTorsion.PowerTorsionSubgroup M (c : D.O) 1) := by
    have h1 := hT 1
    rw [pow_one] at h1
    exact hp.dvd_of_dvd_pow (h1 ▸ dvd_pow hpN (by omega))
  obtain ⟨y, -, hs, hz, hA, hk⟩ := KolchinFixedTorsion.seq (c : D.O) p hfin hdiv hp1
  obtain ⟨C, hinv⟩ := hD.inv
  have hdv := fun n => KolchinFixedTorsion.dvd_card (c : D.O) hc0 hc p C hinv y hs hz hA hk n
  have hdeg : (LinearMap.det (LinearMap.mulLeft ℤ (c : D.O))).natAbs ^ Module.finrank ℤ D.Z =
      (Algebra.norm ℤ c).natAbs ^ (2 * D.g) := by
    have := congrArg Int.natAbs (KolchinFixedTorsion.det_mulLeft_pow_eq_norm_pow D c)
    simpa [Int.natAbs_pow] using this
  generalize hw1 : padicValNat p (LinearMap.det (LinearMap.mulLeft ℤ (c : D.O))).natAbs = w at hdv
  have hw : Module.finrank ℤ D.Z * w = 2 * D.g * padicValNat p (Algebra.norm ℤ c).natAbs := by
    have := congrArg (padicValNat p) hdeg
    rwa [padicValNat.pow, padicValNat.pow, hw1] at this
  have hv : 0 < padicValNat p (Algebra.norm ℤ c).natAbs := one_le_padicValNat_of_dvd hN0 hpN
  have key : ∀ n, (n - C) * D.g ≤ a * n := by
    intro n
    have h1 := pow_dvd_pow_of_dvd (hdv n) (Module.finrank ℤ D.Z)
    rw [hT n, ← pow_mul, map_pow, Int.natAbs_pow] at h1
    have h2 := (padicValNat_dvd_iff_le (pow_ne_zero _ (pow_ne_zero _ hN0))).1 h1
    rw [padicValNat.pow, padicValNat.pow] at h2
    have h3 : (n - C) * D.g * (2 * padicValNat p (Algebra.norm ℤ c).natAbs) ≤
        a * n * (2 * padicValNat p (Algebra.norm ℤ c).natAbs) := by
      calc _ = (n - C) * (2 * D.g * padicValNat p (Algebra.norm ℤ c).natAbs) := by ring
        _ = (n - C) * w * Module.finrank ℤ D.Z := by rw [← hw]; ring
        _ ≤ _ := h2
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right h3 (by omega)
  by_contra hlt
  have hlt' : a + 1 ≤ D.g := by omega
  have h := key ((a + 1) * C + 1)
  have e : (a + 1) * C + 1 - C = a * C + 1 := by
    have : (a + 1) * C = a * C + C := by ring
    omega
  rw [e] at h
  have h2 : (a * C + 1) * (a + 1) ≤ (a * C + 1) * D.g := Nat.mul_le_mul_left _ hlt'
  nlinarith

theorem etaleIsogeny_auxiliary_statement : Kol := fun M Γ _ _ _ l d H hl hd hcard hN => KolchinFixedTorsion.kolchin_infinite_fixed_torsion_of_unipotent M Γ l d H hl hd hcard hN

end Crystallinity
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
noncomputable section
namespace Crystallinity
open UnitaryShimuraModels UnitaryShimuraModels.AbS

namespace TangentVectorsAtUnit
theorem specMap_id₄ (κ : Type) [Field κ] : spm (RingHom.id κ) = 𝟙 (Sp κ) := by
  show Spec.map (CommRingCat.ofHom (RingHom.id κ)) = _
  rw [CommRingCat.ofHom_id]
  exact Spec.map_id _

theorem one_val {κ : Type} [Field κ] {A : SmallScheme₄} {f : A ⟶ Sp κ} (G : RelativeGroupLaw κ f) {T : SmallScheme₄}
    (t : T ⟶ Sp κ) : (G.one t).1 = t ≫ (G.one (𝟙 (Sp κ))).1 :=
  (congrArg Subtype.val (G.one_natural (𝟙 _) t t (Category.comp_id t))).symm

theorem lfp_of {κ : Type} [Field κ] {G A : SmallScheme₄} (f : G ⟶ Sp κ) (q : G ⟶ A) (fA : A ⟶ Sp κ)
    (h : q ≫ fA = f) [LocallyOfFiniteType f] [LocallyOfFiniteType fA] : LocallyOfFinitePresentation q := by
  subst h
  haveI : LocallyOfFiniteType q := locallyOfFiniteType_of_comp q fA
  haveI : IsLocallyNoetherian A := LocallyOfFiniteType.isLocallyNoetherian fA
  refine ⟨fun {U} hU {V} hV e => ?_⟩
  haveI : IsNoetherianRing Γ(A, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  exact RingHom.FinitePresentation.of_finiteType.mp (q.finiteType_appLE hU hV e)
end TangentVectorsAtUnit

theorem etKer : EtKer := fun _ _ _ _ X β hT =>
  TangentVectorsAtUnit.card_ker_of_tan X β hT

theorem tanLift : TanLift := by
  intro κ _ _ G N A f i fA L LN LA q g h a _ _ _ _ _ _ _ _ _ _ _ _ hmul hker x hx
  haveI : Smooth f := SmoothOfRelativeDimension.smooth g f
  haveI : Smooth (i ≫ f) := SmoothOfRelativeDimension.smooth h (i ≫ f)
  haveI : Smooth fA := SmoothOfRelativeDimension.smooth a fA
  haveI := TangentVectorsAtUnit.lfp_of f q.1 fA q.2
  obtain ⟨hx1, hx2⟩ := hx
  rw [TangentVectorsAtUnit.specMap_id₄] at hx2
  let e := (LA.one (𝟙 (Sp κ))).1
  let pG := (L.one (𝟙 (Sp κ))).1
  have he : e ≫ fA = 𝟙 _ := (LA.one (𝟙 (Sp κ))).2
  have hone : schemeHomOverComp (L.one (𝟙 (Sp κ))) q = LA.one (𝟙 (Sp κ)) := by
    letI := LA.pointGroup (𝟙 (Sp κ))
    have h1 := hmul (𝟙 (Sp κ)) (L.one _) (L.one _)
    rw [L.one_mul] at h1
    exact mul_right_cancel (b := schemeHomOverComp (L.one (𝟙 (Sp κ))) q) (h1.symm.trans (LA.one_mul _ _).symm)
  have hpq : pG ≫ q.1 = e := congrArg Subtype.val hone
  have hover : ∀ {T : SmallScheme₄} (u : T ⟶ G) (b : T ⟶ Sp κ), u ≫ q.1 = b ≫ e → u ≫ f = b := by
    intro T u b hub
    calc u ≫ f = u ≫ q.1 ≫ fA := by rw [q.2]
      _ = (u ≫ q.1) ≫ fA := (Category.assoc _ _ _).symm
      _ = (b ≫ e) ≫ fA := by rw [hub]
      _ = b := by rw [Category.assoc, he, Category.comp_id]
  have hlift : ∀ {T : SmallScheme₄} (u : T ⟶ G) (b : T ⟶ Sp κ), u ≫ q.1 = b ≫ e → ∃ c : T ⟶ N, c ≫ i = u := by
    intro T u b hub
    have hub' : u ≫ q.1 = (u ≫ f) ≫ e := by rw [hover u b hub]; exact hub
    obtain ⟨y, hy⟩ := (hker (u ≫ f) ⟨u, rfl⟩).1 (Subtype.ext (by
      rw [TangentVectorsAtUnit.one_val]; exact hub'))
    exact ⟨y.1, congrArg Subtype.val hy⟩
  have hw : i ≫ q.1 = (i ≫ f) ≫ e := by
    have h1 := (hker (i ≫ f) ⟨i, rfl⟩).2 ⟨⟨𝟙 N, Category.id_comp _⟩, Subtype.ext (Category.id_comp _)⟩
    exact (congrArg Subtype.val h1).trans (TangentVectorsAtUnit.one_val LA _)
  have pb : IsPullback i (i ≫ f) q.1 e := ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => (hlift s.fst s.snd s.condition).choose)
    (fun s => (hlift s.fst s.snd s.condition).choose_spec)
    (fun s => by
      have h1 := (hlift s.fst s.snd s.condition).choose_spec
      rw [← Category.assoc, h1]
      exact hover _ _ s.condition)
    (fun s l h1 _ => by
      rw [← cancel_mono i, h1, (hlift s.fst s.snd s.condition).choose_spec])⟩⟩
  let y0 : Sp κ := ⟨⊥, Ideal.isPrime_bot⟩
  have hpt : q.1 (pG y0) = e y0 := by
    rw [← Scheme.Hom.comp_apply, hpq]
  obtain ⟨y, h1, h2⟩ := TangentVectorsAtUnit.lift_tan q.1 pG x (hx2.trans hpq.symm) y0
    (TangentVectorsAtUnit.stalk_fs q.1 i (i ≫ f) e fA he pb (pG y0) y0 hpt)
  refine ⟨y, ⟨?_, ?_⟩, h1⟩
  · rw [← hx1, ← h1, Category.assoc, q.2]
  · rw [TangentVectorsAtUnit.specMap_id₄]; exact h2
end Crystallinity
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField IsDedekindDomain IsLocalRing
open scoped TensorProduct
noncomputable section
namespace Crystallinity.NeronModelTangent
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.Lie UnitaryShimuraModels.GoodReductionCriterion₂
variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {B : SmallScheme₄} {gB : B ⟶ Sp R} {L : RelativeGroupLaw R gB}
  {hc : L.IsCommutative} {O : Type} [Ring O] {act : O → SchemeHomOver gB gB} (ha : Ac L act) {g : ℕ} {X : AbS K g}
  {ι : O →+* End X} {q : X.A ⟶ B} (p : IsPullback q X.f gB (spm (algebraMap R K))) (hq : IsAdditiveOnPoints L X.L q)
  (hl : ∀ b, q ≫ (act b).1 = Hom.m (End.h (ι b)) ≫ q) {d : X.Lie} {Dv : O →+* Module.End K d.V}
  (hD : ∀ b, Lie.IsDifferentialOf d d (End.h (ι b)) (Dv b))
include p hq hl hD
theorem gen {M : Type} [AddCommGroup M] [Module K M] (b c : O) (δ γ : K)
    (h : ∀ v, Dv b (Dv c v - γ • v) = δ • (Dv c v - γ • v)) (x : PP L hc (Ex K M))
    (hx : pm L hc (Ex.fst R K M) x = 0) : Fr ha b c (sc R M δ) (sc R M γ) x = 0 := by
  let β : ∀ (T : Type) [CommRing T] [Algebra R T] [Algebra K T] [IsScalarTower R K T], X.P T →+ PP L hc T :=
    fun T _ _ _ _ => IsAdditiveOnPoints.hom hc X.comm hq p.w _ _ (specMap_algebraMap_tower₃ T)
  have hβ : ∀ (T : Type) [CommRing T] [Algebra R T] [Algebra K T] [IsScalarTower R K T] (y : X.P T),
    (β T y).1 = y.1 ≫ q := fun _ _ _ _ _ _ => rfl
  let y : X.P (Ex K M) := ⟨p.lift x.1 (spm (algebraMap K _)) (x.2.trans (specMap_algebraMap_tower₃ _).symm), p.lift_snd _ _ _⟩
  have hy : β _ y = x := Subtype.ext (p.lift_fst _ _ _)
  have h0 : P.map X (Ex.fst K K M) y = 0 := by
    refine Subtype.ext (p.hom_ext ?_ ((P.map X (Ex.fst K K M) y).2.trans (0 : X.P K).2.symm))
    rw [← hβ K 0, map_zero, ← hx, ← hy, pointsMap_val, hβ, map_val, Category.assoc]; rfl
  obtain ⟨t, ht⟩ := (d.range _ _ Ex.J_sq y).2 ((map_J_iff y).2 h0)
  let σ := (β _).comp (d.τ (Ex K M) (Ex.J K M) Ex.J_sq)
  have h1 : ∀ b a v, ap hc ha b _ (σ (a ⊗ₜ v)) = σ (a ⊗ₜ Dv b v) := fun b a v => by
    apply Subtype.ext
    change (_ ≫ q) ≫ _ = _ ≫ q
    rw [← hD b, Hom.app_val, Category.assoc, Category.assoc, hl]
  have h2 : ∀ (s : K) a v, pm L hc (sc R M s) (σ (a ⊗ₜ v)) = σ (a ⊗ₜ (s • v)) := fun s a v => by
    apply Subtype.ext
    change _ ≫ _ ≫ q = _ ≫ q
    rw [← TensorProduct.smul_tmul, ← d.nat _ _ (sc K M s) _ _ Ex.J_sq Ex.J_sq a (s • a) v (by
      have : a.1.a = 0 := a.2
      ext <;> simp [this]), map_val, Category.assoc]
    rfl
  rw [← hy, ← ht]
  change Fr ha b c _ _ (σ t) = 0
  clear ht
  induction t using TensorProduct.induction_on with
  | zero => simp [Fr]
  | add x y hx hy =>
    simp only [Fr, map_add, map_sub] at *
    rw [← add_zero 0]; conv_rhs => rw [← hx]; enter [2]; rw [hx, ← hy]
    abel
  | tmul a v => rw [Fr, h1, h2, ← map_sub, ← TensorProduct.tmul_sub, h1, h2, h, sub_self]
theorem spec [IsLocalRing R] [Smooth gB] (hi : Function.Injective (algebraMap R K)) {κ : Type} [Field κ]
    [Algebra R κ] (b c : O) (δ γ : R) (hδ : algebraMap R κ δ = 0)
    (h : ∀ v, Dv b (Dv c v - algebraMap R K γ • v) = algebraMap R K δ • (Dv c v - algebraMap R K γ • v))
    (x : PP L hc (Ex κ κ)) (hx : pm L hc (Ex.fst R κ κ) x = 0) :
    ap hc ha b _ (ap hc ha c _ x - pm L hc (sc R κ (algebraMap R κ γ)) x) = 0 := by
  obtain ⟨y, hy, rfl⟩ := up_surj (Finsupp.linearCombination R (id : κ → κ))
    (Finsupp.linearCombination_id_surjective R κ) x hx
  let ψ : (κ →₀ R) →ₗ[R] (κ →₀ K) := Finsupp.mapRange.linearMap (Algebra.linearMap R K)
  have hψ : Function.Injective ψ := Finsupp.mapRange_injective _ (map_zero _) hi
  have h1 : Fr ha b c (sc R _ δ) (sc R _ γ) y = 0 := by
    refine up_inj (S := K) ψ hψ _ ?_ ?_
    · simp only [Fr, map_sub, pm_ap_eq_ap_pm, fst_sc, hy, map_zero, sub_zero]
    · rw [pm_Fr_eq_Fr_pm ha b c _ (up_sc ψ δ) (up_sc ψ γ)]
      exact gen ha p hq hl hD b c _ _ h _ (fst_up ψ y hy)
  have h2 := pm_Fr_eq_Fr_pm ha b c _ (up_sc (S := κ) (Finsupp.linearCombination R (id : κ → κ)) δ) (up_sc _ γ) y
  rw [h1, map_zero, Fr, hδ, sc_zero, sub_zero] at h2
  · exact h2.symm
  · simp only [map_sub, pm_ap_eq_ap_pm, fst_sc, hx, map_zero, sub_zero]
omit p hq hl hD
theorem one_val (T : Type) [CommRing T] [Algebra R T] : (0 : PP L hc T).1 = (L.one (spm (algebraMap R T))).1 := rfl
theorem isTangentSurjective_act {κ : Type} [Field κ] [Algebra R κ] (c : O)
    (h : ∀ x : PP L hc (Ex κ κ), pm L hc (Ex.fst R κ κ) x = 0 →
      ∃ y, pm L hc (Ex.fst R κ κ) y = 0 ∧ ap hc ha c _ y = x) : IsTangentSurjective L L (algebraMap R κ) (act c).1 := by
  intro x hx
  let u : Ex κ κ →ₐ[R] DualNumber κ := Ex.lift R (TrivSqZeroExt.inrHom κ κ) fun _ _ => TrivSqZeroExt.inr_mul_inr _ _ _
  let v : DualNumber κ →ₐ[R] Ex κ κ :=
    { toFun z := ⟨z.fst, z.snd⟩
      map_one' := by ext <;> simp
      map_zero' := by ext <;> simp
      map_mul' x y := by ext <;> simp [mul_comm]
      map_add' x y := by ext <;> simp
      commutes' r := rfl }
  let f : DualNumber κ →ₐ[R] κ := TrivSqZeroExt.fstHom R κ κ
  have e1 : u.comp v = AlgHom.id R _ := AlgHom.ext fun z => TrivSqZeroExt.inl_fst_add_inr_snd_eq z
  have e2 : f.comp u = Ex.fst R κ κ := AlgHom.ext fun z => add_zero z.a
  let x' : PP L hc (DualNumber κ) := ⟨x, hx.1⟩
  have h0 : pm L hc f x' = 0 := Subtype.ext hx.2
  obtain ⟨y, hy, hy'⟩ := h (pm L hc v x') (by rw [← e2, ← pointsMap_pointsMap, pointsMap_pointsMap v, e1, pointsMap_id, h0])
  refine ⟨(pm L hc u y).1, ⟨(pm L hc u y).2, ?_⟩, ?_⟩
  · have : pm L hc f (pm L hc u y) = 0 := by rw [pointsMap_pointsMap, e2, hy]
    exact congrArg Subtype.val this
  · rw [← ap_val ha, ← pm_ap_eq_ap_pm, hy', pointsMap_pointsMap, e1, pointsMap_id]
end Crystallinity.NeronModelTangent
namespace Crystallinity
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.Lie UnitaryShimuraModels.GoodReductionCriterion₂ NeronModelTangent
theorem nerTan : NeronEtaleOnSmoothModelOfKottwitzCondition := by
  intro k _ _ D w l c R K κ _ _ _ _ _ _ _ ρ s₀ X ι B gB _ _ _ L q act hc p hq ha hl hρ hov ⟨hτ, c', b₁, b₂, hcc⟩
    ⟨d, Dv, hD, hK, _⟩
  let : Algebra R κ := ρ.toAlgebra
  have hi := IsFractionRing.injective R K
  have hu : ∀ x ∉ w.asIdeal, IsUnit (s₀ x) := fun x hx => by
    by_contra h
    have : w.asIdeal = (maximalIdeal R).comap s₀ := w.isMaximal.eq_of_le (Ideal.IsPrime.ne_top') hov
    exact hx (this ▸ h)
  let s : D.Z →+* K := ((algebraMap R K).comp s₀).comp D.τ
  have hm : D.a * D.a' = D.m₀ := Subtype.ext (by
    have : star (D.a : D.O) = D.t₀ - D.a := eq_sub_of_add_eq' D.a_tr
    have h := D.a_mul_star
    rw [this] at h
    simpa [Dat.a'] using h)
  let E : D.Z →+* Module.End K d.V := Dv.comp (Subring.subtype _)
  have hE : ∀ z z' v, E z (E z' v) = E (z * z') v := fun z z' v => by rw [map_mul]; rfl
  have hA : ∀ v, E D.a' v = (D.t₀ : K) • v - E D.a v := fun v => by simp [Dat.a', Int.cast_smul_eq_zsmul]
  have hs : s D.a' = D.t₀ - s D.a := by simp [Dat.a']
  have hsm : s D.a * s D.a' = D.m₀ := by rw [← map_mul, hm, map_intCast]
  have key : ∀ v, E D.a' (E c v - s c • v) = s D.a • (E c v - s c • v) := fun v => by
    have h1 : E D.a (E D.a' v - s D.a • v) = s D.a • (E D.a' v - s D.a • v) := by
      rw [map_sub, hE, hm, map_intCast, Module.End.intCast_apply, ← Int.cast_smul_eq_zsmul K, ← hsm, map_smul, hA, hs]
      module
    have h2 : E c _ = s c • _ := hK c _ h1
    rw [map_sub, hE, mul_comm, ← hE, map_smul] at h2
    rw [map_sub, map_smul]
    linear_combination (norm := module) h2
  have r1 := spec (hc := hc) (κ := κ) ha p hq hl hD hi l.π' c (s₀ (D.τ D.a - l.r)) (s₀ (D.τ c))
    (hρ _ (hov _ l.r_mem)) fun v => by
      have : ∀ v, Dv l.π' v = E D.a' v - (l.r : K) • v := fun v => by simp [Loc.π', E, Int.cast_smul_eq_zsmul]
      rw [this, map_sub s₀, map_sub (algebraMap R K), map_intCast, map_intCast, sub_smul]
      congr 1
      exact key v
  have r2 := spec (hc := hc) (κ := κ) ha p hq hl hD hi l.p 1 (s₀ l.p) 0 (hρ _ (hov _ l.p_mem)) fun v => by
    simp [Nat.cast_smul_eq_nsmul]
  obtain ⟨γ, hγ⟩ := ((hu _ hτ).map (algebraMap R κ)).exists_right_inv
  refine isTangentSurjective_act (hc := hc) ha _ fun x hx => ⟨ap hc ha c' _ x - ap hc ha l.π' _ (pm L hc (sc R κ γ) (ap hc ha b₁ _ x)),
    by simp only [map_sub, pm_ap_eq_ap_pm, fst_sc, hx, map_zero, sub_zero], ?_⟩
  have a1 := r1 (pm L hc (sc R κ γ) (ap hc ha b₁ _ x)) (by simp only [pm_ap_eq_ap_pm, fst_sc, hx, map_zero])
  have a2 := r2 (ap hc ha b₂ _ x) (by simp only [pm_ap_eq_ap_pm, hx, map_zero])
  rw [map_zero (algebraMap R κ), sc_zero _ (by simp only [pm_ap_eq_ap_pm, hx, map_zero]), sub_zero, ap_one] at a2
  rw [sc_sc _ _ hγ, map_sub, sub_eq_zero, ← ap_mul, Subring.mem_center_iff.1 c.2, ap_mul] at a1
  have e : (c : D.O) * c' = 1 + l.π' * b₁ + l.p * b₂ := by exact_mod_cast congrArg Subtype.val hcc
  rw [map_sub, a1, ← ap_mul, e, ap_add, ap_add, ap_one, ap_mul, ap_mul, a2]
  abel
end Crystallinity
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace Crystallinity.TorsionNonDivisibility
open UnitaryShimuraModels UnitarySimilitudeShimura UnitaryShimuraModels.PELDatumExistence UnitaryShimuraModels.PELDatumLattice UnitaryShimuraModels.PELDivisionPlaceModule

theorem norm_dvd {Z : Type} [CommRing Z] [Module.Free ℤ Z] [Module.Finite ℤ Z] (c : Z) :
    ∃ y : Z, ((Algebra.norm ℤ c : ℤ) : Z) = c * y := by
  set f := Algebra.lmul ℤ Z c with hf
  have h0 : Polynomial.aeval c (f : Module.End ℤ Z).charpoly = 0 := by
    have h1 := LinearMap.aeval_self_charpoly (f : Module.End ℤ Z)
    have h2 : Polynomial.aeval (f : Module.End ℤ Z) (f : Module.End ℤ Z).charpoly =
        Algebra.lmul ℤ Z (Polynomial.aeval c (f : Module.End ℤ Z).charpoly) :=
      (Polynomial.aeval_algHom_apply (Algebra.lmul ℤ Z) c _)
    rw [h2] at h1
    simpa using congrArg (fun g : Module.End ℤ Z => g 1) h1
  have h3 := Polynomial.X_mul_divX_add (f : Module.End ℤ Z).charpoly
  rw [← h3] at h0
  simp only [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at h0
  have h4 : Algebra.norm ℤ c = (-1) ^ Module.finrank ℤ Z * (f : Module.End ℤ Z).charpoly.coeff 0 := by
    rw [Algebra.norm_apply]; exact LinearMap.det_eq_sign_charpoly_coeff _
  refine ⟨-(-1) ^ Module.finrank ℤ Z * Polynomial.aeval c (f : Module.End ℤ Z).charpoly.divX, ?_⟩
  rw [h4]
  simp only [eq_intCast] at h0
  push_cast
  linear_combination ((-1) ^ Module.finrank ℤ Z : Z) * h0

variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k} {φ₀ : Qb →+* ℂ} {D : Dat k}

theorem centerOrder_finite_int : Module.Finite ℤ D.Z :=
  Module.Finite.of_injective ((Subring.center D.O).subtype.toAddMonoidHom.toIntLinearMap) Subtype.val_injective

theorem centerOrder_free_int : Module.Free ℤ D.Z := by
  haveI := centerOrder_finite_int (D := D)
  haveI : Module.IsTorsionFree ℤ D.Z :=
    Function.Injective.moduleIsTorsionFree (fun z : D.Z => (z : D.O)) Subtype.val_injective (fun r x => by simp)
  exact Module.free_of_finite_type_torsion_free'

theorem unit_at {s u : Pl k} {l M : ℕ} {a : 𝓞 k} {z : Ad k} (hz : z ∈ finiteIntegralAdeles k) (hu : u ≠ s)
    (hl : (l : 𝓞 k) ∈ u.asIdeal)
    (ha : algebraMap k (Ad k) (a : k) = (1 - singleTerm₂ s 1) + l * singleTerm₂ s 1 - (l * l * M : ℕ) • z) : a ∉ u.asIdeal := by
  have hvl : Valued.v (l : Ew k u) < 1 := by
    have h2 : u.intValuation (l : 𝓞 k) < 1 := (u.intValuation_lt_one_iff_mem _).2 hl
    rw [← v_int] at h2
    simpa using h2
  have hzs : Valued.v (z u) ≤ 1 := hz u
  have hvM : Valued.v ((l * M : ℕ) : Ew k u) ≤ 1 := by
    have := v_le u ((l * M : ℕ) : 𝓞 k)
    simpa using this
  have hs : algebraMap k (Ew k u) (a : k) = 1 - l * ((l * M : ℕ) * z u) := by
    have h := congrArg (ev u) ha
    rw [AlgHom.commutes] at h
    simp only [map_sub, map_add, map_mul, map_one, map_natCast, map_nsmul, ev_apply, singleAdele_apply_of_ne hu] at h
    rw [h]
    simp only [nsmul_eq_mul, Nat.cast_mul]
    ring
  have hv1 : Valued.v (1 - l * ((l * M : ℕ) * z u) : Ew k u) = 1 := by
    refine Valuation.map_one_sub_of_lt _ ?_
    rw [map_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (mul_le_one' hvM hzs)) hvl
  intro hm
  have := (u.intValuation_lt_one_iff_mem _).2 hm
  rw [← v_int, hs, hv1] at this
  exact lt_irrefl _ this

theorem exists_inverse_mod_uniformizer_prime {w s : Pl k} (l : Loc D w) (c : D.Z)
    (hu : ∀ u : Pl k, u ≠ s → (l.p : 𝓞 k) ∈ u.asIdeal → D.τ c ∉ u.asIdeal) (hπ : D.τ l.π' ∉ s.asIdeal) :
    ∃ c' b₁ b₂ : D.Z, c * c' = 1 + l.π' * b₁ + (l.p : D.Z) * b₂ := by
  have hp0 : (l.p : 𝓞 k) ≠ 0 := by exact_mod_cast l.prime.ne_zero
  set I : Ideal D.Z := Ideal.span {c, l.π', (l.p : D.Z)} with hId
  have hI : I = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hne
    letI : Algebra D.Z (𝓞 k) := D.τ.toAlgebra
    haveI : Algebra.IsIntegral D.Z (𝓞 k) := ⟨fun x => by
      obtain ⟨f, hf, he⟩ := (Algebra.IsIntegral.isIntegral x : IsIntegral ℤ x)
      refine ⟨f.map (Int.castRingHom D.Z), hf.map _, ?_⟩
      have hcomp : (algebraMap D.Z (𝓞 k)).comp (Int.castRingHom D.Z) = algebraMap ℤ (𝓞 k) := RingHom.ext_int _ _
      rw [Polynomial.eval₂_map, hcomp]
      exact he⟩
    obtain ⟨Q, -, hQ, hQc⟩ := CompatibilityTheory.Ideal.exists_ideal_over_prime_of_isIntegral m (⊥ : Ideal (𝓞 k)) (by
      intro x hx
      have h0 : algebraMap D.Z (𝓞 k) x = 0 := by simpa [Ideal.mem_comap] using hx
      have h0' : D.τ x = 0 := h0
      rw [D.τ_inj (h0'.trans (map_zero _).symm)]
      exact zero_mem _)
    have mem : ∀ x ∈ I, D.τ x ∈ Q := fun x hx => by
      have : x ∈ Q.comap (algebraMap D.Z (𝓞 k)) := hQc ▸ hIm hx
      exact this
    have h1 := mem c (Ideal.subset_span (by simp))
    have h2 := mem l.π' (Ideal.subset_span (by simp))
    have h3 : (l.p : 𝓞 k) ∈ Q := by simpa using mem (l.p : D.Z) (Ideal.subset_span (by simp))
    let u : Pl k := ⟨Q, hQ, fun e => hp0 (by simpa [e] using h3)⟩
    by_cases hus : u = s
    · exact hπ (hus ▸ h2)
    · exact hu u hus h3 h1
  have h1 : (1 : D.Z) ∈ I := hI ▸ trivial
  obtain ⟨a, y, hy, e⟩ := Ideal.mem_span_insert.1 h1
  obtain ⟨x₁, x₂, e'⟩ := Ideal.mem_span_pair.1 hy
  exact ⟨a, -x₁, -x₂, by linear_combination (-1) * e + e'⟩

theorem not_div {N : ℕ} (hN : 1 < N) {w : Pl k} (ψ : Spl B N w) : ¬ ∀ x : LocalAlgebraAt B w, x ≠ 0 → IsUnit x := fun hd => by
  let i : Fin N := ⟨0, by omega⟩
  let j : Fin N := ⟨1, hN⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  set X : Matrix (Fin N) (Fin N) (Ew k w) := Matrix.single i j 1 with hX
  have hX0 : X ≠ 0 := fun e => by
    have := congrFun (congrFun e i) j
    simp [X] at this
  have hXX : X * X = 0 := by rw [hX, Matrix.single_mul_single_of_ne _ _ _ _ hij.symm]
  have hx : ψ.symm X ≠ 0 := fun e => hX0 (by simpa using e)
  have h0 : ψ.symm X * ψ.symm X = 0 := by rw [← map_mul, hXX, map_zero]
  exact hx ((hd _ hx).mul_right_eq_zero.1 h0)

end Crystallinity.TorsionNonDivisibility
namespace Crystallinity
open UnitaryShimuraModels UnitarySimilitudeShimura UnitaryShimuraModels.PELDatumExistence UnitaryShimuraModels.PELDatumLattice UnitaryShimuraModels.PELDivisionPlaceModule Crystallinity.TorsionNonDivisibility

theorem divisionPlaceOverPrime₂ : DivisionPlaceOverPrime := by
  intro k E₀ _ _ B _ _ _ _ _ C S φ₀ D b w l ψ s hB hN hD hSat hRestrictionMapsStabilizers hsp hloc hsS hps
  obtain ⟨-, -, h3, -⟩ := UnitaryShimuraModels.Bd.oppositePlacesCharacterisation_holds k E₀ B C φ₀ D b w l hB hsp
  obtain ⟨-, -, -, -, -, -, -, -, n, m, -, -, -, -, -, hst⟩ := locAlg_holds k D w l
  obtain ⟨s', hs'S, hps', hπ⟩ : ∃ s' ∈ S, (l.p : 𝓞 k) ∈ s'.asIdeal ∧ D.τ l.π' ∉ s'.asIdeal := by
    by_cases h : D.τ l.π' ∈ s.asIdeal
    · refine ⟨conjPlace k s, (hD.spl s hsS).2, ?_, ?_⟩
      · rw [UnitarySimilitudeShimura.AdelicSimilitudeGroup.mem_cPl, UnitarySimilitudeShimura.AdelicSimilitudeGroup.cc_nat]; exact hps
      · rw [UnitarySimilitudeShimura.AdelicSimilitudeGroup.mem_cPl, UnitaryShimuraModels.PELOrderCentre.cc_tau b hst, UnitarySimilitudeShimura.AdelicSimilitudeGroup.cc_cc]
        exact fun h' => (h3 s hps).1 h' h
    · exact ⟨s, hsS, hps, h⟩
  have hd := hD.div s' hs'S
  have hStab' := hRestrictionMapsStabilizers s' (hD.spl s' hs'S).1
  have hne : s' ≠ w := by
    rintro rfl
    exact not_div hN ψ hd
  have hp := l.prime
  obtain ⟨M, hM, hR⟩ := R_open b
  obtain ⟨a, z, hz, ha0, has, ha⟩ := ex_c s' hps' hp.pos hM
  set e := singleTerm₂ s' (1 : Ew k s') with he
  have heR : e ∈ LatticeStabilisingAdeles b := stab_R b hStab' (by simp)
  have htR : M • z ∈ LatticeStabilisingAdeles b := hR z hz
  set t := M • z with ht
  have hlR : (l.p : Ad k) ∈ LatticeStabilisingAdeles b := natCast_mem _ _
  have hc : algebraMap k (Ad k) (a : k) = (1 - e) + l.p * (e - l.p * t) := by
    rw [ha, ht, mul_nsmul']
    simp only [nsmul_eq_mul, Nat.cast_mul]
    ring
  have hee : e * e = e := e_idem s'
  have hce : algebraMap k (Ad k) (a : k) * e = l.p * (1 - l.p * t) * e := by
    rw [hc]; linear_combination (-(1 : Ad k) + l.p) * hee
  have hS : e - l.p * t ∈ LatticeStabilisingAdeles b := sub_mem heR (mul_mem hlR htR)
  have hw : 1 - l.p * t ∈ LatticeStabilisingAdeles b := sub_mem (one_mem _) (mul_mem hlR htR)
  have hcR : algebraMap k (Ad k) (a : k) ∈ LatticeStabilisingAdeles b := by
    rw [hc]; exact add_mem (sub_mem (one_mem _) heR) (mul_mem hlR hS)
  obtain ⟨o, ho⟩ := exists_eO_of_stabilises_datumAdelicLattice b hSat (algebraMap k B (a : k)) fun x hx => by
    rw [mul_alg]; exact hcR x hx
  have descentField1 : o ∈ Subring.center D.O := UnitaryShimuraModels.PELOrderCentre.central b o _ ho
  have hτ : D.τ (⟨o, descentField1⟩ : D.Z) = a := by
    have h2 := b.orderEmbedding_center ⟨o, descentField1⟩
    rw [show (((⟨o, descentField1⟩ : D.Z)) : D.O) = o from rfl, ho] at h2
    exact RingOfIntegers.ext ((algebraMap k B).injective h2).symm
  have hne0 : (⟨o, descentField1⟩ : D.Z) ≠ 0 := fun e0 => by
    rw [e0, map_zero] at hτ
    exact ha0 hτ.symm
  have H : Hy b s' l.p ⟨o, descentField1⟩ (e - l.p * t) (1 - l.p * t) :=
    { prime := hp, hl := hps', stab := hStab', S_mem := hS, w_mem := hw
      c_eq := by rw [ab, hτ]; exact hc
      ce := by rw [ab, hτ]; exact hce
      ne := by rw [hτ]; exact_mod_cast ha0 }
  have hu : ∀ u : Pl k, u ≠ s' → (l.p : 𝓞 k) ∈ u.asIdeal → D.τ (⟨o, descentField1⟩ : D.Z) ∉ u.asIdeal :=
    fun u h1 h2 => by rw [hτ]; exact unit_at hz h1 h2 ha
  haveI := centerOrder_finite_int (D := D)
  haveI := centerOrder_free_int (D := D)
  refine ⟨⟨o, descentField1⟩, ⟨hne0, ?_, inv_pf hSat hd H⟩, hu w hne.symm l.p_mem, exists_inverse_mod_uniformizer_prime l _ hu hπ⟩
  obtain ⟨y, hy⟩ := norm_dvd (⟨o, descentField1⟩ : D.Z)
  have h1 : ((Algebra.norm ℤ (⟨o, descentField1⟩ : D.Z) : ℤ) : 𝓞 k) ∈ s'.asIdeal := by
    have h2 := congrArg D.τ hy
    rw [map_intCast, map_mul, hτ] at h2
    rw [h2]
    exact Ideal.mul_mem_right _ _ has
  exact (UnitarySimilitudeShimura.AdelicSimilitudeGroup.int_mem_iff hp hps' _).1 h1

end Crystallinity
end
end
