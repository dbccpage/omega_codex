import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
import Gln.Functoriality.SmallRank.EtaleCohomology.CupProduct.ExtSign
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ExtAsArrows
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.Main
section
open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory
noncomputable section
namespace EtaleCohomologyTheory
namespace Cup

theorem flat_ker {R : Type} [CommRing R] {K P A : Type} [AddCommGroup K] [AddCommGroup P] [AddCommGroup A]
    [Module R K] [Module R P] [Module R A] [Module.Flat R P] [Module.Flat R A] (g : K →ₗ[R] P)
    (f : P →ₗ[R] A) (hg : Function.Injective g) (hf : Function.Surjective f) (hex : Function.Exact g f) :
    Module.Flat R K := by
  rw [Module.Flat.iff_rTensor_preserves_injective_linearMap]
  intro N N' _ _ _ _ i hi
  have h1 : Function.Injective (LinearMap.lTensor N' g) :=
    LinearMap.lTensor_injective_of_exact_of_flat f hf g hg hex N'
  have h2 : Function.Injective (LinearMap.rTensor P i) :=
    Module.Flat.rTensor_preserves_injective_linearMap i hi
  have h3 : Function.Injective (LinearMap.lTensor N g) :=
    LinearMap.lTensor_injective_of_exact_of_flat f hf g hg hex N
  have e : LinearMap.lTensor N' g ∘ₗ LinearMap.rTensor K i = LinearMap.rTensor P i ∘ₗ LinearMap.lTensor N g := by
    rw [LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]
  have : Function.Injective (LinearMap.lTensor N' g ∘ₗ LinearMap.rTensor K i) := by
    rw [e]; exact h2.comp h3
  exact Function.Injective.of_comp this

lemma preservesFiniteColimits_of_jointly_conservative {A B M : Type*} [Category* A] [Category* B] [Category* M] [HasFiniteColimits A]
    [HasFiniteColimits B] [HasFiniteColimits M] {ι : Type*} (F : ι → B ⥤ M)
    (hF : JointlyReflectIsomorphisms F) [∀ i, PreservesFiniteColimits (F i)]
    (G : A ⥤ B) (hG : ∀ i, PreservesFiniteColimits (G ⋙ F i)) : PreservesFiniteColimits G := by
  constructor; intro J _ _; constructor; intro K
  have : IsIso (colimit.post K G) := by
    refine @JointlyReflectIsomorphisms.isIso _ _ _ _ _ _ hF _ _ _ (fun i => ?_)
    have := hG i
    have : IsIso (colimit.post (K ⋙ G) (F i) ≫ (F i).map (colimit.post K G)) := by
      rw [colimit.post_post]; infer_instance
    exact IsIso.of_isIso_comp_left (colimit.post (K ⋙ G) (F i)) _
  exact preservesColimit_of_isIso_post G K

end Cup

variable (Λ : Type) [CommRing Λ] (X : SmallScheme₂)

@[instance_reducible]
def shMon : MonoidalCategory (Sh Λ X) := Sheaf.monoidalCategory _ _

attribute [local instance] shMon

abbrev geometricPointFamily (X : SmallScheme₂) := (ObjectProperty.ofObj (fun (s : X) ↦ Scheme.pointSmallEtale
      ((Scheme.SpecToEquivOfField (SeparableClosure (X.residueField s)) _).2
        ⟨s, CommRingCat.ofHom (algebraMap (X.residueField s) _)⟩))).FullSubcategory

theorem pts_jointly : JointlyReflectIsomorphisms
    (fun (Φ : geometricPointFamily X) ↦ Φ.obj.sheafFiber (A := ModuleCat.{0} Λ)) :=
  (Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyReflectIsomorphisms _

def ShFlat {X : SmallScheme₂} (F : Sh Λ X) : Prop := ∀ Φ : geometricPointFamily X, Module.Flat Λ ((Φ.obj.sheafFiber (A := ModuleCat.{0} Λ)).obj F)

variable {Λ X}

theorem preservesFiniteColimits_sheaf_tensorLeft (A : Sh Λ X) : PreservesFiniteColimits (tensorLeft A) :=
  Cup.preservesFiniteColimits_of_jointly_conservative _ (pts_jointly Λ X) _ (fun Φ =>
    preservesFiniteColimits_of_natIso (Functor.Monoidal.commTensorLeft Φ.obj.sheafFiber A))
theorem preservesFiniteColimits_sheaf_tensorRight (A : Sh Λ X) : PreservesFiniteColimits (tensorRight A) :=
  Cup.preservesFiniteColimits_of_jointly_conservative _ (pts_jointly Λ X) _ (fun Φ =>
    preservesFiniteColimits_of_natIso (Functor.Monoidal.commTensorRight Φ.obj.sheafFiber A))
theorem preservesFiniteLimits_tensorLeft_of_shFlat {A : Sh Λ X} (hA : ShFlat Λ A) : PreservesFiniteLimits (tensorLeft A) :=
  preservesFiniteLimits_of_jointly_conservative _ (pts_jointly Λ X) _ (fun Φ => by
    have := hA Φ
    have h1 : PreservesFiniteLimits (Φ.obj.sheafFiber (A := ModuleCat.{0} Λ)) := inferInstance
    have h2 : PreservesFiniteLimits (tensorLeft (Φ.obj.sheafFiber.obj A)) := inferInstance
    have := comp_preservesFiniteLimits (Φ.obj.sheafFiber (A := ModuleCat.{0} Λ)) (tensorLeft (Φ.obj.sheafFiber.obj A))
    exact preservesFiniteLimits_of_natIso (Functor.Monoidal.commTensorLeft Φ.obj.sheafFiber A))
theorem preservesFiniteLimits_tensorRight_of_shFlat {A : Sh Λ X} (hA : ShFlat Λ A) : PreservesFiniteLimits (tensorRight A) :=
  preservesFiniteLimits_of_jointly_conservative _ (pts_jointly Λ X) _ (fun Φ => by
    have := hA Φ
    have h1 : PreservesFiniteLimits (Φ.obj.sheafFiber (A := ModuleCat.{0} Λ)) := inferInstance
    have h2 : PreservesFiniteLimits (tensorRight (Φ.obj.sheafFiber.obj A)) := inferInstance
    have := comp_preservesFiniteLimits (Φ.obj.sheafFiber (A := ModuleCat.{0} Λ)) (tensorRight (Φ.obj.sheafFiber.obj A))
    exact preservesFiniteLimits_of_natIso (Functor.Monoidal.commTensorRight Φ.obj.sheafFiber A))

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory
noncomputable section
namespace EtaleCohomologyTheory
namespace Cup
theorem flat_left_of_shortExact {Λ : Type} [CommRing Λ] (S : ShortComplex (ModuleCat.{0} Λ)) (hS : S.ShortExact)
    (h2 : Module.Flat Λ S.X₂) (h3 : Module.Flat Λ S.X₃) : Module.Flat Λ S.X₁ :=
  flat_ker S.f.hom S.g.hom hS.moduleCat_injective_f hS.moduleCat_surjective_g
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 hS.exact)
theorem flat_iso {Λ : Type} [CommRing Λ] {M N : ModuleCat.{0} Λ} (e : M ≅ N) (h : Module.Flat Λ N) :
    Module.Flat Λ M := Module.Flat.of_linearEquiv e.toLinearEquiv
theorem flat_free {Λ : Type} [CommRing Λ] (M : ModuleCat.{0} Λ) :
    Module.Flat Λ ((forget (ModuleCat.{0} Λ) ⋙ ModuleCat.free Λ).obj M) :=
  inferInstanceAs (Module.Flat Λ (M →₀ Λ))
theorem flat_ker_map {Λ : Type} [CommRing Λ] {C : Type*} [Category* C] [Abelian C] (F : C ⥤ ModuleCat.{0} Λ)
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] {P A : C} (π : P ⟶ A) (hπ : Epi π)
    (hP : Module.Flat Λ (F.obj P)) (hA : Module.Flat Λ (F.obj A)) : Module.Flat Λ (F.obj (kernel π)) :=
  flat_left_of_shortExact _ ((kernelSequence_shortExact π hπ).map_of_exact F) hP hA
theorem additive_of_preservesFiniteColimits {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D] (F : C ⥤ D)
    (_ : PreservesFiniteColimits F) : F.Additive := by
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  exact Functor.additive_of_preservesBinaryBiproducts _
end Cup
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}

theorem shFlat_ker {P A : Sh Λ X} (π : P ⟶ A) (hπ : Epi π) (hP : ShFlat Λ P) (hA : ShFlat Λ A) :
    ShFlat Λ (kernel π) := fun Φ =>
  Cup.flat_ker_map (Φ.obj.sheafFiber (A := ModuleCat.{0} Λ)) π hπ (hP Φ) (hA Φ)

theorem shFlat_sheafify (G : (X.Etale)ᵒᵖ ⥤ ModuleCat.{0} Λ)
    (h : ∀ Φ : geometricPointFamily X, Module.Flat Λ ((Φ.obj.presheafFiber (A := ModuleCat.{0} Λ)).obj G)) :
    ShFlat Λ ((presheafToSheaf X.smallEtaleTopology _).obj G) := fun Φ =>
  Cup.flat_iso ((Φ.obj.presheafToSheafCompSheafFiberIso (ModuleCat.{0} Λ)).app G) (h Φ)

theorem shFlat_cover (F : Sh Λ X) : ∃ (P : Sh Λ X) (π : P ⟶ F), Epi π ∧ ShFlat Λ P := by
  let ε : F.obj ⋙ (forget (ModuleCat.{0} Λ) ⋙ ModuleCat.free Λ) ⟶ F.obj ⋙ 𝟭 _ :=
    Functor.whiskerLeft F.obj (ModuleCat.adj Λ).counit
  have : ∀ U, Epi (ε.app U) := fun U =>
    inferInstanceAs (Epi ((ModuleCat.adj Λ).counit.app (F.obj.obj U)))
  have : Epi ε := NatTrans.epi_of_epi_app _
  let π := (presheafToSheaf X.smallEtaleTopology _).map (ε ≫ F.obj.rightUnitor.hom) ≫
    (sheafificationAdjunction X.smallEtaleTopology _).counit.app F
  refine ⟨_, π, epi_comp _ _, shFlat_sheafify _ fun Φ => ?_⟩
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget (ModuleCat.{0} Λ) ⋙ ModuleCat.free Λ) := by
    have := (ModuleCat.adj Λ).isLeftAdjoint
    exact comp_preservesFilteredColimits _ _
  exact Cup.flat_iso ((Φ.obj.presheafFiberCompIso (forget (ModuleCat.{0} Λ) ⋙ ModuleCat.free Λ)).app F.obj)
    (Cup.flat_free _)

attribute [local instance] shMon
variable (Λ X)
def pshOne : 𝟙_ ((X.Etale)ᵒᵖ ⥤ ModuleCat.{0} Λ) ≅ (Functor.const _).obj (ModuleCat.of Λ Λ) := Iso.refl _
def shOne : 𝟙_ (Sh Λ X) ≅ one Λ X :=
  Functor.Monoidal.εIso (presheafToSheaf X.smallEtaleTopology (ModuleCat.{0} Λ)) ≪≫
    (presheafToSheaf X.smallEtaleTopology (ModuleCat.{0} Λ)).mapIso (pshOne Λ X)
theorem shFlat_one : ShFlat Λ (one Λ X) := fun Φ =>
  Cup.flat_iso ((Φ.obj.sheafFiber (A := ModuleCat.{0} Λ)).mapIso (shOne Λ X).symm ≪≫
    (Functor.Monoidal.εIso (Φ.obj.sheafFiber (A := ModuleCat.{0} Λ))).symm)
    (inferInstanceAs (Module.Flat Λ Λ))

def tensorSheafFlat : Cup.FlatTensorData (Sh Λ X) where
  T := curriedTensor (Sh Λ X)
  fl := ShFlat Λ
  addL A := Cup.additive_of_preservesFiniteColimits _ (preservesFiniteColimits_sheaf_tensorLeft A)
  addR A := Cup.additive_of_preservesFiniteColimits _ (preservesFiniteColimits_sheaf_tensorRight A)
  lexL _ h := preservesFiniteLimits_tensorLeft_of_shFlat h
  rightExactLeft A _ := preservesFiniteColimits_sheaf_tensorLeft A
  lexR _ h := preservesFiniteLimits_tensorRight_of_shFlat h
  rightExactRight A _ := preservesFiniteColimits_sheaf_tensorRight A
  ker := shFlat_ker
  cover := shFlat_cover

open Abelian in
theorem ext_one_comm {p q n : ℕ} (x : Ext (one Λ X) (one Λ X) p) (y : Ext (one Λ X) (one Λ X) q)
    (h : p + q = n) (h' : q + p = n) : x.comp y h = ((-1 : ℤ) ^ (p * q)) • y.comp x h' :=
  Cup.comm_of (tensorSheafFlat Λ X) (shFlat_one Λ X)
    ((curriedTensor (Sh Λ X)).mapIso (shOne Λ X).symm ≪≫ leftUnitorNatIso _)
    ((curriedTensor (Sh Λ X)).flip.mapIso (shOne Λ X).symm ≪≫ rightUnitorNatIso _) x y h h'

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}

theorem cup_comm' {i j m : ℤ} (x : EtaleHypercohomology (done Λ X) i) (y : EtaleHypercohomology (done Λ X) j) (h : i + j = m) :
    x.comp y (𝟙 X) m = (i * j).negOnePow • y.comp x (𝟙 X) m := by
  rcases lt_or_ge i 0 with hi | hi
  · rw [DerivedArrowOver.eq_zero_of_le x 0 0 (by omega), DerivedArrowOver.zero_comp, DerivedArrowOver.comp_zero, smul_zero]
  rcases lt_or_ge j 0 with hj | hj
  · rw [DerivedArrowOver.eq_zero_of_le y 0 0 (by omega), DerivedArrowOver.zero_comp, DerivedArrowOver.comp_zero, smul_zero]
  lift i to ℕ using hi
  lift j to ℕ using hj
  obtain ⟨n, hn⟩ : ∃ n : ℕ, i + j = n := ⟨_, rfl⟩
  obtain rfl : m = (n : ℤ) := by omega
  obtain ⟨x, rfl⟩ := (extEquiv (one Λ X) (one Λ X) i).surjective x
  obtain ⟨y, rfl⟩ := (extEquiv (one Λ X) (one Λ X) j).surjective y
  rw [← extEquiv_comp y x (by omega : j + i = n), ← extEquiv_comp x y hn,
    ext_one_comm Λ X y x (by omega) hn, map_zsmul, Units.smul_def]
  congr 1
  rw [← Nat.cast_mul, mul_comm j i, Int.coe_negOnePow_natCast]

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z S : SmallScheme₂} {l k : ℕ}
theorem exists_isTr (c : X ⟶ Y) [IsFinite c] [Etale c] {P : D Λ Y} {φ : DerivedArrowOver c 0 (done Λ X) P} (h : φ.IsPush) :
    ∃! τ, IsTr φ τ := exists_isTr' h
variable [hΛ : Coef Λ l k]
include hΛ
theorem IsAffineLineOver.isPush {A : SmallScheme₂} [IsQuasiCompactSeparated S] (hl : Inv l S) {f : A ⟶ S} {t : Γ(A, ⊤)} (h : IsAffineLineOver f t) {K : D Λ A} {L : D Λ S}
    {φ : DerivedArrowOver f 0 K L} (hφ : φ.IsCartesianOfDegree) (hL : Bdd L) : φ.IsPush := h.isPush' hl hφ hL
theorem smooth_baseChange_along {S' : SmallScheme₂} [IsQuasiCompactSeparated X] [IsQuasiCompactSeparated S] [IsQuasiCompactSeparated S'] (hl : Inv l S) (g : S' ⟶ S) (f : X ⟶ S) [Smooth f] : BCAlong Λ g f := smooth_base_change hl g f
section field
variable {κ : Type} [Field κ] [IsAlgClosed κ] (hl : (l : κ) ≠ 0)
include hl
theorem cohomologicalDim_field_trdeg_le_one (K : Type) [Field K] [Algebra κ K] (h : Algebra.trdeg κ K ≤ 1) (F : Sh Λ (Sp K)) (n : ℤ) (hn : 1 < n) :
    Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ _).obj F) n) := subsingleton_cohomology_field_of_trdeg_le_one hl K h F n hn
theorem cohomologicalDim_proper (f : X ⟶ Sp κ) [IsProper f] (hf : UniversalPushforwardBaseChange Λ f) (d : ℕ)
    (hd : ∀ (Ω : Type) [Field Ω] [Algebra κ Ω] (x : Sp Ω ⟶ X), x ≫ f = specMapOfRingHom₂ (algebraMap κ Ω) → IsPreimmersion x →
      Algebra.trdeg κ Ω ≤ d) (F : Sh Λ X) (n : ℤ) (hn : 2 * d < n) : Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ _).obj F) n) := subsingleton_cohomology_of_trdeg_le_of_two_mul_lt hl f hf d hd F n hn
theorem Good.cd {d : ℕ} {f : X ⟶ Sp κ} (h : Good Λ d f) (F : Sh Λ X) (n : ℤ) (hn : 2 * d < n) :
    Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ _).obj F) n) := Good.cd' hl h F n hn
theorem poincare (d : ℕ) : ∃ t : ∀ ⦃X : SmallScheme₂⦄ (_ : X ⟶ Sp κ), EtaleHypercohomology (done Λ X) (2 * d) →ₗ[Λ] Λ,
    (∀ ⦃X : SmallScheme₂⦄ (f : X ⟶ Sp κ), Good Λ d f → Perfect (t f)) ∧
    ∀ ⦃X Y : SmallScheme₂⦄ (f : Y ⟶ Sp κ) (c : X ⟶ Y) [IsFinite c] [Etale c], Good Λ d f → ∀ ⦃P : D Λ Y⦄
      (φ : DerivedArrowOver c 0 (done Λ X) P) (τ : DerivedArrowOver (𝟙 Y) 0 (done Λ Y) P), φ.IsPush → IsTr φ τ →
      ∀ w : EtaleHypercohomology P (2 * d), t f (τ.act w _) = t (c ≫ f) (φ.act w _) := poincare' hl d
theorem poincare_open {d : ℕ} {U : SmallScheme₂} (j : U ⟶ X) [IsOpenImmersion j] (f : X ⟶ Sp κ) [IsProper f] (hf : UniversalPushforwardBaseChange Λ f)
    [SmoothOfRelativeDimension d (j ≫ f)] {J : D Λ X} {e : DerivedArrowOver j 0 (done Λ U) J} (he : e.IsExt0) :
    ∃ t : EtaleHypercohomology J (2 * d) →ₗ[Λ] Λ, ∀ (B : D Λ X) (a b : ℤ) [B.IsGE a] [B.IsLE b], VanOn B (Set.range j)ᶜ →
      ∀ (i m : ℤ) (h : m + i = 2 * d),
      Function.Bijective fun v : DerivedArrowOver (𝟙 X) m J B => (t ∘ₗ v.actLinearMap i _ h : Module.Dual Λ (EtaleHypercohomology B i)) := poincare_open' hl j f hf he
theorem Good.finite {d : ℕ} {f : X ⟶ Sp κ} (h : Good Λ d f) (n : ℤ) : Finite (EtaleHypercohomology (done Λ X) n) := Good.finite' hl h n
end field
omit hΛ in
theorem cup_comm {i j m : ℤ} (x : EtaleHypercohomology (done Λ X) i) (y : EtaleHypercohomology (done Λ X) j) (h : i + j = m) :
    x.comp y (𝟙 X) m = (i * j).negOnePow • y.comp x (𝟙 X) m := cup_comm' x y h
end EtaleCohomologyTheory
end
end
