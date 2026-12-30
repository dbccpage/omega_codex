import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.Frobenius
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ExtAsArrows
import Gln.Functoriality.SmallRank.EtaleCohomology.CohomologicalDimension.HilbertNinety
import Gln.Functoriality.SmallRank.EtaleCohomology.Kummer.KummerSequence
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.SkyscraperProducts
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
section abs
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D] [HasExt.{0} A] [HasExt.{0} B] [HasExt.{0} C] [HasExt.{0} D]
  (P : A ⥤ B) (R : A ⥤ C) (P' : C ⥤ D) (R' : B ⥤ D)
  [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
  [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
  [P'.Additive] [PreservesFiniteLimits P'] [PreservesFiniteColimits P']
  [R'.Additive] [PreservesFiniteLimits R'] [PreservesFiniteColimits R']
  (e : ∀ X, P'.obj (R.obj X) ⟶ R'.obj (P.obj X))
  (he : ∀ {X Y} (f : X ⟶ Y), P'.map (R.map f) ≫ e Y = e X ≫ R'.map (P.map f))
include he
theorem extClass_mapExactFunctor_square {S : ShortComplex A} (hS : S.ShortExact) :
    ((hS.extClass.mapExactFunctor R).mapExactFunctor P').comp (Ext.mk₀ (e S.X₁)) (add_zero 1) =
      (Ext.mk₀ (e S.X₃)).comp ((hS.extClass.mapExactFunctor P).mapExactFunctor R') (zero_add 1) := by
  have h1 := (congrArg (fun x => Ext.mapExactFunctor P' x) (Ext.mapExactFunctor_extClass R hS)).trans
    (Ext.mapExactFunctor_extClass P' (hS.map_of_exact R))
  have h2 := (congrArg (fun x => Ext.mapExactFunctor R' x) (Ext.mapExactFunctor_extClass P hS)).trans
    (Ext.mapExactFunctor_extClass R' (hS.map_of_exact P))
  rw [h1, h2]
  exact ShortComplex.ShortExact.extClass_naturality ((hS.map_of_exact R).map_of_exact P')
    ((hS.map_of_exact P).map_of_exact R')
    (ShortComplex.homMk (e S.X₁) (e S.X₂) (e S.X₃) (he S.f).symm (he S.g).symm)
theorem ext_one_mapExactFunctor_square [EnoughInjectives A] {X Y : A} (x : Ext X Y 1) :
    ((x.mapExactFunctor R).mapExactFunctor P').comp (Ext.mk₀ (e Y)) (add_zero 1) =
      (Ext.mk₀ (e X)).comp ((x.mapExactFunctor P).mapExactFunctor R') (zero_add 1) := by
  let ι := Injective.ι Y
  let S := ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)
  have hS : S.ShortExact := ShortComplex.ShortExact.mk'
    (S.exact_of_g_is_cokernel (cokernelIsCokernel ι)) inferInstance inferInstance
  obtain ⟨q, rfl⟩ := Ext.covariant_sequence_exact₁ X hS x (Ext.eq_zero_of_injective _) (zero_add 1)
  obtain ⟨q, rfl⟩ := (Ext.mk₀_bijective _ _).2 q
  have h := extClass_mapExactFunctor_square P R P' R' e he hS
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_third_deg_zero]
  erw [h]
  rw [Ext.mk₀_comp_mk₀_assoc, Ext.mk₀_comp_mk₀_assoc, he]
theorem mapExactFunctor_eq_zero_of_comp_eq_zero [EnoughInjectives A] {X Y : A} (x : Ext X Y 1) {O M : C} (o : O ⟶ R.obj X) (j : R.obj Y ⟶ M)
    [IsIso j] {Z : B} (c : P.obj X ≅ Z) {O' : D} (o' : O' ⟶ R'.obj Z) (d : O' ⟶ P'.obj O)
    (w : d ≫ P'.map o ≫ e X = o' ≫ R'.map c.inv)
    (inj : Function.Injective fun y : Ext Z (P.obj Y) 1 => (Ext.mk₀ o').comp (y.mapExactFunctor R') (zero_add 1))
    (h : (((Ext.mk₀ o).comp (x.mapExactFunctor R) (zero_add 1)).comp (Ext.mk₀ j) (add_zero 1)).mapExactFunctor P' = 0) :
    x.mapExactFunctor P = 0 := by
  have h1 : (Ext.mk₀ (P'.map o)).comp ((x.mapExactFunctor R).mapExactFunctor P') (zero_add 1) = 0 := by
    have := congrArg (fun y => y.comp (Ext.mk₀ (P'.map (inv j))) (add_zero 1)) h
    simpa [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, ← Functor.map_comp] using this
  have h2 : (Ext.mk₀ c.inv).comp (x.mapExactFunctor P) (zero_add 1) = 0 := by
    apply inj
    dsimp only
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀_assoc, ← w,
      Ext.mapExactFunctor_zero, Ext.comp_zero, ← Ext.mk₀_comp_mk₀_assoc, ← Ext.mk₀_comp_mk₀_assoc,
      ← ext_one_mapExactFunctor_square P R P' R' e he, ← Ext.comp_assoc_of_third_deg_zero, h1, Ext.zero_comp, Ext.comp_zero]
  have := congrArg (fun y => (Ext.mk₀ c.hom).comp y (zero_add 1)) h2
  simpa using this
end abs
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂}
theorem comp_eq_zero_of_isCartesianOfDegree {g : X ⟶ Y} {K₁ K₂ : D Λ X} {L M : D Λ Y} {φ₁ : DerivedArrowOver g 0 K₁ L} (h₁ : φ₁.IsCartesianOfDegree) (φ₂ : DerivedArrowOver g 0 K₂ L)
    {n : ℤ} (c : DerivedArrowOver (𝟙 Y) n L M) (h : φ₁.comp c g n = 0) : φ₂.comp c g n = 0 := by
  obtain ⟨α, rfl⟩ := (h₁.bij (𝟙 X) g (Category.id_comp g) 0 0 (add_zero 0) K₂).2 φ₂
  dsimp only
  rw [DerivedArrowOver.comp_assoc α φ₁ c (Category.id_comp g) (Category.comp_id g) (Category.comp_id g) (add_zero 0)
    (zero_add n) (zero_add n), h, DerivedArrowOver.comp_zero]
theorem act_extEquiv_eq_zero_iff {g : X ⟶ Y} {K : D Λ X} {F : Sh Λ Y} {φ : DerivedArrowOver g 0 K ((singleTerm₂ Λ Y).obj F)} (hφ : φ.IsCartesianOfDegree) {n : ℕ}
    (x : Ext (one Λ Y) F n) : φ.act (extEquiv _ _ n x) n = 0 ↔ x.mapExactFunctor (pb Λ g) = 0 := by
  have c1 : ∀ G : Sh Λ Y, (DerivedArrowOver.ofSh (𝟙 ((pb Λ g).obj G))).IsCartesianOfDegree := fun G => (DerivedArrowOver.ofSh_isCartesianOfDegree _).2 inferInstance
  have b1 := ((DerivedArrowOver.cst_isCartesianOfDegree (f := g) (ModuleCat.of Λ Λ)).bij (𝟙 X) g (Category.id_comp g) n n (add_zero _) K).1
  have b2 := ((c1 (one Λ Y)).bij (𝟙 X) g (Category.id_comp g) n n (add_zero _) ((singleTerm₂ Λ X).obj ((pb Λ g).obj F))).1
  constructor
  · intro h
    have h1 := DerivedArrowOver.act_comp_u φ (extEquiv _ _ n x) (zero_add (n : ℤ))
    rw [h, DerivedArrowOver.zero_comp] at h1
    have h2 := (extEquiv_map g x).trans (comp_eq_zero_of_isCartesianOfDegree hφ _ _ h1.symm)
    exact (extEquiv _ _ n).map_eq_zero_iff.1 (b2 (h2.trans (DerivedArrowOver.zero_comp _ _ _).symm))
  · intro h
    have h2 := extEquiv_map g x
    rw [h, map_zero, DerivedArrowOver.zero_comp] at h2
    exact b1 (((DerivedArrowOver.act_comp_u φ (extEquiv _ _ n x) (zero_add (n : ℤ))).trans
      (comp_eq_zero_of_isCartesianOfDegree (c1 F) φ _ h2.symm)).trans (DerivedArrowOver.zero_comp _ _ _).symm)
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
theorem unitsH0Equiv_kummerTriangle_b_act {T : SmallScheme₂} {m : ℕ} (hm : m ≠ 0) {ζ : Γ(T, ⊤)} (hζ : Prim m ζ) (z : EtaleHypercohomology ((singleTerm₂ ℤ T).obj (Gm T)) 0) :
    unitsH0Equiv ((kummerTriangle hm hζ).b.act z 0) = m • unitsH0Equiv z := by
  have h := h0Equiv_map ((m : ℤ) • 𝟙 (Gm T)) z
  refine (congrArg gmSec h).trans ?_
  rw [← natCast_zsmul]
  rfl
theorem kummer_field_Z (K : Type) [Field K] {m : ℕ} (hm : m ≠ 0) {ζ : Γ(Sp K, ⊤)} (hζ : Prim m ζ)
    (η : EtaleHypercohomology ((singleTerm₂ ℤ (Sp K)).obj ((cst ℤ (Sp K)).obj (ModuleCat.of ℤ (ZMod m)))) 1) :
    ∃ u : Γ(Sp K, ⊤), IsUnit u ∧ ∀ (T : SmallScheme₂) (g : T ⟶ Sp K) (s : Γ(T, ⊤)), s ^ m = fn g u →
      (DerivedArrowOver.cst g (ModuleCat.of ℤ (ZMod m))).act η 1 = 0 := by
  have := hilbert90_subsingleton_cohomology_Gm K
  obtain ⟨y, rfl⟩ := (kummerTriangle hm hζ).ex₁ 0 1 rfl _ η (Subsingleton.elim _ _)
  refine ⟨(Additive.toMul (unitsH0Equiv y)).val, Units.isUnit _, fun T g s hs => ?_⟩
  have hu : IsUnit s := (isUnit_pow_iff hm).1 (hs ▸ (gmMap g (Additive.toMul (unitsH0Equiv y))).isUnit)
  obtain ⟨s, rfl⟩ := hu
  have h1 : (DerivedArrowOver.ofSh (unitsSheafPullbackMap g)).act y 0 = (kummerTriangle hm (hζ.fn g)).b.act (unitsH0Equiv.symm (Additive.ofMul s)) 0 := by
    apply unitsH0Equiv.injective
    rw [unitsSheafPullbackMap_act, unitsH0Equiv_kummerTriangle_b_act, AddEquiv.apply_symm_apply, ← ofMul_pow]
    exact congrArg _ (Units.ext (by rw [Units.val_pow_eq_pow_val, hs]; rfl))
  rw [← DerivedArrowOver.act_id_map _ y (add_zero 1),
    DerivedArrowOver.act_act _ _ y (Category.comp_id _) (add_zero 1) (zero_add 1) (zero_add 1), ← (kummerTriangle_arrow_pullback hm hζ g).c,
    ← DerivedArrowOver.act_act _ _ y (Category.id_comp _) (add_zero 0) (add_zero 1) (add_zero 1), h1,
    DerivedArrowOver.act_act _ _ _ (Category.id_comp _) (add_zero 0) (add_zero 1) (add_zero 1), Tri.c_b, DerivedArrowOver.act_id_map,
    DerivedArrowOver.zero_comp]
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂}
theorem pullbackRestrictScalarsIso_hom_app_one {Λ' : Type} [CommRing Λ'] (σ : Λ →+* Λ') (g : X ⟶ Y) :
    (constantSheafPullbackIso Λ g).inv.app _ ≫ (pb Λ g).map (restrictScalarsUnit σ Y) ≫ (pullbackRestrictScalarsIso σ g).hom.app (one Λ' Y) =
      restrictScalarsUnit σ X ≫ (restrictScalarsSheaf σ X).map ((constantSheafPullbackIso Λ' g).app (ModuleCat.of Λ' Λ')).inv := by
  have abs : ∀ {C D : Type 1} [Category.{1} C] [Category.{1} D] (P : C ⥤ D) {a b c : C} (t : a ⟶ b) (r : c ≅ b)
      {a' b' c' d : D} (p : P.obj a ≅ a') (q : P.obj b ⟶ b') (t' : a' ⟶ b') (r' : c' ≅ b') (e : P.obj c ⟶ d)
      (k : d ≅ c'), P.map t ≫ q = p.hom ≫ t' → P.map r.hom ≫ q = e ≫ k.hom ≫ r'.hom →
      p.inv ≫ P.map (t ≫ r.inv) ≫ e = (t' ≫ r'.inv) ≫ k.inv := by
    intro C D _ _ P a b c t r a' b' c' d p q t' r' e k h1 h2
    have : e = P.map r.hom ≫ q ≫ r'.inv ≫ k.inv := by rw [reassoc_of% h2]; simp
    rw [this, ← P.map_comp_assoc, Category.assoc, r.inv_hom_id, Category.comp_id, reassoc_of% h1]
    simp
  exact abs (pb Λ g) _ ((constRestrictScalarsIso σ Y).app (ModuleCat.of Λ' Λ')) ((constantSheafPullbackIso Λ g).app _) _ _
    ((constRestrictScalarsIso σ X).app (ModuleCat.of Λ' Λ')) _ ((restrictScalarsSheaf σ X).mapIso ((constantSheafPullbackIso Λ' g).app (ModuleCat.of Λ' Λ')))
    ((constantSheafPullbackIso Λ g).hom.naturality _) (pullbackRestrictScalarsIso_cst σ g (ModuleCat.of Λ' Λ'))
variable {l k : ℕ} [hΛ : Coef Λ l k]
include hΛ
theorem kummer_field' (K : Type) [Field K] {ζ : Γ(Sp K, ⊤)} (hζ : Prim (l ^ k) ζ) (ξ : EtaleHypercohomology (done Λ (Sp K)) 1) :
    ∃ u : Γ(Sp K, ⊤), IsUnit u ∧ ∀ (T : SmallScheme₂) (g : T ⟶ Sp K) (s : Γ(T, ⊤)), s ^ (l ^ k) = fn g u →
      (DerivedArrowOver.u g).act ξ 1 = 0 := by
  obtain ⟨e⟩ := hΛ.iso
  let σ := Int.castRingHom Λ
  let N := (ModuleCat.restrictScalars σ).obj (ModuleCat.of Λ Λ)
  let a : N ≃+ ZMod (l ^ k) := e.toAddEquiv
  let a' : @LinearEquiv ℤ ℤ _ _ (RingHom.id ℤ) (RingHom.id ℤ) _ _ N (ZMod (l ^ k)) _ _ N.isModule _ :=
    @LinearEquiv.mk ℤ ℤ _ _ (RingHom.id ℤ) (RingHom.id ℤ) _ _ N (ZMod (l ^ k)) _ _ N.isModule _
      (@LinearMap.mk ℤ ℤ _ _ (RingHom.id ℤ) N (ZMod (l ^ k)) _ _ N.isModule _ ⟨a, a.map_add⟩
        fun r x => (congrArg a (int_smul_eq_zsmul N.isModule r x)).trans (map_zsmul a r x))
      a.symm a.left_inv a.right_inv
  let i : N ≅ ModuleCat.of ℤ (ZMod (l ^ k)) := @LinearEquiv.toModuleIso ℤ _ N (ZMod (l ^ k)) _ _ N.isModule _ a'
  let j : (restrictScalarsSheaf σ (Sp K)).obj (one Λ (Sp K)) ≅ (cst ℤ (Sp K)).obj (ModuleCat.of ℤ (ZMod (l ^ k))) :=
    (constRestrictScalarsIso σ (Sp K)).app (ModuleCat.of Λ Λ) ≪≫ (cst ℤ (Sp K)).mapIso i
  obtain ⟨x, rfl⟩ := (extEquiv (one Λ (Sp K)) (one Λ (Sp K)) 1).surjective ξ
  obtain ⟨u, hu, H⟩ := kummer_field_Z K (pow_ne_zero k hΛ.pr.ne_zero) hζ (extEquiv _ _ 1
    (((Ext.mk₀ (restrictScalarsUnit σ _)).comp (x.mapExactFunctor (restrictScalarsSheaf σ _)) (zero_add 1)).comp (Ext.mk₀ j.hom) (add_zero 1)))
  refine ⟨u, hu, fun T g s hs => (act_extEquiv_eq_zero_iff (DerivedArrowOver.cst_isCartesianOfDegree _) x).2 ?_⟩
  exact mapExactFunctor_eq_zero_of_comp_eq_zero (pb Λ g) (restrictScalarsSheaf σ _) (pb ℤ g) (restrictScalarsSheaf σ T) (fun F => (pullbackRestrictScalarsIso σ g).hom.app F)
    (fun f => (pullbackRestrictScalarsIso σ g).hom.naturality f) x (restrictScalarsUnit σ _) j.hom ((constantSheafPullbackIso Λ g).app (ModuleCat.of Λ Λ))
    (restrictScalarsUnit σ T) ((constantSheafPullbackIso ℤ g).inv.app _) (pullbackRestrictScalarsIso_hom_app_one σ g) (bijective_ext_restrictScalars σ _ 1).1
    ((act_extEquiv_eq_zero_iff (DerivedArrowOver.cst_isCartesianOfDegree _) _).1 (H T g s hs))
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
theorem kummer_field {l : ℕ} [Fact l.Prime] (F : Type) [Field F] {ζ : F} (hζ : Prim l ζ)
    (ξ : EtaleHypercohomology (done (ZMod l) (Sp F)) 1) : ∃ u : F, u ≠ 0 ∧
    ∀ (F' : Type) [Field F'] (φ : F →+* F') (s : F'), s ^ l = φ u → (DerivedArrowOver.u (specMapOfRingHom₂ φ)).act ξ 1 = 0 := by
  have : Coef (ZMod l) l 1 := ⟨Fact.out, one_pos, by rw [pow_one]; exact ⟨RingEquiv.refl _⟩⟩
  let e : ∀ (R : Type) [CommRing R], Γ(Sp R, ⊤) ≃+* R := fun R _ =>
    (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv
  have hζ' : Prim (l ^ 1) ((e F).symm.toRingHom ζ) := by rw [pow_one]; exact hζ.map _
  obtain ⟨u, hu, H⟩ := kummer_field' (Λ := ZMod l) (l := l) (k := 1) F hζ' ξ
  refine ⟨e F u, (hu.map (e F)).ne_zero, fun F' _ φ s hs => H _ (specMapOfRingHom₂ φ) ((e F').symm s) ((e F').injective ?_)⟩
  have he : e F' (fn (specMapOfRingHom₂ φ) u) = φ (e F u) :=
    ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ)) u
  rw [he, pow_one, map_pow, RingEquiv.apply_symm_apply, hs]
end EtaleCohomologyTheory
end
end
