import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.AffineSpace
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.SpecialFibre
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ProjectiveObjects
import Gln.Functoriality.SmallRank.EtaleCohomology.Limits.ClopenCover
import Gln.Functoriality.SmallRank.EtaleCohomology.Limits.CofilteredBaseChange
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.IntegralSchemeVanishing
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.FieldExtensionLimit
import Mathlib
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.GluingLemmas
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.ConstantSheafRestriction
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.ProjectiveSpace
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.Basic
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z S : SmallScheme₂}

theorem acyc_transfer {f : X ⟶ Y} {K₁ K₂ : D Λ X} {L₁ L₂ : D Λ Y} (φ₁ : DerivedArrowOver f 0 K₁ L₁) (φ₂ : DerivedArrowOver f 0 K₂ L₂)
    (h₁ : φ₁.IsCartesianOfDegree) (h₂ : φ₂.IsCartesianOfDegree) (e : DerivedArrowOver (𝟙 Y) 0 L₁ L₂) (he : e.IsCartesianOfDegree) (ha : φ₁.Acyc) : φ₂.Acyc := by
  obtain ⟨α, hα⟩ := (h₂.bij (𝟙 X) f (Category.id_comp _) 0 0 (by omega) K₁).2 (φ₁.comp e f 0)
  have hα' : α.comp φ₂ f 0 = φ₁.comp e f 0 := hα
  have hc : (α.comp φ₂ f 0).IsCartesianOfDegree := by rw [hα']; exact h₁.comp he _ _
  have hαa : α.Acyc := ((DerivedArrowOver.isPush_iff_isCartesianOfDegree α).2 (DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ hc h₂)).acyc
  have hea : e.Acyc := ((DerivedArrowOver.isPush_iff_isCartesianOfDegree e).2 he).acyc
  have : (α.comp φ₂ f 0).Acyc := by rw [hα']; exact ha.comp hea _ _
  exact DerivedArrowOver.Acyc.of_comp_left _ _ this hαa

theorem gabber_comp {P : Type} [CommRing P] {Y A : SmallScheme₂} [IsQuasiCompactSeparated Y] (h : Sp P ⟶ Y) (i : A ⟶ Y) (hi : IsProEt i)
    {L : Type} [Field L] (η : Sp L ⟶ A) (w : Sp L ⟶ Sp P) (hη : IsAbsolutelyIntegrallyClosed η) (sq : IsPullback w η h i) {n : ℕ}
    [Tor Λ n] (K : D Λ (Sp P)) [K.IsGE 0] [K.IsLE 0] (H : D Λ Y) (φ : DerivedArrowOver h 0 K H) (hφ : φ.IsPush) :
    ∃ (M : ModuleCat.{0} Λ) (ψ : DerivedArrowOver (𝟙 A) 0 ((singleTerm₂ Λ A).obj ((cst Λ A).obj M)) ((derivedEtalePullback Λ i).obj H)),
      ψ.IsCartesianOfDegree ∧ ((derivedEtalePullback Λ i).obj H).IsLE 0 := by
  obtain ⟨φ', hbc⟩ := exists_isBC sq φ (DerivedArrowOver.cartesianArrow w K) (DerivedArrowOver.cartesianArrow i H) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hp' : φ'.IsPush := bcAlong_of_isProEt h i hi φ' φ _ _ hbc ⟨0, inferInstance⟩ hφ
  have hcl := hη.cl
  have : ((derivedEtalePullback Λ w).obj K).IsGE 0 := IsCartesianOfDegree.isGE (DerivedArrowOver.cart_isCartesianOfDegree w K) 0 0 rfl
  have : ((derivedEtalePullback Λ w).obj K).IsLE 0 := IsCartesianOfDegree.isLE (DerivedArrowOver.cart_isCartesianOfDegree w K) 0 0 rfl
  obtain ⟨FL, b, hb⟩ := exists_single_isCartesianOfDegree ((derivedEtalePullback Λ w).obj K) 0
  have : (cst Λ (Sp L)).IsEquivalence := cst_isEquivalence
  obtain ⟨M, ⟨e⟩⟩ : ∃ M, Nonempty ((cst Λ (Sp L)).obj M ≅ FL) :=
    ⟨_, ⟨(cst Λ (Sp L)).objObjPreimageIso FL⟩⟩
  have hb' : (b.comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map e.hom)) (𝟙 _) 0).IsPush :=
    (DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 (hb.comp ((DerivedArrowOver.ofD₀_isCartesianOfDegree _).2 inferInstance) _ _)
  have hθ : ((b.comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map e.hom)) (𝟙 _) 0).comp (DerivedArrowOver.cst η M) η 0).IsPush :=
    hb'.comp (hη.isPush M) _ _
  obtain ⟨ψ', hψ'⟩ := (hp'.bij (𝟙 A) η (Category.comp_id _) 0 0 (by omega) _).2
    ((b.comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map e.hom)) (𝟙 _) 0).comp (DerivedArrowOver.cst η M) η 0)
  obtain ⟨ψ, hψ⟩ := (hθ.bij (𝟙 A) η (Category.comp_id _) 0 0 (by omega) _).2 φ'
  have c' : ψ'.IsCartesianOfDegree := by
    have e1 : φ'.comp ψ' η 0 = (b.comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map e.hom)) (𝟙 _) 0).comp (DerivedArrowOver.cst η M) η 0 := hψ'
    have : (φ'.comp ψ' η 0).IsPush := e1 ▸ hθ
    exact (DerivedArrowOver.isPush_iff_isCartesianOfDegree _).1 (DerivedArrowOver.IsPush.of_comp _ _ this hp')
  have c : ψ.IsCartesianOfDegree := by
    have e1 : ((b.comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map e.hom)) (𝟙 _) 0).comp (DerivedArrowOver.cst η M) η 0).comp ψ η 0 = φ' := hψ
    have : (((b.comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map e.hom)) (𝟙 _) 0).comp (DerivedArrowOver.cst η M) η 0).comp ψ η 0).IsPush :=
      e1 ▸ hp'
    exact (DerivedArrowOver.isPush_iff_isCartesianOfDegree _).1 (DerivedArrowOver.IsPush.of_comp _ _ this hθ)
  exact ⟨M, ψ, c, IsCartesianOfDegree.isLE c' 0 0 rfl⟩

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z S : SmallScheme₂}

theorem DerivedArrowOver.ofSh_zero {f : X ⟶ Y} {F : Sh Λ X} {G : Sh Λ Y} : DerivedArrowOver.ofSh (0 : (pb Λ f).obj G ⟶ F) = 0 := by
  have := DerivedArrowOver.ofSh_add (0 : (pb Λ f).obj G ⟶ F) 0
  rw [add_zero] at this
  calc DerivedArrowOver.ofSh (0 : (pb Λ f).obj G ⟶ F) = DerivedArrowOver.ofSh 0 + DerivedArrowOver.ofSh 0 - DerivedArrowOver.ofSh 0 := by abel
    _ = 0 := by rw [← this, sub_self]

theorem mono_of_push {P : SmallScheme₂} (g : P ⟶ X) [Surjective g] {F G : Sh Λ X}
    (θ : DerivedArrowOver g 0 ((singleTerm₂ Λ P).obj ((pb Λ g).obj F)) ((singleTerm₂ Λ X).obj G)) (u' : (pb Λ (𝟙 X)).obj F ⟶ G)
    (hu : θ.comp (DerivedArrowOver.ofSh u') g 0 = DerivedArrowOver.ofSh (𝟙 _)) : Mono ((etalePullbackIdIso Λ X).inv.app F ≫ u') := by
  refine Preadditive.mono_of_cancel_zero _ fun {F'} t ht => ?_
  have h1 : (pb Λ (𝟙 X)).map t ≫ u' = 0 := by
    have hn : (pb Λ (𝟙 X)).map t ≫ (etalePullbackIdIso Λ X).hom.app F = (etalePullbackIdIso Λ X).hom.app F' ≫ t :=
      (etalePullbackIdIso Λ X).hom.naturality t
    calc (pb Λ (𝟙 X)).map t ≫ u' = ((pb Λ (𝟙 X)).map t ≫ (etalePullbackIdIso Λ X).hom.app F) ≫ (etalePullbackIdIso Λ X).inv.app F ≫ u' := by
          rw [Category.assoc, Iso.hom_inv_id_app_assoc]
      _ = 0 := by rw [hn, Category.assoc, ht, comp_zero]
  have h2 : (DerivedArrowOver.ofSh u').comp (DerivedArrowOver.ofSh ((etalePullbackIdIso Λ X).hom.app F' ≫ t)) (𝟙 X) 0 = 0 := by
    rw [DerivedArrowOver.ofSh_comp _ _ (Category.comp_id _), Functor.map_comp, Category.assoc, h1, comp_zero, comp_zero,
      DerivedArrowOver.ofSh_zero]
  have h3 : (DerivedArrowOver.ofSh (𝟙 ((pb Λ g).obj F))).comp (DerivedArrowOver.ofSh ((etalePullbackIdIso Λ X).hom.app F' ≫ t)) g 0 = 0 := by
    rw [← hu, DerivedArrowOver.comp_assoc θ (DerivedArrowOver.ofSh u') _ (a := 0) (b := 0) (c := 0) (Category.comp_id _) (Category.comp_id _)
      (Category.comp_id _) rfl rfl rfl, h2, DerivedArrowOver.comp_zero]
  rw [DerivedArrowOver.ofSh_comp _ _ (Category.comp_id _), ← DerivedArrowOver.ofSh_zero] at h3
  have h4 := DerivedArrowOver.ofSh_bij.1 h3
  rw [Category.comp_id, Functor.map_comp, ← Category.assoc] at h4
  have h5 : (pb Λ g).map t = 0 := by
    rw [← cancel_epi ((pbComp Λ g (𝟙 X) g (Category.comp_id _)).inv.app F' ≫ (pb Λ g).map ((etalePullbackIdIso Λ X).hom.app F')),
      h4, comp_zero]
  have hm := mono_unit (Λ := Λ) g F
  have h6 := (etalePullbackPushAdj Λ g).unit.naturality t
  rw [Functor.id_map, Functor.comp_map, h5, Functor.map_zero, comp_zero] at h6
  exact (cancel_mono ((etalePullbackPushAdj Λ g).unit.app F)).1 (h6.trans zero_comp.symm)

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory

theorem loc_of_isPullback {T T' : SmallScheme₂} {R R' : Type} [CommRing R] [CommRing R'] [Algebra R R'] (M : Submonoid R)
    [IsLocalization M R'] {a : T' ⟶ T} {b : T' ⟶ Sp R'} {c : T ⟶ Sp R} [IsAffine T]
    (sq : IsPullback a b c (specMapOfRingHom₂ (algebraMap R R'))) {A B : Type} [CommRing A] [CommRing B]
    (eA : Γ(T, ⊤) ≃+* A) (eB : Γ(T', ⊤) ≃+* B) (ψ : R →+* A) (φ : A →+* B)
    (hψ : ∀ r, ψ r = eA (c.appTop ((Scheme.ΓSpecIso (.of R)).inv r)))
    (hφ : ∀ x, φ (eA x) = eB (a.appTop x)) :
    letI := φ.toAlgebra; IsLocalization (M.map ψ) B := by
  let f : R →+* Γ(T, ⊤) := ((Scheme.ΓSpecIso (.of R)).inv ≫ c.appTop).hom
  have h2 : IsPushout (CommRingCat.ofHom f) (CommRingCat.ofHom (algebraMap R R')) a.appTop
      ((Scheme.ΓSpecIso (.of R')).inv ≫ b.appTop) :=
    (isPushout_appTop_of_isPullback sq).of_iso (Scheme.ΓSpecIso (.of R)) (Iso.refl _) (Scheme.ΓSpecIso (.of R'))
      (Iso.refl _) (by simp [f]) (by simp [Scheme.ΓSpecIso_naturality]) (by simp) (by simp)
  let Sₘ := Localization (M.map f)
  let fₘ : R' →+* Sₘ := IsLocalization.map Sₘ f M.le_comap_map
  have h3 := CommRingCat.isPushout_of_isLocalization (Sₘ := Sₘ) f fₘ (IsLocalization.map_comp _) M
  let e := IsPushout.isoIsPushout _ _ h3 h2
  have he : ∀ x, e.hom (algebraMap Γ(T, ⊤) Sₘ x) = a.appTop x := fun x =>
    congr($(IsPushout.inl_isoIsPushout_hom _ _ h3 h2).hom x)
  letI := a.appTop.hom.toAlgebra
  have h4 : IsLocalization (M.map f) Γ(T', ⊤) := IsLocalization.isLocalization_of_algEquiv (M.map f)
    (AlgEquiv.ofRingEquiv (f := e.commRingCatIsoToRingEquiv) he)
  letI i5 : Algebra A Γ(T', ⊤) := ((algebraMap Γ(T, ⊤) Γ(T', ⊤)).comp eA.symm.toRingHom).toAlgebra
  have h5 : IsLocalization ((M.map f).map eA) Γ(T', ⊤) :=
    IsLocalization.isLocalization_of_base_ringEquiv (M.map f) Γ(T', ⊤) eA
  have h6 := (IsLocalization.isLocalization_iff_of_ringEquiv ((M.map f).map eA) eB).1 h5
  have key : φ = eB.toRingHom.comp ((algebraMap Γ(T, ⊤) Γ(T', ⊤)).comp eA.symm.toRingHom) := by
    ext x; obtain ⟨x, rfl⟩ := eA.surjective x; simp [hφ]; rfl
  have key2 : M.map ψ = (M.map f).map eA := by
    ext x; simp only [Submonoid.mem_map]
    constructor
    · rintro ⟨r, hr, rfl⟩; exact ⟨_, ⟨r, hr, rfl⟩, (hψ r).symm⟩
    · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩; exact ⟨r, hr, hψ r⟩
  rw [key, key2]
  exact h6

theorem loc_open' {T T' : SmallScheme₂} {R R' : Type} [CommRing R] [CommRing R'] [Algebra R R'] (M : Submonoid R)
    [IsLocalization M R'] {a : T' ⟶ T} {b : T' ⟶ Sp R'} {c : T ⟶ Sp R}
    (sq : IsPullback a b c (specMapOfRingHom₂ (algebraMap R R'))) {W : T.Opens} (hW : IsAffineOpen W) (e) :
    letI := (a.appLE (W.ι ''ᵁ ⊤) ((a ⁻¹ᵁ W).ι ''ᵁ ⊤) e).hom.toAlgebra
    IsLocalization (M.map ((Scheme.ΓSpecIso (.of R)).inv ≫ c.appLE ⊤ (W.ι ''ᵁ ⊤) le_top).hom)
      Γ(T', (a ⁻¹ᵁ W).ι ''ᵁ ⊤) := by
  have : IsAffine W := hW
  exact loc_of_isPullback M ((isPullback_morphismRestrict a W).paste_vert sq) (RingEquiv.refl _)
    (RingEquiv.refl _) _ _ (fun r => rfl)
    (fun x => by rw [morphismRestrict_appTop]; rfl)

theorem loc_congr {T T' : SmallScheme₂} {R : Type} [CommRing R] (M : Submonoid R) (a : T' ⟶ T) (c : T ⟶ Sp R)
    {U U' : T.Opens} (hU : U = U') {V V' : T'.Opens} (hV : V = V') (e : V ≤ a ⁻¹ᵁ U) :
    (letI := (a.appLE U V e).hom.toAlgebra;
      IsLocalization (M.map ((Scheme.ΓSpecIso (.of R)).inv ≫ c.appLE ⊤ U le_top).hom) Γ(T', V)) →
    (letI := (a.appLE U' V' (hU ▸ hV ▸ e)).hom.toAlgebra;
      IsLocalization (M.map ((Scheme.ΓSpecIso (.of R)).inv ≫ c.appLE ⊤ U' le_top).hom) Γ(T', V')) := by
  subst hU hV; exact id

theorem loc_open {T T' : SmallScheme₂} {R R' : Type} [CommRing R] [CommRing R'] [Algebra R R'] (M : Submonoid R)
    [IsLocalization M R'] {a : T' ⟶ T} {b : T' ⟶ Sp R'} {c : T ⟶ Sp R}
    (sq : IsPullback a b c (specMapOfRingHom₂ (algebraMap R R'))) {W : T.Opens} (hW : IsAffineOpen W) :
    letI := (a.appLE W (a ⁻¹ᵁ W) le_rfl).hom.toAlgebra
    IsLocalization (M.map ((Scheme.ΓSpecIso (.of R)).inv ≫ c.appLE ⊤ W le_top).hom) Γ(T', a ⁻¹ᵁ W) :=
  loc_congr M a c W.ι_image_top (a ⁻¹ᵁ W).ι_image_top _
    (loc_open' M sq hW (by rw [W.ι_image_top, (a ⁻¹ᵁ W).ι_image_top]))

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory

theorem idem_isIntegral {P : Type} [CommRing P] {e : P} (he : IsIdempotentElem e) : IsIntegral ℤ e := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.X, (Polynomial.monic_X_pow 2).sub_of_left ?_, ?_⟩
  · rw [Polynomial.degree_X, Polynomial.degree_X_pow]; decide
  · simp [sq, he.eq]

theorem idem_unit_eq_one {B : Type} [CommRing B] {u : B} (h : IsIdempotentElem u) (hu : IsUnit u) : u = 1 :=
  hu.mul_left_cancel (by rw [h.eq, mul_one])

theorem idemLoc_one {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (M : Submonoid A) [IsLocalization M B]
    (hM : ∀ m ∈ M, IsIdempotentElem m) {m : A} (hm : m ∈ M) : algebraMap A B m = 1 :=
  idem_unit_eq_one ((hM m hm).map _) (IsLocalization.map_units B ⟨m, hm⟩)

theorem idemLoc_surj {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (M : Submonoid A) [IsLocalization M B]
    (hM : ∀ m ∈ M, IsIdempotentElem m) : Function.Surjective (algebraMap A B) := by
  intro b
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective M b
  refine ⟨a, ?_⟩
  rw [eq_comm, IsLocalization.mk'_eq_iff_eq_mul, idemLoc_one M hM s.2, mul_one]

theorem idemCompl_idem {R : Type} [CommRing R] (𝔭 : PrimeSpectrum R) : ∀ m ∈ idemCompl 𝔭, IsIdempotentElem m :=
  fun _ h => h.1

theorem idemCompl_or {R : Type} [CommRing R] (𝔭 : PrimeSpectrum R) {e : R} (he : IsIdempotentElem e) :
    e ∈ idemCompl 𝔭 ∨ 1 - e ∈ idemCompl 𝔭 := by
  by_cases h : e ∈ 𝔭.asIdeal
  · refine Or.inr ⟨he.one_sub, fun h' => 𝔭.2.ne_top ((Ideal.eq_top_iff_one _).2 ?_)⟩
    simpa using 𝔭.asIdeal.add_mem h h'
  · exact Or.inl ⟨he, h⟩

section prod
variable {ι : Type} (K : ι → Type) [∀ i, Field (K i)]

theorem pi_unit_idem (a : ∀ i, K i) : ∃ u e : (∀ i, K i), IsUnit u ∧ IsIdempotentElem e ∧ a = u * e := by
  classical
  refine ⟨fun i => if a i = 0 then 1 else a i, fun i => if a i = 0 then 0 else 1, ?_, ?_, ?_⟩
  · refine isUnit_iff_exists_inv.2 ⟨fun i => if a i = 0 then 1 else (a i)⁻¹, funext fun i => ?_⟩
    simp only [Pi.mul_apply, Pi.one_apply]; split_ifs with h <;> simp [h]
  · funext i; simp only [Pi.mul_apply]; split_ifs <;> simp
  · funext i; simp only [Pi.mul_apply]; split_ifs with h <;> simp [h]

theorem pi_root [∀ i, IsAlgClosed (K i)] (q : Polynomial (∀ i, K i)) (hq : q.Monic) (hd : q.natDegree ≠ 0) : ∃ r, q.eval r = 0 := by
  choose r hr using fun i => IsAlgClosed.exists_root (q.map (Pi.evalRingHom K i)) (by
    rw [Polynomial.degree_eq_natDegree (hq.map _).ne_zero, (hq.natDegree_map _)]; exact_mod_cast hd)
  refine ⟨r, funext fun i => ?_⟩
  change Pi.evalRingHom K i (q.eval r) = 0
  rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map]; exact hr i

abbrev ProductIntegralClosureInt := integralClosure ℤ (∀ i, K i)

variable {K} (𝔭 : PrimeSpectrum (ProductIntegralClosureInt K))

abbrev ProductLocalization := Localization (Algebra.algebraMapSubmonoid (∀ i, K i) (idemCompl 𝔭))

theorem isIdempotentElem_of_mem_algebraMapSubmonoid_idemCompl : ∀ m ∈ Algebra.algebraMapSubmonoid (∀ i, K i) (idemCompl 𝔭), IsIdempotentElem m := by
  rintro _ ⟨m, hm, rfl⟩; exact hm.1.map _

theorem algebraMap_PL_surjective : Function.Surjective (algebraMap (∀ i, K i) (ProductLocalization 𝔭)) := idemLoc_surj _ (isIdempotentElem_of_mem_algebraMapSubmonoid_idemCompl 𝔭)

theorem algebraMap_PL_eq_one_of_mem_idemCompl {m : ProductIntegralClosureInt K} (hm : m ∈ idemCompl 𝔭) : algebraMap (∀ i, K i) (ProductLocalization 𝔭) (algebraMap (ProductIntegralClosureInt K) _ m) = 1 :=
  idemLoc_one _ (isIdempotentElem_of_mem_algebraMapSubmonoid_idemCompl 𝔭) ⟨m, hm, rfl⟩

theorem isField_PL : IsField (ProductLocalization 𝔭) := by
  refine ⟨⟨0, 1, fun h => ?_⟩, mul_comm, fun {x} hx => ?_⟩
  · have h1 : algebraMap (∀ i, K i) (ProductLocalization 𝔭) 1 = 0 := by rw [map_one]; exact h.symm
    obtain ⟨⟨_, m, hm, rfl⟩, h'⟩ := (IsLocalization.map_eq_zero_iff (Algebra.algebraMapSubmonoid (∀ i, K i) (idemCompl 𝔭)) (ProductLocalization 𝔭) 1).1 h1
    have : m = 0 := Subtype.ext (by simpa using h')
    exact hm.2 (this ▸ 𝔭.asIdeal.zero_mem)
  · obtain ⟨a, rfl⟩ := algebraMap_PL_surjective 𝔭 x
    obtain ⟨u, e, hu, he, rfl⟩ := pi_unit_idem K a
    let e' : ProductIntegralClosureInt K := ⟨e, idem_isIntegral he⟩
    have he' : IsIdempotentElem e' := Subtype.ext he.eq
    rcases idemCompl_or 𝔭 he' with h | h
    · obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.1 (hu.map (algebraMap (∀ i, K i) (ProductLocalization 𝔭)))
      refine ⟨v, ?_⟩
      rw [map_mul, show e = algebraMap (ProductIntegralClosureInt K) _ e' from rfl, algebraMap_PL_eq_one_of_mem_idemCompl 𝔭 h, mul_one, hv]
    · exfalso; apply hx
      have h1 := algebraMap_PL_eq_one_of_mem_idemCompl 𝔭 h
      simp only [map_sub, map_one] at h1
      change 1 - algebraMap _ (ProductLocalization 𝔭) e = 1 at h1
      rw [map_mul, sub_eq_self.mp h1, mul_zero]

end prod
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory

theorem exists_affine_surj (X : SmallScheme₂) [CompactSpace X] : ∃ (B : Type) (_ : CommRing B) (p : Sp B ⟶ X), Surjective p := by
  let 𝒰 := X.affineCover.finiteSubcover
  let Z := ∐ 𝒰.X
  refine ⟨Γ(Z, ⊤), inferInstance, Z.isoSpec.inv ≫ Sigma.desc 𝒰.f, ⟨fun x => ?_⟩⟩
  obtain ⟨j, y, rfl⟩ := 𝒰.exists_eq x
  refine ⟨Z.isoSpec.hom (Sigma.ι 𝒰.X j y), ?_⟩
  show (Z.isoSpec.inv ≫ Sigma.desc 𝒰.f) (Z.isoSpec.hom (Sigma.ι 𝒰.X j y)) = _
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, Iso.hom_inv_id_assoc, Sigma.ι_desc]

def ResidueFieldAlgebraicClosure (B : Type) [CommRing B] (q : PrimeSpectrum B) : Type := AlgebraicClosure q.asIdeal.ResidueField

instance (B : Type) [CommRing B] (q : PrimeSpectrum B) : Field (ResidueFieldAlgebraicClosure B q) :=
  inferInstanceAs (Field (AlgebraicClosure q.asIdeal.ResidueField))

instance (B : Type) [CommRing B] (q : PrimeSpectrum B) : IsAlgClosed (ResidueFieldAlgebraicClosure B q) :=
  inferInstanceAs (IsAlgClosed (AlgebraicClosure q.asIdeal.ResidueField))

instance (B : Type) [CommRing B] (q : PrimeSpectrum B) : Algebra q.asIdeal.ResidueField (ResidueFieldAlgebraicClosure B q) :=
  inferInstanceAs (Algebra q.asIdeal.ResidueField (AlgebraicClosure q.asIdeal.ResidueField))

def gφ (B : Type) [CommRing B] : B →+* (∀ q, ResidueFieldAlgebraicClosure B q) :=
  RingHom.pi fun q => (algebraMap q.asIdeal.ResidueField (ResidueFieldAlgebraicClosure B q)).comp (algebraMap B _)

theorem gφ_surj (B : Type) [CommRing B] : Surjective (specMapOfRingHom₂ (gφ B)) := by
  refine ⟨fun (q : PrimeSpectrum B) => ⟨PrimeSpectrum.comap (Pi.evalRingHom (ResidueFieldAlgebraicClosure B) q) ⟨⊥, Ideal.isPrime_bot⟩, ?_⟩⟩
  refine PrimeSpectrum.ext (Ideal.ext fun x => ?_)
  change x ∈ Ideal.comap (gφ B) (Ideal.comap (Pi.evalRingHom (ResidueFieldAlgebraicClosure B) q) ⊥) ↔ _
  rw [Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_bot]
  have := q.isPrime
  change algebraMap _ (ResidueFieldAlgebraicClosure B q) (algebraMap B q.asIdeal.ResidueField x) = 0 ↔ _
  rw [map_eq_zero_iff (algebraMap q.asIdeal.ResidueField (ResidueFieldAlgebraicClosure B q)) (RingHom.injective _),
    Ideal.algebraMap_residueField_eq_zero]

theorem exists_integrallyClosed_factorization (X : SmallScheme₂) [IsQuasiCompactSeparated X] : ∃ (B : Type) (_ : CommRing B) (Y : SmallScheme₂) (h : Sp (∀ q, ResidueFieldAlgebraicClosure B q) ⟶ Y) (ν : Y ⟶ X)
    (y : Y ⟶ Sp (ProductIntegralClosureInt (ResidueFieldAlgebraicClosure B))), IsIntegralHom ν ∧ Surjective (h ≫ ν) ∧
    h ≫ y = specMapOfRingHom₂ (algebraMap (ProductIntegralClosureInt (ResidueFieldAlgebraicClosure B)) (∀ q, ResidueFieldAlgebraicClosure B q)) ∧ IsAffineHom h ∧ ∀ V : X.affineOpens,
      Function.Injective (h.appLE (ν ⁻¹ᵁ V) (h ⁻¹ᵁ ν ⁻¹ᵁ V) le_rfl).hom ∧
      ∀ q, (h.appLE (ν ⁻¹ᵁ V) (h ⁻¹ᵁ ν ⁻¹ᵁ V) le_rfl).hom.IsIntegralElem q →
        q ∈ (h.appLE (ν ⁻¹ᵁ V) (h ⁻¹ᵁ ν ⁻¹ᵁ V) le_rfl).hom.range := by
  obtain ⟨B, _, p, hp⟩ := exists_affine_surj X
  let g : Sp (∀ q, ResidueFieldAlgebraicClosure B q) ⟶ X := specMapOfRingHom₂ (gφ B) ≫ p
  haveI := gφ_surj B
  have hg : Surjective g := inferInstance
  haveI : IsAffineHom (g ≫ terminal.from X) := isAffineHom_of_isAffine _
  haveI : IsAffineHom g := IsAffineHom.of_comp g (terminal.from X)
  haveI : IsIntegralHom (specMapOfRingHom₂ (algebraMap ℤ (ProductIntegralClosureInt (ResidueFieldAlgebraicClosure B)))) :=
    IsIntegralHom.SpecMap_iff.mpr fun x => by
      obtain ⟨p, hp, hpx⟩ := x.2
      refine ⟨p, hp, Subtype.val_injective ?_⟩
      have : (ProductIntegralClosureInt (ResidueFieldAlgebraicClosure B)).val.toRingHom (p.eval₂ (algebraMap ℤ _) x) = 0 := by
        rw [Polynomial.hom_eval₂]
        exact (congrArg (fun f => p.eval₂ f x.1) (RingHom.ext_int _ _)).trans hpx
      exact this
  haveI : IsIntegralHom (pullback.fst (specZIsTerminal.from X) (specMapOfRingHom₂ (algebraMap ℤ (ProductIntegralClosureInt (ResidueFieldAlgebraicClosure B))))) :=
    inferInstance
  let f₁ : Sp (∀ q, ResidueFieldAlgebraicClosure B q) ⟶ pullback (specZIsTerminal.from X) (specMapOfRingHom₂ (algebraMap ℤ (ProductIntegralClosureInt (ResidueFieldAlgebraicClosure B)))) :=
    pullback.lift g (specMapOfRingHom₂ (algebraMap (ProductIntegralClosureInt (ResidueFieldAlgebraicClosure B)) _)) (specZIsTerminal.hom_ext _ _)
  have H : g = f₁ ≫ pullback.fst _ _ := (pullback.lift_fst _ _ _).symm
  refine ⟨B, inferInstance, g.normalization, g.toNormalization, g.fromNormalization,
    g.normalizationDesc f₁ (pullback.fst _ _) H ≫ pullback.snd _ _, inferInstance,
    by rw [Scheme.Hom.toNormalization_fromNormalization]; exact hg, by
      rw [Scheme.Hom.toNormalization_normalizationDesc_assoc]; exact pullback.lift_snd _ _ _, inferInstance, fun V => ?_⟩
  have hV : IsAffineOpen (V : X.Opens) := V.2
  have e : g ⁻¹ᵁ (V : X.Opens) = g.toNormalization ⁻¹ᵁ g.fromNormalization ⁻¹ᵁ V := by
    rw [← Scheme.Hom.comp_preimage, Scheme.Hom.toNormalization_fromNormalization]
  refine (g.toNormalization.appLE_congr e.le rfl e (fun {R S} (f : R ⟶ S) => Function.Injective f.hom ∧
    ∀ q, f.hom.IsIntegralElem q → q ∈ f.hom.range)).1 ?_
  rw [← g.normalizationObjIso_hom_val hV]
  letI := (g.app V).hom.toAlgebra
  refine ⟨fun a b hab => (ConcreteCategory.bijective_of_isIso (g.normalizationObjIso hV).hom).1
    (Subtype.val_injective hab), fun q ⟨P, hPm, hP⟩ => ?_⟩
  have h1 : q ∈ integralClosure (integralClosure Γ(X, V) Γ(Sp (∀ q, ResidueFieldAlgebraicClosure B q), g ⁻¹ᵁ V)) Γ(Sp (∀ q, ResidueFieldAlgebraicClosure B q), g ⁻¹ᵁ V) :=
    ⟨P.map (g.normalizationObjIso hV).hom.hom, hPm.map _, by rw [Polynomial.eval₂_map]; exact hP⟩
  rw [integralClosure_idem] at h1
  obtain ⟨c, hc⟩ := Algebra.mem_bot.1 h1
  refine ⟨(g.normalizationObjIso hV).inv c, ?_⟩
  simpa using hc

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory

theorem idem_mul_eval₂ {C Q : Type} [CommRing C] [CommRing Q] (α : C →+* Q) {τ : Q} (hτ : IsIdempotentElem τ) (x : Q)
    (p : Polynomial C) : τ * p.eval₂ α (τ * x) = τ * p.eval₂ α x := by
  simp only [Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases i with _ | n
  · simp
  · rw [mul_pow, hτ.pow_succ_eq n, mul_left_comm (α _), ← mul_assoc τ τ, hτ.eq]

theorem injective_and_integrallyClosed_localization_idempotents {R C Q C' L' : Type} [CommRing R] [CommRing C] [CommRing Q] [CommRing C'] [CommRing L']
    (ρ : R →+* C) (α : C →+* Q) (S : Submonoid R) (hS : ∀ s ∈ S, IsIdempotentElem s)
    (hα : Function.Injective α) (hcl : ∀ q, α.IsIntegralElem q → q ∈ α.range)
    [Algebra C C'] [IsLocalization (S.map ρ) C'] [Algebra Q L'] [IsLocalization (S.map (α.comp ρ)) L']
    (ψ : C' →+* L') (hψ : ψ.comp (algebraMap C C') = (algebraMap Q L').comp α) :
    Function.Injective ψ ∧ ∀ y, ψ.IsIntegralElem y → y ∈ ψ.range := by
  have hS1 : ∀ m ∈ S.map ρ, IsIdempotentElem m := by rintro _ ⟨s, hs, rfl⟩; exact (hS s hs).map ρ
  have hS2 : ∀ m ∈ S.map (α.comp ρ), IsIdempotentElem m := by rintro _ ⟨s, hs, rfl⟩; exact (hS s hs).map _
  have hsC := idemLoc_surj (S.map ρ) (B := C') hS1
  have hsQ := idemLoc_surj (S.map (α.comp ρ)) (B := L') hS2
  have hψ' : ∀ c, ψ (algebraMap C C' c) = algebraMap Q L' (α c) := fun c => congr($hψ c)
  refine ⟨(injective_iff_map_eq_zero ψ).2 fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨c, rfl⟩ := hsC x
    rw [hψ', IsLocalization.map_eq_zero_iff (S.map (α.comp ρ))] at hx
    obtain ⟨⟨_, s, hs, rfl⟩, h⟩ := hx
    rw [IsLocalization.map_eq_zero_iff (S.map ρ)]
    exact ⟨⟨ρ s, s, hs, rfl⟩, hα (by rw [map_mul, map_zero]; exact h)⟩
  · obtain ⟨F, hFm, hF⟩ := hy
    obtain ⟨G, hGF, -, hGm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
      ((Polynomial.lifts_iff_coeff_lifts F).2 fun n => hsC _) hFm
    obtain ⟨q, rfl⟩ := hsQ y
    have h0 : algebraMap Q L' (G.eval₂ α q) = 0 := by
      rw [Polynomial.hom_eval₂, ← hψ, ← Polynomial.eval₂_map, hGF]; exact hF
    rw [IsLocalization.map_eq_zero_iff (S.map (α.comp ρ))] at h0
    obtain ⟨⟨_, t, ht, rfl⟩, h⟩ := h0
    have hτ : IsIdempotentElem (α (ρ t)) := ((hS t ht).map ρ).map α
    have h' : α (ρ t) * G.eval₂ α q = 0 := h
    obtain ⟨c, hc⟩ := hcl (α (ρ t) * q) ⟨Polynomial.X * G, Polynomial.monic_X.mul hGm, by
      have e : (α (ρ t) * q) * G.eval₂ α (α (ρ t) * q) = q * (α (ρ t) * G.eval₂ α (α (ρ t) * q)) := by ring
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_X, e, idem_mul_eval₂ α hτ, h', mul_zero]⟩
    refine ⟨algebraMap C C' c, ?_⟩
    rw [hψ', hc, map_mul, show α (ρ t) = (α.comp ρ) t from rfl, idemLoc_one _ hS2 ⟨t, ht, rfl⟩, one_mul]

theorem mem_range_comp_of_isIntegralElem_of_bijective {C B B' : Type} [CommRing C] [CommRing B] [CommRing B'] (ψ : C →+* B) (e : B →+* B')
    (he : Function.Bijective e) (h : ∀ y, ψ.IsIntegralElem y → y ∈ ψ.range) :
    ∀ y, (e.comp ψ).IsIntegralElem y → y ∈ (e.comp ψ).range := by
  intro y ⟨p, hpm, hp⟩
  obtain ⟨y, rfl⟩ := he.2 y
  obtain ⟨c, rfl⟩ := h y ⟨p, hpm, he.1 (by rw [Polynomial.hom_eval₂, map_zero]; exact hp)⟩
  exact ⟨c, rfl⟩

theorem integrallyClosed_range_away {C D L : Type} [CommRing C] [CommRing D] [CommRing L] [Algebra C D] (f : C)
    [IsLocalization.Away f D] (ψ : D →+* L)
    (h : ∀ y, (ψ.comp (algebraMap C D)).IsIntegralElem y → y ∈ (ψ.comp (algebraMap C D)).range) :
    ∀ y, ψ.IsIntegralElem y → y ∈ ψ.range := by
  intro y hy
  letI := ψ.toAlgebra
  letI : Algebra C L := (ψ.comp (algebraMap C D)).toAlgebra
  haveI : IsScalarTower C D L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨⟨m, hm⟩, hmy⟩ := IsIntegral.exists_multiple_integral_of_isLocalization (Submonoid.powers f) (Rₘ := D) y hy
  obtain ⟨c, hc⟩ := h _ hmy
  refine ⟨IsLocalization.mk' D c ⟨m, hm⟩, ?_⟩
  have hu : IsUnit (ψ (algebraMap C D m)) := (IsLocalization.map_units D ⟨m, hm⟩).map ψ
  apply hu.mul_left_cancel
  rw [← map_mul, mul_comm, IsLocalization.mk'_spec]
  exact hc.trans rfl

theorem mem_range_of_span {C L : Type} [CommRing C] [CommRing L] (φ : C →+* L) (s : Set C) (hs : Ideal.span s = ⊤)
    (y : L) (H : ∀ f ∈ s, ∃ n : ℕ, φ f ^ n * y ∈ φ.range) : y ∈ φ.range := by
  letI := φ.toAlgebra
  have := Submodule.mem_of_span_eq_top_of_smul_pow_mem (Subalgebra.toSubmodule (⊥ : Subalgebra C L)) s hs y
    fun ⟨f, hf⟩ => by
      obtain ⟨n, c, hc⟩ := H f hf
      exact ⟨n, Algebra.mem_bot.2 ⟨c, by rw [Algebra.smul_def, map_pow]; exact hc⟩⟩
  obtain ⟨c, hc⟩ := Algebra.mem_bot.1 this
  exact ⟨c, hc⟩

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
noncomputable section
namespace EtaleCohomologyTheory

abbrev genericFieldMap {A : SmallScheme₂} {L : Type} [Field L] (η : Sp L ⟶ A) (U : A.Opens) (h : ⊤ ≤ η ⁻¹ᵁ U) : Γ(A, U) →+* L :=
  (Scheme.ΓSpecIso (.of L)).hom.hom.comp (η.appLE U ⊤ h).hom

theorem genericFieldMap_res {A : SmallScheme₂} {L : Type} [Field L] (η : Sp L ⟶ A) {U V : A.Opens} (hVU : V ≤ U) (hU : ⊤ ≤ η ⁻¹ᵁ U)
    (hV : ⊤ ≤ η ⁻¹ᵁ V) : (genericFieldMap η V hV).comp (A.presheaf.map (homOfLE hVU).op).hom = genericFieldMap η U hU := by
  rw [genericFieldMap, genericFieldMap, RingHom.comp_assoc, ← CommRingCat.hom_comp, Scheme.Hom.map_appLE]

theorem basic_unit {A : SmallScheme₂} {L : Type} [Field L] (η : Sp L ⟶ A) {U : A.Opens} (hU : ⊤ ≤ η ⁻¹ᵁ U) (f : Γ(A, U))
    (hf : genericFieldMap η U hU f ≠ 0) : ⊤ ≤ η ⁻¹ᵁ A.basicOpen f := by
  have hu : IsUnit (η.appLE U ⊤ hU f) := by
    have := (Ne.isUnit hf).map (Scheme.ΓSpecIso (.of L)).inv.hom
    simpa using this
  have := Scheme.basicOpen_of_isUnit _ hu
  rw [Scheme.Hom.appLE, CommRingCat.comp_apply, Scheme.basicOpen_res] at this
  rw [Scheme.preimage_basicOpen]
  exact this.symm.le.trans inf_le_right

theorem genericFieldMap_zero {A : SmallScheme₂} {L : Type} [Field L] (η : Sp L ⟶ A) {U : A.Opens} (hU : ⊤ ≤ η ⁻¹ᵁ U) (f : Γ(A, U))
    (hf : ¬ ⊤ ≤ η ⁻¹ᵁ A.basicOpen f) : genericFieldMap η U hU f = 0 :=
  by_contra fun h => hf (basic_unit η hU f h)

theorem mem_range_genericFieldMap_of_isIntegralElem_of_cover {A : SmallScheme₂} {L : Type} [Field L] (η : Sp L ⟶ A) {ι : Type} (U : ι → A.affineOpens)
    (hU : ⨆ i, (U i : A.Opens) = ⊤)
    (hcl : ∀ i (h : ⊤ ≤ η ⁻¹ᵁ (U i : A.Opens)) y, (genericFieldMap η _ h).IsIntegralElem y → y ∈ (genericFieldMap η _ h).range)
    (V : A.Opens) (h : ⊤ ≤ η ⁻¹ᵁ V) (hV : IsAffineOpen V) (y : L) (hy : (genericFieldMap η V h).IsIntegralElem y) :
    y ∈ (genericFieldMap η V h).range := by
  refine of_affine_open_cover (P := fun V : A.affineOpens => ∀ (h : ⊤ ≤ η ⁻¹ᵁ V.1) y,
    (genericFieldMap η V.1 h).IsIntegralElem y → y ∈ (genericFieldMap η V.1 h).range) U hU ⟨V, hV⟩ ?_ ?_ hcl h y hy
  · intro W f hW
    change ∀ (hD : ⊤ ≤ η ⁻¹ᵁ A.basicOpen f) y, (genericFieldMap η (A.basicOpen f) hD).IsIntegralElem y →
      y ∈ (genericFieldMap η (A.basicOpen f) hD).range
    intro hD y hy
    have hW' : ⊤ ≤ η ⁻¹ᵁ W.1 := hD.trans (η.preimage_mono (A.basicOpen_le f))
    have := W.2.isLocalization_basicOpen f
    refine integrallyClosed_range_away f (genericFieldMap η _ hD) ?_ y hy
    intro y' hy'
    have := hW hW' y' (by rw [← genericFieldMap_res η (A.basicOpen_le f) hW' hD]; exact hy')
    rw [← genericFieldMap_res η (A.basicOpen_le f) hW' hD] at this
    exact this
  · intro W s hs H h y hy
    refine mem_range_of_span _ s hs y fun f hf => ?_
    by_cases hD : ⊤ ≤ η ⁻¹ᵁ A.basicOpen f
    · have hres := genericFieldMap_res η (A.basicOpen_le f) h hD
      have := W.2.isLocalization_basicOpen f
      have H' : ∀ (hD : ⊤ ≤ η ⁻¹ᵁ A.basicOpen f) y, (genericFieldMap η (A.basicOpen f) hD).IsIntegralElem y →
        y ∈ (genericFieldMap η (A.basicOpen f) hD).range := H ⟨f, hf⟩
      obtain ⟨d, hd⟩ := H' hD y (by
        obtain ⟨p, hpm, hp⟩ := hy
        refine ⟨p.map (A.presheaf.map (homOfLE (A.basicOpen_le f)).op).hom, hpm.map _, ?_⟩
        rw [Polynomial.eval₂_map, hres]; exact hp)
      obtain ⟨⟨c, _, n, rfl⟩, hc⟩ := IsLocalization.surj (Submonoid.powers f) d
      refine ⟨n, c, ?_⟩
      rw [← map_pow, ← hres, ← hd]
      exact (congr_arg (genericFieldMap η _ hD) hc.symm).trans ((map_mul _ _ _).trans (mul_comm _ _))
    · exact ⟨1, 0, by rw [map_zero, genericFieldMap_zero η h f hD, zero_pow one_ne_zero, zero_mul]⟩

theorem isAbsolutelyIntegrallyClosed_of_cover {A : SmallScheme₂} {L : Type} [Field L] [IsAlgClosed L] (η : Sp L ⟶ A) {ι : Type}
    (U : ι → A.affineOpens) (hU : ⨆ i, (U i : A.Opens) = ⊤)
    (hpt : ∀ i, Nontrivial Γ(A, U i) → ⊤ ≤ η ⁻¹ᵁ (U i : A.Opens))
    (hinj : ∀ i (h : ⊤ ≤ η ⁻¹ᵁ (U i : A.Opens)), Function.Injective (genericFieldMap η _ h))
    (hcl : ∀ i (h : ⊤ ≤ η ⁻¹ᵁ (U i : A.Opens)) y, (genericFieldMap η _ h).IsIntegralElem y → y ∈ (genericFieldMap η _ h).range) :
    IsAbsolutelyIntegrallyClosed η := by
  have hmem : ∀ a : A, ∃ i, a ∈ (U i : A.Opens) := fun a => by
    have : a ∈ (⨆ i, (U i : A.Opens)) := by rw [hU]; trivial
    exact Opens.mem_iSup.1 this
  have key : ∀ (O : A.Opens) (a : A), a ∈ O → η (IsLocalRing.closedPoint L) ∈ O := by
    intro O a ha
    obtain ⟨i, hi⟩ := hmem a
    have h := hpt i (haveI : Nonempty (U i : A.Opens) := ⟨⟨a, hi⟩⟩; inferInstance)
    obtain ⟨f, hfO, haf⟩ := (U i).2.exists_basicOpen_le ⟨a, ha⟩ hi
    have hf0 : genericFieldMap η _ h f ≠ 0 := fun h0 => by
      have := hinj i h (h0.trans (map_zero _).symm)
      rw [this, Scheme.basicOpen_zero] at haf; exact haf
    exact hfO (basic_unit η h f hf0 (show IsLocalRing.closedPoint L ∈ (⊤ : (Sp L).Opens) from trivial))
  have hcl' : closure ({η (IsLocalRing.closedPoint L)} : Set A) = Set.univ := Set.eq_univ_of_forall fun x =>
    mem_closure_iff.2 fun o ho hx => ⟨_, key ⟨o, ho⟩ x hx, rfl⟩
  have hirr : IrreducibleSpace A := (irreducibleSpace_def A).2 (by
    rw [Set.top_eq_univ, ← hcl']; exact isIrreducible_singleton.closure)
  have hred : IsReduced A := by
    have hR : ∀ i, _root_.IsReduced Γ(A, U i) := fun i => by
      rcases subsingleton_or_nontrivial Γ(A, U i) with h | h
      · exact ⟨fun x _ => Subsingleton.elim _ _⟩
      · exact isReduced_of_injective _ (hinj i (hpt i h))
    have : ∀ i, IsReduced ((A.openCoverOfIsOpenCover (fun i => (U i : A.Opens)) hU).X i) := fun i => by
      change IsReduced (U i : A.Opens).toScheme
      have : IsAffine (U i : A.Opens) := (U i).2
      have := hR i
      have : _root_.IsReduced Γ((U i : A.Opens), ⊤) := isReduced_of_injective (U i : A.Opens).topIso.hom.hom
        (U i : A.Opens).topIso.commRingCatIsoToRingEquiv.injective
      exact isReduced_of_isAffine_isReduced _
    exact IsReduced.of_openCover _ (A.openCoverOfIsOpenCover (fun i => (U i : A.Opens)) hU)
  exact ⟨‹_›, isIntegral_of_irreducibleSpace_of_isReduced A,
    (show IsGenericPoint (η (IsLocalRing.closedPoint L)) ⊤ from hcl').eq (genericPoint_spec A),
    fun V h hV y hy => mem_range_genericFieldMap_of_isIntegralElem_of_cover η U hU hcl V h hV y hy⟩

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
noncomputable section
namespace EtaleCohomologyTheory

theorem appLE_of_eq {X Y : SmallScheme₂} {f f' : X ⟶ Y} (hf : f = f') (U : Y.Opens) (V : X.Opens) (e e') :
    f.appLE U V e = f'.appLE U V e' := by subst hf; rfl

theorem piece {R P L : Type} [CommRing R] [CommRing P] [Field L] {Y A : SmallScheme₂} (h : Sp P ⟶ Y) (y : Y ⟶ Sp R)
    (𝔭 : PrimeSpectrum R) (i : A ⟶ Y) (z : A ⟶ Sp (Localization (idemCompl 𝔭)))
    (sq : IsPullback i z y (specMapOfRingHom₂ (algebraMap R _))) (w : Sp L ⟶ Sp P) (η : Sp L ⟶ A)
    (big : IsPullback w (η ≫ z) (h ≫ y) (specMapOfRingHom₂ (algebraMap R _))) (comm : η ≫ i = w ≫ h) [IsAffineHom h]
    {W : Y.Opens} (hW : IsAffineOpen W) (hN1 : Function.Injective (h.appLE W (h ⁻¹ᵁ W) le_rfl).hom)
    (hN2 : ∀ q, (h.appLE W (h ⁻¹ᵁ W) le_rfl).hom.IsIntegralElem q → q ∈ (h.appLE W (h ⁻¹ᵁ W) le_rfl).hom.range) :
    (Nontrivial Γ(A, i ⁻¹ᵁ W) → ⊤ ≤ η ⁻¹ᵁ i ⁻¹ᵁ W) ∧ ∀ h' : ⊤ ≤ η ⁻¹ᵁ i ⁻¹ᵁ W,
      Function.Injective (genericFieldMap η _ h') ∧ ∀ y, (genericFieldMap η _ h').IsIntegralElem y → y ∈ (genericFieldMap η _ h').range := by
  have hV : IsAffineOpen (h ⁻¹ᵁ W) := hW.preimage h
  have heq : w ⁻¹ᵁ h ⁻¹ᵁ W = η ⁻¹ᵁ i ⁻¹ᵁ W := by
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, comm]
  letI := (i.appLE W (i ⁻¹ᵁ W) le_rfl).hom.toAlgebra
  have L1 := loc_open (idemCompl 𝔭) sq hW
  letI := (w.appLE (h ⁻¹ᵁ W) (w ⁻¹ᵁ h ⁻¹ᵁ W) le_rfl).hom.toAlgebra
  have L2 := loc_open (idemCompl 𝔭) big hV
  have e2 : ((Scheme.ΓSpecIso (.of R)).inv ≫ (h ≫ y).appLE ⊤ (h ⁻¹ᵁ W) le_top).hom =
      (h.appLE W (h ⁻¹ᵁ W) le_rfl).hom.comp ((Scheme.ΓSpecIso (.of R)).inv ≫ y.appLE ⊤ W le_top).hom := by
    have E := Scheme.Hom.appLE_comp_appLE h y ⊤ W (h ⁻¹ᵁ W) le_top le_rfl
    rw [← CommRingCat.hom_comp, Category.assoc, E]
  rw [e2] at L2
  have hψ : (η.appLE (i ⁻¹ᵁ W) (w ⁻¹ᵁ h ⁻¹ᵁ W) heq.le).hom.comp (algebraMap Γ(Y, W) Γ(A, i ⁻¹ᵁ W)) =
      (algebraMap Γ(Sp P, h ⁻¹ᵁ W) Γ(Sp L, w ⁻¹ᵁ h ⁻¹ᵁ W)).comp (h.appLE W (h ⁻¹ᵁ W) le_rfl).hom := by
    change (η.appLE _ _ heq.le).hom.comp (i.appLE W _ le_rfl).hom = (w.appLE _ _ le_rfl).hom.comp (h.appLE W _ le_rfl).hom
    rw [← CommRingCat.hom_comp, ← CommRingCat.hom_comp, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE,
      appLE_of_eq comm]
  obtain ⟨hinj, hcl⟩ := injective_and_integrallyClosed_localization_idempotents ((Scheme.ΓSpecIso (.of R)).inv ≫ y.appLE ⊤ W le_top).hom
    (h.appLE W (h ⁻¹ᵁ W) le_rfl).hom (idemCompl 𝔭) (idemCompl_idem 𝔭) hN1 hN2 _ hψ
  refine ⟨fun hnt => ?_, fun h' => ?_⟩
  · have hsub : ∀ x : Sp L, x = IsLocalRing.closedPoint L := fun x => Subsingleton.elim _ _
    by_cases hc : IsLocalRing.closedPoint L ∈ w ⁻¹ᵁ h ⁻¹ᵁ W
    · exact fun x _ => heq.le (hsub x ▸ hc)
    · have hb : w ⁻¹ᵁ h ⁻¹ᵁ W = ⊥ := eq_bot_iff.2 fun x hx => hc (hsub x ▸ hx)
      have : Subsingleton Γ(Sp L, w ⁻¹ᵁ h ⁻¹ᵁ W) := by rw [hb]; infer_instance
      exact absurd ⟨fun a b => hinj (Subsingleton.elim _ _)⟩ (not_subsingleton Γ(A, i ⁻¹ᵁ W))
  · have hVt : ⊤ = w ⁻¹ᵁ h ⁻¹ᵁ W := le_antisymm (heq ▸ h') le_top
    have hres : Function.Bijective ((Scheme.ΓSpecIso (.of L)).hom.hom.comp
        ((Sp L).presheaf.map (eqToHom hVt).op).hom) :=
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of L)).hom).comp
        (ConcreteCategory.bijective_of_isIso ((Sp L).presheaf.map (eqToHom hVt).op))
    have key : genericFieldMap η _ h' = ((Scheme.ΓSpecIso (.of L)).hom.hom.comp
        ((Sp L).presheaf.map (eqToHom hVt).op).hom).comp (η.appLE (i ⁻¹ᵁ W) (w ⁻¹ᵁ h ⁻¹ᵁ W) heq.le).hom := by
      rw [genericFieldMap, ← Scheme.Hom.appLE_map η heq.le (eqToHom hVt).op]; rfl
    rw [key]
    exact ⟨hres.1.comp hinj, mem_range_comp_of_isIntegralElem_of_bijective _ _ hres hcl⟩

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
noncomputable section
namespace EtaleCohomologyTheory

theorem algClosed_of_pi_surj {ι : Type} (K : ι → Type) [∀ i, Field (K i)] [∀ i, IsAlgClosed (K i)] {L : Type} [Field L]
    (f : (∀ i, K i) →+* L) (hf : Function.Surjective f) : IsAlgClosed L := by
  refine IsAlgClosed.of_exists_root _ fun p hp hirr => ?_
  obtain ⟨q, hqp, hqd, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.lifts_iff_coeff_lifts (f := f) p).2 fun n => hf _) hp
  obtain ⟨r, hr⟩ := pi_root K q hqm (by rw [hqd]; exact hirr.natDegree_pos.ne')
  exact ⟨f r, by rw [← hqp, Polynomial.eval_map, Polynomial.eval₂_at_apply, hr, map_zero]⟩

theorem exists_isAbsolutelyIntegrallyClosed_component {R P L : Type} [CommRing R] [CommRing P] [Field L] [IsAlgClosed L] {X Y A : SmallScheme₂}
    (ρ : R →+* P) [Algebra P L] (𝔭 : PrimeSpectrum R) [IsLocalization ((idemCompl 𝔭).map ρ) L]
    (h : Sp P ⟶ Y) (ν : Y ⟶ X) (y : Y ⟶ Sp R) [IsAffineHom ν] [IsAffineHom h] (hy : h ≫ y = specMapOfRingHom₂ ρ)
    (hN : ∀ V : X.affineOpens, Function.Injective (h.appLE (ν ⁻¹ᵁ V) (h ⁻¹ᵁ ν ⁻¹ᵁ V) le_rfl).hom ∧
      ∀ q, (h.appLE (ν ⁻¹ᵁ V) (h ⁻¹ᵁ ν ⁻¹ᵁ V) le_rfl).hom.IsIntegralElem q →
        q ∈ (h.appLE (ν ⁻¹ᵁ V) (h ⁻¹ᵁ ν ⁻¹ᵁ V) le_rfl).hom.range)
    (i : A ⟶ Y) [IsAffineHom i] (z : A ⟶ Sp (Localization (idemCompl 𝔭)))
    (sq : IsPullback i z y (specMapOfRingHom₂ (algebraMap R _))) :
    ∃ (η : Sp L ⟶ A) (w : Sp L ⟶ Sp P), IsAbsolutelyIntegrallyClosed η ∧ IsPullback w η h i := by
  let χ : Localization (idemCompl 𝔭) →+* L := IsLocalization.map L ρ (idemCompl 𝔭).le_comap_map
  have big : IsPullback (specMapOfRingHom₂ (algebraMap P L)) (specMapOfRingHom₂ χ) (specMapOfRingHom₂ ρ) (specMapOfRingHom₂ (algebraMap R (Localization (idemCompl 𝔭)))) :=
    isPullback_SpecMap_of_isPushout _ _ _ _
      (CommRingCat.isPushout_of_isLocalization ρ χ (IsLocalization.map_comp _) (idemCompl 𝔭))
  let η : Sp L ⟶ A := sq.lift (specMapOfRingHom₂ (algebraMap P L) ≫ h) (specMapOfRingHom₂ χ) (by rw [Category.assoc, hy]; exact big.w)
  have comm : η ≫ i = specMapOfRingHom₂ (algebraMap P L) ≫ h := sq.lift_fst _ _ _
  have big' : IsPullback (specMapOfRingHom₂ (algebraMap P L)) (η ≫ z) (h ≫ y)
      (specMapOfRingHom₂ (algebraMap R (Localization (idemCompl 𝔭)))) := by
    rw [hy, show η ≫ z = specMapOfRingHom₂ χ from sq.lift_snd _ _ _]; exact big
  refine ⟨η, specMapOfRingHom₂ (algebraMap P L), ?_, IsPullback.of_bot big' comm.symm sq⟩
  have hW : ∀ V : X.affineOpens, IsAffineOpen (ν ⁻¹ᵁ V) := fun V => IsAffineOpen.preimage V.2 ν
  have pc := fun V : X.affineOpens => piece h y 𝔭 i z sq _ η big' comm (hW V) (hN V).1 (hN V).2
  refine isAbsolutelyIntegrallyClosed_of_cover η (fun V : X.affineOpens => ⟨i ⁻¹ᵁ ν ⁻¹ᵁ V, (hW V).preimage i⟩) ?_
    (fun V => (pc V).1) (fun V h' => ((pc V).2 h').1) (fun V h' => ((pc V).2 h').2)
  change ⨆ V : X.affineOpens, i ⁻¹ᵁ ν ⁻¹ᵁ (V : X.Opens) = ⊤
  rw [← Scheme.Hom.preimage_iSup, ← Scheme.Hom.preimage_iSup, iSup_affineOpens_eq_top]
  rfl

theorem exists_proEt_absIntClosed_components {X : SmallScheme₂} [IsQuasiCompactSeparated X] : ∃ (P : Type) (_ : CommRing P) (Y : SmallScheme₂) (h : Sp P ⟶ Y) (ν : Y ⟶ X) (R : Type)
    (_ : CommRing R) (y : Y ⟶ Sp R), IsIntegralHom ν ∧ Surjective (h ≫ ν) ∧
    ∀ (𝔭 : PrimeSpectrum R) ⦃A : SmallScheme₂⦄ (i : A ⟶ Y) (z : A ⟶ Sp (Localization (idemCompl 𝔭))),
      IsPullback i z y (specMapOfRingHom₂ (algebraMap R _)) → IsProEt i ∧ IsClosedImmersion i ∧
      ∃ (L : Type) (_ : Field L) (η : Sp L ⟶ A) (w : Sp L ⟶ Sp P), IsAbsolutelyIntegrallyClosed η ∧ IsPullback w η h i := by
  obtain ⟨B, _, Y, h, ν, y, hν, hs, hy, hh, hN⟩ := exists_integrallyClosed_factorization X
  refine ⟨_, inferInstance, Y, h, ν, _, inferInstance, y, hν, hs, fun 𝔭 A i z sq => ?_⟩
  have hc : IsClosedImmersion i := MorphismProperty.of_isPullback (P := @IsClosedImmersion) sq.flip
    (IsClosedImmersion.spec_of_surjective _ (idemLoc_surj (idemCompl 𝔭) (idemCompl_idem 𝔭)))
  refine ⟨(isProEt_localization _).bc sq.flip, hc, ProductLocalization 𝔭, (isField_PL 𝔭).toField, ?_⟩
  let _ : Field (ProductLocalization 𝔭) := (isField_PL 𝔭).toField
  have : IsAlgClosed (ProductLocalization 𝔭) := algClosed_of_pi_surj (ResidueFieldAlgebraicClosure B) (algebraMap _ (ProductLocalization 𝔭)) (algebraMap_PL_surjective 𝔭)
  have : IsLocalization ((idemCompl 𝔭).map (algebraMap (ProductIntegralClosureInt (ResidueFieldAlgebraicClosure B)) (∀ q, ResidueFieldAlgebraicClosure B q))) (ProductLocalization 𝔭) :=
    Localization.isLocalization (M := Algebra.algebraMapSubmonoid (∀ q, ResidueFieldAlgebraicClosure B q) (idemCompl 𝔭))
  exact exists_isAbsolutelyIntegrallyClosed_component (algebraMap (ProductIntegralClosureInt (ResidueFieldAlgebraicClosure B)) (∀ q, ResidueFieldAlgebraicClosure B q)) 𝔭 h ν y hy hN i z sq

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
theorem exists_component_lift_geometricPoint {Y : SmallScheme₂} {R : Type} [CommRing R] (y : Y ⟶ Sp R) (x : GPt Y) : ∃ (𝔭 : PrimeSpectrum R)
    (x' : Sp x.Ω ⟶ pullback y (specMapOfRingHom₂ (algebraMap R (Localization (idemCompl 𝔭))))),
    x' ≫ pullback.fst _ _ = x.x := by
  let φ : R →+* x.Ω := (Spec.preimage (x.x ≫ y)).hom
  let 𝔭 : PrimeSpectrum R := ⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩
  have hu : ∀ e : idemCompl 𝔭, IsUnit (φ e) := fun e => IsUnit.mk0 _ e.2.2
  let ψ : Localization (idemCompl 𝔭) →+* x.Ω := IsLocalization.lift hu
  refine ⟨𝔭, pullback.lift x.x (specMapOfRingHom₂ ψ) ?_, pullback.lift_fst _ _ _⟩
  rw [specMapOfRingHom₂, specMapOfRingHom₂, ← Spec.map_comp, ← CommRingCat.ofHom_comp, IsLocalization.lift_comp]
  exact (Spec.map_preimage (x.x ≫ y)).symm
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z S : SmallScheme₂}
theorem exists_algClosed_cover_components [IsQuasiCompactSeparated X] : ∃ (P : Type) (_ : CommRing P) (Y : SmallScheme₂) (h : Sp P ⟶ Y) (ν : Y ⟶ X) (R : Type) (_ : CommRing R)
    (y : Y ⟶ Sp R), IsIntegralHom ν ∧ Surjective (h ≫ ν) ∧
    ∀ (𝔭 : PrimeSpectrum R) ⦃A : SmallScheme₂⦄ (i : A ⟶ Y) (z : A ⟶ Sp (Localization (idemCompl 𝔭))),
      IsPullback i z y (specMapOfRingHom₂ (algebraMap R _)) → IsProEt i ∧ IsClosedImmersion i ∧
      ∃ (L : Type) (_ : Field L) (η : Sp L ⟶ A) (w : Sp L ⟶ Sp P), IsAbsolutelyIntegrallyClosed η ∧ IsPullback w η h i := exists_proEt_absIntClosed_components
theorem geometricPoint_factors_through_component {R : Type} [CommRing R] (y : Y ⟶ Sp R) (x : GPt Y) : ∃ (𝔭 : PrimeSpectrum R)
    (x' : Sp x.Ω ⟶ pullback y (specMapOfRingHom₂ (algebraMap R (Localization (idemCompl 𝔭))))),
    x' ≫ pullback.fst _ _ = x.x := exists_component_lift_geometricPoint y x
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z S : SmallScheme₂}

theorem gabber' {n : ℕ} [Tor Λ n] [IsQuasiCompactSeparated X] [IsQuasiCompactSeparated Z] (a : Z ⟶ X)
    (hyp : ∀ ⦃Y Z' : SmallScheme₂⦄ (L : Type) [Field L] (η : Sp L ⟶ Y) (ν : Y ⟶ X) [IsIntegralHom ν] (a' : Z' ⟶ Y)
      (ν' : Z' ⟶ Z), IsAbsolutelyIntegrallyClosed η → IsPullback ν' a' a ν → ∀ M : ModuleCat.{0} Λ, (DerivedArrowOver.cst a' M).Acyc) :
    AcycMap Λ a := by
  obtain ⟨P, _, Y, h, ν, R, _, y, hν, hsurj, hcomp⟩ := exists_algClosed_cover_components (X := X)
  have : IsQuasiCompactSeparated Y := IsQuasiCompactSeparated.of_hom ν
  have : IsQuasiCompactSeparated (pullback ν a) := IsQuasiCompactSeparated.of_hom (pullback.snd ν a)
  have sq := IsPullback.of_hasPullback ν a
  apply acycMap_of_embed' a
  intro F
  obtain ⟨H, φ, hH0, hφ⟩ := DerivedArrowOver.exists_push h ((singleTerm₂ Λ (Sp P)).obj ((pb Λ (h ≫ ν)).obj F)) 0
  have comp : ∀ (𝔭 : PrimeSpectrum R) ⦃A : SmallScheme₂⦄ (i : A ⟶ Y) (z : A ⟶ Sp (Localization (idemCompl 𝔭))),
      IsPullback i z y (specMapOfRingHom₂ (algebraMap R _)) → IsClosedImmersion i ∧ ∃ (L : Type) (_ : Field L) (η : Sp L ⟶ A)
        (_ : IsAbsolutelyIntegrallyClosed η) (M : ModuleCat.{0} Λ) (ψ : DerivedArrowOver (𝟙 A) 0 ((singleTerm₂ Λ A).obj ((cst Λ A).obj M)) ((derivedEtalePullback Λ i).obj H)),
        ψ.IsCartesianOfDegree ∧ ((derivedEtalePullback Λ i).obj H).IsLE 0 := by
    intro 𝔭 A i z sqz
    obtain ⟨hpe, hci, L, _, η, w, hη, sqw⟩ := hcomp 𝔭 i z sqz
    obtain ⟨M, ψ, hψ, hle⟩ := gabber_comp h i hpe η w hη sqw _ H φ hφ
    exact ⟨hci, L, inferInstance, η, hη, M, ψ, hψ, hle⟩
  have hHle : H.IsLE 0 := by
    apply isLE_of_small
    intro x _
    obtain ⟨𝔭, x', hx'⟩ := geometricPoint_factors_through_component y x
    obtain ⟨-, -, -, -, -, -, -, -, hle⟩ := comp 𝔭 _ _ (IsPullback.of_hasPullback _ _)
    exact IsCartesianOfDegree.isLE (DerivedArrowOver.tr_isCartesianOfDegree H x' _ x.x hx') 0 0 rfl
  obtain ⟨G', φ2, hφ2, hG'ge, hG'le⟩ := exists_push_integral ν H
  have : G'.IsGE 0 := hG'ge 0 hH0
  have : G'.IsLE 0 := hG'le 0 hHle
  obtain ⟨G, e', he'⟩ := exists_single_isCartesianOfDegree G' 0
  have hθ : ((φ.comp φ2 (h ≫ ν) 0).comp e' (h ≫ ν) 0).IsPush :=
    (hφ.comp hφ2 _ _).comp ((DerivedArrowOver.isPush_iff_isCartesianOfDegree e').2 he') _ _
  obtain ⟨γ, hγ⟩ := (hθ.bij (𝟙 X) (h ≫ ν) (Category.comp_id _) 0 0 (by omega) ((singleTerm₂ Λ X).obj F)).2
    (DerivedArrowOver.ofSh (𝟙 _))
  obtain ⟨u', rfl⟩ := DerivedArrowOver.ofSh_bij.2 γ
  have : Surjective (h ≫ ν) := hsurj
  refine ⟨G, (etalePullbackIdIso Λ X).inv.app F ≫ u', mono_of_push (h ≫ ν) _ u' hγ, ?_⟩
  have hZ : (DerivedArrowOver.cartesianArrow (pullback.fst ν a) H).Acyc := by
    refine acyc_of_components y (DerivedArrowOver.cartesianArrow (pullback.fst ν a) H) (DerivedArrowOver.IsCartesianOfDegree.bdd (DerivedArrowOver.cart_isCartesianOfDegree _ _) ⟨0, hH0⟩)
      ⟨0, hH0⟩ fun 𝔭 A A' i i'' fa z sq' sqz φ' hφ' => ?_
    obtain ⟨hci, L, _, η, hη, M, ψ, hψ, -⟩ := comp 𝔭 i z sqz
    have hcst := hyp L η (i ≫ ν) fa (i'' ≫ pullback.snd ν a) hη (sq'.paste_horiz sq.flip) M
    have hc : φ'.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (by rw [hφ']; exact (DerivedArrowOver.cart_isCartesianOfDegree _ _).comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ _)
      (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    exact acyc_transfer (DerivedArrowOver.cst fa M) φ' (DerivedArrowOver.cst_isCartesianOfDegree M) hc ψ hψ hcst
  exact acyc_transfer (DerivedArrowOver.cartesianArrow a G') (DerivedArrowOver.cartesianArrow a _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) e' he'
    (cart_acyc_of_isPush_integral sq φ2 hφ2 ⟨0, hH0⟩ hZ)

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z S : SmallScheme₂}
theorem acycMap_of_embed (a : Z ⟶ X) (h : ∀ F : Sh Λ X, ∃ (G : Sh Λ X) (u : F ⟶ G), Mono u ∧
    (DerivedArrowOver.cartesianArrow a ((singleTerm₂ Λ X).obj G)).Acyc) : AcycMap Λ a := acycMap_of_embed' a h
theorem PStalk.of_cover {X' : SmallScheme₂} (π : X' ⟶ X) [IsIntegralHom π] [Surjective π] {p : X ⟶ S}
    (h : PStalk Λ (π ≫ p)) : PStalk Λ p := PStalk.of_cover' π h
theorem gabber {n : ℕ} [Tor Λ n] [IsQuasiCompactSeparated X] [IsQuasiCompactSeparated Z] (a : Z ⟶ X)
    (H : ∀ ⦃Y Z' : SmallScheme₂⦄ (L : Type) [Field L] (η : Sp L ⟶ Y) (ν : Y ⟶ X) [IsIntegralHom ν] (a' : Z' ⟶ Y) (ν' : Z' ⟶ Z),
      IsAbsolutelyIntegrallyClosed η → IsPullback ν' a' a ν → ∀ M : ModuleCat.{0} Λ, (DerivedArrowOver.cst a' M).Acyc) : AcycMap Λ a := gabber' a H
end EtaleCohomologyTheory
end
end
section
open Polynomial
noncomputable section
namespace EtaleCohomologyTheory

def IsIntegralOverAdjoin (A : Type) [CommRing A] {T : Type} [CommRing T] [Algebra A T] (y v : T) : Prop :=
  IsIntegral (Algebra.adjoin A {y}) v

def adjoinSingletonMap {A A' T T' : Type} [CommRing A] [CommRing A'] [CommRing T] [CommRing T'] [Algebra A T]
    [Algebra A' T'] (β : T →+* T') (h : ∀ a : A, ∃ a' : A', β (algebraMap A T a) = algebraMap A' T' a')
    (y : T) : Algebra.adjoin A {y} →+* Algebra.adjoin A' {β y} :=
  (β.comp (Algebra.adjoin A {y}).val.toRingHom).codRestrict (Algebra.adjoin A' {β y}) (by
    rintro ⟨z, hz⟩
    change β z ∈ _
    induction hz using Algebra.adjoin_induction with
    | mem z hz => obtain rfl := hz; exact Algebra.subset_adjoin rfl
    | algebraMap a => obtain ⟨a', h'⟩ := h a; rw [h']; exact Subalgebra.algebraMap_mem _ _
    | add _ _ _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
    | mul _ _ _ _ h1 h2 => rw [map_mul]; exact mul_mem h1 h2)

theorem IsIntegralOverAdjoin.map {A A' T T' : Type} [CommRing A] [CommRing A'] [CommRing T] [CommRing T']
    [Algebra A T] [Algebra A' T'] (β : T →+* T')
    (h : ∀ a : A, ∃ a' : A', β (algebraMap A T a) = algebraMap A' T' a') {y v : T}
    (hv : IsIntegralOverAdjoin A y v) : IsIntegralOverAdjoin A' (β y) (β v) :=
  IsIntegral.map_of_comp_eq (adjoinSingletonMap β h y) β rfl hv

theorem IsIntegralOverAdjoin.of_map {A T T' : Type} [CommRing A] [CommRing T] [CommRing T']
    [Algebra A T] [Algebra A T'] (β : T →ₐ[A] T') (hβ : Function.Injective β) {y v : T}
    (hv : IsIntegralOverAdjoin A (β y) (β v)) : IsIntegralOverAdjoin A y v := by
  let ψ := adjoinSingletonMap (A := A) (A' := A) β.toRingHom (fun a => ⟨a, β.commutes a⟩) y
  have hψ : Function.Surjective ψ := by
    rintro ⟨z, hz⟩
    have : z ∈ (Algebra.adjoin A {y}).map β := by
      rw [AlgHom.map_adjoin, Set.image_singleton]; exact hz
    obtain ⟨u, hu, rfl⟩ := this
    exact ⟨⟨u, hu⟩, rfl⟩
  obtain ⟨p, hp, hpv⟩ := hv
  obtain ⟨q, rfl, -, hq⟩ := lifts_and_natDegree_eq_and_monic
    (Polynomial.mem_lifts _ |>.2 (Polynomial.map_surjective ψ hψ p)) hp
  refine ⟨q, hq, hβ ?_⟩
  rw [map_zero, ← hpv, eval₂_map]
  exact hom_eval₂ q _ β.toRingHom v

theorem h1_fin {R U W : Type} [CommRing R] [CommRing U] [CommRing W] [Algebra R U] [Algebra R W]
    [Algebra.FiniteType R U] (φ : U →ₐ[R] W) (hφ : Function.Injective φ) (x : U) (y : W)
    (hxy : y * φ x = 1) (hW : ∀ g : W, ∃ a : ℕ, φ x ^ a * g ∈ φ.range) (hU : ∀ u : U, IsIntegralOverAdjoin R x u)
    (K : ℕ) (f : U) (v : W) (hf : φ f = φ x ^ K * (φ x + v)) (hv : IsIntegralOverAdjoin R y v) :
    Module.Finite R (U ⧸ Ideal.span {f ^ 2}) := by
  let π := Ideal.Quotient.mkₐ R (Ideal.span {φ f})
  have h1 : π v = - π (φ x) := by
    have h0 : π (φ x ^ K * (φ x + v)) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span hf.symm)
    have h2 : (π y * π (φ x)) ^ K = 1 := by rw [← map_mul, hxy, map_one, one_pow]
    rw [map_mul, map_add, map_pow] at h0
    rw [mul_pow] at h2
    linear_combination π y ^ K * h0 - (π (φ x) + π v) * h2
  have h2 : IsIntegral R (π (φ x)) := by
    refine isIntegral_of_isIntegral_adjoin_of_mul_eq_one _ (π y) (by rw [← map_mul, hxy, map_one]) ?_
    have := hv.map (A' := R) π.toRingHom (fun a => ⟨a, π.commutes a⟩)
    have h3 : IsIntegral (Algebra.adjoin R {π y}) (π v) := this
    rw [h1] at h3
    simpa using h3.neg
  obtain ⟨p, hp, hpx⟩ := h2
  rw [← aeval_def, aeval_algHom_apply, aeval_algHom_apply] at hpx
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 hpx)
  obtain ⟨a, u, hu⟩ := hW g
  have hu' : φ u = φ x ^ a * g := hu
  have h3 : aeval x (X ^ a * p) = u * f := hφ (by
    rw [map_mul, map_mul, map_mul, ← hg, hu']; simp; ring)
  let ρ := Ideal.Quotient.mkₐ R (Ideal.span {f ^ 2})
  have h4 : IsIntegral R (ρ x) := by
    refine ⟨(X ^ a * p) ^ 2, ((monic_X_pow a).mul hp).pow 2, ?_⟩
    rw [← aeval_def, aeval_algHom_apply, map_pow, h3, mul_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
  have : Algebra.IsIntegral R (U ⧸ Ideal.span {f ^ 2}) := ⟨fun z => by
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective z
    have h5 : IsIntegral (Algebra.adjoin R {ρ x}) (ρ u) :=
      (hU u).map (A' := R) ρ.toRingHom (fun a => ⟨a, ρ.commutes a⟩)
    have : Algebra.IsIntegral R (Algebra.adjoin R {ρ x}) :=
      Algebra.IsIntegral.adjoin (by rintro _ rfl; exact h4)
    exact isIntegral_trans _ h5⟩
  exact Algebra.IsIntegral.finite

attribute [local instance] MvPolynomial.algebraMvPolynomial

theorem h1_fin_mv {A U W : Type} [CommRing A] [CommRing U] [CommRing W] [Algebra A U] [Algebra A W]
    [Algebra.FiniteType A U] (φ : U →ₐ[A] W) (hφ : Function.Injective φ) (x : U) (y : W)
    (hxy : y * φ x = 1) (hW : ∀ g : W, ∃ a : ℕ, φ x ^ a * g ∈ φ.range) (hU : ∀ u : U, IsIntegralOverAdjoin A x u)
    (K N : ℕ) (f : U) (v : W) (hf : φ f = φ x ^ K * (φ x + v)) (hv : IsIntegralOverAdjoin A y v)
    (γ : Fin N → U) (γ' : Fin N → W) (hγ : ∀ i, φ (γ i) = φ x ^ K * γ' i) (hγ' : ∀ i, IsIntegralOverAdjoin A y (γ' i)) :
    Module.Finite (MvPolynomial (Fin N) A) (MvPolynomial (Fin N) U ⧸
      Ideal.span {(MvPolynomial.C f + ∑ i, MvPolynomial.X i * MvPolynomial.C (γ i)) ^ 2}) := by
  have : Algebra.FiniteType (MvPolynomial (Fin N) A) (MvPolynomial (Fin N) U) :=
    .of_restrictScalars_finiteType A _ _
  let Φ : MvPolynomial (Fin N) U →ₐ[MvPolynomial (Fin N) A] MvPolynomial (Fin N) W :=
    { MvPolynomial.map φ.toRingHom with
      commutes' := fun p => by
        simp [MvPolynomial.map_map] }
  have hΦ : ∀ p, Φ p = MvPolynomial.map φ.toRingHom p := fun _ => rfl
  have hC : ∀ (T : Type) [CommRing T] [Algebra A T] (y v : T), IsIntegralOverAdjoin A y v →
      IsIntegralOverAdjoin (MvPolynomial (Fin N) A) (MvPolynomial.C y : MvPolynomial (Fin N) T) (MvPolynomial.C v) :=
    fun T _ _ y v h => h.map MvPolynomial.C (fun a => ⟨MvPolynomial.C a, by simp⟩)
  have hX : ∀ (T : Type) [CommRing T] [Algebra A T] (y : MvPolynomial (Fin N) T) (i : Fin N),
      IsIntegral (Algebra.adjoin (MvPolynomial (Fin N) A) {y}) (MvPolynomial.X i : MvPolynomial (Fin N) T) :=
    fun T _ _ y i => by
      have := isIntegral_algebraMap (A := MvPolynomial (Fin N) T) (x :=
        (algebraMap (MvPolynomial (Fin N) A) (Algebra.adjoin (MvPolynomial (Fin N) A) {y}) (MvPolynomial.X i)))
      simpa using this
  refine h1_fin Φ (MvPolynomial.map_injective _ hφ) (MvPolynomial.C x) (MvPolynomial.C y) ?_ ?_ ?_ K _
    (MvPolynomial.C v + ∑ i, MvPolynomial.X i * MvPolynomial.C (γ' i)) ?_ ?_
  · simp [hΦ, ← map_mul, hxy]
  · intro g
    induction g using MvPolynomial.induction_on with
    | C g => obtain ⟨a, u, hu⟩ := hW g
             exact ⟨a, MvPolynomial.C u, by
               have hu' : φ u = φ x ^ a * g := hu
               simp [hΦ, hu']⟩
    | add p q h1 h2 =>
      obtain ⟨a, h1⟩ := h1
      obtain ⟨b, h2⟩ := h2
      refine ⟨a + b, ?_⟩
      have h3 : ∀ k : ℕ, Φ (MvPolynomial.C x) ^ k ∈ Φ.range := fun k => pow_mem (Φ.mem_range_self _) k
      convert add_mem (mul_mem (h3 b) h1) (mul_mem (h3 a) h2) using 1
      ring
    | mul_X p i h1 =>
      obtain ⟨a, h1⟩ := h1
      refine ⟨a, ?_⟩
      rw [← mul_assoc]
      exact mul_mem h1 ⟨MvPolynomial.X i, by simp [hΦ]⟩
  · intro g
    induction g using MvPolynomial.induction_on with
    | C g => exact hC U _ _ (hU g)
    | add p q h1 h2 => exact IsIntegral.add h1 h2
    | mul_X p i h1 => exact IsIntegral.mul h1 (hX U _ i)
  · simp [hΦ, hf, hγ, mul_add, Finset.mul_sum, add_assoc, mul_left_comm]
  · exact IsIntegral.add (hC W _ _ hv) (IsIntegral.sum _ fun i _ => IsIntegral.mul (hX W _ i) (hC W _ _ (hγ' i)))
end EtaleCohomologyTheory
end
end
section
open IsLocalRing
noncomputable section
namespace EtaleCohomologyTheory
variable {A W : Type} [CommRing A] [CommRing W] [Algebra A W]

def h1m [IsLocalRing A] (S : Subalgebra A W) : Submodule A W := maximalIdeal A • Subalgebra.toSubmodule S

theorem mem_map_maximalIdeal_iff_mem_h1m [IsLocalRing A] (S : Subalgebra A W) (u : S) :
    u ∈ (maximalIdeal A).map (algebraMap A S) ↔ (u : W) ∈ h1m S := by
  have : h1m S = (maximalIdeal A • (⊤ : Submodule A S)).map S.val.toLinearMap := by
    rw [Submodule.map_smul'', h1m]; congr 1; ext z; simp
  rw [this, Ideal.smul_top_eq_map]
  constructor
  · exact fun h => ⟨u, h, rfl⟩
  · rintro ⟨v, hv, h⟩
    obtain rfl : v = u := Subtype.ext h
    exact hv

theorem mem_of_mem_h1m [IsLocalRing A] {S : Subalgebra A W} {g : W} (h : g ∈ h1m S) : g ∈ S :=
  (Submodule.smul_le_right : h1m S ≤ _) h

theorem mul_mem_h1m [IsLocalRing A] {S : Subalgebra A W} {g u : W} (hu : u ∈ S) (h : g ∈ h1m S) :
    u * g ∈ h1m S :=
  (mem_map_maximalIdeal_iff_mem_h1m S (⟨u, hu⟩ * ⟨g, mem_of_mem_h1m h⟩)).1 (Ideal.mul_mem_left _ _ ((mem_map_maximalIdeal_iff_mem_h1m S ⟨g, mem_of_mem_h1m h⟩).2 h))

theorem mem_map_maximalIdeal_of_mem_h1m [IsLocalRing A] {S : Subalgebra A W} {g : W} (h : g ∈ h1m S) :
    g ∈ (maximalIdeal A).map (algebraMap A W) := by
  rw [← Submodule.restrictScalars_mem A, ← Ideal.smul_top_eq_map]
  exact Submodule.smul_mono le_rfl le_top h

theorem h1_lift [IsLocalRing A] {U V : Subalgebra A W} {x y : W} (hy : y ∈ V) (hxy : y * x = 1) {D : ℕ}
    (hS : ∀ g : W, ∃ u ∈ U, ∃ v ∈ V, g = u + x ^ D * v) {K : ℕ} (hK : D ≤ K) {s₀ s₁ : W} (h₀ : s₀ ∈ U)
    (h₁ : s₁ ∈ V) (h : s₀ - x ^ K * s₁ ∈ (maximalIdeal A).map (algebraMap A W)) :
    ∃ r ∈ U, ∃ v ∈ V, r = x ^ K * v ∧ r - s₀ ∈ h1m U ∧ v - s₁ ∈ h1m V := by
  have key : ∀ j ∈ (maximalIdeal A).map (algebraMap A W), ∃ u ∈ h1m U, ∃ v ∈ h1m V, j = u + x ^ D * v := by
    intro j hj
    rw [← Submodule.restrictScalars_mem A, ← Ideal.smul_top_eq_map] at hj
    refine Submodule.smul_induction_on hj ?_ ?_
    · intro a ha g _
      obtain ⟨u, hu, v, hv, rfl⟩ := hS g
      exact ⟨a • u, Submodule.smul_mem_smul ha hu, a • v, Submodule.smul_mem_smul ha hv, by simp⟩
    · rintro _ _ ⟨u, hu, v, hv, rfl⟩ ⟨u', hu', v', hv', rfl⟩
      exact ⟨u + u', add_mem hu hu', v + v', add_mem hv hv', by ring⟩
  obtain ⟨u, hu, v, hv, e⟩ := key _ h
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hK
  have h1 : (y * x) ^ j = 1 := by rw [hxy, one_pow]
  have h2 := mul_mem_h1m (pow_mem hy j) hv
  refine ⟨s₀ - u, sub_mem h₀ (mem_of_mem_h1m hu), s₁ + y ^ j * v, add_mem h₁ (mem_of_mem_h1m h2), ?_, by simpa using hu,
    by simpa using h2⟩
  rw [mul_pow] at h1
  linear_combination e - x ^ D * v * h1

theorem h1_level (hIFT : HenselianImplicitFunction) {A W : Type} [CommRing A] [HenselianLocalRing A] [CommRing W] [Algebra A W]
    (k : ℕ) (hn : IsUnit ((k + 1 : ℕ) : A)) {U V : Subalgebra A W} {x y : W} (hx : x ∈ U) (hy : y ∈ V)
    (hxy : y * x = 1) (hU : ∀ g : W, ∃ a : ℕ, x ^ a * g ∈ U) (hV : ∀ g : W, ∃ a : ℕ, y ^ a * g ∈ V) {D : ℕ}
    (hS : ∀ g : W, ∃ u ∈ U, ∃ v ∈ V, g = u + x ^ D * v) [Algebra.FiniteType A U]
    (iU : ∀ u ∈ U, IsIntegralOverAdjoin A x u) (iV : ∀ v ∈ V, IsIntegralOverAdjoin A y v) (w : W)
    (hw : w ^ (k + 1) - 1 ∈ (maximalIdeal A).map (algebraMap A W)) :
    ∃ N : ℕ, ∃ f ∈ U, ∃ b ∈ U, ∃ e ∈ U, ∃ s ∈ V, f - b ^ (k + 1) = e * f ^ 2 ∧ f - b ^ (k + 1) ∈ h1m U ∧
      b - w * x ^ N * (1 + y * s) ∈ (maximalIdeal A).map (algebraMap A W) ∧
      (y ^ N) ^ (k + 1) * f - (1 + y * s) ^ (k + 1) ∈ h1m V := by
  set J := (maximalIdeal A).map (algebraMap A W) with hJ
  have hp : ∀ j : ℕ, y ^ j * x ^ j = 1 := fun j => by rw [← mul_pow, hxy, one_pow]
  obtain ⟨a, ha⟩ := hV (w ^ k)
  obtain ⟨N, hN⟩ : ∃ N, N = D + a := ⟨_, rfl⟩
  have S2 : ∀ g : W, ∃ u ∈ U, ∃ v ∈ V, g - (w ^ k * u + x ^ N * v) ∈ J := fun g => by
    obtain ⟨u, hu, v, hv, e⟩ := hS (w * g)
    refine ⟨u, hu, _, mul_mem ha hv, ?_⟩
    convert J.mul_mem_left (-g) hw using 1
    rw [hN]
    linear_combination w ^ k * e - x ^ D * w ^ k * v * hp a
  obtain ⟨b, hb, s', hs', hσ⟩ := S2 (x ^ (N + 1))
  obtain ⟨s, rfl⟩ : ∃ s, s' = -s := ⟨-s', (neg_neg _).symm⟩
  have hs : s ∈ V := by simpa using hs'
  have hb1 : b - w * x ^ (N + 1) * (1 + y * s) ∈ J := by
    convert sub_mem (J.mul_mem_left (-w) hσ) (J.mul_mem_left b hw) using 1
    linear_combination (-w * x ^ N * s) * hxy
  have hpow : ∀ j : ℕ, ∃ t ∈ V, (1 + y * s) ^ j = 1 + y * t := fun j => by
    induction j with
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | succ j ih =>
      obtain ⟨t, ht, e⟩ := ih
      exact ⟨t + s + y * t * s, add_mem (add_mem ht hs) (mul_mem (mul_mem hy ht) hs), by rw [pow_succ, e]; ring⟩
  have hbj : ∀ j : ℕ, b ^ j - (w * x ^ (N + 1) * (1 + y * s)) ^ j ∈ J := fun j =>
    Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow _ _ j) hb1
  obtain ⟨K, hK⟩ : ∃ K, K = k * (N + 1) + N := ⟨_, rfl⟩
  have hDK : D ≤ K := by rw [hK, hN]; omega
  obtain ⟨t, ht, et⟩ := hpow (k + 1)
  obtain ⟨r, hr, v, hv, erv, hr', hv'⟩ := h1_lift hy hxy hS hDK (s₀ := b ^ (k + 1) - x ^ (K + 1))
    (sub_mem (pow_mem hb _) (pow_mem hx _)) ht (by
      convert add_mem (hbj (k + 1)) (J.mul_mem_left ((x ^ (N + 1) * (1 + y * s)) ^ (k + 1)) hw) using 1
      simp only [mul_pow, et, hK]
      linear_combination x ^ (k * (N + 1) + N) * t * hxy)
  have hsp : ∀ β : U, ∃ (γ c : U) (γ' : W), γ' ∈ V ∧ (γ : W) = x ^ K * γ' ∧
      (β : W) - γ - b ^ k * c ∈ h1m U := fun β => by
    obtain ⟨t', ht', et'⟩ := hpow k
    obtain ⟨j, hj⟩ := hV (y ^ K * β)
    obtain ⟨q, hq⟩ := sub_dvd_pow_sub_pow 1 (-(y * t')) j
    obtain ⟨c, hc, c', hc', h⟩ := S2 (x ^ N * (y ^ K * β * q))
    obtain ⟨γ, hγ, γ', hγ', e, h', -⟩ := h1_lift hy hxy hS hDK (s₀ := β - b ^ k * c)
      (s₁ := (-t') ^ j * (y ^ j * (y ^ K * β)) + (1 + y * t') * c') (sub_mem β.2 (mul_mem (pow_mem hb _) hc))
      (add_mem (mul_mem (pow_mem (neg_mem ht') _) hj) (mul_mem (add_mem (one_mem _) (mul_mem hy ht')) hc')) (by
        convert sub_mem (J.mul_mem_left (x ^ (k * (N + 1)) * (1 + y * t')) h) (J.mul_mem_left c (hbj k)) using 1
        have e1 : (-(y * t')) ^ j = (-t') ^ j * y ^ j := by rw [← mul_pow]; congr 1; ring
        have e2 := hp K
        simp only [mul_pow, et']
        rw [e1] at hq
        rw [hK] at e2 ⊢
        linear_combination (x ^ (k * (N + 1) + N) * y ^ (k * (N + 1) + N) * β) * hq - β * e2)
    exact ⟨⟨γ, hγ⟩, ⟨c, hc⟩, γ', hγ', e, by convert neg_mem h' using 1; ring⟩
  choose γ c γ' h1 h2 h3 using hsp
  let f : U := ⟨x ^ (K + 1) + r, add_mem (pow_mem hx _) hr⟩
  have hf : U.val f = U.val ⟨x, hx⟩ ^ K * (U.val ⟨x, hx⟩ + v) := by
    change x ^ (K + 1) + r = x ^ K * (x + v); rw [erv]; ring
  have hU' : ∀ g : W, ∃ a : ℕ, U.val ⟨x, hx⟩ ^ a * g ∈ U.val.range := by simpa using hU
  have iU' : ∀ u : U, IsIntegralOverAdjoin A ⟨x, hx⟩ u := fun u => IsIntegralOverAdjoin.of_map U.val Subtype.val_injective (iU u u.2)
  have hfin := h1_fin U.val Subtype.val_injective ⟨x, hx⟩ y hxy hU' iU' K f v hf (iV v hv)
  obtain ⟨M, β', hβ'⟩ := Module.Finite.exists_fin (R := A) (M := U ⧸ Ideal.span {f ^ 2})
  choose β hβ using fun i => Ideal.Quotient.mk_surjective (β' i)
  obtain ⟨l, b', e, hl, hb', he⟩ := exists_sub_pow_eq_mul_sq_of_henselian hIFT (k + 1) hn M f ⟨b, hb⟩ (fun i => γ (β i)) (fun i => c (β i)) β
    ((mem_map_maximalIdeal_iff_mem_h1m _ _).2 (by convert hr' using 1; simp [f]; ring))
    (fun u => by
      have : Ideal.Quotient.mk _ u ∈ Submodule.span A (Set.range β') := by rw [hβ']; trivial
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun A).1 this
      have : u - ∑ i, algebraMap A U (a i) * β i ∈ Ideal.span {f ^ 2} := by
        rw [← Ideal.Quotient.eq, ← ha, map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [← hβ, ← Algebra.smul_def]; rfl
      obtain ⟨h, hh⟩ := Ideal.mem_span_singleton'.1 this
      exact ⟨a, h, by rw [hh]; ring⟩)
    (fun i => (mem_map_maximalIdeal_iff_mem_h1m _ _).2 (by simpa using h3 (β i)))
    (h1_fin_mv U.val Subtype.val_injective ⟨x, hx⟩ y hxy hU' iU' K M f v hf (iV v hv) _ (fun i => γ' (β i))
      (fun i => h2 _) fun i => iV _ (h1 _))
  have hfb : f - ⟨b, hb⟩ ^ (k + 1) ∈ (maximalIdeal A).map (algebraMap A U) :=
    (mem_map_maximalIdeal_iff_mem_h1m _ _).2 (by convert hr' using 1; simp [f]; ring)
  refine ⟨N + 1, _, (f + ∑ i, algebraMap A U (l i) * γ (β i)).2, _, b'.2, _, e.2, s, hs,
    congrArg Subtype.val he, (mem_map_maximalIdeal_iff_mem_h1m U (_ - b' ^ (k + 1))).1 ?_, ?_, ?_⟩
  · convert sub_mem (add_mem hfb (Ideal.sum_mem _ (t := Finset.univ) fun i _ =>
      Ideal.mul_mem_right (γ (β i)) _ (Ideal.mem_map_of_mem _ (hl i))))
      (Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow _ _ (k + 1)) hb') using 1
    ring
  · convert add_mem hb1 (mem_map_maximalIdeal_of_mem_h1m ((mem_map_maximalIdeal_iff_mem_h1m _ _).1 hb')) using 1
    simp
  · have h4 : ∑ i, l i • γ' (β i) ∈ h1m V :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (hl i) (h1 _)
    convert mul_mem_h1m hy (add_mem hv' h4) using 1
    have h5 : ((f + ∑ i, algebraMap A U (l i) * γ (β i) : U) : W)
        = x ^ K * (x + v + ∑ i, l i • γ' (β i)) := by
      simp [f, erv, h2, Algebra.smul_def, mul_add, Finset.mul_sum, pow_succ, mul_left_comm]
    have h6 : (y ^ (N + 1)) ^ (k + 1) = y ^ K * y := by rw [hK]; ring
    rw [h5, et, h6]
    linear_combination (y * (x + v + ∑ i, l i • γ' (β i))) * hp K + hxy
end EtaleCohomologyTheory
end
end
section
open IsLocalRing Polynomial
noncomputable section
namespace EtaleCohomologyTheory

theorem h1_clear {A W : Type} [CommRing A] [CommRing W] [Algebra A W] {s : Set W} (U : Subalgebra A W) {x : W}
    (hx : x ∈ U) (hs : ∀ g ∈ s, ∃ a : ℕ, x ^ a * g ∈ U) {g : W} (hg : g ∈ Algebra.adjoin A s) :
    ∃ a : ℕ, x ^ a * g ∈ U := by
  induction hg using Algebra.adjoin_induction with
  | mem z hz => exact hs z hz
  | algebraMap a => exact ⟨0, by simp⟩
  | add p q _ _ h1 h2 =>
    obtain ⟨a, h1⟩ := h1
    obtain ⟨b, h2⟩ := h2
    exact ⟨a + b, by convert add_mem (mul_mem (pow_mem hx b) h1) (mul_mem (pow_mem hx a) h2) using 1; ring⟩
  | mul p q _ _ h1 h2 =>
    obtain ⟨a, h1⟩ := h1
    obtain ⟨b, h2⟩ := h2
    exact ⟨a + b, by convert mul_mem h1 h2 using 1; ring⟩

theorem h1_int_adjoin {A W : Type} [CommRing A] [CommRing W] [Algebra A W] {x t : W} (ht : IsIntegralOverAdjoin A x t)
    {u : W} (hu : u ∈ Algebra.adjoin A ({x} ∪ {t})) : IsIntegralOverAdjoin A x u := by
  rw [Algebra.adjoin_union_eq_adjoin_adjoin, Subalgebra.mem_restrictScalars] at hu
  have : Algebra.adjoin (Algebra.adjoin A {x}) {t} ≤ integralClosure _ W :=
    Algebra.adjoin_le (by rintro _ rfl; exact ht)
  exact this hu

theorem h1_serre {A W : Type} [CommRing A] [CommRing W] [Algebra A W] {x y t : W} (hxy : y * x = 1)
    (ht : IsIntegralOverAdjoin A x t) {V : Subalgebra A W} (hy : y ∈ V) (hV : ∀ g : W, ∃ a : ℕ, y ^ a * g ∈ V)
    (hU : ∀ g : W, ∃ a : ℕ, x ^ a * g ∈ Algebra.adjoin A ({x} ∪ {t})) :
    ∃ D : ℕ, ∀ g : W, ∃ u ∈ Algebra.adjoin A ({x} ∪ {t}), ∃ v ∈ V, g = u + x ^ D * v := by
  have hp : ∀ j : ℕ, y ^ j * x ^ j = 1 := fun j => by rw [← mul_pow, hxy, one_pow]
  obtain ⟨G, hG⟩ := IsIntegral.fg_adjoin_singleton ht
  choose a ha using hV
  set U := Algebra.adjoin A ({x} ∪ {t}) with hUdef
  have hm : ∀ u, u ∈ U ↔ u ∈ Submodule.span (Algebra.adjoin A {x}) (G : Set W) := fun u => by
    rw [hG, hUdef, Algebra.adjoin_union_eq_adjoin_adjoin]; rfl
  refine ⟨G.sup a, ?_⟩
  have c1 : ∀ u ∈ U, ∃ u' ∈ U, ∃ v ∈ V, y * u = u' + x ^ G.sup a * v := by
    intro u hu
    rw [hm] at hu
    induction hu using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := a) hg)
      refine ⟨0, zero_mem _, _, mul_mem (pow_mem hy (j + 1)) (ha g), ?_⟩
      have := hp (G.sup a)
      rw [hj] at this ⊢
      linear_combination (-y * g) * this
    | zero => exact ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
    | add p q _ _ h1 h2 =>
      obtain ⟨u, hu, v, hv, e⟩ := h1
      obtain ⟨u', hu', v', hv', e'⟩ := h2
      exact ⟨u + u', add_mem hu hu', v + v', add_mem hv hv', by linear_combination e + e'⟩
    | smul c u hu h1 =>
      obtain ⟨u', hu', v, hv, e⟩ := h1
      obtain ⟨c, hc⟩ := c
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hc
      obtain ⟨p, rfl⟩ := hc
      have hx : x ∈ U := Algebra.subset_adjoin (Or.inl rfl)
      have h2 : aeval x p.divX ∈ U := Algebra.adjoin_mono Set.subset_union_left (aeval_mem_adjoin_singleton A x)
      have h3 : aeval x p = x * aeval x p.divX + algebraMap A W (p.coeff 0) := by
        conv_lhs => rw [← X_mul_divX_add p]
        rw [map_add, map_mul, aeval_X, aeval_C]
      refine ⟨_, add_mem (mul_mem (U.algebraMap_mem (p.coeff 0)) hu') (mul_mem h2 ((hm u).2 hu)), _,
        mul_mem (V.algebraMap_mem (p.coeff 0)) hv, ?_⟩
      change y * (aeval x p * u) = _
      rw [h3]
      linear_combination algebraMap A W (p.coeff 0) * e + aeval x p.divX * u * hxy
  have c2 : ∀ j : ℕ, ∀ u ∈ U, ∃ u' ∈ U, ∃ v ∈ V, y ^ j * u = u' + x ^ G.sup a * v := by
    intro j u hu
    induction j with
    | zero => exact ⟨u, hu, 0, zero_mem _, by simp⟩
    | succ j ih =>
      obtain ⟨u', hu', v, hv, e⟩ := ih
      obtain ⟨u'', hu'', v', hv', e'⟩ := c1 u' hu'
      exact ⟨u'', hu'', v' + y * v, add_mem hv' (mul_mem hy hv), by linear_combination y * e + e'⟩
  intro g
  obtain ⟨j, hj⟩ := hU g
  obtain ⟨u', hu', v, hv, e⟩ := c2 j _ hj
  exact ⟨u', hu', v, hv, by linear_combination e - g * hp j⟩

theorem h1_newton {A W : Type} [CommRing A] [CommRing W] [Algebra A W] (J : Ideal W)
    (k : ℕ) (hn : IsUnit ((k + 1 : ℕ) : A)) (w : W) (hw : w ^ (k + 1) - 1 ∈ J.radical) :
    ∃ w', w' ^ (k + 1) - 1 ∈ J ∧ w - w' ∈ J.radical := by
  have nil : ∀ g : W, g ∈ J.radical ↔ IsNilpotent (Ideal.Quotient.mk J g) := fun g =>
    exists_congr fun j => by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  rw [nil] at hw
  have h1 : IsUnit (Ideal.Quotient.mk J w ^ (k + 1)) := by
    simpa using hw.isUnit_add_one
  obtain ⟨r, ⟨h2, h3⟩, -⟩ := existsUnique_nilpotent_sub_and_aeval_eq_zero (x := Ideal.Quotient.mk J w)
    (P := (X ^ (k + 1) - 1 : A[X])) (by simpa using hw) (by
      have := (hn.map (algebraMap A (W ⧸ J))).mul (((isUnit_pow_iff k.succ_ne_zero).1 h1).pow k)
      simpa using this)
  obtain ⟨w', rfl⟩ := Ideal.Quotient.mk_surjective r
  exact ⟨w', Ideal.Quotient.eq_zero_iff_mem.1 (by simpa using h3), (nil _).2 (by simpa using h2)⟩

theorem h1_level2 (hIFT : HenselianImplicitFunction) {A W : Type} [CommRing A] [HenselianLocalRing A] [CommRing W] [Algebra A W]
    (k : ℕ) (hn : IsUnit ((k + 1 : ℕ) : A)) {x y t : W} (hxy : y * x = 1)
    (hW : ∀ g, g ∈ Algebra.adjoin A {x, y, t}) (d : ℕ) (ht : IsIntegralOverAdjoin A x t) (ht' : IsIntegralOverAdjoin A y (y ^ d * t)) (w : W)
    (hw : w ^ (k + 1) - 1 ∈ ((maximalIdeal A).map (algebraMap A W)).radical) :
    ∃ U V : Subalgebra A W, (∀ u ∈ U, IsIntegralOverAdjoin A x u) ∧ (∀ v ∈ V, IsIntegralOverAdjoin A y v) ∧
      ∃ N : ℕ, ∃ f ∈ U, ∃ b ∈ U, ∃ e ∈ U, ∃ s ∈ V, f - b ^ (k + 1) = e * f ^ 2 ∧ f - b ^ (k + 1) ∈ h1m U ∧
      b - w * x ^ N * (1 + y * s) ∈ ((maximalIdeal A).map (algebraMap A W)).radical ∧
      (y ^ N) ^ (k + 1) * f - (1 + y * s) ^ (k + 1) ∈ h1m V := by
  obtain ⟨w', hw', hww⟩ := h1_newton _ k hn w hw
  have hx : x ∈ Algebra.adjoin A ({x} ∪ {t}) := Algebra.subset_adjoin (Or.inl rfl)
  have hy : y ∈ Algebra.adjoin A ({y} ∪ {y ^ d * t}) := Algebra.subset_adjoin (Or.inl rfl)
  have hU : ∀ g : W, ∃ a : ℕ, x ^ a * g ∈ Algebra.adjoin A ({x} ∪ {t}) := fun g =>
    h1_clear _ hx (by
      rintro _ (rfl | rfl | rfl)
      · exact ⟨0, by simpa using hx⟩
      · exact ⟨1, by rw [pow_one, mul_comm, hxy]; exact one_mem _⟩
      · exact ⟨0, by rw [pow_zero, one_mul]; exact Algebra.subset_adjoin (Or.inr rfl)⟩) (hW g)
  have hV : ∀ g : W, ∃ a : ℕ, y ^ a * g ∈ Algebra.adjoin A ({y} ∪ {y ^ d * t}) := fun g =>
    h1_clear _ hy (by
      rintro _ (rfl | rfl | rfl)
      · exact ⟨1, by rw [pow_one, hxy]; exact one_mem _⟩
      · exact ⟨0, by simpa using hy⟩
      · exact ⟨d, Algebra.subset_adjoin (Or.inr rfl)⟩) (hW g)
  obtain ⟨D, hS⟩ := h1_serre hxy ht hy hV hU
  have : Algebra.FiniteType A (Algebra.adjoin A ({x} ∪ {t})) :=
    Algebra.FiniteType.adjoin_of_finite (Set.toFinite _)
  obtain ⟨N, f, hf, b, hb, e, he, s, hs, h1, h2, h3, h4⟩ := h1_level hIFT k hn hx hy hxy hU hV hS
    (fun u => h1_int_adjoin ht) (fun v => h1_int_adjoin ht') w' hw'
  refine ⟨_, _, fun u => h1_int_adjoin ht, fun v => h1_int_adjoin ht', N, f, hf, b, hb, e, he, s, hs, h1, h2, ?_, h4⟩
  convert sub_mem (Ideal.le_radical h3) (Ideal.mul_mem_right (x ^ N * (1 + y * s)) _ hww) using 1
  ring
end EtaleCohomologyTheory
end
end
section
open IsLocalRing
noncomputable section
namespace EtaleCohomologyTheory
variable {A L : Type} [CommRing A] [IsLocalRing A] [Field L] [Algebra A L]

def h1r (S : Subalgebra A L) (g : L) : Prop := g ∈ S ∧ ∃ k : ℕ, g ^ k ∈ h1m S

theorem h1r_iff {S : Subalgebra A L} (u : S) :
    u ∈ ((maximalIdeal A).map (algebraMap A S)).radical ↔ h1r S u :=
  ⟨fun ⟨k, h⟩ => ⟨u.2, k, (mem_map_maximalIdeal_iff_mem_h1m S (u ^ k)).1 h⟩, fun ⟨_, k, h⟩ => ⟨k, (mem_map_maximalIdeal_iff_mem_h1m S (u ^ k)).2 h⟩⟩

theorem h1r_primes {S : Subalgebra A L} (u : S) : h1r S u ↔
    ∀ p : Ideal S, p.IsPrime → (maximalIdeal A).map (algebraMap A S) ≤ p → u ∈ p := by
  rw [← h1r_iff, Ideal.radical_eq_sInf, Ideal.mem_sInf]
  exact ⟨fun h p h1 h2 => h ⟨h2, h1⟩, fun h p hp => h p hp.2 hp.1⟩

theorem h1r.add {S : Subalgebra A L} {g g' : L} (h : h1r S g) (h' : h1r S g') : h1r S (g + g') :=
  (h1r_iff (⟨g, h.1⟩ + ⟨g', h'.1⟩)).1 (add_mem ((h1r_iff _).2 h) ((h1r_iff _).2 h'))

theorem h1r.mul {S : Subalgebra A L} {u g : L} (hu : u ∈ S) (h : h1r S g) : h1r S (u * g) :=
  (h1r_iff (⟨u, hu⟩ * ⟨g, h.1⟩)).1 (Ideal.mul_mem_left _ _ ((h1r_iff _).2 h))

theorem h1r.pow_sub {S : Subalgebra A L} {a b : L} (ha : a ∈ S) (hb : b ∈ S) (h : h1r S (a - b)) (n : ℕ) :
    h1r S (a ^ n - b ^ n) :=
  (h1r_iff ((⟨a, ha⟩ : S) ^ n - (⟨b, hb⟩ : S) ^ n)).1
    (Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow _ _ n) ((h1r_iff ((⟨a, ha⟩ : S) - (⟨b, hb⟩ : S))).2 h))

theorem map_mem_h1m {W : Type} [CommRing W] [Algebra A W] (φ : W →ₐ[A] L) {U : Subalgebra A W}
    {S : Subalgebra A L} (h : ∀ u ∈ U, φ u ∈ S) {g : W} (hg : g ∈ h1m U) : φ g ∈ h1m S := by
  refine Submodule.smul_induction_on hg ?_ ?_
  · intro a ha u hu
    rw [map_smul]; exact Submodule.smul_mem_smul ha (h u hu)
  · intro a b h1 h2
    rw [map_add]; exact add_mem h1 h2

theorem h1r.mono {S S' : Subalgebra A L} (h : S ≤ S') {g : L} (hg : h1r S g) : h1r S' g :=
  let ⟨h1, k, h2⟩ := hg
  ⟨h h1, k, map_mem_h1m (AlgHom.id A L) (fun _ hu => h hu) h2⟩

theorem h1r.down {S S' : Subalgebra A L} (h : S ≤ S') (hi : ∀ g ∈ S', IsIntegral S g) {g : L} (hg : g ∈ S)
    (h' : h1r S' g) : h1r S g := by
  letI : Algebra S S' := (Subalgebra.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower S S' L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.IsIntegral S S' := ⟨fun u =>
    (CompatibilityTheory.isIntegral_algebraMap_iff (A := S') (B := L) Subtype.val_injective).1 (hi u u.2)⟩
  refine (h1r_primes ⟨g, hg⟩).2 fun p hp hm => ?_
  obtain ⟨q, -, hq, rfl⟩ := CompatibilityTheory.Ideal.exists_ideal_over_prime_of_isIntegral p (⊥ : Ideal S') (by
    intro u hu
    have h0 : algebraMap S S' u = 0 := Ideal.mem_bot.1 (Ideal.mem_comap.1 hu)
    have : u = 0 := Subalgebra.inclusion_injective h (h0.trans (map_zero _).symm)
    rw [this]; exact zero_mem _)
  refine (h1r_primes ⟨g, h hg⟩).1 h' q hq ?_
  rw [Ideal.map_le_iff_le_comap] at hm ⊢
  exact fun a ha => hm ha

omit [IsLocalRing A] in
theorem h1_int_mono {S S' : Subalgebra A L} (h : S ≤ S') {g : L} (hg : IsIntegral S g) : IsIntegral S' g :=
  IsIntegral.map_of_comp_eq (Subalgebra.inclusion h).toRingHom (RingHom.id L) rfl hg

theorem adjoinIntegralClosure_mono {s t : Set L} (h : s ⊆ t) : AdjoinIntegralClosure₂ A s ≤ AdjoinIntegralClosure₂ A t :=
  fun _ hg => h1_int_mono (Algebra.adjoin_mono h) hg

theorem mem_adjoinIntegralClosure_of_mem {s : Set L} {g : L} (h : g ∈ s) : g ∈ AdjoinIntegralClosure₂ A s :=
  isIntegral_algebraMap (R := Algebra.adjoin A s) (x := ⟨g, Algebra.subset_adjoin h⟩)

theorem mem_adjoinIntegralClosure_of_pow_succ_mem {s : Set L} {g : L} {k : ℕ} (h : g ^ (k + 1) ∈ AdjoinIntegralClosure₂ A s) : g ∈ AdjoinIntegralClosure₂ A s :=
  IsIntegral.of_pow k.succ_pos h

theorem exists_pow_mul_mem_adjoinIntegralClosure_singleton {x y g : L} (hxy : y * x = 1) (hg : g ∈ AdjoinIntegralClosure₂ A {x, y}) : ∃ j : ℕ, x ^ j * g ∈ AdjoinIntegralClosure₂ A {x} := by
  have h : Algebra.adjoin A {x} ≤ Algebra.adjoin A {x, y} := Algebra.adjoin_mono (by simp)
  letI : Algebra (Algebra.adjoin A {x}) (Algebra.adjoin A {x, y}) :=
    (Subalgebra.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower (Algebra.adjoin A {x}) (Algebra.adjoin A {x, y}) L :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hx : x ∈ Algebra.adjoin A {x} := Algebra.subset_adjoin rfl
  haveI : IsLocalization (Submonoid.powers (⟨x, hx⟩ : Algebra.adjoin A {x})) (Algebra.adjoin A {x, y}) :=
    { map_units := by
        rintro ⟨_, j, rfl⟩
        rw [map_pow]
        exact (IsUnit.of_mul_eq_one_right ⟨y, Algebra.subset_adjoin (by simp)⟩ (Subtype.ext hxy)).pow j
      surj := fun z => by
        obtain ⟨a, ha⟩ := h1_clear (Algebra.adjoin A {x}) hx (by
          rintro _ (rfl | rfl)
          · exact ⟨0, by simpa using hx⟩
          · exact ⟨1, by rw [pow_one, mul_comm, hxy]; exact one_mem _⟩) z.2
        exact ⟨⟨⟨_, ha⟩, _, a, rfl⟩, Subtype.ext (mul_comm _ _)⟩
      exists_of_eq := fun {a b} e => ⟨1, by rw [Subalgebra.inclusion_injective h e]⟩ }
  obtain ⟨⟨_, j, rfl⟩, hj⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    (Submonoid.powers (⟨x, hx⟩ : Algebra.adjoin A {x})) g hg
  exact ⟨j, hj⟩

theorem h1r_clear {x y g : L} (hxy : y * x = 1) (hg : h1r (AdjoinIntegralClosure₂ A {x, y}) g) (h : g ∈ AdjoinIntegralClosure₂ A {x}) :
    h1r (AdjoinIntegralClosure₂ A {x}) (x * g) := by
  have hx : x ∈ AdjoinIntegralClosure₂ A {x} := mem_adjoinIntegralClosure_of_mem rfl
  have key : ∀ u ∈ h1m (AdjoinIntegralClosure₂ A {x, y}), ∃ j : ℕ, x ^ j * u ∈ h1m (AdjoinIntegralClosure₂ A {x}) := by
    intro u hu
    refine Submodule.smul_induction_on hu ?_ ?_
    · intro a ha u hu
      obtain ⟨j, hj⟩ := exists_pow_mul_mem_adjoinIntegralClosure_singleton hxy hu
      exact ⟨j, by rw [mul_smul_comm]; exact Submodule.smul_mem_smul ha hj⟩
    · rintro u v ⟨a, h1⟩ ⟨b, h2⟩
      exact ⟨a + b, by
        convert add_mem (mul_mem_h1m (pow_mem hx b) h1) (mul_mem_h1m (pow_mem hx a) h2) using 1; ring⟩
  obtain ⟨-, k, hk⟩ := hg
  obtain ⟨j, hj⟩ := key _ hk
  exact ⟨mul_mem hx h, j + k, by
    convert mul_mem_h1m (mul_mem (pow_mem hx k) (pow_mem h j)) hj using 1; ring⟩

theorem h1_glue {Y : Type} [CommRing Y] (p : Ideal Y) (hp : p.IsPrime) (n : ℕ) {z σ α β y κ : Y}
    (h1 : z ^ n - σ ^ n ∈ p) (h2 : σ * α + y * β = 1) (h3 : y * ((α * z + y * κ) ^ n - 1) ∈ p) :
    (α * z + y * κ) ^ n - 1 ∈ p := by
  refine (hp.mem_or_mem h3).elim (fun hy => ?_) id
  rw [← Ideal.Quotient.eq_zero_iff_mem] at h1 hy ⊢
  have h4 := congrArg (fun u => Ideal.Quotient.mk p u ^ n) h2
  simp only [map_add, map_mul, map_sub, map_pow, map_one, hy, zero_mul, add_zero, mul_pow, one_pow] at h1 h4 ⊢
  linear_combination Ideal.Quotient.mk p α ^ n * h1 + h4
end EtaleCohomologyTheory
end
end
section
open IsLocalRing
noncomputable section
namespace EtaleCohomologyTheory

theorem h1_data (hIFT : HenselianImplicitFunction) {A L : Type} [CommRing A] [HenselianLocalRing A] [Field L] [Algebra A L]
    (k : ℕ) (hn : IsUnit ((k + 1 : ℕ) : A)) {x y w : L} (hxy : y * x = 1) (hwZ : w ∈ AdjoinIntegralClosure₂ A {x, y})
    (hw : h1r (AdjoinIntegralClosure₂ A {x, y}) (w ^ (k + 1) - 1)) :
    ∃ N : ℕ, ∃ f ∈ AdjoinIntegralClosure₂ A {x}, ∃ b ∈ AdjoinIntegralClosure₂ A {x}, ∃ e ∈ AdjoinIntegralClosure₂ A {x}, ∃ s ∈ AdjoinIntegralClosure₂ A {y}, f - b ^ (k + 1) = e * f ^ 2 ∧
      f - b ^ (k + 1) ∈ h1m (AdjoinIntegralClosure₂ A {x}) ∧ h1r (AdjoinIntegralClosure₂ A {x, y}) (b - w * x ^ N * (1 + y * s)) ∧
      (y ^ N) ^ (k + 1) * f - (1 + y * s) ^ (k + 1) ∈ h1m (AdjoinIntegralClosure₂ A {y}) := by
  obtain ⟨j, hj⟩ := exists_pow_mul_mem_adjoinIntegralClosure_singleton hxy hwZ
  have hxZ : x ∈ AdjoinIntegralClosure₂ A {x, y} := mem_adjoinIntegralClosure_of_mem (by simp)
  have hyZ : y ∈ AdjoinIntegralClosure₂ A {x, y} := mem_adjoinIntegralClosure_of_mem (by simp)
  have htZ : x ^ j * w ∈ AdjoinIntegralClosure₂ A {x, y} := mul_mem (pow_mem hxZ j) hwZ
  obtain ⟨d, hd⟩ := exists_pow_mul_mem_adjoinIntegralClosure_singleton (x := y) (y := x) (g := x ^ j * w) (by rw [mul_comm, hxy])
    (by rwa [Set.pair_comm])
  generalize ht : x ^ j * w = t at hj htZ hd
  let W := Algebra.adjoin A {x, y, t}
  have hx : x ∈ W := Algebra.subset_adjoin (by simp)
  have hy : y ∈ W := Algebra.subset_adjoin (by simp)
  have htW : t ∈ W := Algebra.subset_adjoin (by simp)
  have hwW : w ∈ W := by
    have : w = y ^ j * t := by rw [← ht, ← mul_assoc, ← mul_pow, hxy, one_pow, one_mul]
    rw [this]; exact mul_mem (pow_mem hy j) htW
  have hWZ : W ≤ AdjoinIntegralClosure₂ A {x, y} := Algebra.adjoin_le (by rintro _ (rfl | rfl | rfl) <;> assumption)
  have hr := hw.down hWZ (fun g hg => h1_int_mono (Algebra.adjoin_mono (by
    rintro _ (rfl | rfl) <;> simp)) hg) (sub_mem (pow_mem hwW _) (one_mem _))
  obtain ⟨U, V, iU, iV, N, f, hf, b, hb, e, he, s, hs, h1, h2, h3, h4⟩ := h1_level2 hIFT (W := W) k hn
    (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) (t := ⟨t, htW⟩) (Subtype.ext hxy) (by
      rintro ⟨g, hg⟩
      have : g ∈ (Algebra.adjoin A {(⟨x, hx⟩ : W), ⟨y, hy⟩, ⟨t, htW⟩}).map W.val := by
        rw [AlgHom.map_adjoin]; simpa [Set.image_insert_eq] using hg
      obtain ⟨u, hu, rfl⟩ := this
      exact hu) d
    (IsIntegralOverAdjoin.of_map W.val Subtype.val_injective hj) (IsIntegralOverAdjoin.of_map W.val Subtype.val_injective hd) ⟨w, hwW⟩
    ((h1r_iff _).2 hr)
  have jU : ∀ u ∈ U, W.val u ∈ AdjoinIntegralClosure₂ A {x} := fun u hu =>
    (iU u hu).map (A' := A) W.val.toRingHom fun a => ⟨a, rfl⟩
  have jV : ∀ u ∈ V, W.val u ∈ AdjoinIntegralClosure₂ A {y} := fun u hu =>
    (iV u hu).map (A' := A) W.val.toRingHom fun a => ⟨a, rfl⟩
  exact ⟨N, f, jU f hf, b, jU b hb, e, jU e he, s, jV s hs, congrArg Subtype.val h1, map_mem_h1m W.val jU h2,
    ((h1r_iff _).1 h3).mono hWZ, map_mem_h1m W.val jV h4⟩

theorem h1_core (hIFT : HenselianImplicitFunction) {A L : Type} [CommRing A] [HenselianLocalRing A] [Field L] [IsAlgClosed L]
    [Algebra A L] (k : ℕ) (hn : IsUnit ((k + 1 : ℕ) : A)) {x y w : L} (hxy : y * x = 1) (hwZ : w ∈ AdjoinIntegralClosure₂ A {x, y})
    (hw : h1r (AdjoinIntegralClosure₂ A {x, y}) (w ^ (k + 1) - 1)) :
    ∃ τ ∈ AdjoinIntegralClosure₂ A {x}, ∃ θ ∈ AdjoinIntegralClosure₂ A {y}, h1r (AdjoinIntegralClosure₂ A {x}) (τ ^ (k + 1) - 1) ∧ h1r (AdjoinIntegralClosure₂ A {y}) (θ ^ (k + 1) - 1) ∧
      h1r (AdjoinIntegralClosure₂ A {x, y}) (θ - w * τ) := by
  obtain ⟨N, f, hf, b, hb, e, he, s, hs, h1, h2, h3, h4⟩ := h1_data hIFT k hn hxy hwZ hw
  have hXZ : AdjoinIntegralClosure₂ A {x} ≤ AdjoinIntegralClosure₂ A {x, y} := adjoinIntegralClosure_mono (by simp)
  have hYZ : AdjoinIntegralClosure₂ A {y} ≤ AdjoinIntegralClosure₂ A {x, y} := adjoinIntegralClosure_mono (by simp)
  have hy : y ∈ AdjoinIntegralClosure₂ A {y} := mem_adjoinIntegralClosure_of_mem rfl
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (1 - e * f) k.succ_pos
  obtain ⟨z, hz, hzb⟩ : ∃ z, z ^ (k + 1) = f ∧ z * ρ = b := by
    have h5 : f * ρ ^ (k + 1) = b ^ (k + 1) := by rw [hρ]; linear_combination h1
    by_cases h0 : ρ = 0
    · obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq f k.succ_pos
      refine ⟨z, hz, ?_⟩
      rw [h0, zero_pow k.succ_ne_zero, mul_zero] at h5
      rw [h0, mul_zero, pow_eq_zero_iff k.succ_ne_zero |>.1 h5.symm]
    · exact ⟨b / ρ, by rw [div_pow, ← h5]; field_simp, by field_simp⟩
  have hρX : ρ ∈ AdjoinIntegralClosure₂ A {x} := mem_adjoinIntegralClosure_of_pow_succ_mem (by rw [hρ]; exact sub_mem (one_mem _) (mul_mem he hf))
  have hzX : z ∈ AdjoinIntegralClosure₂ A {x} := mem_adjoinIntegralClosure_of_pow_succ_mem (by rw [hz]; exact hf)
  have hef : h1r (AdjoinIntegralClosure₂ A {x}) (e * f) := ⟨mul_mem he hf, 2, by
    convert mul_mem_h1m he h2 using 1; rw [h1]; ring⟩
  have hτX : ρ ^ k ∈ AdjoinIntegralClosure₂ A {x} := pow_mem hρX k
  have hτ : h1r (AdjoinIntegralClosure₂ A {x}) ((ρ ^ k) ^ (k + 1) - 1) := by
    have := h1r.pow_sub (pow_mem hρX (k + 1)) (one_mem _)
      (by convert hef.mul (neg_mem (one_mem _)) using 1; rw [hρ]; ring) k
    convert this using 1; ring
  have hσ : 1 + y * s ∈ AdjoinIntegralClosure₂ A {y} := add_mem (one_mem _) (mul_mem hy hs)
  have hz' : y ^ N * z ∈ AdjoinIntegralClosure₂ A {y} := mem_adjoinIntegralClosure_of_pow_succ_mem (k := k) (by
    rw [mul_pow, hz]; convert add_mem (mem_of_mem_h1m h4) (pow_mem hσ (k + 1)) using 1; ring)
  have hwτ : w * ρ ^ k ∈ AdjoinIntegralClosure₂ A {x, y} := mul_mem hwZ (hXZ hτX)
  have hyx : x * y = 1 := by rw [mul_comm, hxy]
  obtain ⟨j, hj⟩ := exists_pow_mul_mem_adjoinIntegralClosure_singleton hyx (g := w * ρ ^ k) (by rwa [Set.pair_comm])
  let α := ∑ i ∈ Finset.range (j + 1), (-(y * s)) ^ i
  have hα : α ∈ AdjoinIntegralClosure₂ A {y} := sum_mem fun i _ => pow_mem (neg_mem (mul_mem hy hs)) i
  have hα' : (1 + y * s) * α + y * (y ^ j * (-s) ^ (j + 1)) = 1 := by
    have h6 : (1 - -(y * s)) * α = 1 - (-(y * s)) ^ (j + 1) := mul_neg_geom_sum _ _
    have h7 : (-(y * s)) ^ (j + 1) = y ^ (j + 1) * (-s) ^ (j + 1) := by rw [← mul_pow]; congr 1; ring
    linear_combination h6 - h7
  have hκ : (-s) ^ (j + 1) * (y ^ j * (w * ρ ^ k)) ∈ AdjoinIntegralClosure₂ A {y} := mul_mem (pow_mem (neg_mem hs) _) hj
  have hθ := add_mem (mul_mem hα hz') (mul_mem hy hκ)
  have h8 : h1r (AdjoinIntegralClosure₂ A {x, y}) (α * (y ^ N * z) + y * ((-s) ^ (j + 1) * (y ^ j * (w * ρ ^ k))) - w * ρ ^ k) := by
    have hyN := mul_mem (hYZ hα) (hYZ (pow_mem hy N))
    convert ((hef.mul hzX).mono hXZ |>.mul hyN).add (h3.mul (mul_mem hyN (hXZ hτX))) using 1
    have hp : y ^ N * x ^ N = 1 := by rw [← mul_pow, hxy, one_pow]
    have hρ' : ρ ^ (k + 1) = 1 - e * f := hρ
    linear_combination w * ρ ^ k * hα' + α * ρ ^ k * w * (1 + y * s) * hp - α * y ^ N * z * hρ'
      + α * y ^ N * ρ ^ k * hzb
  refine ⟨_, hτX, _, hθ, hτ, ?_, h8⟩
  have h9 := ((h8.pow_sub (hYZ hθ) hwτ (k + 1)).add (hw.mul (pow_mem (hXZ hτX) (k + 1)))).add (hτ.mono hXZ)
  have h10 := h1r_clear hyx (g := _ ^ (k + 1) - 1) (by rw [Set.pair_comm]; convert h9 using 1; ring)
    (sub_mem (pow_mem hθ (k + 1)) (one_mem _))
  refine (h1r_primes ((⟨α, hα⟩ * ⟨_, hz'⟩ + ⟨y, hy⟩ * ⟨_, hκ⟩ : AdjoinIntegralClosure₂ A {y}) ^ (k + 1) - 1)).2 fun p hp hm => ?_
  refine h1_glue p hp _ (σ := ⟨_, hσ⟩) (β := ⟨_, mul_mem (pow_mem hy j) (pow_mem (neg_mem hs) (j + 1))⟩)
    (hm ((mem_map_maximalIdeal_iff_mem_h1m _ _).2 ?_)) (Subtype.ext hα') ((h1r_primes _).1 h10 p hp hm)
  convert h4 using 1
  change (y ^ N * z) ^ (k + 1) - _ = _
  rw [mul_pow, hz]; rfl
end EtaleCohomologyTheory
end
end
section
open IsLocalRing
noncomputable section
namespace EtaleCohomologyTheory

theorem h1_prim {A S : Type} [CommRing A] [CommRing S] [IsDomain S] [Algebra A S] {k : ℕ}
    (hn : IsUnit ((k + 1 : ℕ) : A)) {ζ : S} (hζ : IsPrimitiveRoot ζ (k + 1)) (p : Ideal S) [p.IsPrime] :
    IsPrimitiveRoot (Ideal.Quotient.mk p ζ) (k + 1) := by
  refine IsPrimitiveRoot.mk_of_lt _ k.succ_pos (by rw [← map_pow, hζ.pow_eq_one, map_one]) fun l h0 hl h => ?_
  have h1 := congrArg (Ideal.Quotient.mk p) hζ.prod_one_sub_pow_eq_order
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
  rw [map_prod, Finset.prod_eq_zero (i := l) (by simp; omega) (by simp [h])] at h1
  have h2 := (hn.map (algebraMap A (S ⧸ p))).ne_zero
  simp only [map_natCast, map_add, map_one] at h1 h2
  exact h2 (by push_cast; exact h1.symm)

theorem h1_inj {T : Type} [CommRing T] {n : ℕ} {ζ : T} (hζ : IsPrimitiveRoot ζ n) {i j : ℕ}
    (hn : n ≠ 0) (h : ζ ^ i = ζ ^ j) : (i : ZMod n) = j := by
  obtain ⟨u, rfl⟩ := hζ.isUnit hn
  rw [ZMod.natCast_eq_natCast_iff, (IsPrimitiveRoot.coe_units_iff.1 hζ).eq_orderOf, ← pow_eq_pow_iff_modEq]
  exact Units.ext (by simpa using h)

variable {A L : Type} [CommRing A] [IsLocalRing A] [Field L] [Algebra A L]

def fibreToPrimeSpectrum (s : Set L) : Fib A s → PrimeSpectrum (AdjoinIntegralClosure₂ A s) := fun p => p.1

theorem h1_closed (s : Set L) : Topology.IsClosedEmbedding (fibreToPrimeSpectrum (A := A) s) :=
  IsClosed.isClosedEmbedding_subtypeVal
    (s := {p : PrimeSpectrum (AdjoinIntegralClosure₂ A s) | (maximalIdeal A).map (algebraMap A (AdjoinIntegralClosure₂ A s)) ≤ p.asIdeal})
    ((PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).2 ⟨(maximalIdeal A).map (algebraMap A (AdjoinIntegralClosure₂ A s)), rfl⟩)

theorem mem_asIdeal_of_ov {s t : Set L} {q : Fib A t} {p : Fib A s} (h : q.FibrePointLiesOver A p) (u : AdjoinIntegralClosure₂ A s) (v : AdjoinIntegralClosure₂ A t)
    (e : (u : L) = v) (hu : u ∈ p.1.asIdeal) : v ∈ q.1.asIdeal := by
  obtain ⟨u, h1⟩ := u
  obtain ⟨v, h2⟩ := v
  obtain rfl : u = v := e
  exact (h u h1 h2).1 hu

theorem h1_zeta {k : ℕ} {ζ : L} (hζ : IsPrimitiveRoot ζ (k + 1)) (s : Set L) : ζ ∈ AdjoinIntegralClosure₂ A s :=
  mem_adjoinIntegralClosure_of_pow_succ_mem (k := k) (by rw [hζ.pow_eq_one]; exact one_mem _)

theorem h1_prim' {k : ℕ} (hn : IsUnit ((k + 1 : ℕ) : A)) {ζ : L} (hζ : IsPrimitiveRoot ζ (k + 1)) {s : Set L}
    (p : Fib A s) : IsPrimitiveRoot (Ideal.Quotient.mk p.1.asIdeal ⟨ζ, h1_zeta hζ s⟩) (k + 1) :=
  h1_prim hn (IsPrimitiveRoot.of_map_of_injective (f := (AdjoinIntegralClosure₂ A s).val) hζ Subtype.val_injective) _

theorem h1_log {k : ℕ} (hn : IsUnit ((k + 1 : ℕ) : A)) {ζ : L} (hζ : IsPrimitiveRoot ζ (k + 1)) {s : Set L}
    (u : AdjoinIntegralClosure₂ A s) (hu : h1r (AdjoinIntegralClosure₂ A s) ((u : L) ^ (k + 1) - 1)) :
    ∃ a : Fib A s → ZMod (k + 1), IsLocallyConstant a ∧
      ∀ p, u - ⟨ζ, h1_zeta hζ s⟩ ^ (a p).val ∈ p.1.asIdeal := by
  have : ∀ p : Fib A s, ∃ i : ZMod (k + 1), u - ⟨ζ, h1_zeta hζ s⟩ ^ i.val ∈ p.1.asIdeal := fun p => by
    have h1 := (h1r_primes (u ^ (k + 1) - 1)).1 hu _ p.1.isPrime p.2
    rw [← Ideal.Quotient.eq, map_pow, map_one] at h1
    obtain ⟨i, hi, e⟩ := (h1_prim' hn hζ p).eq_pow_of_pow_eq_one h1
    exact ⟨i, by rw [ZMod.val_natCast_of_lt hi, ← Ideal.Quotient.eq, map_pow, e]⟩
  choose a ha using this
  refine ⟨a, fun T => ?_, ha⟩
  rw [← isClosed_compl_iff]
  have : (a ⁻¹' T)ᶜ = ⋃ i ∈ Tᶜ, fibreToPrimeSpectrum s ⁻¹' PrimeSpectrum.zeroLocus {u - ⟨ζ, h1_zeta hζ s⟩ ^ i.val} := by
    ext p
    simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_preimage, PrimeSpectrum.mem_zeroLocus,
      Set.singleton_subset_iff, SetLike.mem_coe]
    refine ⟨fun h => ⟨a p, h, ha p⟩, fun ⟨i, h, hi⟩ => ?_⟩
    have h1 := ha p
    change _ ∈ p.1.asIdeal at hi
    rw [← Ideal.Quotient.eq, map_pow] at h1 hi
    have h2 := h1_inj (h1_prim' hn hζ p) k.succ_ne_zero (h1.symm.trans hi)
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h2
    rwa [h2]
  rw [this]
  exact (Set.toFinite _).isClosed_biUnion fun i _ =>
    (PrimeSpectrum.isClosed_zeroLocus _).preimage (h1_closed s).continuous

theorem h1_sep {s : Set L} {E : Set (Fib A s)} (hE : IsClopen E) :
    ∃ e : AdjoinIntegralClosure₂ A s, ∀ p : Fib A s, (p ∈ E → 1 - e ∈ p.1.asIdeal) ∧ (p ∉ E → e ∈ p.1.asIdeal) := by
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1 ((h1_closed s).isClosedMap _ hE.isClosed)
  obtain ⟨J, hJ⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1
    ((h1_closed s).isClosedMap _ hE.compl.isClosed)
  have : I ⊔ J = ⊤ := by
    rw [← PrimeSpectrum.zeroLocus_empty_iff_eq_top, PrimeSpectrum.zeroLocus_sup, ← hI, ← hJ,
      ← Set.image_inter (h1_closed s).injective]
    simp
  obtain ⟨i, hi, e, he, h⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 this)
  refine ⟨e, fun p => ⟨fun hp => ?_, fun hp => ?_⟩⟩
  · have : p.1 ∈ PrimeSpectrum.zeroLocus (I : Set _) := by
      have : fibreToPrimeSpectrum s p ∈ fibreToPrimeSpectrum s '' E := ⟨p, hp, rfl⟩
      rwa [hI] at this
    rw [← h, add_sub_cancel_right]; exact this hi
  · have : p.1 ∈ PrimeSpectrum.zeroLocus (J : Set _) := by
      have : fibreToPrimeSpectrum s p ∈ fibreToPrimeSpectrum s '' Eᶜ := ⟨p, hp, rfl⟩
      rwa [hJ] at this
    exact this he

open Classical in
theorem h1_ind (hIFT : HenselianImplicitFunction) {A L : Type} [CommRing A] [HenselianLocalRing A] [Field L] [IsAlgClosed L]
    [Algebra A L] (k : ℕ) (hn : IsUnit ((k + 1 : ℕ) : A)) {x y : L} (hxy : y * x = 1)
    {E : Set (Fib A {x, y})} (hE : IsClopen E) :
    ∃ (a : Fib A {x} → ZMod (k + 1)) (a' : Fib A {y} → ZMod (k + 1)), IsLocallyConstant a ∧ IsLocallyConstant a' ∧
      ∀ (q : Fib A {x, y}) p p', q.FibrePointLiesOver A p → q.FibrePointLiesOver A p' → (if q ∈ E then 1 else 0) = a' p' - a p := by
  have : NeZero ((k + 1 : ℕ) : L) := ⟨by simpa using (hn.map (algebraMap A L)).ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot L (k + 1)
  obtain ⟨e, he⟩ := h1_sep hE
  let z : AdjoinIntegralClosure₂ A {x, y} := ⟨ζ, h1_zeta hζ _⟩
  obtain ⟨w, hw0⟩ : ∃ w : AdjoinIntegralClosure₂ A {x, y}, w = 1 + (z - 1) * e := ⟨_, rfl⟩
  have hw : ∀ q : Fib A {x, y}, Ideal.Quotient.mk q.1.asIdeal w
      = Ideal.Quotient.mk q.1.asIdeal z ^ (if q ∈ E then 1 else 0) := fun q => by
    rw [← map_pow, Ideal.Quotient.eq]
    split_ifs with h
    · convert Ideal.mul_mem_left _ (1 - z) ((he q).1 h) using 1; rw [hw0]; ring
    · convert Ideal.mul_mem_left _ (z - 1) ((he q).2 h) using 1; rw [hw0]; ring
  obtain ⟨τ, hτ, θ, hθ, h1, h2, h3⟩ := h1_core hIFT k hn hxy w.2
    ((h1r_primes (w ^ (k + 1) - 1)).2 fun p hp hm => by
      have := hw ⟨⟨p, hp⟩, hm⟩
      rw [← Ideal.Quotient.eq, map_pow, map_one, this, ← pow_mul, mul_comm, pow_mul,
        (h1_prim' hn hζ ⟨⟨p, hp⟩, hm⟩).pow_eq_one, one_pow])
  obtain ⟨a, ha, ha2⟩ := h1_log hn hζ ⟨τ, hτ⟩ h1
  obtain ⟨a', ha', ha2'⟩ := h1_log hn hζ ⟨θ, hθ⟩ h2
  refine ⟨a, a', ha, ha', fun q p p' hp hp' => ?_⟩
  have hτ' : τ ∈ AdjoinIntegralClosure₂ A {x, y} := adjoinIntegralClosure_mono (by simp) hτ
  have hθ' : θ ∈ AdjoinIntegralClosure₂ A {x, y} := adjoinIntegralClosure_mono (by simp) hθ
  have e1 : ⟨τ, hτ'⟩ - z ^ (a p).val ∈ q.1.asIdeal := mem_asIdeal_of_ov hp _ _ (by simp [z]) (ha2 p)
  have e2 : ⟨θ, hθ'⟩ - z ^ (a' p').val ∈ q.1.asIdeal := mem_asIdeal_of_ov hp' _ _ (by simp [z]) (ha2' p')
  have e3 := (h1r_primes ((⟨θ, hθ'⟩ : AdjoinIntegralClosure₂ A {x, y}) - w * ⟨τ, hτ'⟩)).1 h3 _ q.1.isPrime q.2
  rw [← Ideal.Quotient.eq] at e1 e2 e3
  rw [map_mul, e1, e2, hw, map_pow, map_pow, ← pow_add] at e3
  have e4 := h1_inj (h1_prim' hn hζ q) k.succ_ne_zero e3
  rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at e4
  rw [e4]; split_ifs <;> simp

theorem stH1_of_henselianImplicitFunction (hIFT : HenselianImplicitFunction) : StH1 := by
  intro A _ _ L _ _ _ x n hx hn M _ hM φ hφ
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := n) (by rintro rfl; simp at hn)
  have : CompactSpace (Fib A {x, x⁻¹}) := (h1_closed _).compactSpace
  choose a a' ha ha' h using fun m : M => h1_ind hIFT k hn (inv_mul_cancel₀ hx) (hφ.isClopen_fiber m)
  have hM' : ∀ m : M, zmultiplesHom M m ((k + 1 : ℕ) : ℤ) = 0 := fun m => by
    rw [zmultiplesHom_apply, natCast_zsmul]; exact hM m
  let ψ : M → ZMod (k + 1) →+ M := fun m => ZMod.lift (k + 1) ⟨zmultiplesHom M m, hM' m⟩
  have hψ : ∀ m, ψ m 1 = m := fun m => by
    have := ZMod.lift_coe (k + 1) ⟨zmultiplesHom M m, hM' m⟩ 1
    simpa using this
  let T := hφ.range_finite.toFinset
  have lc : ∀ {X : Type} [TopologicalSpace X] (b : M → X → ZMod (k + 1)), (∀ m, IsLocallyConstant (b m)) →
      IsLocallyConstant fun p => -∑ m ∈ T, ψ m (b m p) := fun b hb => by
    induction T using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact IsLocallyConstant.const (-0 : M)
    | insert m T hm ih =>
      simp only [Finset.sum_insert hm, neg_add]
      exact ((hb m).comp fun i => -ψ m i).add ih
  refine ⟨_, _, lc a ha, lc a' ha', fun q p p' hp hp' => ?_⟩
  rw [neg_sub_neg, ← Finset.sum_sub_distrib]
  simp only [← map_sub, ← h _ q p p' hp hp']
  rw [Finset.sum_eq_single (φ q)]
  · simp [hψ]
  · intro m _ hm; simp [hm.symm]
  · intro hq; simp [T] at hq
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Topology
noncomputable section
namespace EtaleCohomologyTheory
namespace AffineLineCharts

theorem fib_eq_of_ov {A L : Type} [CommRing A] [IsLocalRing A] [Field L] [Algebra A L] {s t : Set L}
    (hst : s ⊆ t) {q : Fib A t} {p p' : Fib A s} (h : q.FibrePointLiesOver A p) (h' : q.FibrePointLiesOver A p') : p = p' := by
  apply Subtype.ext; apply PrimeSpectrum.ext; ext ⟨c, hc⟩
  rw [h c hc (Bc_le_Bc_of_subset hst hc), h' c hc (Bc_le_Bc_of_subset hst hc)]

section
variable {A L : Type} [CommRing A] [HenselianLocalRing A] [Field L] [IsAlgClosed L] [Algebra A L] {x : L}
  (hx : x ≠ 0) {Y₀ : SmallScheme₂} {U V : Y₀.Opens}
  (eU : U.toScheme ≃ₜ Fib A {x}) (eV : V.toScheme ≃ₜ Fib A {x⁻¹}) (eW : (U ⊓ V).toScheme ≃ₜ Fib A {x, x⁻¹})
  (cU : ∀ w, (eW w).FibrePointLiesOver A (eU (Y₀.homOfLE inf_le_left w)))
  (cV : ∀ w, (eW w).FibrePointLiesOver A (eV (Y₀.homOfLE inf_le_right w)))
include hx cU cV

theorem fib_h0 (hcov : ∀ y, y ∈ U ∨ y ∈ V) :
    Nonempty Y₀ ∧ ∀ (M : Type) (f : LocallyConstant Y₀ M) (y y' : Y₀), f y = f y' := by
  obtain ⟨hne, hc⟩ := normalizationSpecialFibreConnected₂ A L x hx
  refine ⟨hne.elim (fun ⟨p⟩ => ⟨U.ι (eU.symm p)⟩) (fun ⟨p⟩ => ⟨V.ι (eV.symm p)⟩), fun M f y y' => ?_⟩
  have hs1 : ({x} : Set L) ⊆ {x, x⁻¹} := by simp
  have hs2 : ({x⁻¹} : Set L) ⊆ {x, x⁻¹} := by simp
  obtain ⟨m, hm1, hm2⟩ := hc M (fun p => f (U.ι (eU.symm p))) (fun p => f (V.ι (eV.symm p)))
    (f.isLocallyConstant.comp_continuous (U.ι.continuous.comp eU.symm.continuous))
    (f.isLocallyConstant.comp_continuous (V.ι.continuous.comp eV.symm.continuous))
    (fun q p p' hp hp' => by
      have c1 := cU (eW.symm q)
      have c2 := cV (eW.symm q)
      rw [Homeomorph.apply_symm_apply] at c1 c2
      rw [fib_eq_of_ov hs1 hp c1, fib_eq_of_ov hs2 hp' c2, Homeomorph.symm_apply_apply,
        Homeomorph.symm_apply_apply, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply,
        Scheme.homOfLE_ι, Scheme.homOfLE_ι])
  have key : ∀ y, f y = m := fun y => (hcov y).elim
    (fun hy => (congrArg (fun z => f (U.ι z)) (eU.symm_apply_apply ⟨y, hy⟩)).symm.trans (hm1 _))
    (fun hy => (congrArg (fun z => f (V.ι z)) (eV.symm_apply_apply ⟨y, hy⟩)).symm.trans (hm2 _))
  rw [key, key]

theorem fib_h1 {n : ℕ} (hn : IsUnit (n : A)) (M : Type) [AddCommGroup M] (hM : ∀ m : M, n • m = 0)
    (φ : LocallyConstant (U ⊓ V).toScheme M) : ∃ (α : LocallyConstant U.toScheme M)
      (β : LocallyConstant V.toScheme M),
      ∀ w, φ w = α (Y₀.homOfLE inf_le_left w) - β (Y₀.homOfLE inf_le_right w) := by
  obtain ⟨a, a', ha, ha', H⟩ := stH1_of_henselianImplicitFunction henselianImplicitFunction_holds A L x n hx hn M hM (fun q => φ (eW.symm q))
    (φ.isLocallyConstant.comp_continuous eW.symm.continuous)
  refine ⟨⟨fun u => a (eU u), ha.comp_continuous eU.continuous⟩,
    ⟨fun v => a' (eV v), ha'.comp_continuous eV.continuous⟩, fun w => ?_⟩
  have := H (eW w) _ _ (cU w) (cV w)
  rw [Homeomorph.symm_apply_apply] at this
  exact this

end
end AffineLineCharts
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Topology
noncomputable section
namespace EtaleCohomologyTheory
namespace AffineLineCharts
variable {Λ : Type} [CommRing Λ] {W X Y Z S : SmallScheme₂}

theorem absIntClosed_pieces {N : ℕ} [Tor Λ N] {A : Type} [CommRing A] [HenselianLocalRing A] (hN : IsUnit (N : A))
    {L : Type} [Field L] [Algebra A L] {η : Sp L ⟶ Y} (h : IsAbsolutelyIntegrallyClosed η) {Y₀ : SmallScheme₂} (a : Y₀ ⟶ Y)
    [IsClosedImmersion a] (φY : A →+* Γ(Y, ⊤))
    (hφ : ∀ z, algebraMap A L z = iota η ⊤ (fun _ _ => trivial) (φY z))
    (hm : ∀ y, y ∈ Set.range a ↔ ∀ z ∈ IsLocalRing.maximalIdeal A, y ∉ Y.basicOpen (φY z))
    (O₁ O₂ : Y.Opens) (h₁ : IsAffineOpen O₁) (h₂ : IsAffineOpen O₂) (h₁₂ : IsAffineOpen (O₁ ⊓ O₂))
    (hcov : ∀ y, y ∈ O₁ ∨ y ∈ O₂) (e₁ : ⊤ ≤ η ⁻¹ᵁ O₁) (e₂ : ⊤ ≤ η ⁻¹ᵁ O₂) {x : L} (hx : x ≠ 0)
    (r₁ : ∀ y, y ∈ AdjoinIntegralClosure₂ A {x} ↔ ∃ r, iota η O₁ e₁ r = y)
    (r₂ : ∀ y, y ∈ AdjoinIntegralClosure₂ A {x⁻¹} ↔ ∃ r, iota η O₂ e₂ r = y)
    (r₁₂ : ∀ y, y ∈ AdjoinIntegralClosure₂ A {x, x⁻¹} ↔ ∃ r, iota η (O₁ ⊓ O₂) (fun _ hp => ⟨e₁ hp, e₂ hp⟩) r = y)
    (M : ModuleCat.{0} Λ) : (DerivedArrowOver.cst a M).Acyc := by
  have := h.cl
  have hW : a ⁻¹ᵁ O₁ ⊓ a ⁻¹ᵁ O₂ = a ⁻¹ᵁ (O₁ ⊓ O₂) := rfl
  obtain ⟨E₁, hE₁⟩ := piece_data h a φY hφ hm h₁ e₁ {x} r₁ (a ⁻¹ᵁ O₁) rfl
  obtain ⟨E₂, hE₂⟩ := piece_data h a φY hφ hm h₂ e₂ {x⁻¹} r₂ (a ⁻¹ᵁ O₂) rfl
  obtain ⟨E₁₂, hE₁₂⟩ := piece_data h a φY hφ hm h₁₂ _ {x, x⁻¹} r₁₂ (a ⁻¹ᵁ O₁ ⊓ a ⁻¹ᵁ O₂) hW
  have pt : ∀ (w : (a ⁻¹ᵁ O₁ ⊓ a ⁻¹ᵁ O₂).toScheme) (V : Y₀.Opens) (hle : a ⁻¹ᵁ O₁ ⊓ a ⁻¹ᵁ O₂ ≤ V),
      a (V.ι (Y₀.homOfLE hle w)) = a ((a ⁻¹ᵁ O₁ ⊓ a ⁻¹ᵁ O₂).ι w) := fun w V hle =>
    congrArg a (by rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι])
  let ψ₁ := reOf (AdjoinIntegralClosure₂ A {x}) (iota η O₁ e₁) (IsAbsolutelyIntegrallyClosed.injective h O₁ e₁) r₁
  let ψ₂ := reOf (AdjoinIntegralClosure₂ A {x⁻¹}) (iota η O₂ e₂) (IsAbsolutelyIntegrallyClosed.injective h O₂ e₂) r₂
  let ψ₁₂ := reOf (AdjoinIntegralClosure₂ A {x, x⁻¹}) (iota η (O₁ ⊓ O₂) (fun _ hp => ⟨e₁ hp, e₂ hp⟩))
    (IsAbsolutelyIntegrallyClosed.injective h _ _) r₁₂
  have cU : ∀ w, (E₁₂ w).FibrePointLiesOver A (E₁ (Y₀.homOfLE inf_le_left w)) := fun w b hs ht =>
    mem_asIdeal_iff_of_basicOpen (Y := Y) inf_le_left ψ₁ ψ₁₂ (fun r => by
      exact iota_res η _ _ _ r) _ _ _ w.2
      (fun c => by rw [hE₁, pt]; exact Iff.rfl) (hE₁₂ w) b hs ht
  have cV : ∀ w, (E₁₂ w).FibrePointLiesOver A (E₂ (Y₀.homOfLE inf_le_right w)) := fun w b hs ht =>
    mem_asIdeal_iff_of_basicOpen (Y := Y) inf_le_right ψ₂ ψ₁₂ (fun r => by
      exact iota_res η _ _ _ r) _ _ _ w.2
      (fun c => by rw [hE₂, pt]; exact Iff.rfl) (hE₁₂ w) b hs ht
  have hcov₀ : ∀ y, y ∈ a ⁻¹ᵁ O₁ ∨ y ∈ a ⁻¹ᵁ O₂ := fun y => hcov (a y)
  obtain ⟨hne, hc⟩ := fib_h0 hx E₁ E₂ E₁₂ cU cV hcov₀
  have hM : ∀ m : M, N • m = 0 := fun m => by
    rw [← Nat.cast_smul_eq_nsmul Λ, Tor.tor, zero_smul]
  refine acyc_of_fibre (N := N) h a M hne (hc M) (mv_vanish Y₀ _ _ hcov₀ M
    (piece_acyc (N := N) h a h₁ _ rfl M) (piece_acyc (N := N) h a h₂ _ rfl M)
    (piece_acyc (N := N) h a h₁₂ _ hW M) (fun φ => fib_h1 hx E₁ E₂ E₁₂ cU cV hN M hM φ))

end AffineLineCharts
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Polynomial
noncomputable section
namespace EtaleCohomologyTheory
namespace AffineLineCharts

theorem int_range {A L R : Type} [CommRing A] [Field L] [Algebra A L] [CommRing R] (ι : R →+* L)
    (S : Subalgebra A L) (hS : ∀ y ∈ S, ∃ r, ι r = y) (y : L) (hy : IsIntegral S y) : ι.IsIntegralElem y := by
  obtain ⟨p, hp, hp0⟩ := hy
  have hl : p.map (algebraMap S L) ∈ lifts ι := by
    rw [lifts_iff_coeff_lifts]; intro n
    rw [coeff_map]; exact hS _ (p.coeff n).2
  obtain ⟨q, hq1, -, hq2⟩ := lifts_and_natDegree_eq_and_monic hl (hp.map _)
  refine ⟨q, hq2, ?_⟩
  rw [← Polynomial.eval_map, hq1, Polynomial.eval_map]; exact hp0

section
variable {A : Type} [CommRing A] {L : Type} [Field L] [Algebra A L] {Y : SmallScheme₂} {η : Sp L ⟶ Y}
  {P : SmallScheme₂} (p : P ⟶ Sp A) (ν : Y ⟶ P) [IsIntegralHom ν]
  (hφ : ∀ z, algebraMap A L z = iota η ⊤ (fun _ _ => trivial) ((ν ≫ p).appTop ((Scheme.ΓSpecIso (.of A)).inv z)))
  {Aₛ : SmallScheme₂} (j : Aₛ ⟶ P) [IsOpenImmersion j] (t : Γ(Aₛ, ⊤)) (ha : IsAffineLineOver (j ≫ p) t)

include ha in
theorem isAffineOpen_image_top : IsAffineOpen (j ''ᵁ ⊤) := by
  have := IsAff.isAffineHom ha
  have : IsAffine Aₛ := isAffine_of_isAffineHom (j ≫ p)
  exact (isAffineOpen_top Aₛ).image_of_isOpenImmersion j

include ha in
theorem chart_aff : IsAffineOpen (ν ⁻¹ᵁ (j ''ᵁ ⊤)) := (isAffineOpen_image_top p j t ha).preimage ν

theorem appIso_inv_appTop (w : Γ(P, ⊤)) :
    (j.appIso ⊤).inv (j.appTop w) = P.presheaf.map (homOfLE le_top).op w := by
  apply (j.appIso ⊤).commRingCatIsoToRingEquiv.injective
  change (j.appIso ⊤).hom ((j.appIso ⊤).inv (j.appTop w)) = (j.appIso ⊤).hom _
  rw [Iso.inv_hom_id_apply, Scheme.Hom.appIso_hom', ← CommRingCat.comp_apply, Scheme.Hom.map_appLE]
  exact congrArg (fun φ => φ.hom w) (Scheme.Hom.appLE_eq_app j (U := ⊤)).symm

omit [IsIntegralHom ν] in
include hφ in
theorem chart_alg (e : ⊤ ≤ η ⁻¹ᵁ (ν ⁻¹ᵁ (j ''ᵁ ⊤))) (z : A) :
    iota η _ e (ν.app (j ''ᵁ ⊤) ((j.appIso ⊤).inv (cA (j ≫ p) z))) = algebraMap A L z := by
  change iota η _ e (ν.app (j ''ᵁ ⊤) ((j.appIso ⊤).inv (j.appTop (p.appTop _)))) = _
  rw [appIso_inv_appTop, ← CommRingCat.comp_apply, Scheme.Hom.naturality, CommRingCat.comp_apply, hφ]
  exact iota_res η le_top _ e _

include hφ ha in
theorem chart_int (e : ⊤ ≤ η ⁻¹ᵁ (ν ⁻¹ᵁ (j ''ᵁ ⊤))) (b : Γ(Y, ν ⁻¹ᵁ (j ''ᵁ ⊤))) :
    IsIntegral (Algebra.adjoin A {iota η _ e (ν.app (j ''ᵁ ⊤) ((j.appIso ⊤).inv t))}) (iota η _ e b) := by
  set x := iota η _ e (ν.app (j ''ᵁ ⊤) ((j.appIso ⊤).inv t))
  let θ : Γ(P, j ''ᵁ ⊤) →+* L := (iota η _ e).comp (ν.app (j ''ᵁ ⊤)).hom
  have hθ : ∀ c, θ c ∈ Algebra.adjoin A {x} := by
    intro c
    obtain ⟨Pol, hP⟩ := gen_A1 ha ((j.appIso ⊤).hom c)
    have e1 : c = (j.appIso ⊤).inv (Pol.eval₂ (cA (j ≫ p)) t) := by rw [← hP, Iso.hom_inv_id_apply]
    have e2 : θ c = Pol.eval₂ (algebraMap A L) x := by
      rw [e1]
      change θ ((j.appIso ⊤).inv.hom _) = _
      rw [Polynomial.hom_eval₂, Polynomial.hom_eval₂]
      congr 1
      ext z; exact chart_alg p ν hφ j e z
    rw [e2, ← Polynomial.aeval_def]
    exact Polynomial.aeval_mem_adjoin_singleton A x
  obtain ⟨q, hq, hq0⟩ := ν.isIntegral_app (j ''ᵁ ⊤) (isAffineOpen_image_top p j t ha) b
  let θ' : Γ(P, j ''ᵁ ⊤) →+* Algebra.adjoin A {x} := θ.codRestrict _ hθ
  refine ⟨q.map θ', hq.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  have : (algebraMap (Algebra.adjoin A {x}) L).comp θ' = θ := rfl
  rw [this]
  change Polynomial.eval₂ ((iota η _ e).comp (ν.app _).hom) (iota η _ e b) q = 0
  rw [← Polynomial.hom_eval₂, hq0, map_zero]

end
end AffineLineCharts
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Polynomial
noncomputable section
namespace EtaleCohomologyTheory
namespace AffineLineCharts

theorem mem_chart {Y P Aₛ : SmallScheme₂} (ν : Y ⟶ P) (j : Aₛ ⟶ P) [IsOpenImmersion j] (y : Y) :
    y ∈ ν ⁻¹ᵁ (j ''ᵁ ⊤) ↔ ν y ∈ Set.range j :=
  ⟨fun ⟨w, _, hw⟩ => ⟨w, hw⟩, fun ⟨w, hw⟩ => ⟨w, trivial, hw⟩⟩

theorem chart_basic {Y P Aₛ : SmallScheme₂} (ν : Y ⟶ P) (j : Aₛ ⟶ P) [IsOpenImmersion j] (t : Γ(Aₛ, ⊤)) (y : Y) :
    y ∈ Y.basicOpen (ν.app (j ''ᵁ ⊤) ((j.appIso ⊤).inv t)) ↔ ∃ w, j w = ν y ∧ w ∈ Aₛ.basicOpen t := by
  rw [← Scheme.preimage_basicOpen, Scheme.Hom.mem_preimage]
  have hb : Aₛ.basicOpen t = ⊤ ⊓ j ⁻¹ᵁ P.basicOpen ((j.appIso ⊤).inv t) := by
    rw [← Scheme.basicOpen_appLE j ⊤ (j ''ᵁ ⊤) (j.preimage_image_eq ⊤).ge, ← Scheme.Hom.appIso_hom',
      Iso.inv_hom_id_apply]
  constructor
  · intro hz
    obtain ⟨w, -, hw⟩ := Scheme.basicOpen_le _ _ hz
    refine ⟨w, hw, ?_⟩
    rw [hb]; exact ⟨trivial, by change j w ∈ P.basicOpen _; rw [show j w = ν y from hw]; exact hz⟩
  · rintro ⟨w, hw, hwt⟩
    rw [hb] at hwt
    rw [← hw]; exact hwt.2

section
variable {A : Type} [CommRing A] {L : Type} [Field L] [Algebra A L] {Y : SmallScheme₂} {η : Sp L ⟶ Y}
  (h : IsAbsolutelyIntegrallyClosed η) {P : SmallScheme₂} (p : P ⟶ Sp A) (ν : Y ⟶ P) [IsIntegralHom ν]
  (hφ : ∀ z, algebraMap A L z = iota η ⊤ (fun _ _ => trivial) ((ν ≫ p).appTop ((Scheme.ΓSpecIso (.of A)).inv z)))
  {Aₛ : SmallScheme₂} (j : Aₛ ⟶ P) [IsOpenImmersion j] (t : Γ(Aₛ, ⊤)) (ha : IsAffineLineOver (j ≫ p) t)
include h hφ ha

theorem chart_range (e : ⊤ ≤ η ⁻¹ᵁ (ν ⁻¹ᵁ (j ''ᵁ ⊤))) (y : L) :
    y ∈ AdjoinIntegralClosure₂ A {iota η _ e (ν.app (j ''ᵁ ⊤) ((j.appIso ⊤).inv t))} ↔ ∃ r, iota η _ e r = y := by
  constructor
  · intro hy
    let Rg : Subalgebra A L := { (iota η _ e).range with
      algebraMap_mem' := fun z => ⟨_, chart_alg p ν hφ j e z⟩ }
    have hle : Algebra.adjoin A {iota η _ e (ν.app (j ''ᵁ ⊤) ((j.appIso ⊤).inv t))} ≤ Rg :=
      Algebra.adjoin_le (Set.singleton_subset_iff.2 ⟨_, rfl⟩)
    have hi := int_range (iota η _ e) _ (fun y hy => hle hy) y (mem_adjoinIntegralClosure.1 hy)
    exact h.icl _ e (chart_aff p ν j t ha) y hi
  · rintro ⟨r, rfl⟩
    exact mem_adjoinIntegralClosure.2 (chart_int p ν hφ j t ha e r)

end
end AffineLineCharts
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Polynomial
noncomputable section
namespace EtaleCohomologyTheory
namespace AffineLineCharts
variable {Λ : Type} [CommRing Λ]

theorem absIntClosed_acyclic_two_charts {N : ℕ} [Tor Λ N] {A : Type} [CommRing A] [HenselianLocalRing A] (hN : IsUnit (N : A))
    (Q : P1 (Sp A)) {L : Type} [Field L] [Algebra A L] {Y : SmallScheme₂} {η : Sp L ⟶ Y} (h : IsAbsolutelyIntegrallyClosed η)
    (ν : Y ⟶ Q.P) [IsIntegralHom ν] {Y₀ : SmallScheme₂} (a : Y₀ ⟶ Y) [IsClosedImmersion a]
    (hφ : ∀ z, algebraMap A L z =
      iota η ⊤ (fun _ _ => trivial) ((ν ≫ Q.p).appTop ((Scheme.ΓSpecIso (.of A)).inv z)))
    (hm : ∀ y, y ∈ Set.range a ↔ ∀ z ∈ IsLocalRing.maximalIdeal A,
      y ∉ Y.basicOpen ((ν ≫ Q.p).appTop ((Scheme.ΓSpecIso (.of A)).inv z)))
    (hg₁ : ν (η (IsLocalRing.closedPoint L)) ∈ Set.range Q.j)
    (hg₂ : ν (η (IsLocalRing.closedPoint L)) ∈ Set.range Q.j') (M : ModuleCat.{0} Λ) :
    (DerivedArrowOver.cst a M).Acyc := by
  have e₁ := gen_le η (ν ⁻¹ᵁ (Q.j ''ᵁ ⊤)) ((mem_chart ν Q.j _).2 hg₁)
  have e₂ := gen_le η (ν ⁻¹ᵁ (Q.j' ''ᵁ ⊤)) ((mem_chart ν Q.j' _).2 hg₂)
  set O₁ := ν ⁻¹ᵁ (Q.j ''ᵁ ⊤)
  set O₂ := ν ⁻¹ᵁ (Q.j' ''ᵁ ⊤)
  set s₁ := ν.app (Q.j ''ᵁ ⊤) ((Q.j.appIso ⊤).inv Q.t)
  set s₂ := ν.app (Q.j' ''ᵁ ⊤) ((Q.j'.appIso ⊤).inv Q.t')
  set x := iota η O₁ e₁ s₁
  have hr : ∀ (Aₛ : SmallScheme₂) (j : Aₛ ⟶ Q.P), ν (η (IsLocalRing.closedPoint L)) ∈ Set.range j →
      Set.range (η ≫ ν) ⊆ Set.range j := by
    rintro Aₛ j hj _ ⟨q, rfl⟩
    rw [Subsingleton.elim q (IsLocalRing.closedPoint L)]; exact hj
  let a₁ := IsOpenImmersion.lift Q.j (η ≫ ν) (hr _ _ hg₁)
  let a₂ := IsOpenImmersion.lift Q.j' (η ≫ ν) (hr _ _ hg₂)
  have f₁ : a₁ ≫ Q.j = η ≫ ν := IsOpenImmersion.lift_fac _ _ _
  have f₂ : a₂ ≫ Q.j' = η ≫ ν := IsOpenImmersion.lift_fac _ _ _
  have hxx : x * iota η O₂ e₂ s₂ = 1 := by
    simp only [x, s₁, s₂]
    rw [x_eq η ν Q.j Q.t a₁ f₁, x_eq η ν Q.j' Q.t' a₂ f₂, ← map_mul,
      Q.inv (Sp L) a₁ a₂ (by rw [f₁, f₂]), map_one]
  have hx : x ≠ 0 := left_ne_zero_of_mul_eq_one hxx
  have hx' : iota η O₂ e₂ s₂ = x⁻¹ := (inv_eq_of_mul_eq_one_right hxx).symm
  have r₁ := chart_range h Q.p ν hφ Q.j Q.t Q.a1 e₁
  have r₂ := chart_range h Q.p ν hφ Q.j' Q.t' Q.a1' e₂
  rw [hx'] at r₂
  have hcov : ∀ y, y ∈ O₁ ∨ y ∈ O₂ := fun y =>
    (Q.cov (ν y)).imp (mem_chart ν Q.j y).2 (mem_chart ν Q.j' y).2
  have hW : O₁ ⊓ O₂ = Y.basicOpen s₁ := by
    ext y
    change y ∈ O₁ ∧ y ∈ O₂ ↔ y ∈ Y.basicOpen s₁
    rw [chart_basic, mem_chart, mem_chart]
    constructor
    · rintro ⟨⟨w, hw⟩, hy2⟩
      exact ⟨w, hw, (Q.ov w).1 (hw ▸ hy2)⟩
    · rintro ⟨w, hw, hwt⟩
      exact ⟨⟨w, hw⟩, hw ▸ (Q.ov w).2 hwt⟩
  have hB := (chart_aff Q.p ν Q.j Q.t Q.a1).basicOpen s₁
  have h₁₂ : IsAffineOpen (O₁ ⊓ O₂) := by rw [hW]; exact hB
  have eB : ⊤ ≤ η ⁻¹ᵁ Y.basicOpen s₁ := by rw [← hW]; exact fun _ hp => ⟨e₁ hp, e₂ hp⟩
  have hBle₂ : Y.basicOpen s₁ ≤ O₂ := hW ▸ inf_le_right
  have hxi : x⁻¹ ∈ AdjoinIntegralClosure₂ A {x, x⁻¹} :=
    mem_adjoinIntegralClosure.2 (isIntegral_algebraMap (x := (⟨x⁻¹, Algebra.subset_adjoin (by simp)⟩ :
      Algebra.adjoin A ({x, x⁻¹} : Set L))))
  have r₁₂ : ∀ y, y ∈ AdjoinIntegralClosure₂ A {x, x⁻¹} ↔
      ∃ r, iota η (O₁ ⊓ O₂) (fun _ hp => ⟨e₁ hp, e₂ hp⟩) r = y := by
    intro y
    refine Iff.trans ?_ (range_of_eq η hW _ eB y).symm
    constructor
    · intro hy
      let Rg : Subalgebra A L := { (iota η _ eB).range with
        algebraMap_mem' := fun z => ⟨Y.presheaf.map (homOfLE le_top).op
          ((ν ≫ Q.p).appTop ((Scheme.ΓSpecIso (.of A)).inv z)), by
            rw [iota_res η le_top (fun _ _ => trivial) eB, hφ]⟩ }
      have hle : Algebra.adjoin A ({x, x⁻¹} : Set L) ≤ Rg := by
        refine Algebra.adjoin_le (Set.insert_subset_iff.2 ⟨?_, Set.singleton_subset_iff.2 ?_⟩)
        · exact ⟨Y.presheaf.map (homOfLE (Y.basicOpen_le s₁)).op s₁, iota_res η _ e₁ eB s₁⟩
        · exact ⟨Y.presheaf.map (homOfLE hBle₂).op s₂, (iota_res η hBle₂ e₂ eB s₂).trans hx'⟩
      exact h.icl _ eB hB y (int_range (iota η _ eB) _ (fun y hy => hle hy) y (mem_adjoinIntegralClosure.1 hy))
    · rintro ⟨r, rfl⟩
      have := hB
      obtain ⟨⟨c, ⟨_, n, rfl⟩⟩, hc⟩ := @IsLocalization.surj _ _ (Submonoid.powers s₁) _ _ _
        ((chart_aff Q.p ν Q.j Q.t Q.a1).isLocalization_basicOpen s₁) r
      have hc' := congrArg (iota η _ eB) hc
      rw [map_mul] at hc'
      change _ * iota η _ eB (Y.presheaf.map (homOfLE (Y.basicOpen_le s₁)).op (s₁ ^ n)) =
        iota η _ eB (Y.presheaf.map (homOfLE (Y.basicOpen_le s₁)).op c) at hc'
      rw [iota_res η _ e₁ eB, iota_res η _ e₁ eB, map_pow] at hc'
      have : iota η _ eB r = iota η O₁ e₁ c * x⁻¹ ^ n := by
        rw [← hc', mul_assoc, ← mul_pow, mul_inv_cancel₀ hx, one_pow, mul_one]
      rw [this]
      exact mul_mem (Bc_le_Bc_of_subset (Set.singleton_subset_iff.2 (Set.mem_insert x _)) ((r₁ _).2 ⟨c, rfl⟩)) (pow_mem hxi n)
  exact absIntClosed_pieces hN h a ((ν ≫ Q.p).appTop.hom.comp (Scheme.ΓSpecIso (.of A)).inv.hom) hφ hm O₁ O₂ (chart_aff Q.p ν Q.j Q.t Q.a1)
    (chart_aff Q.p ν Q.j' Q.t' Q.a1') h₁₂ hcov e₁ e₂ hx r₁ r₂ r₁₂ M

end AffineLineCharts
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Polynomial
noncomputable section
namespace EtaleCohomologyTheory
namespace AffineLineCharts
variable {Λ : Type} [CommRing Λ]

theorem absIntClosed_acyclic_one_chart {N : ℕ} [Tor Λ N] {A : Type} [CommRing A] [HenselianLocalRing A] (hN : IsUnit (N : A))
    {P : SmallScheme₂} (p : P ⟶ Sp A) {L : Type} [Field L] [Algebra A L] {Y : SmallScheme₂} {η : Sp L ⟶ Y} (h : IsAbsolutelyIntegrallyClosed η)
    (ν : Y ⟶ P) [IsIntegralHom ν] {Y₀ : SmallScheme₂} (a : Y₀ ⟶ Y) [IsClosedImmersion a]
    (hφ : ∀ z, algebraMap A L z =
      iota η ⊤ (fun _ _ => trivial) ((ν ≫ p).appTop ((Scheme.ΓSpecIso (.of A)).inv z)))
    (hm : ∀ y, y ∈ Set.range a ↔ ∀ z ∈ IsLocalRing.maximalIdeal A,
      y ∉ Y.basicOpen ((ν ≫ p).appTop ((Scheme.ΓSpecIso (.of A)).inv z)))
    {Aₛ : SmallScheme₂} (j : Aₛ ⟶ P) [IsOpenImmersion j] (t : Γ(Aₛ, ⊤)) (ha : IsAffineLineOver (j ≫ p) t)
    (hg : ν (η (IsLocalRing.closedPoint L)) ∈ Set.range j) (hall : ∀ y, ν y ∈ Set.range j)
    (hnb : ∀ w, j w = ν (η (IsLocalRing.closedPoint L)) → w ∉ Aₛ.basicOpen t) (M : ModuleCat.{0} Λ) :
    (DerivedArrowOver.cst a M).Acyc := by
  have e := gen_le η (ν ⁻¹ᵁ (j ''ᵁ ⊤)) ((mem_chart ν j _).2 hg)
  have hx0 : iota η _ e (ν.app (j ''ᵁ ⊤) ((j.appIso ⊤).inv t)) = 0 := iota_zero η _ e _ fun hb => by
    obtain ⟨w, hw, hwt⟩ := (chart_basic ν j t _).1 hb
    exact hnb w hw hwt
  have r := chart_range h p ν hφ j t ha e
  rw [hx0] at r
  have hadj : Algebra.adjoin A ({0} : Set L) = Algebra.adjoin A {1} :=
    le_antisymm (Algebra.adjoin_le (Set.singleton_subset_iff.2 (zero_mem _)))
      (Algebra.adjoin_le (Set.singleton_subset_iff.2 (one_mem _)))
  have r1 : ∀ y, y ∈ AdjoinIntegralClosure₂ A {(1 : L)} ↔ ∃ r, iota η _ e r = y := fun y => (mem_Bc_iff_of_adjoin_eq hadj y).symm.trans (r y)
  have hO := chart_aff p ν j t ha
  have h₁₂ : IsAffineOpen (ν ⁻¹ᵁ (j ''ᵁ ⊤) ⊓ ν ⁻¹ᵁ (j ''ᵁ ⊤)) := by rw [inf_idem]; exact hO
  exact absIntClosed_pieces hN h a ((ν ≫ p).appTop.hom.comp (Scheme.ΓSpecIso (.of A)).inv.hom) hφ hm _ _ hO hO h₁₂
    (fun y => Or.inl ((mem_chart ν j y).2 (hall y))) e e one_ne_zero r1
    (fun y => by rw [inv_one]; exact r1 y)
    (fun y => by
      rw [inv_one, Set.pair_eq_singleton]
      exact (r1 y).trans (range_of_eq η (inf_idem _).symm e _ y)) M

theorem acyc_cst_closedFibre_projLine_aux {N : ℕ} [Tor Λ N] (A : Type) [CommRing A] [HenselianLocalRing A] (hn : IsUnit (N : A))
    (Q : P1 (Sp A)) {L : Type} [Field L] {Y : SmallScheme₂} {η : Sp L ⟶ Y} (h : IsAbsolutelyIntegrallyClosed η) (ν : Y ⟶ Q.P)
    [IsIntegralHom ν] {Y₀ : SmallScheme₂} (a : Y₀ ⟶ Y) (b : Y₀ ⟶ Sp (IsLocalRing.ResidueField A))
    (sq : IsPullback a b (ν ≫ Q.p) (specMapOfRingHom₂ (IsLocalRing.residue A))) (M : ModuleCat.{0} Λ) :
    (DerivedArrowOver.cst a M).Acyc := by
  let _ : Algebra A L := ((iota η ⊤ (fun _ _ => trivial)).comp
    ((ν ≫ Q.p).appTop.hom.comp (Scheme.ΓSpecIso (.of A)).inv.hom)).toAlgebra
  have hφ : ∀ z, algebraMap A L z =
      iota η ⊤ (fun _ _ => trivial) ((ν ≫ Q.p).appTop ((Scheme.ΓSpecIso (.of A)).inv z)) := fun _ => rfl
  have := isClosedImmersion_of_isPullback_residue a b sq
  have hm := mem_range_iff_forall_maximalIdeal a b sq
  have := h.int
  have gen_mem : ∀ (O : Y.Opens) (y : Y), y ∈ O → η (IsLocalRing.closedPoint L) ∈ O := fun O y hy => by
    rw [h.gen]; exact ((genericPoint_spec Y).mem_open_set_iff O.isOpen).2 ⟨y, trivial, hy⟩
  by_cases h1 : ν (η (IsLocalRing.closedPoint L)) ∈ Set.range Q.j <;>
    by_cases h2 : ν (η (IsLocalRing.closedPoint L)) ∈ Set.range Q.j'
  · exact absIntClosed_acyclic_two_charts hn Q h ν a hφ hm h1 h2 M
  · refine absIntClosed_acyclic_one_chart hn Q.p h ν a hφ hm Q.j Q.t Q.a1 h1 (fun y => (Q.cov (ν y)).resolve_right fun hy => ?_)
      (fun w hw hwt => h2 (hw ▸ (Q.ov w).2 hwt)) M
    exact h2 ((mem_chart ν Q.j' _).1 (gen_mem _ y ((mem_chart ν Q.j' y).2 hy)))
  · refine absIntClosed_acyclic_one_chart hn Q.p h ν a hφ hm Q.j' Q.t' Q.a1' h2 (fun y => (Q.cov (ν y)).resolve_left fun hy => ?_)
      (fun w hw hwt => h1 (hw ▸ (Q.ov' w).2 hwt)) M
    exact h1 ((mem_chart ν Q.j _).1 (gen_mem _ y ((mem_chart ν Q.j y).2 hy)))
  · exact ((Q.cov _).elim h1 h2).elim

end AffineLineCharts
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z S : SmallScheme₂}
theorem acyc_cst_closedFibre_projLine {n : ℕ} [Tor Λ n] (A : Type) [CommRing A] [HenselianLocalRing A] (hn : IsUnit (n : A)) (Q : P1 (Sp A))
    {L : Type} [Field L] {η : Sp L ⟶ Y} (h : IsAbsolutelyIntegrallyClosed η) (ν : Y ⟶ Q.P) [IsIntegralHom ν] {Y₀ : SmallScheme₂} (a : Y₀ ⟶ Y)
    (b : Y₀ ⟶ Sp (IsLocalRing.ResidueField A)) (sq : IsPullback a b (ν ≫ Q.p) (specMapOfRingHom₂ (IsLocalRing.residue A)))
    (M : ModuleCat.{0} Λ) : (DerivedArrowOver.cst a M).Acyc :=
  AffineLineCharts.acyc_cst_closedFibre_projLine_aux A hn Q h ν a b sq M
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z S : SmallScheme₂}
theorem Inv.isUnit_ring {n : ℕ} {A : Type} [CommRing A] (h : Inv n (Sp A)) : IsUnit (n : A) := by
  have := IsUnit.map (Scheme.ΓSpecIso (.of A)).hom.hom h
  rwa [map_natCast] at this
theorem inv_of_isUnit {n : ℕ} {A : Type} [CommRing A] (h : IsUnit (n : A)) : Inv n (Sp A) := by
  have := IsUnit.map (Scheme.ΓSpecIso (.of A)).inv.hom h
  rwa [map_natCast] at this
theorem pStalk_projLine {n : ℕ} [Tor Λ n] (h : Inv n S) (Q : P1 S) : PStalk Λ Q.p := by
  intro A _ _ g XA X₀ pA gA i p₀ sq sq'
  obtain ⟨Q', e, -, -, hp, -⟩ := Q.bc sq
  subst e
  simp only [eqToHom_refl, Category.id_comp] at hp
  subst hp
  have : IsQuasiCompactSeparated Q'.P := IsQuasiCompactSeparated.of_hom Q'.p
  have : IsProper p₀ := MorphismProperty.of_isPullback (P := @IsProper) sq' inferInstance
  have : IsQuasiCompactSeparated X₀ := IsQuasiCompactSeparated.of_hom p₀
  refine gabber i fun Y Z' L _ η ν _ a' ν' hη sq'' M => ?_
  exact acyc_cst_closedFibre_projLine A (h.pull g).isUnit_ring Q' hη ν a' (ν' ≫ p₀) (sq''.flip.paste_vert sq') M
theorem properBaseChange_projLine {n : ℕ} [Tor Λ n] (h : Inv n S) (Q : P1 S) : UniversalPushforwardBaseChange Λ Q.p := (pStalk_projLine h Q).pbc
theorem properBaseChange_projSpace {n : ℕ} [Tor Λ n] {R : Type} [CommRing R] (h : IsUnit (n : R)) (M : ℕ) :
    UniversalPushforwardBaseChange Λ (ProjSpace.π R M) := by
  induction M with
  | zero => have := isFinite_projSpace_zero R; exact universalPushforwardBaseChange_integral _
  | succ M ih =>
    obtain ⟨Q⟩ := P1.nonempty (PP R M)
    obtain ⟨μ, h₁, h₂, h₃⟩ := exists_mu R M Q
    have h₄ : UniversalPushforwardBaseChange Λ (Q.p ≫ ProjSpace.π R M) := (properBaseChange_projLine ((inv_of_isUnit h).pull (ProjSpace.π R M)) Q).comp ih
    rw [← h₃] at h₄
    exact (PStalk.of_cover μ h₄.pstalk).pbc
theorem properBaseChange_of_isProj {n : ℕ} [Tor Λ n] {R : Type} [CommRing R] (h : IsUnit (n : R)) {f : X ⟶ Sp R} (hf : IsProj f) :
    UniversalPushforwardBaseChange Λ f := by
  obtain ⟨M, i, hi, rfl⟩ := hf
  exact (universalPushforwardBaseChange_integral i).comp (properBaseChange_projSpace h M)
end EtaleCohomologyTheory
end
end
