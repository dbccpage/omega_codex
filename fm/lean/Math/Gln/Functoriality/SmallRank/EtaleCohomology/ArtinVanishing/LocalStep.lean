import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.AffineSpace
import Gln.Functoriality.SmallRank.EtaleCohomology.ArtinVanishing.Statement
import Gln.Functoriality.SmallRank.EtaleCohomology.ArtinVanishing.VanishingRanges
import Gln.Functoriality.SmallRank.EtaleCohomology.CupProduct.TensorProduct
import Gln.Functoriality.SmallRank.EtaleCohomology.ArtinVanishing.Defs
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {l k : ℕ}

theorem locallyQuasiFinite_of_etale₂ {X Y : SmallScheme₂} (f : X ⟶ Y) [h : Etale f] : LocallyQuasiFinite f := by
  rw [HasRingHomProperty.eq_affineLocally @Etale] at h
  rw [HasRingHomProperty.eq_affineLocally @LocallyQuasiFinite]
  refine affineLocally_le ?_ f h
  intro R S _ _ φ hφ
  algebraize [φ]
  exact (inferInstance : Algebra.QuasiFinite R S)

theorem van_dpb_of_isProEt [Coef Λ l k] {c : ℕ} (hAV : AV Λ c) (hE : EtaleTrdegBound) {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    (hl : (l : Ω) ≠ 0) {Y T : SmallScheme₂} [IsAffine Y] (f : Y ⟶ Sp Ω) [LocallyOfFiniteType f] (hT : TDu f c) {b : T ⟶ Y}
    (hb : IsProEt b) (G : Sh Λ Y) : Van ((derivedEtalePullback Λ b).obj ((singleTerm₂ Λ Y).obj G)) c := by
  intro n hn
  obtain ⟨I, _, _, F, π, ⟨hc⟩, hF⟩ := hb
  have isAffineOpen_coverInter : ∀ i, IsAffine (F.obj i).left := fun i => by
    have := (hF i).2
    exact isAffine_of_isAffineHom (F.obj i).hom
  have : ∀ i, IsQuasiCompactSeparated (F.obj i).left := fun i => IsQuasiCompactSeparated.of_isAffine
  have : ∀ {i j} (a : i ⟶ j), IsAffineHom (F.map a).left := fun a => inferInstance
  refine sub_of_all_zero fun x => ?_
  obtain ⟨i, y, hy⟩ := lim_surj F (Cone.mk _ π) hc ((singleTerm₂ Λ Y).obj G) (bounded_single₂ G) n x
  have := (hF i).1
  have := locallyQuasiFinite_of_etale₂ (F.obj i).hom
  have h1 : Van ((singleTerm₂ Λ _).obj ((pb Λ (F.obj i).hom).obj G)) c := fun m hm =>
    hAV Ω hl _ ((F.obj i).hom ≫ f) (fun Ω' _ _ x h1 h2 _ => hE f _ c hT Ω' x h1 h2) _ m hm
  have h2 := van_of_isCartesianOfDegree (DerivedArrowOver.cart_isCartesianOfDegree _ _) (shc_isCartesianOfDegree (F.obj i).hom G) h1 n hn
  obtain rfl : y = 0 := Subsingleton.elim _ _
  exact hy.symm.trans (DerivedArrowOver.actLinearMap _ n n (by simp)).map_zero

theorem trdeg_ratFunc_le_one (κ : Type) [Field κ] : Algebra.trdeg κ (RatFunc κ) ≤ 1 := by
  have : Algebra.IsAlgebraic (Polynomial κ) (RatFunc κ) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors (Polynomial κ))
  rw [← trdeg_add_eq κ (Polynomial κ) (A := RatFunc κ), trdeg_eq_zero (R := Polynomial κ), Polynomial.trdeg_of_isDomain]
  simp

theorem isUnit_map_polynomial_of_ne_zero {κ A R : Type} [Field κ] [CommRing A] [IsLocalRing A] [CommRing R] (ψ : Polynomial κ →+* A)
    (h : ψ Polynomial.X ∈ IsLocalRing.maximalIdeal A) (ρ : A →+* R) (hu : IsUnit (ρ (ψ Polynomial.X)))
    (p : Polynomial κ) (hp : p ≠ 0) : IsUnit (ρ (ψ p)) := by
  obtain ⟨q, e, hq⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  rw [map_zero, sub_zero] at e hq
  rw [e, map_mul, map_mul, map_pow, map_pow]
  refine (hu.pow _).mul (IsUnit.map ρ ?_)
  have h0 : IsUnit (ψ (Polynomial.C (q.coeff 0))) :=
    (Polynomial.isUnit_C.2 (Ne.isUnit (fun h0 => hq (Polynomial.X_dvd_iff.2 h0)))).map ψ
  by_contra hn
  have h1 : ψ q ∈ IsLocalRing.maximalIdeal A := hn
  have h2 : ψ (Polynomial.C (q.coeff 0)) = ψ q - ψ Polynomial.X * ψ q.divX := by
    rw [← map_mul, ← map_sub]; congr 1; exact eq_sub_of_add_eq' (Polynomial.X_mul_divX_add q)
  have h3 : ψ (Polynomial.C (q.coeff 0)) ∈ IsLocalRing.maximalIdeal A := by
    rw [h2]; exact Ideal.sub_mem _ h1 (Ideal.mul_mem_right _ _ h)
  exact h3 h0

theorem exists_hom_spec_ratFunc {κ A : Type} [Field κ] [CommRing A] [IsLocalRing A] (s : Sp A ⟶ Sp (Polynomial κ))
    (h : (Scheme.ΓSpecIso (.of A)).hom (fn s ((Scheme.ΓSpecIso (.of (Polynomial κ))).inv Polynomial.X)) ∈
      IsLocalRing.maximalIdeal A) {W : SmallScheme₂} (v : W ⟶ Sp A)
    (hu : IsUnit (fn v (fn s ((Scheme.ΓSpecIso (.of (Polynomial κ))).inv Polynomial.X)))) :
    ∃ u : W ⟶ Sp (RatFunc κ), u ≫ specMapOfRingHom₂ (algebraMap (Polynomial κ) (RatFunc κ)) = v ≫ s := by
  obtain ⟨ψ, rfl⟩ : ∃ ψ : CommRingCat.of (Polynomial κ) ⟶ CommRingCat.of A, Spec.map ψ = s := ⟨_, Spec.map_preimage s⟩
  have e : fn (Spec.map ψ) ((Scheme.ΓSpecIso (.of (Polynomial κ))).inv Polynomial.X) =
      (Scheme.ΓSpecIso (.of A)).inv (ψ Polynomial.X) := by
    have := Scheme.ΓSpecIso_inv_naturality ψ
    exact (congrArg (fun a => a.hom Polynomial.X) this).symm
  rw [e] at h hu
  rw [Iso.inv_hom_id_apply] at h
  let ρ : CommRingCat.of A ⟶ Γ(W, ⊤) := (Scheme.ΓSpecIso (.of A)).inv ≫ v.appTop
  have hρ : W.toSpecΓ ≫ Spec.map ρ = v := by
    simp only [ρ, Spec.map_comp]
    rw [← Scheme.toSpecΓ_naturality_assoc]
    simp
  have H : ∀ y : nonZeroDivisors (Polynomial κ), IsUnit ((ρ.hom.comp ψ.hom) y) := fun y =>
    isUnit_map_polynomial_of_ne_zero ψ.hom h ρ.hom hu y (nonZeroDivisors.coe_ne_zero y)
  refine ⟨W.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (IsLocalization.lift (S := RatFunc κ) H)), ?_⟩
  rw [← hρ, Category.assoc, Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    IsLocalization.lift_comp]
  rfl

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {l k : ℕ}

theorem van_geometricGenericFibre [Coef Λ l k] {c : ℕ} (hAV : AV Λ c) (hP : ProEtBCSt) (hE : EtaleTrdegBound) (hFib : GenericFibreTrdegBound) {κ : Type}
    [Field κ] (hl : (l : κ) ≠ 0) {W₀ W : SmallScheme₂} [IsAffine W₀] (h : W₀ ⟶ Sp (Polynomial κ))
    [LocallyOfFiniteType h] (hT : TDu (h ≫ specMapOfRingHom₂ (algebraMap κ (Polynomial κ))) (c + 1)) {w : W ⟶ W₀} (hw : IsProEt w)
    (u : W ⟶ Sp (RatFunc κ)) (hu : u ≫ specMapOfRingHom₂ (algebraMap (Polynomial κ) (RatFunc κ)) = w ≫ h)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (τ : RatFunc κ →+* Ω) {T : SmallScheme₂} {a : T ⟶ W} {b : T ⟶ Sp Ω}
    (sq : IsPullback a b u (specMapOfRingHom₂ τ)) (F : Sh Λ W₀) : Van ((derivedEtalePullback Λ (a ≫ w)).obj ((singleTerm₂ Λ W₀).obj F)) c := by
  let _ : Algebra (RatFunc κ) Ω := τ.toAlgebra
  obtain ⟨η, e, hT'⟩ : ∃ η : Sp Ω ⟶ Sp (Polynomial κ), specMapOfRingHom₂ τ ≫ specMapOfRingHom₂ (algebraMap (Polynomial κ) (RatFunc κ)) = η ∧
      TDu (pullback.snd h η) c :=
    ⟨_, by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp], hFib c _ h rfl hT Ω⟩
  have hlΩ : (l : Ω) ≠ 0 := by
    rw [← map_natCast (τ.comp (algebraMap κ (RatFunc κ))) l]
    exact (map_ne_zero _).2 hl
  have : IsPreimmersion (specMapOfRingHom₂ (algebraMap (Polynomial κ) (RatFunc κ))) :=
    IsPreimmersion.of_isLocalization (nonZeroDivisors (Polynomial κ))
  have s1 : IsPullback (𝟙 W) u (w ≫ h) (specMapOfRingHom₂ (algebraMap (Polynomial κ) (RatFunc κ))) :=
    IsPullback.of_horiz_isIso_mono ⟨by rw [Category.id_comp, hu]⟩
  have s2 := sq.paste_horiz s1
  rw [Category.comp_id, e] at s2
  let m : T ⟶ pullback h η := pullback.lift (a ≫ w) b (by rw [Category.assoc]; exact s2.w)
  have hm1 : m ≫ pullback.fst h η = a ≫ w := pullback.lift_fst _ _ _
  have hm2 : m ≫ pullback.snd h η = b := pullback.lift_snd _ _ _
  have s3 : IsPullback a m w (pullback.fst h η) := by
    refine IsPullback.of_bot ?_ hm1.symm (IsPullback.of_hasPullback h η)
    rw [hm2]; exact s2
  have hm : IsProEt m := hP hw s3
  have := van_dpb_of_isProEt hAV hE hlΩ (pullback.snd h η) hT' hm ((pb Λ (pullback.fst h η)).obj F)
  exact (van_pullback_iff_of_cartesian m (shc_isCartesianOfDegree _ F) _ hm1 _).2 this

theorem van_succ_of_hom_spec_ratFunc [Coef Λ l k] {c : ℕ} (hAV : AV Λ c) (hP : ProEtBCSt) (hF : ProEtFieldSt) (hR : RadSt) (hE : EtaleTrdegBound)
    (hFib : GenericFibreTrdegBound) {κ : Type} [Field κ] [IsAlgClosed κ] (hl : (l : κ) ≠ 0) {W₀ W : SmallScheme₂} [IsAffine W₀] [IsAffine W]
    (h : W₀ ⟶ Sp (Polynomial κ)) [LocallyOfFiniteType h]
    (hT : TDu (h ≫ specMapOfRingHom₂ (algebraMap κ (Polynomial κ))) (c + 1)) {w : W ⟶ W₀} (hw : IsProEt w)
    (u : W ⟶ Sp (RatFunc κ)) (hu : u ≫ specMapOfRingHom₂ (algebraMap (Polynomial κ) (RatFunc κ)) = w ≫ h)
    (F : Sh Λ W₀) : Van ((derivedEtalePullback Λ w).obj ((singleTerm₂ Λ W₀).obj F)) (c + 1) := by
  have : IsQuasiCompactSeparated W := IsQuasiCompactSeparated.of_isAffine
  have hK : Bdd ((derivedEtalePullback Λ w).obj ((singleTerm₂ Λ W₀).obj F)) := (DerivedArrowOver.cart_isCartesianOfDegree w _).bdd (bounded_single₂ F)
  obtain ⟨a₀, ha₀⟩ := id hK
  obtain ⟨L, φ, hL, hφ⟩ := DerivedArrowOver.exists_push u ((derivedEtalePullback Λ w).obj ((singleTerm₂ Λ W₀).obj F)) a₀
  have hle : L.IsLE c := isLE_of_small L _ fun x _ => stalk_le hφ hK x c fun A _ _ s r hs _ => by
    have hA : IsField A := hF A s hs (Subsingleton.elim _ _)
    obtain ⟨σ, rfl⟩ : ∃ σ : RatFunc κ →+* A, specMapOfRingHom₂ σ = s := ⟨(Spec.preimage s).hom, Spec.map_preimage s⟩
    let ℓ := IsLocalRing.ResidueField A
    have : IsSepClosed ℓ := SH.sep
    let Ω := AlgebraicClosure ℓ
    obtain ⟨r1, r2, r3⟩ := hR ℓ Ω
    have : IsClosedImmersion (specMapOfRingHom₂ (IsLocalRing.residue A)) :=
      IsClosedImmersion.spec_of_surjective _ IsLocalRing.residue_surjective
    have : Surjective (specMapOfRingHom₂ (IsLocalRing.residue A)) := by
      let _ := hA.toField
      exact ⟨fun z => ⟨IsLocalRing.closedPoint ℓ, Subsingleton.elim _ _⟩⟩
    obtain ⟨ν, hν, n1, n2, n3⟩ : ∃ ν : Sp Ω ⟶ Sp A, ν ≫ specMapOfRingHom₂ σ = specMapOfRingHom₂ ((algebraMap ℓ Ω).comp
        ((IsLocalRing.residue A).comp σ)) ∧ IsIntegralHom ν ∧ UniversallyInjective ν ∧ Surjective ν :=
      ⟨specMapOfRingHom₂ (algebraMap ℓ Ω) ≫ specMapOfRingHom₂ (IsLocalRing.residue A), by
        rw [← Spec.map_comp, ← Spec.map_comp]; rfl, inferInstance,
        MorphismProperty.comp_mem @UniversallyInjective _ _ r2 inferInstance, inferInstance⟩
    have s1 := IsPullback.of_hasPullback (pullback.snd u (specMapOfRingHom₂ σ)) ν
    have s2 := s1.paste_horiz (IsPullback.of_hasPullback u (specMapOfRingHom₂ σ))
    rw [hν] at s2
    have H := van_geometricGenericFibre hAV hP hE hFib hl h hT hw u hu _ s2 F
    generalize pullback.fst (pullback.snd u (specMapOfRingHom₂ σ)) ν = e at s1 H
    have : IsIntegralHom e := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsIntegralHom) s1.flip n1
    have : UniversallyInjective e :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @UniversallyInjective) s1.flip n2
    have : Surjective e := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Surjective) s1.flip n3
    have H2 := (van_pullback_iff_of_cartesian (e ≫ pullback.fst u (specMapOfRingHom₂ σ)) (DerivedArrowOver.cart_isCartesianOfDegree w ((singleTerm₂ Λ W₀).obj F)) _ rfl c).1 H
    have H3 := (van_pullback_iff_of_cartesian e (DerivedArrowOver.cart_isCartesianOfDegree (pullback.fst u (specMapOfRingHom₂ σ)) ((derivedEtalePullback Λ w).obj ((singleTerm₂ Λ W₀).obj F))) _ rfl c).1 H2
    exact ((DerivedArrowOver.cart_isCartesianOfDegree e _).isPush_of_homeo.acyc.van c).1 H3
  refine (hφ.acyc.van _).2 fun n hn => ?_
  exact subsingleton_HH_of_sheaf_vanishing 1 (fun G m hm => cohomologicalDim_field_trdeg_le_one hl (RatFunc κ) (trdeg_ratFunc_le_one κ) G m hm) L ⟨a₀, hL⟩ c n (by omega)

theorem locSt_of [Coef Λ l k] (hP : ProEtBCSt) (hF : ProEtFieldSt) (hR : RadSt) (hE : EtaleTrdegBound) (hFib : GenericFibreTrdegBound)
    (c : ℕ) (hAV : AV Λ c) : LocSt Λ l c := by
  intro κ _ _ hl X₀ _ f₀ _ hT A _ _ s hs g hg W₀ ι _ hι W w v sq F
  obtain ⟨h, ⟨h1, h2⟩, -⟩ := isA1_spec κ X₀ f₀ fun _ => g
  have h2 : fn h ((Scheme.ΓSpecIso (.of (Polynomial κ))).inv Polynomial.X) = g := h2 ()
  have : IsAffine W₀ := by
    have h3 : IsAffineOpen ι.opensRange := by
      rw [show ι.opensRange = X₀.basicOpen g from TopologicalSpace.Opens.ext hι]
      exact (isAffineOpen_top X₀).basicOpen g
    have : IsAffine ι.opensRange := h3
    exact IsAffine.of_isIso ι.isoOpensRange.hom
  have : IsAffineHom v := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom) sq inferInstance
  have : IsAffine W := isAffine_of_isAffineHom v
  have : LocallyOfFiniteType (h ≫ specMapOfRingHom₂ (algebraMap κ (Polynomial κ))) := by rw [h1]; infer_instance
  have : LocallyOfFiniteType h := locallyOfFiniteType_of_comp h (specMapOfRingHom₂ (algebraMap κ (Polynomial κ)))
  have hc : ∀ {U V Z : SmallScheme₂} (a : U ⟶ V) (b : V ⟶ Z) (t : Γ(Z, ⊤)), fn (a ≫ b) t = fn a (fn b t) := fun a b t => by
    simp only [fn, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  have hun : IsUnit (fn ι g) := by
    refine RingedSpace.isUnit_of_isUnit_germ W₀.toRingedSpace ⊤ _ fun x _ => ?_
    have : x ∈ W₀.basicOpen (fn ι g) := by
      rw [← Scheme.preimage_basicOpen_top]
      show ι x ∈ (X₀.basicOpen g : Set X₀)
      rw [← hι]; exact ⟨x, rfl⟩
    exact (W₀.mem_basicOpen_top _ x).1 this
  obtain ⟨u, hu⟩ := exists_hom_spec_ratFunc (s ≫ h) (by rw [hc, h2]; exact hg) v (by
    rw [hc, h2, ← hc, ← sq.w, hc]; exact hun.map w.appTop.hom)
  refine van_succ_of_hom_spec_ratFunc hAV hP hF hR hE hFib hl (ι ≫ h) ?_ (hP hs sq.flip) u ?_ F
  · rw [Category.assoc, h1]
    exact hE f₀ ι _ fun Ω _ _ x a b => hT Ω x a b trivial
  · rw [hu, ← Category.assoc, ← sq.w, Category.assoc]

end EtaleCohomologyTheory
end
end
