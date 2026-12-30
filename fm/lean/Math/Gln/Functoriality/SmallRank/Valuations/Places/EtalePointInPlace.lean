import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.Frobenius
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.AffineSpace
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.VanishingLemmas
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.CorrespondenceSpecialisation
import Gln.Functoriality.SmallRank.EtaleCohomology.CupProduct.TensorProduct
import Gln.Functoriality.SmallRank.EtaleCohomology.Limits.CofilteredLimits
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.Main
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.FieldExtensionLimit
import Gln.Functoriality.SmallRank.EtaleCohomology.ArtinVanishing.Stalks
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.Specialization
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace EtalePointPlaceExtension
open TensorProduct in
theorem alg_of_etale {R' A K : Type} [CommRing R'] [IsDomain R'] [CommRing A] [Field K] [Algebra R' A]
    [Algebra.QuasiFinite R' A] [Algebra R' K] [FaithfulSMul R' K] (β : A →ₐ[R'] K) (a : A) : IsAlgebraic R' (β a) := by
  let F := FractionRing R'
  let : Algebra F K := FractionRing.liftAlgebra R' K
  have : IsScalarTower R' F K := inferInstance
  have : Algebra.QuasiFinite F (F ⊗[R'] A) := inferInstance
  have : Module.Finite F (F ⊗[R'] A) := .of_quasiFinite
  let γ : F ⊗[R'] A →ₐ[F] K := Algebra.TensorProduct.lift (Algebra.ofId F K) β (fun _ _ => Commute.all _ _)
  have h1 : IsIntegral F ((1 : F) ⊗ₜ[R'] a) := Algebra.IsIntegral.isIntegral _
  have h2 : γ ((1 : F) ⊗ₜ[R'] a) = β a := by simp [γ]
  have h3 : IsIntegral F (β a) := h2 ▸ h1.map γ
  exact (IsFractionRing.isAlgebraic_iff R' F K).2 h3.isAlgebraic
theorem mem_of_poly {R O K : Type} [CommRing R] [CommRing O] [IsDomain O] [Field K] [Algebra O K] [IsFractionRing O K]
    [IsIntegrallyClosed O] (ρ : R →+* O) (ψ : R →+* K) (h : (algebraMap O K).comp ρ = ψ) (P : Polynomial R)
    (hu : IsUnit (ρ P.leadingCoeff)) (x : K) (hx : P.eval₂ ψ x = 0) : x ∈ (algebraMap O K).range := by
  obtain ⟨u, hu'⟩ := hu
  have hne : ρ P.leadingCoeff ≠ 0 := hu' ▸ u.ne_zero
  have hdeg : (P.map ρ).natDegree = P.natDegree := Polynomial.natDegree_map_of_leadingCoeff_ne_zero ρ hne
  have hlc : (P.map ρ).leadingCoeff = u := by
    rw [Polynomial.leadingCoeff, hdeg, Polynomial.coeff_map, hu']; rfl
  let Q := Polynomial.C ((u⁻¹ : Oˣ) : O) * P.map ρ
  have hQ : Q.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul' (by simp [hlc]), Polynomial.leadingCoeff_C, hlc]; simp
  have hz : Q.eval₂ (algebraMap O K) x = 0 := by
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_map, h, hx, mul_zero]
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (⟨Q, hQ, hz⟩ : IsIntegral O x)
  exact ⟨y, rfl⟩
theorem ext_ring {R A K : Type} [CommRing R] [CommRing A] [Field K] (ψ : R →+* K) (hψ : Function.Injective ψ)
    (t : R →+* A) (ht : t.FiniteType) (β : A →+* K) (hβ : β.comp t = ψ)
    (halg : ∀ a : A, ∃ P : Polynomial R, P ≠ 0 ∧ P.eval₂ ψ (β a) = 0) :
    ∃ r : R, r ≠ 0 ∧ ∀ (O : Type) [CommRing O] [IsDomain O] [Algebra O K] [IsFractionRing O K] [IsIntegrallyClosed O]
      (ρ : R →+* O), (algebraMap O K).comp ρ = ψ → IsUnit (ρ r) → ∃ y : A →+* O, (algebraMap O K).comp y = β := by
  have : IsDomain R := hψ.isDomain ψ
  let := t.toAlgebra
  have : Algebra.FiniteType R A := ht
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra R A).FG)
  choose P hP0 hP using halg
  refine ⟨∏ a ∈ s, (P a).leadingCoeff, Finset.prod_ne_zero_iff.2 fun a _ => Polynomial.leadingCoeff_ne_zero.2 (hP0 a),
    fun O _ _ _ _ _ ρ hρ hu => ?_⟩
  have hmem : ∀ a ∈ s, β a ∈ (algebraMap O K).range := fun a ha =>
    mem_of_poly ρ ψ hρ (P a) (isUnit_of_dvd_unit (map_dvd ρ (Finset.dvd_prod_of_mem (fun a => (P a).leadingCoeff) ha)) hu) _ (hP a)
  let S : Subalgebra R A :=
    { (algebraMap O K).range.comap β with
      algebraMap_mem' := fun x => ⟨ρ x, by
        have := congr($hρ x); have h2 := congr($hβ x); exact (this.trans h2.symm :)⟩ }
  have hall : ∀ a : A, β a ∈ (algebraMap O K).range := fun a => by
    have h1 : Algebra.adjoin R (s : Set A) ≤ S := Algebra.adjoin_le fun b hb => hmem b hb
    rw [hs] at h1
    exact h1 (Algebra.mem_top (x := a))
  have hinj : Function.Injective (algebraMap O K) := IsFractionRing.injective O K
  let e : O ≃+* (algebraMap O K).range := RingEquiv.ofBijective (algebraMap O K).rangeRestrict
    ⟨fun a b h => hinj (congrArg Subtype.val h), (algebraMap O K).rangeRestrict_surjective⟩
  refine ⟨(e.symm : _ →+* O).comp (β.codRestrict _ hall), RingHom.ext fun a => ?_⟩
  have : e (e.symm (β.codRestrict _ hall a)) = β.codRestrict _ hall a := e.apply_symm_apply _
  exact congrArg Subtype.val this
end EtalePointPlaceExtension
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace PlaceExtensionPoint
open EtalePointPlaceExtension
theorem ext_point {R K : Type} [CommRing R] [Field K] (ψ : R →+* K) (hψ : Function.Injective ψ) {V : SmallScheme₂} [IsAffine V]
    (v : V ⟶ Sp R) [Etale v] (b : Sp K ⟶ V) (hb : b ≫ v = specMapOfRingHom₂ ψ) :
    ∃ r : R, r ≠ 0 ∧ ∀ (O : Type) [CommRing O] [Algebra O K] [Trait O K] (ρ : R →+* O), (algebraMap O K).comp ρ = ψ →
      IsUnit (ρ r) → ∃ y : Sp O ⟶ V, y ≫ v = specMapOfRingHom₂ ρ ∧ specMapOfRingHom₂ (algebraMap O K) ≫ y = b := by
  have : IsDomain R := hψ.isDomain ψ
  let e := V.isoSpec
  obtain ⟨t, ht⟩ := Spec.map_surjective (e.inv ≫ v)
  obtain ⟨β, hβ⟩ := Spec.map_surjective (b ≫ e.hom)
  have hE : t.hom.Etale := by
    have : Etale (Spec.map t) := by rw [ht]; infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @Etale)).1 this
  have hc : β.hom.comp t.hom = ψ := by
    have h1 : Spec.map (t ≫ β) = specMapOfRingHom₂ ψ := by
      rw [Spec.map_comp, hβ, ht, Category.assoc, e.hom_inv_id_assoc, hb]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h1)
  have halg : ∀ a, ∃ P : Polynomial R, P ≠ 0 ∧ P.eval₂ ψ (β.hom a) = 0 := by
    intro a
    let := t.hom.toAlgebra
    have : Algebra.Etale R Γ(V, ⊤) := hE
    let := ψ.toAlgebra
    have : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).2 hψ
    let βa : Γ(V, ⊤) →ₐ[R] K := ⟨β.hom, fun r => congr($hc r)⟩
    obtain ⟨P, h0, hP⟩ := alg_of_etale βa a
    exact ⟨P, h0, hP⟩
  obtain ⟨r, hr, H⟩ := ext_ring ψ hψ t.hom (RingHom.FiniteType.of_finitePresentation
    (RingHom.Etale.iff_flat_and_formallyUnramified.1 hE).2.2) β.hom hc halg
  refine ⟨r, hr, fun O _ _ hO ρ hρ hu => ?_⟩
  have := hO.dom
  have := hO.fr
  have := hO.icl
  obtain ⟨y, hy⟩ := H O ρ hρ hu
  have hyt : y.comp t.hom = ρ := by
    apply RingHom.ext; intro x
    apply IsFractionRing.injective O K
    have h1 := congr($hy (t.hom x)); have h2 := congr($hc x); have h3 := congr($hρ x)
    exact h1.trans (h2.trans h3.symm)
  refine ⟨specMapOfRingHom₂ y ≫ e.inv, ?_, ?_⟩
  · have h1 : t ≫ CommRingCat.ofHom y = CommRingCat.ofHom ρ := by
      rw [← hyt]; rfl
    rw [Category.assoc, ← ht, ← Spec.map_comp, h1]
  · have h1 : CommRingCat.ofHom y ≫ CommRingCat.ofHom (algebraMap O K) = β := by
      apply CommRingCat.hom_ext; exact hy
    rw [← Category.assoc, ← Spec.map_comp, h1, hβ, Category.assoc, e.hom_inv_id, Category.comp_id]
attribute [local instance] MvPolynomial.gradedAlgebra in
theorem trdeg_le_of_finite_over_projectiveSpace {κ : Type} [Field κ] {X : SmallScheme₂} (f : X ⟶ Sp κ) (hf : IsProj f) :
    ∃ d : ℕ, ∀ (Ω : Type) [Field Ω] [Algebra κ Ω] (x : Sp Ω ⟶ X), x ≫ f = specMapOfRingHom₂ (algebraMap κ Ω) → IsPreimmersion x →
      Algebra.trdeg κ Ω ≤ d := by
  obtain ⟨M, i, hi, rfl⟩ := hf
  refine ⟨M + 1, fun Ω _ _ x hx hp => ?_⟩
  have hcov := (ProjSpace.affineOpenCover κ M).openCover.covers ((x ≫ i) (IsLocalRing.closedPoint Ω))
  obtain ⟨j, hj⟩ : ∃ j : Fin (M + 1), (x ≫ i) (IsLocalRing.closedPoint Ω) ∈
      Set.range (Proj.awayι _ (MvPolynomial.X j) (ProjSpace.X_mem_one κ M j) one_pos) := ⟨_, hcov⟩
  let ι := Proj.awayι _ (MvPolynomial.X j) (ProjSpace.X_mem_one κ M j) one_pos
  have hr : Set.range (x ≫ i) ⊆ Set.range ι := by
    rintro _ ⟨p, rfl⟩; rw [Subsingleton.elim p (IsLocalRing.closedPoint Ω)]; exact hj
  let y := IsOpenImmersion.lift ι (x ≫ i) hr
  have hy : y ≫ ι = x ≫ i := IsOpenImmersion.lift_fac _ _ _
  have := hi
  have : LocallyQuasiFinite (y ≫ ι) := by rw [hy]; infer_instance
  have := LocallyQuasiFinite.of_comp y ι
  obtain ⟨θ, hθ⟩ := Spec.map_surjective y
  have hq : θ.hom.QuasiFinite := by
    have : LocallyQuasiFinite (Spec.map θ) := by rw [hθ]; infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @LocallyQuasiFinite)).1 this
  let π : MvPolynomial (Fin (M + 1)) κ →ₐ[κ] _ := MvPolynomial.aeval (ProjSpace.ratio κ M j)
  have hπ : Function.Surjective π := by
    have h1 := ProjSpace.adjoin_range_ratio κ M j
    rw [Algebra.adjoin_range_eq_range_aeval] at h1
    exact AlgHom.range_eq_top _ |>.1 h1
  have hκ : θ.hom.comp (algebraMap κ _) = algebraMap κ Ω := by
    have h1 : Spec.map (CommRingCat.ofHom (algebraMap κ _) ≫ θ) = specMapOfRingHom₂ (algebraMap κ Ω) := by
      rw [Spec.map_comp, hθ, ← ProjSpace.awayι_comp_π, ← Category.assoc, hy, Category.assoc, hx]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h1)
  let ψ : MvPolynomial (Fin (M + 1)) κ →ₐ[κ] Ω :=
    { (θ.hom.comp (π : _ →+* _)) with
      commutes' := fun r => by
        have := congr($hκ r); simpa [π] using this }
  exact ExtensionByZeroVanishing.trdeg_le_of_quasiFinite ψ (hq.comp (RingHom.QuasiFinite.of_finite (RingHom.Finite.of_surjective _ hπ)))
end PlaceExtensionPoint
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace PlacePushforwardBaseChange
open PlaceExtensionPoint
variable {Λ : Type} [CommRing Λ]
theorem isPush_baseChange_of_projective {l k : ℕ} [Coef Λ l k] {R K : Type} [CommRing R] [Field K] (ψ : R →+* K) (hl : (l : K) ≠ 0) {X XK : SmallScheme₂}
    [IsQuasiCompactSeparated X] (f : X ⟶ Sp R) (hf : IsProj f) {B : D Λ X} {L : D Λ (Sp R)} (φ : DerivedArrowOver f 0 B L) (hB : Bdd B) (hφ : φ.IsPush)
    {fK : XK ⟶ Sp K} {g : XK ⟶ X} {BK : D Λ XK} {LK : D Λ (Sp K)} (φK : DerivedArrowOver fK 0 BK LK) (ψK : DerivedArrowOver g 0 BK B)
    (χK : DerivedArrowOver (specMapOfRingHom₂ ψ) 0 LK L) (H : IsBC φK φ ψK χK) : φK.IsPush := by
  let R' := Localization.Away (l : R)
  let u : Sp R' ⟶ Sp R := specMapOfRingHom₂ (algebraMap R R')
  have hu : IsProEt u := isProEt_localization _
  have hunit : IsUnit (ψ (l : R)) := by rw [map_natCast]; exact hl.isUnit
  let ψ' : R' →+* K := IsLocalization.Away.lift (l : R) hunit
  have hψ' : ψ'.comp (algebraMap R R') = ψ := IsLocalization.Away.lift_comp (l : R) hunit
  have hx : specMapOfRingHom₂ ψ' ≫ u = specMapOfRingHom₂ ψ := by
    rw [← hψ']; simp only [u, specMapOfRingHom₂, ← Spec.map_comp]; rfl
  let sq0 := IsPullback.of_hasPullback f u
  let p0 : pullback f u ⟶ X := pullback.fst f u
  let f' : pullback f u ⟶ Sp R' := pullback.snd f u
  have hf' : IsProj f' := hf.bc _ sq0
  obtain ⟨φ', H'⟩ := exists_isBC sq0 φ (DerivedArrowOver.cartesianArrow p0 B) (DerivedArrowOver.cartesianArrow u L) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hφ' : φ'.IsPush := bcAlong_of_isProEt (Λ := Λ) f u hu φ' φ _ _ H' hB hφ
  have hlR : IsUnit ((l ^ k : ℕ) : R') := by
    have : IsUnit (algebraMap R R' (l : R)) := IsLocalization.Away.algebraMap_isUnit (l : R)
    rw [map_natCast] at this
    rw [Nat.cast_pow]; exact this.pow k
  have hP : UniversalPushforwardBaseChange Λ f' := properBaseChange_of_isProj (n := l ^ k) hlR hf'
  have hbc : BCAlong Λ f' (specMapOfRingHom₂ ψ') := hP f' (𝟙 _) (𝟙 _) (IsPullback.of_horiz_isIso ⟨by simp⟩) (specMapOfRingHom₂ ψ')
  have hw : g ≫ f = (fK ≫ specMapOfRingHom₂ ψ') ≫ u := by rw [H.sq.w, Category.assoc, hx]
  let k0 : XK ⟶ pullback f u := pullback.lift g (fK ≫ specMapOfRingHom₂ ψ') hw
  have h1 : k0 ≫ p0 = g := pullback.lift_fst _ _ _
  have h2 : k0 ≫ f' = fK ≫ specMapOfRingHom₂ ψ' := pullback.lift_snd _ _ _
  have sq1 : IsPullback k0 fK f' (specMapOfRingHom₂ ψ') := by
    refine IsPullback.of_right ?_ h2 sq0
    rw [h1, hx]; exact H.sq
  obtain ⟨ψ1, hψ1⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree p0 B).bij k0 g h1 0 0 (by omega) BK).2 ψK
  obtain ⟨χ1, hχ1⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree u L).bij (specMapOfRingHom₂ ψ') (specMapOfRingHom₂ ψ) hx 0 0 (by omega) LK).2 χK
  simp only at hψ1 hχ1
  have c1 : ψ1.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp h1 (by omega) (hψ1 ▸ H.c₁) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have c2 : χ1.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp hx (by omega) (hχ1 ▸ H.c₂) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hwf : (k0 ≫ f') ≫ u = g ≫ f := by rw [h2, Category.assoc, hx, H.sq.w]
  refine hbc φK φ' ψ1 χ1 ⟨sq1, c1, c2, ?_⟩ (H.c₁.bdd hB |> fun _ => ?_) hφ'
  · apply ((DerivedArrowOver.cart_isCartesianOfDegree u L).bij (k0 ≫ f') (g ≫ f) hwf 0 0 (by omega) _).1
    simp only
    rw [DerivedArrowOver.comp_assoc φK χ1 (DerivedArrowOver.cartesianArrow u L) (ef := k0 ≫ f') (fg := specMapOfRingHom₂ ψ) (efg := g ≫ f) (a := 0) (b := 0) (c := 0)
        sq1.w.symm hx hwf (by omega) (by omega) (by omega)]
    rw [hχ1, H.w, DerivedArrowOver.comp_assoc ψ1 φ' (DerivedArrowOver.cartesianArrow u L) (ef := k0 ≫ f') (fg := p0 ≫ f) (efg := g ≫ f) (a := 0) (b := 0) (c := 0)
        rfl sq0.w.symm hwf (by omega) (by omega) (by omega), H'.w,
      ← DerivedArrowOver.comp_assoc ψ1 (DerivedArrowOver.cartesianArrow p0 B) φ (ef := g) (fg := p0 ≫ f) (efg := g ≫ f) (a := 0) (b := 0) (c := 0)
        h1 rfl rfl (by omega) (by omega) (by omega), hψ1]
  · exact (DerivedArrowOver.cart_isCartesianOfDegree p0 B).bdd hB
theorem spec_map_algebraMap_comp {R O K : Type} [CommRing R] [CommRing O] [Field K] [Algebra O K] {ρ : R →+* O} {ψ : R →+* K}
    (hρ : (algebraMap O K).comp ρ = ψ) : specMapOfRingHom₂ (algebraMap O K) ≫ specMapOfRingHom₂ ρ = specMapOfRingHom₂ ψ := by
  rw [← hρ]; simp only [specMapOfRingHom₂, ← Spec.map_comp]; rfl
def Ext {R K : Type} [CommRing R] [Field K] (ψ : R →+* K) (L : D Λ (Sp R)) (n : ℤ) (d : PullbackHypercohomologyAlong L (specMapOfRingHom₂ ψ) n) (r : R) : Prop :=
  ∀ (O : Type) [CommRing O] [Algebra O K] [Trait O K] (ρ : R →+* O) (hρ : (algebraMap O K).comp ρ = ψ), IsUnit (ρ r) →
    ∃ e : PullbackHypercohomologyAlong L (specMapOfRingHom₂ ρ) n, e.res (specMapOfRingHom₂ (algebraMap O K)) (specMapOfRingHom₂ ψ) (spec_map_algebraMap_comp hρ) = d
theorem exists_ext {R K : Type} [CommRing R] [Field K] [IsAlgClosed K] (ψ : R →+* K) (hψ : Function.Injective ψ)
    (L : D Λ (Sp R)) (hL : Bdd L) (n : ℤ) (d : PullbackHypercohomologyAlong L (specMapOfRingHom₂ ψ) n) : ∃ r : R, r ≠ 0 ∧ Ext ψ L n d r := by
  obtain ⟨u, b, h, y, hy⟩ := stalk_from_small L hL (⟨K, specMapOfRingHom₂ ψ⟩ : GPt (Sp R)) n d
  obtain ⟨r, hr, H⟩ := ext_point ψ hψ (eh (smallEt (Sp R) u)) b h
  refine ⟨r, hr, fun O _ _ _ ρ hρ hu => ?_⟩
  obtain ⟨Y, hY1, hY2⟩ := H O ρ hρ hu
  refine ⟨y.res Y (specMapOfRingHom₂ ρ) hY1, ?_⟩
  rw [PullbackHypercohomologyAlong.res_res, ← hy]
  exact PullbackHypercohomologyAlong.res_congrA y hY2 _ _ _
end PlacePushforwardBaseChange
open PlaceExtensionPoint PlacePushforwardBaseChange
theorem cohomologySurjectiveOntoGenericFibre_of_constructible {Λ : Type} [Field Λ] {l k : ℕ} [Coef Λ l k] (hF : StFin Λ l)
    (hpull : ∀ ⦃X Y : SmallScheme₂⦄ [IsQuasiCompactSeparated X] [IsQuasiCompactSeparated Y] (f : X ⟶ Y) (K : D Λ Y), IsConstructibleComplex K → IsConstructibleComplex ((derivedEtalePullback Λ f).obj K)) : CohomologySurjectiveOntoGenericFibre Λ l := by
  intro R K _ _ _ ψ hψ hl X f hf B hB
  have : IsDomain R := hψ.isDomain ψ
  have := hf.isProper
  have : IsQuasiCompactSeparated X := IsQuasiCompactSeparated.of_hom f
  obtain ⟨a0, b0, hge, hle⟩ := hB.1
  have hBd : Bdd B := ⟨a0, hge⟩
  obtain ⟨L, φ, hLge, hφ⟩ := DerivedArrowOver.exists_push f B a0
  have hLd : Bdd L := ⟨a0, hLge⟩
  let sqK := IsPullback.of_hasPullback f (specMapOfRingHom₂ ψ)
  let g0 := pullback.fst f (specMapOfRingHom₂ ψ)
  let f0 := pullback.snd f (specMapOfRingHom₂ ψ)
  have hf0 : IsProj f0 := hf.bc ψ sqK
  have := hf0.isProper
  have : IsQuasiCompactSeparated (pullback f (specMapOfRingHom₂ ψ)) := IsQuasiCompactSeparated.of_hom f0
  obtain ⟨φ0, H0⟩ := exists_isBC sqK φ (DerivedArrowOver.cartesianArrow g0 B) (DerivedArrowOver.cartesianArrow (specMapOfRingHom₂ ψ) L) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hac := (isPush_baseChange_of_projective ψ hl f hf φ hBd hφ φ0 _ _ H0).acyc
  have hcons := hpull g0 B hB
  have hfin : ∀ n, Finite (PullbackHypercohomologyAlong L (specMapOfRingHom₂ ψ) n) := fun n =>
    have := hF K hl f0 hf0 _ hcons n
    Finite.of_injective (fun c => φ0.act c n) (hac n n (by omega)).1
  obtain ⟨d, hd⟩ := trdeg_le_of_finite_over_projectiveSpace f0 hf0
  have hP : UniversalPushforwardBaseChange Λ f0 := properBaseChange_of_isProj (n := l ^ k) (by rw [Nat.cast_pow]; exact hl.isUnit.pow k) hf0
  have hle0 : ((derivedEtalePullback Λ g0).obj B).IsLE b0 := IsCartesianOfDegree.isLE (DerivedArrowOver.cart_isCartesianOfDegree g0 B) b0 b0 (by omega)
  have hup : ∀ n : ℤ, 2 * (d : ℤ) + b0 < n → Subsingleton (PullbackHypercohomologyAlong L (specMapOfRingHom₂ ψ) n) := fun n hn =>
    have h1 : Subsingleton (EtaleHypercohomology ((derivedEtalePullback Λ g0).obj B) n) := subsingleton_HH_of_sheaf_vanishing (2 * (d : ℤ))
      (fun F m hm => cohomologicalDim_proper hl f0 hP d hd F m hm) _ ((DerivedArrowOver.cart_isCartesianOfDegree _ _).bdd hBd) b0 n hn
    (hac n n (by omega)).1.subsingleton
  have hlo : ∀ n : ℤ, n < a0 → Subsingleton (PullbackHypercohomologyAlong L (specMapOfRingHom₂ ψ) n) := fun n hn => by
    have : ((derivedEtalePullback Λ (specMapOfRingHom₂ ψ)).obj L).IsGE a0 := IsCartesianOfDegree.isGE (DerivedArrowOver.cart_isCartesianOfDegree _ L) a0 a0 (by omega)
    exact (isGE_iff_hypercohomology _ _).1 this n hn
  choose rr hr0 hrE using fun (n : ℤ) (c : PullbackHypercohomologyAlong L (specMapOfRingHom₂ ψ) n) => exists_ext ψ hψ L hLd n c
  let ι := Σ n : Set.Icc a0 (2 * (d : ℤ) + b0), PullbackHypercohomologyAlong L (specMapOfRingHom₂ ψ) n.1
  have hι : Finite ι := by
    have := fun n : Set.Icc a0 (2 * (d : ℤ) + b0) => hfin n.1
    infer_instance
  let := Fintype.ofFinite ι
  refine ⟨∏ i : ι, rr i.1.1 i.2, Finset.prod_ne_zero_iff.2 fun i _ => hr0 _ _, ?_⟩
  intro O _ _ hO ρ hρ hu XO XK a fO sqO g fK sqG n c
  have hx := spec_map_algebraMap_comp hρ
  have sqP : IsPullback (g ≫ a) fK f (specMapOfRingHom₂ ψ) := hx ▸ sqG.paste_horiz sqO
  obtain ⟨φO, HO⟩ := exists_isBC sqO φ (DerivedArrowOver.cartesianArrow a B) (DerivedArrowOver.cartesianArrow (specMapOfRingHom₂ ρ) L) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  obtain ⟨φK, HK⟩ := exists_isBC sqP φ (DerivedArrowOver.cartesianArrow (g ≫ a) B) (DerivedArrowOver.cartesianArrow (specMapOfRingHom₂ ψ) L) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  obtain ⟨dd, rfl⟩ := ((isPush_baseChange_of_projective ψ hl f hf φ hBd hφ φK _ _ HK).acyc n n (by omega)).2 c
  have hE : ∃ e : PullbackHypercohomologyAlong L (specMapOfRingHom₂ ρ) n, e.res (specMapOfRingHom₂ (algebraMap O K)) (specMapOfRingHom₂ ψ) hx = dd := by
    by_cases hn : n ∈ Set.Icc a0 (2 * (d : ℤ) + b0)
    · exact hrE n dd O ρ hρ (isUnit_of_dvd_unit (map_dvd ρ (Finset.dvd_prod_of_mem (fun i : ι => rr i.1.1 i.2)
        (Finset.mem_univ (⟨⟨n, hn⟩, dd⟩ : ι)))) hu)
    · have hs : Subsingleton (PullbackHypercohomologyAlong L (specMapOfRingHom₂ ψ) n) := by
        by_cases h1 : n < a0
        · exact hlo n h1
        · exact hup n (by
            by_contra h2
            exact hn ⟨by omega, by omega⟩)
      exact ⟨0, Subsingleton.elim _ _⟩
  obtain ⟨e, rfl⟩ := hE
  exact ⟨φO.act e n (by omega), (act_res_nat_c1 φ φO φK sqO.w.symm sqP.w.symm HO.w HK.w (specMapOfRingHom₂ (algebraMap O K)) g hx rfl
    sqG.w n n (by omega) e).symm⟩
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace TotalCohomologyDimensionTriangle
section generic
variable {Λ : Type} [CommRing Λ]
theorem acyc_tr {X Y : SmallScheme₂} {f : X ⟶ Y} {m : ℤ} {K K' : D Λ X} {L L' : D Λ Y} (φ : DerivedArrowOver f 0 K L) (φ' : DerivedArrowOver f 0 K' L')
    (s : DerivedArrowOver (𝟙 Y) m L L') (t : DerivedArrowOver (𝟙 X) m K K') (hs : s.IsCartesianOfDegree) (ht : t.IsCartesianOfDegree)
    (h : t.comp φ' f m (Category.id_comp f) (add_zero m) = φ.comp s f m (Category.comp_id f) (zero_add m))
    (H : φ'.Acyc) : φ.Acyc := by
  have a1 := DerivedArrowOver.Acyc.comp ht.gam_acyc H (Category.id_comp f) (add_zero m)
  rw [h] at a1
  exact DerivedArrowOver.Acyc.of_comp_right _ _ a1 hs.gam_acyc
variable (K : Type) [Field K] {O : Type} [CommRing O] [Algebra O K] {U V : SmallScheme₂}
def G (L : D Λ V) (z : Sp O ⟶ V) : Prop :=
  ∀ (m : ℤ) (P : D Λ (Sp O)) (χ : DerivedArrowOver z m P L), χ.IsCartesianOfDegree → ∀ (Q : D Λ (Sp K)) (φ : DerivedArrowOver (specMapOfRingHom₂ (algebraMap O K)) 0 Q P),
    φ.IsCartesianOfDegree → φ.Acyc
variable {K}
theorem G_of {L : D Λ V} {z : Sp O ⟶ V} {m₀ : ℤ} {P₀ : D Λ (Sp O)} {Q₀ : D Λ (Sp K)} (χ₀ : DerivedArrowOver z m₀ P₀ L)
    (h₀ : χ₀.IsCartesianOfDegree) (φ₀ : DerivedArrowOver (specMapOfRingHom₂ (algebraMap O K)) 0 Q₀ P₀) (hφ₀ : φ₀.IsCartesianOfDegree) (H : φ₀.Acyc) : G K L z := by
  intro m P χ hχ Q φ hφ
  obtain ⟨s, hs⟩ := (h₀.bij (𝟙 _) z (Category.id_comp z) (m - m₀) m (by omega) P).2 χ
  have hs' : s.comp χ₀ z m (Category.id_comp z) (by omega) = χ := hs
  have hsc : s.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp (Category.id_comp z) (sub_add_cancel m m₀) (by rw [hs']; exact hχ) h₀
  obtain ⟨t, ht⟩ := (hφ₀.bij (𝟙 _) _ (Category.id_comp _) (m - m₀) (m - m₀) (add_zero _) Q).2
    (φ.comp s _ (m - m₀) (Category.comp_id _) (zero_add _))
  have ht' : t.comp φ₀ _ (m - m₀) (Category.id_comp _) (add_zero _) = φ.comp s _ (m - m₀) (Category.comp_id _) (zero_add _) := ht
  have htc : t.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp (Category.id_comp _) (add_zero _)
    (by rw [ht']; exact hφ.comp hsc (Category.comp_id _) (zero_add _)) hφ₀
  exact acyc_tr φ φ₀ s t hsc htc ht' H
theorem G_of_isCartesianOfDegree {L₁ L₂ : D Λ V} {n : ℤ} (a : DerivedArrowOver (𝟙 V) n L₁ L₂) (ha : a.IsCartesianOfDegree) {z : Sp O ⟶ V} (H : G K L₂ z) :
    G K L₁ z := fun m P χ hχ Q φ hφ =>
  H (m + n) P (χ.comp a z (m + n) (Category.comp_id z) rfl) (hχ.comp ha _ _) Q φ hφ
theorem G_pull (v : U ⟶ V) {L : D Λ V} {y : Sp O ⟶ U} (H : G K ((derivedEtalePullback Λ v).obj L) y) : G K L (y ≫ v) := by
  intro m P χ hχ Q φ hφ
  obtain ⟨χ₁, h₁⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree v L).bij y (y ≫ v) rfl m m (add_zero m) P).2 χ
  have h₁' : χ₁.comp (DerivedArrowOver.cartesianArrow v L) (y ≫ v) m rfl (add_zero m) = χ := h₁
  exact H m P χ₁ (DerivedArrowOver.IsCartesianOfDegree.of_comp rfl (add_zero m) (by rw [h₁']; exact hχ) (DerivedArrowOver.cart_isCartesianOfDegree v L)) Q φ hφ
theorem G_tri {K₁ K₂ K₃ : D Λ V} (T : Tri K₁ K₂ K₃) {y : Sp O ⟶ V} (h₁ : G K K₁ y) (h₃ : G K K₃ y) : G K K₂ y := by
  obtain ⟨TO, aO⟩ := Tri.exists_pull (T' := T) y (DerivedArrowOver.cartesianArrow y K₁) (DerivedArrowOver.cartesianArrow y K₂) (DerivedArrowOver.cartesianArrow y K₃) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  let e := specMapOfRingHom₂ (algebraMap O K)
  obtain ⟨TK, aK⟩ := Tri.exists_pull (T' := TO) e (DerivedArrowOver.cartesianArrow e _) (DerivedArrowOver.cartesianArrow e _) (DerivedArrowOver.cartesianArrow e _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  exact G_of (DerivedArrowOver.cartesianArrow y K₂) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cartesianArrow e _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    (aK.acyc₂ (h₁ 0 _ (DerivedArrowOver.cartesianArrow y K₁) (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ (DerivedArrowOver.cartesianArrow e _) (DerivedArrowOver.cart_isCartesianOfDegree _ _))
      (h₃ 0 _ (DerivedArrowOver.cartesianArrow y K₃) (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ (DerivedArrowOver.cartesianArrow e _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)))
theorem G_done [Trait O K] (y : Sp O ⟶ V) : G K (done Λ V) y := by
  have := Trait.cl (O := O) (K := K)
  have := Trait.cl' (O := O) (K := K)
  exact G_of (DerivedArrowOver.u y) (DerivedArrowOver.cst_isCartesianOfDegree _) (DerivedArrowOver.u (specMapOfRingHom₂ (algebraMap O K))) (DerivedArrowOver.cst_isCartesianOfDegree _) (acyc_u_of_isAlgClosed _)
theorem sub_of_isZero {X : SmallScheme₂} {P : D Λ X} (h : IsZero P) (n : ℤ) : Subsingleton (EtaleHypercohomology P n) :=
  ⟨fun a b => by
    apply (DerivedArrowOver.ofDEquiv _ _ n).symm.injective
    exact ((CategoryTheory.shiftFunctor (D Λ X) n).map_isZero h).eq_of_tgt _ _⟩
theorem G_zero {L : D Λ V} {z : Sp O ⟶ V} (h : IsZero ((derivedEtalePullback Λ z).obj L)) : G K L z := by
  let e := specMapOfRingHom₂ (algebraMap O K)
  have h2 : IsZero ((derivedEtalePullback Λ e).obj ((derivedEtalePullback Λ z).obj L)) := (derivedEtalePullback Λ e).map_isZero h
  refine G_of (DerivedArrowOver.cartesianArrow z L) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cartesianArrow e _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) fun n k hk => ?_
  have := sub_of_isZero h n
  have := sub_of_isZero h2 k
  exact ⟨fun a b _ => Subsingleton.elim a b, fun c => ⟨0, Subsingleton.elim _ _⟩⟩
end generic
section dim
variable {Λ : Type} [Field Λ]
def TotalCohomologyDimension {X : SmallScheme₂} (P : D Λ X) : ℕ := ∑ᶠ m : ℤ, Module.finrank Λ (EtaleHypercohomology P m)
theorem Dm_eq_of_isCartesianOfDegree {X : SmallScheme₂} {n : ℤ} {P P' : D Λ X} (s : DerivedArrowOver (𝟙 X) n P P') (hs : s.IsCartesianOfDegree) : TotalCohomologyDimension P = TotalCohomologyDimension P' := by
  have h : ∀ j : ℤ, Module.finrank Λ (EtaleHypercohomology P (n + j)) = Module.finrank Λ (EtaleHypercohomology P' j) := fun j =>
    (LinearEquiv.ofBijective (s.actLinearMap j (n + j) rfl) (hs.gam_acyc j (n + j) rfl)).finrank_eq.symm
  unfold TotalCohomologyDimension
  rw [← finsum_comp_equiv (Equiv.addLeft n)]
  exact finsum_congr fun j => h j
theorem sum_step {f g : ℤ → ℕ} (hf : (Function.support f).Finite) (h : ∀ m, m ≠ 0 → f m = g m) (h0 : f 0 = g 0 + 1) :
    ∑ᶠ m, f m = ∑ᶠ m, g m + 1 := by
  classical
  let s : Finset ℤ := insert 0 hf.toFinset
  have h1 : Function.support f ⊆ ↑s := fun m hm => by simp [s, hm]
  have h2 : Function.support g ⊆ ↑s := fun m hm => by
    by_cases h3 : m = 0
    · simp [s, h3]
    · have : f m ≠ 0 := by rw [h m h3]; exact hm
      simp [s, this]
  have h3 : (s.erase 0).sum f = (s.erase 0).sum g := Finset.sum_congr rfl fun m hm => h m (Finset.ne_of_mem_erase hm)
  rw [finsum_eq_sum_of_support_subset f h1, finsum_eq_sum_of_support_subset g h2,
    ← Finset.add_sum_erase s f (show (0 : ℤ) ∈ s by simp [s]), ← Finset.add_sum_erase s g (show (0 : ℤ) ∈ s by simp [s]), h0, h3]
  exact Nat.add_right_comm _ _ _
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω]
theorem exists_eq_smul_id_cohomology_point (z : EtaleHypercohomology (done Λ (Sp Ω)) 0) : ∃ t : Λ, z = t • DerivedArrowOver.id (done Λ (Sp Ω)) := by
  let pt : Sp Ω := IsLocalRing.closedPoint Ω
  refine ⟨lcEquiv _ (ModuleCat.of Λ Λ) z pt, cohomology_zero_ext_of_isLocalRing pt ?_⟩
  rw [map_smul, LocallyConstant.coe_smul, Pi.smul_apply, lcEquiv_id]
  simp
theorem dim_support {P : D Λ (Sp Ω)} (hP : Bd P) : (Function.support fun m => Module.finrank Λ (EtaleHypercohomology P m)).Finite := by
  obtain ⟨a, b, h1, h2⟩ := hP
  refine (Set.finite_Icc a b).subset fun m hm => ?_
  by_contra hn
  apply hm
  have : Subsingleton (EtaleHypercohomology P m) := by
    by_cases h : m < a
    · exact (isGE_iff_hypercohomology P a).1 h1 m h
    · exact (isLE_iff_hypercohomology P b).1 h2 m (by
        by_contra h3
        exact hn ⟨by omega, by omega⟩)
  exact Module.finrank_zero_of_subsingleton
theorem tri_dim {P Q : D Λ (Sp Ω)} (T : Tri (done Λ (Sp Ω)) P Q) (hT : T.a ≠ 0) (hb : Bd P) (hf : ∀ n, Finite (EtaleHypercohomology P n)) :
    TotalCohomologyDimension P = TotalCohomologyDimension Q + 1 := by
  let p : ∀ m : ℤ, EtaleHypercohomology P m →ₗ[Λ] EtaleHypercohomology Q m := fun m => T.b.actLinearMap m m (zero_add m)
  have hp : ∀ m (c : EtaleHypercohomology P m), p m c = T.b.comp c (𝟙 _) m (Category.comp_id _) (zero_add m) := fun m c =>
    DerivedArrowOver.act_id_map T.b c (zero_add m)
  have aid : ∀ t : Λ, T.a.comp (t • DerivedArrowOver.id (done Λ (Sp Ω))) (𝟙 _) 0 (Category.comp_id _) (add_zero 0) = t • T.a := fun t => by
    rw [DerivedArrowOver.comp_smul, DerivedArrowOver.comp_id]
  have surj : ∀ m, Function.Surjective (p m) := fun m x => by
    have hz : T.c.comp x (𝟙 _) (1 + m) (Category.comp_id _) rfl = 0 := by
      by_cases h1 : 1 + m = 0
      · have key : ∀ (k : ℤ) (hk : 1 + m = k), k = 0 → T.c.comp x (𝟙 _) k (Category.comp_id _) hk = 0 := by
          rintro k hk rfl
          obtain ⟨t, ht⟩ := exists_eq_smul_id_cohomology_point (T.c.comp x (𝟙 _) 0 (Category.comp_id _) hk)
          have h2 : T.a.comp (T.c.comp x (𝟙 _) 0 (Category.comp_id _) hk) (𝟙 _) 0 (Category.comp_id _) (add_zero 0) = 0 := by
            rw [← DerivedArrowOver.comp_assoc T.a T.c x (ef := 𝟙 _) (fg := 𝟙 _) (efg := 𝟙 _) (a := 1) (b := 0) (c := 0)
              (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) (zero_add 1) hk hk, T.a_c, DerivedArrowOver.zero_comp]
          rw [ht, aid] at h2
          rcases smul_eq_zero.1 h2 with h3 | h3
          · rw [ht, h3, zero_smul]
          · exact absurd h3 hT
        exact key _ rfl h1
      · have := wt_hhΩ_sub (Λ := Λ) (Ω := Ω) (1 + m) h1
        exact Subsingleton.elim _ _
    obtain ⟨y, hy⟩ := T.ex₃ m (1 + m) rfl _ x hz
    exact ⟨y, (hp m y).trans hy⟩
  have inj : ∀ m, m ≠ 0 → Function.Injective (p m) := fun m hm => by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨y, rfl⟩ := T.ex₂ m _ x ((hp m x).symm.trans hx)
    have := wt_hhΩ_sub (Λ := Λ) (Ω := Ω) m hm
    rw [Subsingleton.elim y 0, DerivedArrowOver.comp_zero]
  have hk0 : LinearMap.ker (p 0) = Submodule.span Λ {(T.a : EtaleHypercohomology P 0)} := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro hx
      obtain ⟨y, rfl⟩ := T.ex₂ 0 _ x ((hp 0 x).symm.trans hx)
      obtain ⟨t, rfl⟩ := exists_eq_smul_id_cohomology_point y
      exact ⟨t, (aid t).symm⟩
    · rintro ⟨t, rfl⟩
      rw [map_smul, hp, show T.b.comp T.a (𝟙 _) 0 (Category.comp_id _) (zero_add 0) = 0 from T.b_a, smul_zero]
  unfold TotalCohomologyDimension
  refine sum_step (dim_support hb) (fun m hm => ?_) ?_
  · exact (LinearEquiv.ofBijective (p m) ⟨inj m hm, surj m⟩).finrank_eq
  · have : Module.Finite Λ (EtaleHypercohomology P 0) := Module.Finite.of_finite
    have h1 := LinearMap.finrank_range_add_finrank_ker (p 0)
    rw [LinearMap.range_eq_top.2 (surj 0), finrank_top, hk0, finrank_span_singleton hT] at h1
    exact h1.symm
end dim
end TotalCohomologyDimensionTriangle
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace TraitVanishingInduction
open TotalCohomologyDimensionTriangle PlaceExtensionPoint PlacePushforwardBaseChange
variable {Λ : Type} [Field Λ]
theorem isNoeth_of_etale {U V : SmallScheme₂} [IsAffine U] [IsNoetherian V] (v : U ⟶ V) [LocallyOfFiniteType v] : IsNoetherian U :=
  have := LocallyOfFiniteType.isLocallyNoetherian v
  { }
theorem closedPoint_mem_closure_genericPoint_image {O K : Type} [CommRing O] [Field K] [Algebra O K] [hO : Trait O K] {V : SmallScheme₂} (y : Sp O ⟶ V) (p : Sp O) :
    y p ∈ closure {(specMapOfRingHom₂ (algebraMap O K) ≫ y) (IsLocalRing.closedPoint K)} := by
  have := hO.dom
  have := hO.fr
  have h : (specMapOfRingHom₂ (algebraMap O K)) (IsLocalRing.closedPoint K) ⤳ p := by
    have h1 : (specMapOfRingHom₂ (algebraMap O K)) (IsLocalRing.closedPoint K) =
      PrimeSpectrum.comap (algebraMap O K) (IsLocalRing.closedPoint K) := rfl
    rw [h1]
    refine (PrimeSpectrum.le_iff_specializes _ p).1 ?_
    show Ideal.comap (algebraMap O K) (IsLocalRing.maximalIdeal K) ≤ p.asIdeal
    rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.comap_bot_of_injective _ (IsFractionRing.injective O K)]
    exact bot_le
  have h2 := h.map y.continuous
  exact specializes_iff_mem_closure.1 h2
variable {K : Type} [Field K] [IsAlgClosed K]
theorem base (hs : StSpread Λ) {V : SmallScheme₂} [IsAffine V] [IsNoetherian V] (L : D Λ V) (hL : IsConstructibleComplex L) (b : Sp K ⟶ V)
    (hz : IsZero ((derivedEtalePullback Λ b).obj L)) :
    ∃ (V' : SmallScheme₂) (_ : IsAffine V') (w : V' ⟶ V) (_ : Etale w) (b' : Sp K ⟶ V'), b' ≫ w = b ∧
      ∀ (O : Type) [CommRing O] [Algebra O K] [Trait O K] (y : Sp O ⟶ V'), specMapOfRingHom₂ (algebraMap O K) ≫ y = b' →
        G K L (y ≫ w) := by
  have : IsQuasiCompactSeparated V := IsQuasiCompactSeparated.of_isAffine
  obtain ⟨W, hW, hv⟩ := (hs L hL).1 ⟨K, b⟩ hz
  obtain ⟨U, hU, hx, hUW⟩ := exists_isAffineOpen_mem_and_subset hW
  have : IsAffine U := hU
  have hr : Set.range b ⊆ Set.range U.ι := by
    rintro _ ⟨p, rfl⟩
    rw [Subsingleton.elim p (IsLocalRing.closedPoint K), Scheme.Opens.range_ι]
    exact hx
  refine ⟨U, inferInstance, U.ι, inferInstance, IsOpenImmersion.lift U.ι b hr, IsOpenImmersion.lift_fac _ _ _,
    fun O _ _ _ y hy => G_zero (isZero_of_small _ fun x _ => ?_)⟩
  have h1 : IsZero ((derivedEtalePullback Λ (x.x ≫ y ≫ U.ι)).obj L) := by
    have hb2 : specMapOfRingHom₂ (algebraMap O K) ≫ y ≫ U.ι = b := by
      rw [← Category.assoc, hy]; exact IsOpenImmersion.lift_fac _ _ _
    have e1 : (x.x ≫ y ≫ U.ι) (IsLocalRing.closedPoint x.Ω) = U.ι (y (x.x (IsLocalRing.closedPoint x.Ω))) := rfl
    have hcl := closedPoint_mem_closure_genericPoint_image (K := K) (y ≫ U.ι) (x.x (IsLocalRing.closedPoint x.Ω))
    rw [hb2] at hcl
    refine hv ⟨x.Ω, x.x ≫ y ≫ U.ι⟩ ⟨?_, ?_⟩
    · refine hUW ?_
      show (x.x ≫ y ≫ U.ι) (IsLocalRing.closedPoint x.Ω) ∈ U
      rw [e1]
      have : U.ι (y (x.x (IsLocalRing.closedPoint x.Ω))) ∈ Set.range U.ι := Set.mem_range_self _
      rwa [Scheme.Opens.range_ι] at this
    · show (x.x ≫ y ≫ U.ι) (IsLocalRing.closedPoint x.Ω) ∈ closure {b (IsLocalRing.closedPoint K)}
      rw [e1]
      simpa using hcl
  exact h1.of_iso ((derivedPullbackCompIso Λ x.x (y ≫ U.ι) _ rfl).app L)
variable (cd : ConstructibleComplexCalculus Λ) (hs : StSpread Λ) (hp : StPt Λ) {l k : ℕ} [hΛ : Coef Λ l k]
include cd hs hp hΛ
theorem main (d : ℕ) : ∀ {V : SmallScheme₂} [IsAffine V] [IsNoetherian V] (L : D Λ V) (_ : IsConstructibleComplex L) (b : Sp K ⟶ V),
    TotalCohomologyDimension ((derivedEtalePullback Λ b).obj L) = d →
    ∃ (V' : SmallScheme₂) (_ : IsAffine V') (w : V' ⟶ V) (_ : Etale w) (b' : Sp K ⟶ V'), b' ≫ w = b ∧
      ∀ (O : Type) [CommRing O] [Algebra O K] [Trait O K] (y : Sp O ⟶ V'), specMapOfRingHom₂ (algebraMap O K) ≫ y = b' →
        G K L (y ≫ w) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro V _ _ L hL b hd
  have : IsQuasiCompactSeparated V := IsQuasiCompactSeparated.of_isAffine
  have hfin : Finite Λ := by
    obtain ⟨e⟩ := hΛ.iso
    have : NeZero (l ^ k) := ⟨Tor.ne (Λ := Λ)⟩
    exact Finite.of_equiv _ e.symm.toEquiv
  have hpt : ∀ {T : SmallScheme₂} [IsAffine T] (b : Sp K ⟶ T) (M : D Λ T), IsConstructibleComplex M →
      Bd ((derivedEtalePullback Λ b).obj M) ∧ ∀ n, Finite (EtaleHypercohomology ((derivedEtalePullback Λ b).obj M) n) := fun b M hM =>
    (hp hfin K _).1 (cd.cart b (DerivedArrowOver.cartesianArrow b M) (DerivedArrowOver.cart_isCartesianOfDegree _ _) hM)
  by_cases hall : ∀ n, Subsingleton (EtaleHypercohomology ((derivedEtalePullback Λ b).obj L) n)
  · exact base hs L hL b ((isZero_iff_hypercohomology _).2 hall)
  obtain ⟨n, c, hc⟩ : ∃ n, ∃ c : EtaleHypercohomology ((derivedEtalePullback Λ b).obj L) n, c ≠ 0 := by
    obtain ⟨n, hn⟩ := not_forall.1 hall
    have := not_subsingleton_iff_nontrivial.1 hn
    exact ⟨n, exists_ne 0⟩
  obtain ⟨a0, b0, hge, hle⟩ := hL.1
  obtain ⟨u, b₁, hb₁, y, hy⟩ := stalk_from_small L ⟨a0, hge⟩ (⟨K, b⟩ : GPt V) n c
  let v := eh (smallEt V u)
  have : IsNoetherian (smallEt V u).left := isNoeth_of_etale v
  have : IsQuasiCompactSeparated (smallEt V u).left := IsQuasiCompactSeparated.of_isAffine
  let L₁ := (derivedEtalePullback Λ v).obj L
  let L₂ : D Λ (smallEt V u).left := L₁⟦n⟧
  let s : DerivedArrowOver (𝟙 _) n L₁ L₂ := DerivedArrowOver.ofD (𝟙 L₂ : L₂ ⟶ L₁⟦n⟧)
  have hsc : s.IsCartesianOfDegree := ofD_isCartesianOfDegree_of_isIso₂ (𝟙 L₂ : L₂ ⟶ L₁⟦n⟧)
  obtain ⟨α, hα⟩ := (hsc.gam_acyc 0 n (add_zero n)).2 y
  have hα' : s.act α n (add_zero n) = y := hα
  obtain ⟨C, T, hT⟩ := Tri.exists_cone α
  have hL₁ : IsConstructibleComplex L₁ := cd.cart v (DerivedArrowOver.cartesianArrow v L) (DerivedArrowOver.cart_isCartesianOfDegree _ _) hL
  have hL₂ : IsConstructibleComplex L₂ := (cd.iso s hsc).1 hL₁
  have hC : IsConstructibleComplex C := (cd.tri T).2.2 (cd.done _) hL₂
  have ub : (DerivedArrowOver.u b₁ : DerivedArrowOver b₁ 0 (done Λ _) _).IsCartesianOfDegree := DerivedArrowOver.cst_isCartesianOfDegree _
  obtain ⟨TK, aK⟩ := Tri.exists_pull (T' := T) b₁ (DerivedArrowOver.u b₁) (DerivedArrowOver.cartesianArrow b₁ L₂) (DerivedArrowOver.cartesianArrow b₁ C) ub (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  let tr := DerivedArrowOver.tr L b₁ v b hb₁
  have trc : tr.IsCartesianOfDegree := DerivedArrowOver.tr_isCartesianOfDegree L b₁ v b hb₁
  obtain ⟨sK, hsK⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree b₁ L₂).bij (𝟙 _) b₁ (Category.id_comp _) n n (add_zero n) ((derivedEtalePullback Λ b).obj L)).2
    (tr.comp s b₁ n (Category.comp_id _) (zero_add n))
  have hsK' : sK.comp (DerivedArrowOver.cartesianArrow b₁ L₂) b₁ n (Category.id_comp _) (add_zero n) = tr.comp s b₁ n (Category.comp_id _) (zero_add n) := hsK
  have sKc : sK.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp (Category.id_comp _) (add_zero n)
    (by rw [hsK']; exact trc.comp hsc _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hne : TK.a ≠ 0 := by
    intro h0
    apply hc
    have key : (0 : DerivedArrowOver (𝟙 _) n _ (done Λ _)).comp (DerivedArrowOver.u b₁) b₁ n (Category.id_comp _) (add_zero n) =
        c.comp (DerivedArrowOver.u b₁) b₁ n (Category.id_comp _) (add_zero n) := by
      have e1 : sK.comp TK.a (𝟙 _) n (Category.id_comp _) (add_zero n) = 0 := by rw [h0, DerivedArrowOver.comp_zero]
      rw [← e1, DerivedArrowOver.comp_assoc sK TK.a (DerivedArrowOver.u b₁) (ef := 𝟙 _) (fg := b₁) (efg := b₁) (a := n) (b := 0) (c := n)
        (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (add_zero n) (add_zero 0) (add_zero n), aK.a, hT,
        ← DerivedArrowOver.comp_assoc sK (DerivedArrowOver.cartesianArrow b₁ L₂) α (ef := b₁) (fg := b₁) (efg := b₁) (a := n) (b := 0) (c := n)
        (Category.id_comp _) (Category.comp_id _) (Category.comp_id _) (add_zero n) (add_zero 0) (add_zero n), hsK',
        DerivedArrowOver.comp_assoc tr s α (ef := b₁) (fg := 𝟙 _) (efg := b₁) (a := n) (b := n) (c := n)
        (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) (zero_add n) (add_zero n) (add_zero n),
        ← DerivedArrowOver.act_id_map s α (add_zero n), hα', ← hy]
      exact (DerivedArrowOver.act_comp_u tr y (zero_add n)).symm
    exact ((ub.bij (𝟙 _) b₁ (Category.id_comp _) n n (add_zero n) _).1 key).symm
  have hP := hpt b₁ L₂ hL₂
  have e1 : TotalCohomologyDimension ((derivedEtalePullback Λ b).obj L) = TotalCohomologyDimension ((derivedEtalePullback Λ b₁).obj C) + 1 :=
    (Dm_eq_of_isCartesianOfDegree sK sKc).trans (tri_dim TK hne hP.1 hP.2)
  obtain ⟨V', _, w, _, b', hb', H⟩ := ih _ (by omega) C hC b₁ rfl
  refine ⟨V', inferInstance, w ≫ v, inferInstance, b', by rw [← Category.assoc, hb', hb₁], fun O _ _ _ y' hy' => ?_⟩
  rw [← Category.assoc]
  exact G_pull v (G_of_isCartesianOfDegree s hsc (G_tri T (G_done _) (H O y' hy')))
end TraitVanishingInduction
open TotalCohomologyDimensionTriangle TraitVanishingInduction PlaceExtensionPoint PlacePushforwardBaseChange
theorem localRingGenericCohomology_of_spread {Λ : Type} [Field Λ] {l k : ℕ} [Coef Λ l k] (hF2 : ProperPushforwardConstructible Λ l) (cd : ConstructibleComplexCalculus Λ) (hs : StSpread Λ) (hp : StPt Λ) :
    LocalRingGenericCohomology Λ l := by
  intro R K _ _ _ _ ψ hψ hl hz X f hf B hB
  have := hf.isProper
  have : IsQuasiCompactSeparated X := IsQuasiCompactSeparated.of_hom f
  obtain ⟨a0, b0, hge, hle⟩ := hB.1
  have hBd : Bdd B := ⟨a0, hge⟩
  obtain ⟨L, φ, hLge, hφ⟩ := DerivedArrowOver.exists_push f B a0
  have hLc : IsConstructibleComplex L := hF2 R hl hz f hf φ hφ hB
  obtain ⟨V', _, w, _, b', hb', H⟩ := main cd hs hp _ L hLc (specMapOfRingHom₂ ψ) rfl
  obtain ⟨r, hr, E⟩ := ext_point ψ hψ w b' hb'
  refine ⟨r, hr, fun O _ _ hO ρ hρ hu XO XK a fO sqO g fK sqG n => ?_⟩
  obtain ⟨y, hy1, hy2⟩ := E O ρ hρ hu
  have hx := spec_map_algebraMap_comp hρ
  have sqP : IsPullback (g ≫ a) fK f (specMapOfRingHom₂ ψ) := hx ▸ sqG.paste_horiz sqO
  have hlR : IsUnit ((l ^ k : ℕ) : R) := by rw [Nat.cast_pow]; exact hl.pow k
  have hP : UniversalPushforwardBaseChange Λ f := properBaseChange_of_isProj (n := l ^ k) hlR hf
  have hbc : ∀ (S' : Type) [CommRing S'] (t : R →+* S'), BCAlong Λ f (specMapOfRingHom₂ t) := fun S' _ t =>
    hP f (𝟙 _) (𝟙 _) (IsPullback.of_horiz_isIso ⟨by simp⟩) (specMapOfRingHom₂ t)
  obtain ⟨φO, HO⟩ := exists_isBC sqO φ (DerivedArrowOver.cartesianArrow a B) (DerivedArrowOver.cartesianArrow (specMapOfRingHom₂ ρ) L) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  obtain ⟨φK, HK⟩ := exists_isBC sqP φ (DerivedArrowOver.cartesianArrow (g ≫ a) B) (DerivedArrowOver.cartesianArrow (specMapOfRingHom₂ ψ) L) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have pO : φO.IsPush := hbc O ρ φO φ _ _ HO hBd hφ
  have pK : φK.IsPush := hbc K ψ φK φ _ _ HK hBd hφ
  have hG := H O y hy2
  rw [hy1] at hG
  have bL : Function.Bijective fun c : PullbackHypercohomologyAlong L (specMapOfRingHom₂ ρ) n => c.res (specMapOfRingHom₂ (algebraMap O K)) (specMapOfRingHom₂ ψ) hx :=
    hG 0 _ (DerivedArrowOver.cartesianArrow (specMapOfRingHom₂ ρ) L) (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ (DerivedArrowOver.tr L _ _ _ hx) (DerivedArrowOver.tr_isCartesianOfDegree L _ _ _ hx) n n (zero_add n)
  have b1 := pO.acyc n n (zero_add n)
  have b3 := pK.acyc n n (zero_add n)
  refine (Function.Bijective.of_comp_iff _ b1).1 ?_
  have : ((fun c : PullbackHypercohomologyAlong B a n => c.res g (g ≫ a)) ∘ fun c => φO.act c n) =
      (fun c => φK.act c n) ∘ fun c : PullbackHypercohomologyAlong L (specMapOfRingHom₂ ρ) n => c.res (specMapOfRingHom₂ (algebraMap O K)) (specMapOfRingHom₂ ψ) hx := by
    funext e
    exact (act_res_nat_c1 φ φO φK sqO.w.symm sqP.w.symm HO.w HK.w (specMapOfRingHom₂ (algebraMap O K)) g hx rfl sqG.w n n (by omega) e).symm
  rw [this]
  exact b3.comp bL
end EtaleDuality
end
end
