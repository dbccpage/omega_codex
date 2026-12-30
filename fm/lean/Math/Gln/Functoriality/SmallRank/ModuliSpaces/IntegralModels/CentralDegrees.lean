import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Defs
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.DegreeNormPower
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.EndomorphismDegree.JacobianHomogeneousPolynomial
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.EndomorphismDegree.JacobianMultiplicativeOfNeZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.EndomorphismDegree.JacobianNonzeroForFactorOfMultiplication
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RelativeGroupLaw.JacobianKrullRelativeDimensionOfFibreDimension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.EndomorphismDegree.JacobianEtaleKernelCardinality
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MultiplicationMap.JacobianUnramifiedOfUnit
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.HopfAlgebras.GroupLikeRankBound
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.HopfAlgebras.TorsionPointTrivial
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GroupSchemeHopfAlgebras.JacobianGlobalSectionsHopfAlgebra
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GroupSchemeHopfAlgebras.JacobianBialgebraHomOfHomomorphism
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GroupSchemeQuotients.JacobianSmoothQuotientByNormalSubgroup
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.AlgebraicGroupStructure.JacobianAffineClosedSubgroupFromQuotient
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.AlgebraicGroupStructure.JacobianProperOfTrivialAffineSubgroups
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.AlgebraicGroupStructure.JacobianIdentityComponentGeometricallyConnected
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GroupSchemeQuotients.JacobianFactorThroughFlatSurjection
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.HopfAlgebraTranslations
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Rigidity.JacobianConstantOnAffineLine
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Rigidity.JacobianLaurentConstantOnMultiplicativeGroup
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.IntegralReduced.SmoothPreconnected
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Morphisms.ExtRationalPointsAlgebraicallyClosed
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MultiplicationMap.JacobianMultipleAsComposition
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.TorsionSubschemes.JacobianFiniteFlatAbelianScheme
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
noncomputable section
namespace UnitaryShimuraModels.SpecialisationDegrees
open AbS RelativeGroupLaw

theorem exists_mul_eq_int_aux {O : Type} [Ring O] [IsDomain O] {b : O} (hb : b ≠ 0) :
    ∀ (n : ℕ) (p : Polynomial ℤ), p.natDegree = n → p ≠ 0 → Polynomial.aeval b p = 0 →
      ∃ (b' : O) (a : ℤ), a ≠ 0 ∧ b * b' = (a : O) := by
  intro n
  induction n with
  | zero =>
    intro p hp hp0 hev
    rw [Polynomial.eq_C_of_natDegree_eq_zero hp] at hev hp0
    refine ⟨0, p.coeff 0, fun h => hp0 (by rw [h, map_zero]), ?_⟩
    rw [Polynomial.aeval_C] at hev
    simpa using hev.symm
  | succ n ih =>
    intro p hp hp0 hev
    have hq : Polynomial.X * p.divX + Polynomial.C (p.coeff 0) = p := by
      rw [mul_comm]; exact Polynomial.divX_mul_X_add p
    by_cases h0 : p.coeff 0 = 0
    · have hq0 : p.divX ≠ 0 := by
        intro h; rw [h, mul_zero, h0, map_zero, add_zero] at hq; exact hp0 hq.symm
      have : Polynomial.aeval b p.divX = 0 := by
        rw [← hq, h0, map_zero, add_zero, map_mul, Polynomial.aeval_X] at hev
        exact (mul_eq_zero.1 hev).resolve_left hb
      exact ih p.divX (by rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one, hp]; rfl) hq0 this
    · refine ⟨-Polynomial.aeval b p.divX, p.coeff 0, h0, ?_⟩
      rw [← hq, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at hev
      rw [mul_neg, neg_eq_iff_add_eq_zero, add_comm]
      have e : (algebraMap ℤ O) (p.coeff 0) = ((p.coeff 0 : ℤ) : O) := by simp
      rw [← e, add_comm]; exact hev

theorem exists_mul_eq_nat {O : Type} [Ring O] [IsDomain O] [Module.Finite ℤ O] {b : O} (hb : b ≠ 0) :
    ∃ (b' : O) (M : ℕ), 0 < M ∧ b * b' = (M : O) := by
  obtain ⟨p, hm, hp⟩ := IsIntegral.of_finite ℤ b
  obtain ⟨b', a, ha, h⟩ := exists_mul_eq_int_aux hb _ p rfl hm.ne_zero (by simpa [Polynomial.aeval_def] using hp)
  rcases Int.natAbs_eq a with e | e
  · exact ⟨b', a.natAbs, Int.natAbs_pos.2 ha,
      h.trans ((congrArg (Int.cast : ℤ → O) e).trans (Int.cast_natCast _))⟩
  · refine ⟨-b', a.natAbs, Int.natAbs_pos.2 ha, ?_⟩
    rw [mul_neg, h, neg_eq_iff_eq_neg]
    exact (congrArg (Int.cast : ℤ → O) e).trans (by rw [Int.cast_neg, Int.cast_natCast])

abbrev cv {R : Type} [CommRing R] {g : ℕ} (X : AbS R g) {T : SmallScheme₄} {t : T ⟶ Sp R} (a : SchemeHomOver t X.f) : X.Pt t := a

theorem pt_prod_zpow {R : Type} [CommRing R] {g : ℕ} (X : AbS R g) {T : SmallScheme₄} (t : T ⟶ Sp R) {ι : Type} [Fintype ι]
    (α : ι → SchemeHomOver t X.f) (n : ι → ℤ) :
    (letI := X.L.pointCommGroup X.comm t; ∏ i, α i ^ n i) = ∑ i, n i • cv X (α i) := by
  letI := X.L.pointCommGroup X.comm t
  let φ : Multiplicative (X.Pt t) →* SchemeHomOver t X.f :=
    { toFun := fun a => Multiplicative.toAdd a, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have h := map_prod φ (fun i => Multiplicative.ofAdd (n i • cv X (α i))) Finset.univ
  have h2 : ∀ i, φ (Multiplicative.ofAdd (n i • cv X (α i))) = α i ^ n i := fun i => by
    rw [ofAdd_zsmul, map_zpow]; rfl
  simp only [h2] at h
  rw [← h, ← ofAdd_sum]
  rfl

theorem natCast_end {R : Type} [CommRing R] {g : ℕ} (X : AbS R g) (M : ℕ) :
    (End.h (M : End X)).1 = X.L.nsmul X.f M RelativeGroupLaw.idPoint := by
  induction M with
  | zero => rfl
  | succ n ih =>
    rw [Nat.cast_succ]
    have : (End.h ((n : End X) + 1)).1 = (End.h (n : End X)).1 + (End.h (1 : End X)).1 := rfl
    rw [this, ih]
    rfl

section
variable {κ : Type} [Field κ] [IsAlgClosed κ] {g : ℕ} (X : AbS κ g)

theorem smooth_X {R : Type} [CommRing R] {g : ℕ} (X : AbS R g) : SmoothOfRelativeDimension g X.f := by
  have := X.bundle.smooth
  exact X.L.smoothOfRelativeDimension_of_forall_topologicalKrullDim_eq g X.dim

theorem deg_ne_zero {β γ : End X} {M : ℕ} (hM : M ≠ 0) (h : γ * β = (M : End X)) :
    X.L.endDegree (End.h β).1 ≠ 0 := by
  have := smooth_X X
  refine (RelativeGroupLaw.isFinite_endKerStr_and_endDegree_ne_zero_of_hom_of_schemeHomOverComp_eq_nsmul
    κ X.f X.L X.comm X.bundle g (End.h β).1 (End.h γ).1 (fun t x y => β.2 t x y) (fun t x y => γ.2 t x y) M hM
    ?_).2
  rw [← natCast_end, ← h]
  rfl

theorem deg_mul {β γ : End X} (hβ : X.L.endDegree (End.h β).1 ≠ 0) (hγ : X.L.endDegree (End.h γ).1 ≠ 0) :
    X.L.endDegree (End.h (γ * β)).1 = X.L.endDegree (End.h β).1 * X.L.endDegree (End.h γ).1 := by
  have := smooth_X X
  exact RelativeGroupLaw.endDegree_schemeHomOverComp_eq_mul_of_ne_zero
    κ X.f X.L X.comm X.bundle g (End.h β).1 (End.h γ).1 (fun t x y => β.2 t x y) (fun t x y => γ.2 t x y) hβ hγ
end

end UnitaryShimuraModels.SpecialisationDegrees

namespace UnitaryShimuraModels
open AbS RelativeGroupLaw SpecialisationDegrees
theorem degCen_holds : DegCen := by
  intro Z _ _ _ _ κ _ _ g X ι z
  have := smooth_X X
  let b := Module.Free.chooseBasis ℤ Z
  obtain ⟨P, hP, hev⟩ := RelativeGroupLaw.exists_isHomogeneous_eval_eq_endDegree_of_abelianSchemePropertyBundle
    κ X.f X.L X.comm X.bundle g (fun i => (End.h (ι (b i))).1) (fun i {T} t x y => (ι (b i)).2 t x y)
  have hne : ∀ z : Z, z ≠ 0 → X.L.endDegree (End.h (ι z)).1 ≠ 0 := fun z hz => by
    obtain ⟨w, M, hM, h⟩ := exists_mul_eq_nat hz
    refine deg_ne_zero X hM.ne' (γ := ι w) ?_
    rw [← map_mul, mul_comm, h, map_natCast]
  have key := normPow_holds Z (fun z => (X.L.endDegree (End.h (ι z)).1 : ℤ)) (2 * g) _ b P hP ?_ ?_ ?_ z
  · have h2 : (((X.L.endDegree (End.h (ι z)).1) ^ Module.finrank ℤ Z : ℕ) : ℤ) = ((Algebra.norm ℤ z).natAbs ^ (2 * g) : ℕ) := by
      push_cast
      rw [key]; exact ((even_two_mul g).pow_abs _).symm
    exact_mod_cast h2
  · intro z
    have h1 := hev (fun i => b.repr z i)
    rw [pt_prod_zpow X X.f] at h1
    let A : End X →+ X.Pt X.f := AddMonoidHom.mk' (fun φ : End X => (End.h φ).1) (fun _ _ => rfl)
    let F : Z →+ X.Pt X.f := A.comp ι.toAddMonoidHom
    have e : F z = ∑ i, b.repr z i • cv X (End.h (ι (b i))).1 := by
      conv_lhs => rw [← b.sum_repr z]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => map_zsmul F _ _
    have e2 : (End.h (ι z)).1 = ∑ i, b.repr z i • cv X (End.h (ι (b i))).1 := e
    rw [← e2] at h1
    exact_mod_cast h1
  · rw [map_one]
    exact_mod_cast X.L.endDegree_schemeHomOverId
  · intro z z' hz hz'
    rw [mul_comm, map_mul]
    exact_mod_cast deg_mul X (hne z hz) (hne z' hz')
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
noncomputable section
namespace UnitaryShimuraModels.SpecialisationDegrees
open AbS RelativeGroupLaw

theorem locallyOfFinitePresentation_of_field (K : Type) [Field K] {X : SmallScheme₄}
    (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q] :
    LocallyOfFinitePresentation q := by
  haveI : IsNoetherianRing (Γ(Spec (CommRingCat.of K), ⊤) : CommRingCat) :=
    isNoetherianRing_of_ringEquiv K
      (Scheme.ΓSpecIso (CommRingCat.of K)).symm.commRingCatIsoToRingEquiv
  have h := (HasRingHomProperty.iff_of_source_openCover (P := @LocallyOfFiniteType)
    (f := q) X.affineCover).mp inferInstance
  exact HasRingHomProperty.of_source_openCover (P := @LocallyOfFinitePresentation)
    X.affineCover (fun i => RingHom.FinitePresentation.of_finiteType.mp (h i))


section
variable {κ : Type} [Field κ] [IsAlgClosed κ] {a : ℕ} (X : AbS κ a)
theorem etale_ker {β γ : End X} {M : ℕ} (hM : (M : κ) ≠ 0) (h : γ * β = (M : End X)) :
    Etale (X.L.endKerStr (End.h β).1) := by
  have hunit : IsUnit (M : κ) := isUnit_iff_ne_zero.mpr hM
  have := X.bundle.smooth
  haveI hfu : FormallyUnramified (X.L.schemeNsmul M) :=
    GoodReductionJacobian.RelativeGroupLaw.formallyUnramified_schemeNsmul_of_isUnit_of_isLocalRing
      X.L (fun t x y => X.comm t x y) M hunit
  have e : (End.h β).1.1 ≫ (End.h γ).1.1 = X.L.schemeNsmul M := by
    have := natCast_end X M
    rw [← h] at this
    exact congrArg Subtype.val this
  haveI : FormallyUnramified ((End.h β).1.1 ≫ (End.h γ).1.1) := by rw [e]; exact hfu
  haveI : FormallyUnramified (End.h β).1.1 := FormallyUnramified.of_comp _ (End.h γ).1.1
  haveI : LocallyOfFiniteType ((End.h β).1.1 ≫ X.f) := by rw [(End.h β).1.2]; infer_instance
  haveI : LocallyOfFiniteType (End.h β).1.1 := locallyOfFiniteType_of_comp _ X.f
  haveI : FormallyUnramified (X.L.endKerStr (End.h β).1) := MorphismProperty.pullback_snd _ _ inferInstance
  haveI : LocallyOfFiniteType (X.L.endKerStr (End.h β).1) := MorphismProperty.pullback_snd _ _ inferInstance
  haveI : LocallyOfFinitePresentation (X.L.endKerStr (End.h β).1) := locallyOfFinitePresentation_of_field κ _
  haveI : Flat (X.L.endKerStr (End.h β).1) := inferInstance
  exact Etale.of_formallyUnramified_of_flat _

theorem card_ker {β γ : End X} {M : ℕ} (hM : (M : κ) ≠ 0) (h : γ * β = (M : End X)) :
    Finite {x : SchemeHomOver (𝟙 (Sp κ)) X.f // schemeHomOverComp x (End.h β).1 = X.L.one (𝟙 (Sp κ))} ∧
    Nat.card {x : SchemeHomOver (𝟙 (Sp κ)) X.f // schemeHomOverComp x (End.h β).1 = X.L.one (𝟙 (Sp κ))} =
      X.L.endDegree (End.h β).1 := by
  haveI := etale_ker X hM h
  haveI := X.bundle.proper
  exact (RelativeGroupLaw.isFinite_endKerStr_and_natCard_eq_endDegree_of_etale κ X.f X.L (End.h β).1).2
end

section Hopf
variable {κ H O : Type} [Field κ] [CommRing H] [HopfAlgebra κ H] [Ring O] [IsDomain O] [Module.Finite ℤ O]

theorem hopf_rank [Module.Free ℤ (Additive (GroupLike κ H))] [Module.Finite ℤ (Additive (GroupLike κ H))]
    (ψ : O → (H →ₐc[κ] H)) (h1 : ∀ x, ψ 1 x = x) (hmul : ∀ b b' x, ψ (b * b') x = ψ b' (ψ b x))
    (hadd : ∀ b b' g, IsGroupLikeElem κ g → ψ (b + b') g = ψ b g * ψ b' g)
    (g : GroupLike κ H) (hg1 : g ≠ 1) :
    Module.finrank ℤ O ≤ Module.finrank ℤ (Additive (GroupLike κ H)) := by
  let Φ : O →+ Additive (GroupLike κ H) := AddMonoidHom.mk' (fun b => Additive.ofMul ⟨ψ b g.1, g.2.map (ψ b)⟩)
    fun b b' => by
      apply Additive.toMul.injective
      apply GroupLike.ext
      exact hadd b b' g.1 g.2
  have hΦ1 : Φ 1 = Additive.ofMul g := by
    apply Additive.toMul.injective
    apply GroupLike.ext
    exact h1 _
  have inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    by_contra hb0
    obtain ⟨b', M, hM, e⟩ := exists_mul_eq_nat hb0
    have h2 : Φ (M : O) = 0 := by
      rw [← e]
      apply Additive.toMul.injective
      apply GroupLike.ext
      have h3 : ψ b g.1 = 1 := congrArg (fun z : Additive (GroupLike κ H) => (Additive.toMul z).1) hb
      change ψ (b * b') g.1 = 1
      rw [hmul, h3, map_one]
    have h4 : (M : O) = M • (1 : O) := by simp
    rw [h4, map_nsmul, hΦ1] at h2
    have : Additive.ofMul g = 0 := by
      have h5 : (M : ℤ) • Additive.ofMul g = 0 := by rw [natCast_zsmul]; exact h2
      rcases smul_eq_zero.1 h5 with h | h
      · omega
      · exact h
    exact hg1 (Additive.ofMul.injective this)
  exact LinearMap.finrank_le_finrank_of_injective (f := Φ.toIntLinearMap) inj
end Hopf
end UnitaryShimuraModels.SpecialisationDegrees
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open WithConv
noncomputable section
namespace UnitaryShimuraModels.SpecialisationDegrees
open AbS RelativeGroupLaw

theorem convMul_gl {κ H B : Type} [Field κ] [CommRing H] [HopfAlgebra κ H] [CommRing B] [Algebra κ B]
    (φ ψ : WithConv (H →ₐ[κ] B)) {g : H} (hg : IsGroupLikeElem κ g) : (φ * ψ) g = φ g * ψ g := by
  rw [AlgHom.convMul_apply, hg.comul_eq_tmul_self, Algebra.TensorProduct.lift_tmul]

theorem specMap_self (κ : Type) [Field κ] : Spec.map (CommRingCat.ofHom (algebraMap κ κ)) = 𝟙 (Sp κ) := by
  rw [Algebra.algebraMap_self, CommRingCat.ofHom_id]
  exact Spec.map_id _

theorem conn_of_iso {N : SmallScheme₄} [ConnectedSpace N] (H : Type) [CommRing H]
    (I : N ≅ Spec (CommRingCat.of H)) : ConnectedSpace (PrimeSpectrum H) := by
  let e := Scheme.homeoOfIso I
  exact e.surjective.connectedSpace e.continuous

theorem locally_smooth {k : Type} [Field k] {N : SmallScheme₄} (f : N ⟶ Sp k) [IsAffine N] (h : ℕ)
    [SmoothOfRelativeDimension h f] (H : Type) [CommRing H]
    (algN : Algebra k Γ(N, ⊤))
    (halg : algebraMap k Γ(N, ⊤) = ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ f.appTop).hom)
    [Algebra k H] (iso : H ≃ₐ[k] Γ(N, ⊤)) :
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension h) (algebraMap k H) := by
  have hP : RingHom.RespectsIso (RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension h)) :=
    RingHom.locally_respectsIso RingHom.isStandardSmoothOfRelativeDimension_respectsIso
  have H1 : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension h) f.appTop.hom :=
    HasRingHomProperty.appTop (P := @SmoothOfRelativeDimension h) f inferInstance
  let e₁ : k ≃+* Γ(Spec (CommRingCat.of k), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.symm
  have H2 : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension h)
      (f.appTop.hom.comp e₁.toRingHom) := hP.2 _ e₁ H1
  let e₂ : Γ(N, ⊤) ≃+* H := iso.symm.toRingEquiv
  have H3 := hP.1 _ e₂ H2
  have heq : algebraMap k H = e₂.toRingHom.comp (f.appTop.hom.comp e₁.toRingHom) := by
    ext x
    change algebraMap k H x = iso.symm (f.appTop.hom (e₁ x))
    have h1 : algebraMap k H x = iso.symm (algebraMap k Γ(N, ⊤) x) := (iso.symm.commutes x).symm
    rw [h1, halg]
    rfl
  rw [heq]
  exact H3

section
variable {k : Type} [CommRing k] {X : SmallScheme₄} {f : X ⟶ Sp k} (L : RelativeGroupLaw k f)
  {T : SmallScheme₄} (t : T ⟶ Sp k)
theorem equiv_one {W : Type} [Monoid W] (e : W ≃ SchemeHomOver t f)
    (he : ∀ φ ψ : W, e (φ * ψ) = L.mul t (e φ) (e ψ)) : e 1 = L.one t := by
  have h1 : L.mul t (e 1) (e 1) = e 1 := by rw [← he, _root_.one_mul]
  calc e 1 = L.mul t (L.inv t (e 1)) (L.mul t (e 1) (e 1)) := by
          rw [← L.mul_assoc, L.inv_mul_cancel, L.one_mul]
    _ = L.one t := by rw [h1, L.inv_mul_cancel]
theorem equiv_pow {W : Type} [Monoid W] (e : W ≃ SchemeHomOver t f)
    (he : ∀ φ ψ : W, e (φ * ψ) = L.mul t (e φ) (e ψ)) (n : ℕ) (φ : W) :
    e (φ ^ n) = L.nsmul t n (e φ) := by
  induction n with
  | zero => rw [pow_zero, L.nsmul_zero, equiv_one L t e he]
  | succ n ih => rw [pow_succ, he, ih, L.nsmul_succ]
end

variable {κ O : Type} [Field κ] [IsAlgClosed κ] [Ring O] [IsDomain O] [Module.Finite ℤ O]
  {N : SmallScheme₄} [IsAffine N] [ConnectedSpace N] (fN : N ⟶ Sp κ) (LN : RelativeGroupLaw κ fN)

theorem no_tors (hc : LN.IsCommutative) (h : ℕ) [SmoothOfRelativeDimension h fN]
    (α : O → SchemeHomOver fN fN)
    (hα : ∀ (b : O) {T : SmallScheme₄} (t : T ⟶ Sp κ) (x y : SchemeHomOver t fN),
      NeronModelInfra.schemeHomOverComp (LN.mul t x y) (α b) =
        LN.mul t (NeronModelInfra.schemeHomOverComp x (α b)) (NeronModelInfra.schemeHomOverComp y (α b)))
    (h1 : (α 1).1 = 𝟙 N) (hmul : ∀ b b', (α (b * b')).1 = (α b').1 ≫ (α b).1)
    (hadd : ∀ b b', α (b + b') = LN.mul fN (α b) (α b')) (hrank : h < Module.finrank ℤ O)
    (m : ℕ) (hm : (m : κ) ≠ 0) (x : SchemeHomOver (𝟙 (Sp κ)) fN) (hx : LN.IsTorsionPoint _ m x) :
    x = LN.one _ := by
  haveI : Smooth fN := SmoothOfRelativeDimension.smooth h fN
  haveI : LocallyOfFiniteType fN := inferInstance
  letI algN : Algebra κ Γ(N, ⊤) := ((Scheme.ΓSpecIso (CommRingCat.of κ)).inv ≫ fN.appTop).hom.toAlgebra
  obtain ⟨H, _instR, _instH, hft, hfl, hcocomm, iso, e, hept, hemul, henat⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_hopfAlgebra_algEquiv_globalSections_of_isAffineHom
      LN (fun t x y => hc t x y)
  haveI := hcocomm
  haveI : ConnectedSpace (PrimeSpectrum H) := by
    refine conn_of_iso (N := N) H (N.isoSpec ≪≫ ?_)
    exact Scheme.Spec.mapIso (iso.toRingEquiv.toCommRingCatIso).op
  have hsm := locally_smooth fN h H algN rfl iso
  obtain ⟨hfree, hfin, hrk⟩ :=
    HopfAlgebra.free_and_finite_and_finrank_groupLike_le_of_locally_isStandardSmoothOfRelativeDimension κ H h hsm
  have hex : ∀ b, ∃ ψ : H →ₐc[κ] H, ∀ (T : Type) [CommRing T] [Algebra κ T] (φ : WithConv (H →ₐ[κ] T)),
      (e T (.toConv (φ.ofConv.comp (ψ : H →ₐ[κ] H)))).1 = (e T φ).1 ≫ (α b).1 := fun b => by
    obtain ⟨ψ, -, h2, -⟩ := RelativeGroupLaw.exists_bialgHom_of_schemeHomOver_of_forall_mul LN LN (α b)
      (fun t x y => hα b t x y) H H iso iso e e hept hept hemul hemul
    exact ⟨ψ, h2⟩
  choose ψ hψ using hex
  let idc : WithConv (H →ₐ[κ] H) := .toConv (AlgHom.id κ H)
  have inj : ∀ a b : H →ₐ[κ] H, (e H (.toConv a)).1 = (e H (.toConv b)).1 → a = b := fun a b hab =>
    WithConv.toConv_injective ((e H).injective (Subtype.ext hab))
  have hψ1 : ∀ x, ψ 1 x = x := fun x => by
    have := inj ((AlgHom.id κ H).comp (ψ 1 : H →ₐ[κ] H)) (AlgHom.id κ H)
      ((hψ 1 H idc).trans (by rw [h1]; exact Category.comp_id _))
    exact DFunLike.congr_fun this x
  have hψm : ∀ b b' x, ψ (b * b') x = ψ b' (ψ b x) := fun b b' x => by
    have := inj ((AlgHom.id κ H).comp (ψ (b * b') : H →ₐ[κ] H))
      (((AlgHom.id κ H).comp (ψ b' : H →ₐ[κ] H)).comp (ψ b : H →ₐ[κ] H)) (by
      refine (hψ (b * b') H idc).trans ?_
      refine Eq.trans ?_ (hψ b H (.toConv ((AlgHom.id κ H).comp (ψ b' : H →ₐ[κ] H)))).symm
      have h2 : (e H (.toConv ((AlgHom.id κ H).comp (ψ b' : H →ₐ[κ] H)))).1 = (e H idc).1 ≫ (α b').1 := hψ b' H idc
      rw [hmul, h2, Category.assoc])
    exact DFunLike.congr_fun this x
  have hψa : ∀ b b' g, IsGroupLikeElem κ g → ψ (b + b') g = ψ b g * ψ b' g := fun b b' g hg => by
    let φ₁ : WithConv (H →ₐ[κ] H) := .toConv ((AlgHom.id κ H).comp (ψ b : H →ₐ[κ] H))
    let φ₂ : WithConv (H →ₐ[κ] H) := .toConv ((AlgHom.id κ H).comp (ψ b' : H →ₐ[κ] H))
    have e1 : e H (.toConv ((AlgHom.id κ H).comp (ψ (b + b') : H →ₐ[κ] H))) = e H (φ₁ * φ₂) := by
      apply Subtype.ext
      refine (hψ (b + b') H idc).trans ?_
      rw [hemul, hadd]
      have := LN.mul_natural fN _ (e H idc).1 (e H idc).2 (α b) (α b')
      have a1 : GoodReductionJacobian.schemeHomOverComp (e H idc).1 (e H idc).2 (α b) = e H φ₁ :=
        Subtype.ext (hψ b H idc).symm
      have a2 : GoodReductionJacobian.schemeHomOverComp (e H idc).1 (e H idc).2 (α b') = e H φ₂ :=
        Subtype.ext (hψ b' H idc).symm
      rw [a1, a2] at this
      exact congrArg Subtype.val this
    have e2 := (e H).injective e1
    have := convMul_gl φ₁ φ₂ hg
    rw [← e2] at this
    exact this
  have hG : ∀ x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap κ κ))) fN,
      LN.IsTorsionPoint _ m x → x = LN.one _ := by
    intro x hx
    by_contra hne
    set φ := (e κ).symm x with hφ
    have hex : e κ φ = x := by simp [hφ]
    have hφm : φ ^ m = 1 := by
      apply (e κ).injective
      rw [equiv_pow LN _ (e κ) (hemul κ), equiv_one LN _ (e κ) (hemul κ), hex]
      exact (LN.isTorsionPoint_def _ _ _).1 hx
    have : ∃ g : H, IsGroupLikeElem κ g ∧ φ g ≠ 1 := by
      by_contra hcon
      push Not at hcon
      apply hne
      rw [← hex, HopfAlgebra.withConv_algHom_eq_one_of_pow_eq_one_of_forall_isGroupLikeElem κ H φ m hm hφm hcon]
      exact equiv_one LN _ (e κ) (hemul κ)
    obtain ⟨g, hg, hg1⟩ := this
    have hg' : (⟨g, hg⟩ : GroupLike κ H) ≠ 1 := fun h => hg1 (by
      have : g = 1 := congrArg GroupLike.val h
      rw [this, map_one])
    have := hopf_rank ψ hψ1 hψm hψa ⟨g, hg⟩ hg'
    omega
  have ht : ∀ {t : Sp κ ⟶ Sp κ}, t = 𝟙 (Sp κ) → (∀ x : SchemeHomOver t fN, LN.IsTorsionPoint _ m x → x = LN.one _) →
      ∀ x : SchemeHomOver (𝟙 (Sp κ)) fN, LN.IsTorsionPoint _ m x → x = LN.one _ := fun h H => by
    subst h; exact H
  exact ht (specMap_self κ) hG x hx
end UnitaryShimuraModels.SpecialisationDegrees
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
noncomputable section
namespace UnitaryShimuraModels.SpecialisationDegrees
open RelativeGroupLaw
section
variable {k : Type} [Field k] {G : SmallScheme₄} {f : G ⟶ Sp k}
def IsHomI (L : RelativeGroupLaw k f) {N : SmallScheme₄} (i : N ⟶ G) (LN : RelativeGroupLaw k (i ≫ f)) : Prop :=
  ∀ {T : SmallScheme₄} (t : T ⟶ Sp k) (x y : SchemeHomOver t (i ≫ f)),
    NeronModelInfra.schemeHomOverComp (LN.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
      L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
        (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
theorem eq_of_incl {N : SmallScheme₄} (i : N ⟶ G) [Mono i] {T : SmallScheme₄}
    {t : T ⟶ Sp k} {x y : SchemeHomOver t (i ≫ f)}
    (hxy : NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
      NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)) : x = y := by
  have hval := congrArg Subtype.val hxy
  simp only [NeronModelInfra.schemeHomOverComp_coe] at hval
  exact Subtype.ext ((cancel_mono i).1 hval)
theorem isComm_of_hom (L : RelativeGroupLaw k f) (hc : L.IsCommutative)
    {N : SmallScheme₄} (i : N ⟶ G) [Mono i] (LN : RelativeGroupLaw k (i ≫ f))
    (hi : IsHomI L i LN) : LN.IsCommutative := by
  intro T t x y
  apply eq_of_incl i
  rw [hi t x y, hi t y x, hc t]
theorem conj_eq (L : RelativeGroupLaw k f) (hc : L.IsCommutative)
    {N : SmallScheme₄} (i : N ⟶ G) {T : SmallScheme₄} (t : T ⟶ Sp k)
    (x : SchemeHomOver t f) (n : SchemeHomOver t (i ≫ f)) :
    ∃ n' : SchemeHomOver t (i ≫ f),
      NeronModelInfra.schemeHomOverComp n' (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
        L.mul t (L.mul t x (NeronModelInfra.schemeHomOverComp n (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)))
          (L.inv t x) :=
  ⟨n, by rw [hc t x, L.mul_assoc, L.mul_inv_cancel, L.mul_one]⟩
theorem geomConn {N : SmallScheme₄} {fN : N ⟶ Sp k} [LocallyOfFiniteType fN] [QuasiCompact fN] [ConnectedSpace N]
    (LN : RelativeGroupLaw k fN) : GeometricallyConnected fN := by
  obtain ⟨G₀, i₀, L₀, hopen, _, _, _, hgc, hrange, _⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_isOpenImmersion_geometricallyConnected_range_eq_connectedComponent
      k LN
  have hsurj : Surjective i₀ := ⟨by
    rw [← Set.range_eq_univ, hrange]
    exact PreconnectedSpace.connectedComponent_eq_univ _⟩
  have : IsIso i₀ := (isIso_iff_isOpenImmersion_and_surjective i₀).mpr ⟨hopen, hsurj⟩
  exact (MorphismProperty.cancel_left_of_respectsIso @GeometricallyConnected i₀ fN).mp hgc
def HasAffineClosedSubgroup (L : RelativeGroupLaw k f) (h : ℕ) : Prop :=
  ∃ (N : SmallScheme₄) (i : N ⟶ G) (LN : RelativeGroupLaw k (i ≫ f)),
    IsClosedImmersion i ∧ IsAffine N ∧ ConnectedSpace N ∧ SmoothOfRelativeDimension h (i ≫ f) ∧
      IsHomI L i LN
end
theorem chevalley_structure (k : Type) [Field k] [IsAlgClosed k] {G : SmallScheme₄} (f : G ⟶ Sp k)
    [IsSeparated f] [QuasiCompact f] [ConnectedSpace G]
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative)
    (g : ℕ) [SmoothOfRelativeDimension g f] (hG : ¬ IsProper f) :
    ∃ (N : SmallScheme₄) (i : N ⟶ G) (LN : RelativeGroupLaw k (i ≫ f)) (h : ℕ)
      (A : SmallScheme₄) (fA : A ⟶ Sp k) (LA : RelativeGroupLaw k fA) (a : ℕ) (q : SchemeHomOver f fA),
      IsClosedImmersion i ∧ IsAffine N ∧ ConnectedSpace N ∧ SmoothOfRelativeDimension h (i ≫ f) ∧
      LN.IsCommutative ∧ IsHomI L i LN ∧
      AbelianSchemePropertyBundle k fA ∧ SmoothOfRelativeDimension a fA ∧ LA.IsCommutative ∧
      (∀ {T : SmallScheme₄} (t : T ⟶ Sp k) (x y : SchemeHomOver t f),
        NeronModelInfra.schemeHomOverComp (L.mul t x y) q =
          LA.mul t (NeronModelInfra.schemeHomOverComp x q) (NeronModelInfra.schemeHomOverComp y q)) ∧
      Surjective q.1 ∧ Flat q.1 ∧ QuasiCompact q.1 ∧
      (∀ {T : SmallScheme₄} (t : T ⟶ Sp k) (x : SchemeHomOver t f),
        NeronModelInfra.schemeHomOverComp x q = LA.one t ↔
          ∃ y : SchemeHomOver t (i ≫ f),
            NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) = x) ∧
      g = h + a ∧ 1 ≤ h := by
  classical
  have hbound : ∀ h, HasAffineClosedSubgroup L h → h ≤ g := by
    rintro h ⟨N, i, LN, hci, hNa, hNc, hNs, hhom⟩
    obtain ⟨Q, fQ, LQ, q, -, -, -, hle, -⟩ :=
      GoodReductionJacobian.RelativeGroupLaw.exists_quotient_smoothOfRelativeDimension_sub_of_isClosedImmersion_of_isAlgClosed
        k f L g i LN h hhom (conj_eq L hc i)
    exact hle
  obtain ⟨h₁, hh₁, hh₁0⟩ : ∃ h, HasAffineClosedSubgroup L h ∧ h ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hG
    refine GoodReductionJacobian.RelativeGroupLaw.isProper_of_forall_isAffine_isClosedImmersion_eq_zero k f L hc g ?_
    intro N i LN h hci hNa hNc hNs hhom
    exact hcon h ⟨N, i, LN, hci, hNa, hNc, hNs, hhom⟩
  set h₀ := Nat.findGreatest (fun h => HasAffineClosedSubgroup L h) g with hh₀def
  have hmem : HasAffineClosedSubgroup L h₀ := Nat.findGreatest_spec (hbound h₁ hh₁) hh₁
  have hmax : ∀ h, HasAffineClosedSubgroup L h → h ≤ h₀ := fun h hh => Nat.le_findGreatest (hbound h hh) hh
  have h₀pos : 1 ≤ h₀ := by
    have := hmax h₁ hh₁
    omega
  have h₀le : h₀ ≤ g := hbound h₀ hmem
  obtain ⟨N, i, LN, hci, hNa, hNc, hNs, hhom⟩ := hmem
  obtain ⟨Q, fQ, LQ, q, hsep, hqc, hQs, -, hqs, hsurj, hqhom, hQcomm, hker⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_quotient_smoothOfRelativeDimension_sub_of_isClosedImmersion_of_isAlgClosed
      k f L g i LN h₀ hhom (conj_eq L hc i)
  have hqqc : QuasiCompact q.1 := by
    have : QuasiCompact (q.1 ≫ fQ) := by rw [q.2]; infer_instance
    exact QuasiCompact.of_comp q.1 fQ
  have hNsm : Smooth (i ≫ f) := SmoothOfRelativeDimension.smooth h₀ (i ≫ f)
  have hNgc : GeometricallyConnected (i ≫ f) := geomConn LN
  have hQcore : ∀ (M : SmallScheme₄) (j : M ⟶ Q) (LM : RelativeGroupLaw k (j ≫ fQ)) (m : ℕ),
      IsClosedImmersion j → IsAffine M → ConnectedSpace M → SmoothOfRelativeDimension m (j ≫ fQ) →
      (∀ {T : SmallScheme₄} (t : T ⟶ Sp k) (x y : SchemeHomOver t (j ≫ fQ)),
        NeronModelInfra.schemeHomOverComp (LM.mul t x y) (⟨j, rfl⟩ : SchemeHomOver (j ≫ fQ) fQ) =
          LQ.mul t (NeronModelInfra.schemeHomOverComp x (⟨j, rfl⟩ : SchemeHomOver (j ≫ fQ) fQ))
            (NeronModelInfra.schemeHomOverComp y (⟨j, rfl⟩ : SchemeHomOver (j ≫ fQ) fQ))) →
      m = 0 := by
    intro M j LM m hcj hMa hMc hMs hjhom
    obtain ⟨P, ι, LP, hcι, hPa, hPc, hPs, hιhom, -⟩ :=
      GoodReductionJacobian.RelativeGroupLaw.exists_isAffine_isClosedImmersion_of_isAffine_of_comp_eq_one_iff
        k f L i fQ LQ q h₀ hqhom hker j LM m hjhom
    have hle := hmax (h₀ + m) ⟨P, ι, LP, hcι, hPa, hPc, hPs, hιhom⟩
    omega
  have hQconn : ConnectedSpace Q := by
    have hr : Set.range q.1.base = Set.univ := Set.range_eq_univ.mpr q.1.surjective
    exact connectedSpace_iff_univ.mpr (hr ▸ isConnected_range q.1.continuous)
  have hproper : IsProper fQ :=
    GoodReductionJacobian.RelativeGroupLaw.isProper_of_forall_isAffine_isClosedImmersion_eq_zero
      k fQ LQ (hQcomm hc) (g - h₀) hQcore
  have hbundle : AbelianSchemePropertyBundle k fQ :=
    { smooth := SmoothOfRelativeDimension.smooth (g - h₀) fQ
      proper := hproper
      connectedFibres := fun s => by
        have huniv : fQ.base ⁻¹' {s} = Set.univ :=
          Set.eq_univ_of_forall fun _ => Subsingleton.elim (α := PrimeSpectrum k) _ _
        rw [huniv]
        exact isConnected_univ
      hasGroupLaw := ⟨LQ⟩ }
  have hqsm : Smooth q.1 := SmoothOfRelativeDimension.smooth h₀ q.1
  exact ⟨N, i, LN, h₀, Q, fQ, LQ, g - h₀, q, hci, hNa, hNc, hNs,
    isComm_of_hom L hc i LN hhom, hhom, hbundle, hQs, hQcomm hc, hqhom, hsurj, inferInstance, hqqc, hker,
    by omega, h₀pos⟩
end UnitaryShimuraModels.SpecialisationDegrees
end
end
section
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryShimuraModels.SpecialisationDegrees

theorem norm_congr {Z : Type} [CommRing Z] [Module.Free ℤ Z] [Module.Finite ℤ Z] (z y : Z) (n : ℕ) :
    (n : ℤ) ∣ Algebra.norm ℤ (z + n * y) - Algebra.norm ℤ z := by
  let b := Module.Free.chooseBasis ℤ Z
  rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, Algebra.norm_eq_matrix_det b, Algebra.norm_eq_matrix_det b]
  have h := (Int.castRingHom (ZMod n)).map_det (Algebra.leftMulMatrix b z)
  have h2 := (Int.castRingHom (ZMod n)).map_det (Algebra.leftMulMatrix b (z + n * y))
  have e : (Int.castRingHom (ZMod n)).mapMatrix (Algebra.leftMulMatrix b (z + n * y)) =
      (Int.castRingHom (ZMod n)).mapMatrix (Algebra.leftMulMatrix b z) := by
    rw [← nsmul_eq_mul, map_add, map_nsmul]
    ext i j
    simp [Matrix.add_apply]
    rw [← nsmul_eq_mul, Matrix.smul_apply]
    simp
  simp only [eq_intCast] at h h2
  rw [h, h2, e]

theorem prime_to {Z : Type} [CommRing Z] [IsDomain Z] [Module.Free ℤ Z] {p : ℕ} (hp : p.Prime) {c' y : Z}
    (hc : c' = 1 + p * y) : ∀ (M : ℕ) (w : Z), 0 < M → w * c' = M →
      ∃ (w' : Z) (M' : ℕ), 0 < M' ∧ ¬ p ∣ M' ∧ w' * c' = M' := by
  have hp0 : (p : Z) ≠ 0 := by
    have : (p : ℤ) • (1 : Z) ≠ 0 := smul_ne_zero (by exact_mod_cast hp.ne_zero) one_ne_zero
    simpa using this
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    intro w hM h
    by_cases hd : p ∣ M
    · obtain ⟨M', rfl⟩ := hd
      have hM' : 0 < M' := Nat.pos_of_mul_pos_left hM |> fun _ => by
        rcases Nat.eq_zero_or_pos M' with h0 | h0
        · simp [h0] at hM
        · exact h0
      have e : w = p * (M' - w * y) := by
        have : w + p * (w * y) = p * M' := by
          rw [hc] at h; push_cast at h; linear_combination h
        linear_combination this
      have e2 : (M' - w * y) * c' = M' := by
        apply mul_left_cancel₀ hp0
        rw [← mul_assoc, ← e, h]; push_cast; ring
      exact ih M' (by nlinarith [hp.two_le]) _ hM' e2
    · exact ⟨w, M, hM, hd, h⟩

theorem exists_c' {κ : Type} [Field κ] {Z : Type} [CommRing Z] [IsDomain Z] [Module.Free ℤ Z] [Module.Finite ℤ Z]
    {c : Z} (hc : c ≠ 0) {l : ℕ} (hl : l.Prime) (hlκ : (l : κ) ≠ 0) (s : ℕ) :
    ∃ (c' w : Z) (M : ℕ) (A B : ℤ), c' = A * c + (l : Z) ^ s * B ∧ 0 < M ∧ (M : κ) ≠ 0 ∧ w * c' = M ∧
      ((l ^ s : ℕ) : ℤ) ∣ Algebra.norm ℤ c' - Algebra.norm ℤ c := by
  rcases CharP.exists κ with ⟨p, hpc⟩
  rcases CharP.char_is_prime_or_zero κ p with hp | rfl
  · have hpl : p ≠ l := fun h => hlκ (by rw [← h]; exact CharP.cast_eq_zero κ p)
    have hco : IsCoprime ((l ^ s : ℕ) : ℤ) (p : ℤ) :=
      Nat.isCoprime_iff_coprime.2 (Nat.Coprime.pow_left _ ((Nat.coprime_primes hl hp).2 hpl.symm))
    obtain ⟨a, b, hab⟩ := hco
    have hab' : (a : Z) * ((l : Z) ^ s) + b * p = 1 := by
      have := congrArg (Int.cast : ℤ → Z) hab
      push_cast at this; exact this
    set c' : Z := b * p * c + (l : Z) ^ s * a with hc'
    have e1 : c' = 1 + p * (b * (c - 1)) := by
      rw [hc']; linear_combination (1 : Z) * hab'
    have e2 : c' = c + ((l ^ s : ℕ) : Z) * (a * (1 - c)) := by
      rw [hc']; push_cast; linear_combination c * hab'
    have hn := norm_congr (1 : Z) (b * (c - 1)) p
    rw [← e1, map_one] at hn
    have hc0 : c' ≠ 0 := by
      intro h0
      rw [h0, Algebra.norm_zero] at hn
      have h1 : (p : ℤ) ∣ 1 := by simpa using (dvd_neg.2 hn)
      have h2 : p ∣ 1 := by exact_mod_cast h1
      exact hp.one_lt.ne' (Nat.dvd_one.1 h2)
    obtain ⟨w, M, hM, h⟩ := exists_mul_eq_nat hc0
    obtain ⟨w', M', hM', hd, h'⟩ := prime_to hp e1 M w hM (by rw [mul_comm]; exact h)
    refine ⟨c', w', M', b * p, a, by rw [hc']; push_cast; ring, hM', ?_, h', ?_⟩
    · rwa [Ne, CharP.cast_eq_zero_iff κ p]
    · have := norm_congr c (a * (1 - c)) (l ^ s)
      rwa [← e2] at this
  · haveI : CharZero κ := CharP.charP_to_charZero κ
    obtain ⟨w, M, hM, h⟩ := exists_mul_eq_nat hc
    exact ⟨c, w, M, 1, 0, by simp, hM, Nat.cast_ne_zero.2 hM.ne', by rw [mul_comm]; exact h, by simp⟩

theorem val_eq {l : ℕ} (hl : l.Prime) {N N' : ℤ} (hN : N ≠ 0) {s : ℕ} (hs : padicValNat l N.natAbs < s)
    (h : ((l ^ s : ℕ) : ℤ) ∣ N' - N) : N' ≠ 0 ∧ padicValNat l N'.natAbs = padicValNat l N.natAbs := by
  haveI := Fact.mk hl
  set v := padicValNat l N.natAbs with hv
  have hn : N.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hN
  have h1 : l ^ v ∣ N.natAbs := (padicValNat_dvd_iff_le hn).2 le_rfl
  have h2 : ¬ l ^ (v + 1) ∣ N.natAbs := fun h => by
    have := (padicValNat_dvd_iff_le hn).1 h; omega
  have d1 : ((l ^ (v + 1) : ℕ) : ℤ) ∣ N' - N :=
    dvd_trans (by exact_mod_cast pow_dvd_pow l hs) h
  have d0 : ((l ^ v : ℕ) : ℤ) ∣ N' - N := dvd_trans (by exact_mod_cast pow_dvd_pow l (Nat.le_succ v)) d1
  have h1' : ((l ^ v : ℕ) : ℤ) ∣ N := Int.natCast_dvd.2 h1
  have h2' : ¬ ((l ^ (v + 1) : ℕ) : ℤ) ∣ N := fun h => h2 (Int.natCast_dvd.1 h)
  have g1 : ((l ^ v : ℕ) : ℤ) ∣ N' := by simpa using dvd_add d0 h1'
  have g2 : ¬ ((l ^ (v + 1) : ℕ) : ℤ) ∣ N' := fun h => h2' (by simpa using dvd_sub h d1)
  have hN' : N' ≠ 0 := fun h0 => g2 (by simp [h0])
  refine ⟨hN', ?_⟩
  have hn' : N'.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hN'
  have a1 : v ≤ padicValNat l N'.natAbs := (padicValNat_dvd_iff_le hn').1 (Int.natCast_dvd.1 g1)
  have a2 : ¬ v + 1 ≤ padicValNat l N'.natAbs := fun h =>
    g2 (Int.natCast_dvd.2 ((padicValNat_dvd_iff_le hn').2 h))
  omega

theorem final_count {l C δ n d g a v : ℕ} (hl : l.Prime) (hd : 0 < d) (hC : C ^ d = (l ^ v) ^ (2 * g))
    (hdvd : C ∣ δ) (hδ : δ ^ d = n ^ (2 * a)) (hn : n ≠ 0) (hv : padicValNat l n = v) (ha : a < g)
    (hC2 : 1 < C) : False := by
  haveI := Fact.mk hl
  rcases Nat.eq_zero_or_pos v with h0 | h0
  · rw [h0] at hC
    simp only [pow_zero, one_pow] at hC
    have := Nat.one_lt_pow hd.ne' hC2
    omega
  · have h1 : l ^ (v * (2 * g)) ∣ n ^ (2 * a) := by
      rw [pow_mul, ← hC, ← hδ]; exact pow_dvd_pow_of_dvd hdvd d
    have h2 := (padicValNat_dvd_iff_le (pow_ne_zero _ hn)).1 h1
    rw [padicValNat.pow, hv] at h2
    have : v * (2 * g) ≤ v * (2 * a) := by linarith [mul_comm v (2 * a)]
    have := Nat.le_of_mul_le_mul_left this h0
    omega
end UnitaryShimuraModels.SpecialisationDegrees
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
noncomputable section
namespace UnitaryShimuraModels
def AffTriv : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (N : SmallScheme₄) [IsAffine N] [ConnectedSpace N]
  (fN : N ⟶ Sp κ) (LN : RelativeGroupLaw κ fN), LN.IsCommutative → ∀ (h : ℕ) [SmoothOfRelativeDimension h fN]
  (A : SmallScheme₄) (fA : A ⟶ Sp κ) (LA : RelativeGroupLaw κ fA), LA.IsCommutative → ∀ (a : ℕ)
  [SmoothOfRelativeDimension a fA], AbelianSchemePropertyBundle κ fA →
  ∀ ψ : SchemeHomOver fN fA,
  (∀ {T : SmallScheme₄} (t : T ⟶ Sp κ) (x y : SchemeHomOver t fN),
    NeronModelInfra.schemeHomOverComp (LN.mul t x y) ψ =
      LA.mul t (NeronModelInfra.schemeHomOverComp x ψ) (NeronModelInfra.schemeHomOverComp y ψ)) →
  ψ = LA.one fN
namespace SpecialisationDegrees
open RelativeGroupLaw
section
variable {B T S U W : SmallScheme₄} {t : T ⟶ B} {s : S ⟶ B} {u : U ⟶ B} {w : W ⟶ B}
theorem schemeHomOverComp_assoc₂ (x : SchemeHomOver t s) (y : SchemeHomOver s u) (z : SchemeHomOver u w) :
    NeronModelInfra.schemeHomOverComp (NeronModelInfra.schemeHomOverComp x y) z = NeronModelInfra.schemeHomOverComp x (NeronModelInfra.schemeHomOverComp y z) := Subtype.ext (Category.assoc _ _ _)
end
variable {κ O : Type} [Field κ] [Ring O] {G N A : SmallScheme₄} {f : G ⟶ Sp κ} {L : RelativeGroupLaw κ f}
theorem groupLaw_mul_naturality {T S : SmallScheme₄} {t : T ⟶ Sp κ} {s : S ⟶ Sp κ} (x : SchemeHomOver s t) (u v : SchemeHomOver t f) :
    NeronModelInfra.schemeHomOverComp x (L.mul t u v) = L.mul s (NeronModelInfra.schemeHomOverComp x u) (NeronModelInfra.schemeHomOverComp x v) := L.mul_natural t s x.1 x.2 u v
theorem groupLaw_one_naturality {T S : SmallScheme₄} {t : T ⟶ Sp κ} {s : S ⟶ Sp κ} (x : SchemeHomOver s t) :
    NeronModelInfra.schemeHomOverComp x (L.one t) = L.one s := L.one_natural t s x.1 x.2
theorem idem {T : SmallScheme₄} {t : T ⟶ Sp κ} {z : SchemeHomOver t f} (h : L.mul t z z = z) : z = L.one t := by
  calc z = L.mul t (L.one t) z := (L.one_mul t z).symm
    _ = L.mul t (L.mul t (L.inv t z) z) z := by rw [L.inv_mul_cancel]
    _ = L.mul t (L.inv t z) (L.mul t z z) := L.mul_assoc t _ _ _
    _ = L.one t := by rw [h, L.inv_mul_cancel]
variable {act : O → SchemeHomOver f f}
  (hhom : ∀ (b : O) {T : SmallScheme₄} (t : T ⟶ Sp κ) (x y : SchemeHomOver t f),
    NeronModelInfra.schemeHomOverComp (L.mul t x y) (act b) = L.mul t (NeronModelInfra.schemeHomOverComp x (act b)) (NeronModelInfra.schemeHomOverComp y (act b)))
  (hone : (act 1).1 = 𝟙 G) (hmul : ∀ b b', (act (b * b')).1 = (act b').1 ≫ (act b).1)
  (hadd : ∀ b b', act (b + b') = L.mul f (act b) (act b'))
  {i : N ⟶ G} [Mono i] {LN : RelativeGroupLaw κ (i ≫ f)} (hi : IsHomI L i LN)
  {fA : A ⟶ Sp κ} {LA : RelativeGroupLaw κ fA} {q : SchemeHomOver f fA}
  (hq : ∀ {T : SmallScheme₄} (t : T ⟶ Sp κ) (x y : SchemeHomOver t f),
    NeronModelInfra.schemeHomOverComp (L.mul t x y) q = LA.mul t (NeronModelInfra.schemeHomOverComp x q) (NeronModelInfra.schemeHomOverComp y q))
  (hker : ∀ {T : SmallScheme₄} (t : T ⟶ Sp κ) (x : SchemeHomOver t f),
    NeronModelInfra.schemeHomOverComp x q = LA.one t ↔ ∃ y : SchemeHomOver t (i ≫ f), NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) = x)
include hhom hi hq in
theorem psi_hom (b : O) {T : SmallScheme₄} (t : T ⟶ Sp κ) (x y : SchemeHomOver t (i ≫ f)) :
    NeronModelInfra.schemeHomOverComp (LN.mul t x y) (NeronModelInfra.schemeHomOverComp (NeronModelInfra.schemeHomOverComp (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) (act b)) q) =
      LA.mul t (NeronModelInfra.schemeHomOverComp x (NeronModelInfra.schemeHomOverComp (NeronModelInfra.schemeHomOverComp (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) (act b)) q))
        (NeronModelInfra.schemeHomOverComp y (NeronModelInfra.schemeHomOverComp (NeronModelInfra.schemeHomOverComp (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) (act b)) q)) := by
  rw [← schemeHomOverComp_assoc₂, ← schemeHomOverComp_assoc₂, ← schemeHomOverComp_assoc₂, ← schemeHomOverComp_assoc₂, ← schemeHomOverComp_assoc₂, ← schemeHomOverComp_assoc₂, hi t x y, hhom b t, hq]
include hhom hone hmul hadd hi hker in
theorem exists_lift_action_to_subgroup (htriv : ∀ b, NeronModelInfra.schemeHomOverComp (NeronModelInfra.schemeHomOverComp (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) (act b)) q = LA.one (i ≫ f)) :
    ∃ α : O → SchemeHomOver (i ≫ f) (i ≫ f),
      (∀ b, (α b).1 ≫ i = i ≫ (act b).1) ∧
      (∀ (b : O) {T : SmallScheme₄} (t : T ⟶ Sp κ) (x y : SchemeHomOver t (i ≫ f)),
        NeronModelInfra.schemeHomOverComp (LN.mul t x y) (α b) = LN.mul t (NeronModelInfra.schemeHomOverComp x (α b)) (NeronModelInfra.schemeHomOverComp y (α b))) ∧
      (α 1).1 = 𝟙 N ∧ (∀ b b', (α (b * b')).1 = (α b').1 ≫ (α b).1) ∧
      ∀ b b', α (b + b') = LN.mul (i ≫ f) (α b) (α b') := by
  have hex : ∀ b, ∃ y : SchemeHomOver (i ≫ f) (i ≫ f), NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
      NeronModelInfra.schemeHomOverComp (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) (act b) := fun b => (hker _ _).1 (htriv b)
  choose α hα using hex
  have hα' : ∀ b, (α b).1 ≫ i = i ≫ (act b).1 := fun b => congrArg Subtype.val (hα b)
  have key : ∀ (b : O) {T : SmallScheme₄} {t : T ⟶ Sp κ} (x : SchemeHomOver t (i ≫ f)),
      NeronModelInfra.schemeHomOverComp (NeronModelInfra.schemeHomOverComp x (α b)) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
        NeronModelInfra.schemeHomOverComp (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)) (act b) := fun b T t x => by
    rw [schemeHomOverComp_assoc₂, hα, schemeHomOverComp_assoc₂]
  refine ⟨α, hα', fun b T t x y => ?_, ?_, fun b b' => ?_, fun b b' => ?_⟩
  · apply eq_of_incl i
    rw [key, hi t, hhom, hi t, key, key]
  · rw [← cancel_mono i, hα', hone]; simp
  · rw [← cancel_mono i, hα', hmul, Category.assoc, hα', ← Category.assoc (α b').1, hα', Category.assoc]
  · apply eq_of_incl i
    rw [hα, hadd, groupLaw_mul_naturality, hi (i ≫ f), hα, hα]
include hhom hone hmul hadd hq hker in
theorem exists_descend_action_to_quotient [Flat q.1] [Surjective q.1] [QuasiCompact q.1]
    (htriv : ∀ b, NeronModelInfra.schemeHomOverComp (NeronModelInfra.schemeHomOverComp (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) (act b)) q = LA.one (i ≫ f)) :
    ∃ β : O → SchemeHomOver fA fA,
      (∀ b, q.1 ≫ (β b).1 = (act b).1 ≫ q.1) ∧
      (∀ (b : O) {T : SmallScheme₄} (t : T ⟶ Sp κ) (x y : SchemeHomOver t fA),
        NeronModelInfra.schemeHomOverComp (LA.mul t x y) (β b) = LA.mul t (NeronModelInfra.schemeHomOverComp x (β b)) (NeronModelInfra.schemeHomOverComp y (β b))) ∧
      (β 1).1 = 𝟙 A ∧ (∀ b b', (β (b * b')).1 = (β b').1 ≫ (β b).1) ∧
      ∀ b b', β (b + b') = LA.mul fA (β b) (β b') := by
  have hex := fun b : O => RelativeGroupLaw.existsUnique_comp_eq_of_forall_ker_of_flat_of_surjective
    L LA LA q.1 q.2 (fun t P Q => hq t P Q) (NeronModelInfra.schemeHomOverComp (act b) q).1 (NeronModelInfra.schemeHomOverComp (act b) q).2
    (fun t P Q => by
      have : NeronModelInfra.schemeHomOverComp (L.mul t P Q) (NeronModelInfra.schemeHomOverComp (act b) q) = LA.mul t (NeronModelInfra.schemeHomOverComp P (NeronModelInfra.schemeHomOverComp (act b) q)) (NeronModelInfra.schemeHomOverComp Q (NeronModelInfra.schemeHomOverComp (act b) q)) := by
        rw [← schemeHomOverComp_assoc₂, hhom, hq, schemeHomOverComp_assoc₂, schemeHomOverComp_assoc₂]
      exact this)
    (fun t P hP => by
      obtain ⟨y, hy⟩ := (hker t P).1 hP
      have : NeronModelInfra.schemeHomOverComp P (NeronModelInfra.schemeHomOverComp (act b) q) = LA.one t := by
        rw [← hy, schemeHomOverComp_assoc₂, ← schemeHomOverComp_assoc₂ (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f), htriv, groupLaw_one_naturality]
      exact this)
  choose h h1 h2 h3 using hex
  choose hh hm using h2
  have h1' : ∀ b, q.1 ≫ h b = (act b).1 ≫ q.1 := h1
  refine ⟨fun b => ⟨h b, hh b⟩, h1, fun b T t x y => hm b t x y, ?_, fun b b' => ?_, fun b b' => ?_⟩
  · exact (h3 1 (𝟙 A) (by
      rw [Category.comp_id]; change _ = (act 1).1 ≫ q.1; rw [hone, Category.id_comp])).symm
  · refine (h3 (b * b') _ ?_).symm
    change q.1 ≫ h b' ≫ h b = ((act (b * b')).1 ≫ q.1)
    rw [hmul, ← Category.assoc, h1', Category.assoc, h1', Category.assoc]
  · refine Subtype.ext ((h3 (b + b') _ ?_).symm)
    have e1 : ∀ c, NeronModelInfra.schemeHomOverComp q (⟨h c, hh c⟩ : SchemeHomOver fA fA) = NeronModelInfra.schemeHomOverComp (act c) q := fun c => Subtype.ext (h1 c)
    have : NeronModelInfra.schemeHomOverComp q (LA.mul fA ⟨h b, hh b⟩ ⟨h b', hh b'⟩) = NeronModelInfra.schemeHomOverComp (act (b + b')) q := by
      rw [groupLaw_mul_naturality, e1, e1, hadd, hq]
    exact congrArg Subtype.val this
end SpecialisationDegrees
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
noncomputable section
namespace UnitaryShimuraModels
open AbS RelativeGroupLaw SpecialisationDegrees
namespace SpecialisationDegrees
variable {k : Type} [Field k] [NumberField k] (D : Dat k)

theorem center_finite : Module.Finite ℤ D.Z :=
  Module.Finite.of_injective ((Subring.center D.O).subtype.toAddMonoidHom.toIntLinearMap) Subtype.val_injective

theorem center_free : Module.Free ℤ D.Z := by
  haveI := center_finite D
  haveI : Module.IsTorsionFree ℤ D.Z :=
    Function.Injective.moduleIsTorsionFree (fun z : D.Z => (z : D.O)) Subtype.val_injective (fun r x => by simp)
  exact Module.free_of_finite_type_torsion_free'

def abelianSchemeOfGroupLaw {κ : Type} [Field κ] {A : SmallScheme₄} {fA : A ⟶ Sp κ} {LA : RelativeGroupLaw κ fA} {a : ℕ}
    (hAc : LA.IsCommutative) (hAb : AbelianSchemePropertyBundle κ fA) [SmoothOfRelativeDimension a fA] : AbS κ a where
  A := A
  f := fA
  L := LA
  comm := hAc
  bundle := hAb
  dim s := SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_eq _ _ s (hAb.connectedFibres s).nonempty

theorem exists_ring {κ O : Type} [Field κ] [Ring O] {a : ℕ} {Y : AbS κ a} (β : O → SchemeHomOver Y.f Y.f)
    (hom : ∀ (b : O) {T : SmallScheme₄} (t : T ⟶ Sp κ) (x y : SchemeHomOver t Y.f),
      NeronModelInfra.schemeHomOverComp (Y.L.mul t x y) (β b) = Y.L.mul t (NeronModelInfra.schemeHomOverComp x (β b)) (NeronModelInfra.schemeHomOverComp y (β b)))
    (h1 : (β 1).1 = 𝟙 Y.A) (hm : ∀ b b', (β (b * b')).1 = (β b').1 ≫ (β b).1)
    (ha : ∀ b b', β (b + b') = Y.L.mul Y.f (β b) (β b')) :
    ∃ ι : O →+* End Y, ∀ b, (End.h (ι b)).1 = β b := by
  let F : O → End Y := fun b => ⟨β b, fun t x y => hom b t x y⟩
  refine ⟨RingHom.mk' ⟨⟨F, Hom.ext' h1⟩, fun b b' => Hom.ext' (hm b b')⟩ (fun b b' => Subtype.ext (ha b b')),
    fun b => rfl⟩

theorem exists_nonzero {M O : Type} [AddCommGroup M] [Ring O] [Module O M] (c : O)
    (x : M) (hx : x ≠ 0) {n : ℕ} (hn : c ^ n • x = 0) : ∃ m : ℕ, c ^ m • x ≠ 0 ∧ c • c ^ m • x = 0 := by
  classical
  have hex : ∃ n, c ^ n • x = 0 := ⟨n, hn⟩
  have h0 : Nat.find hex ≠ 0 := fun h => by
    have := Nat.find_spec hex
    rw [h, pow_zero, one_smul] at this
    exact hx this
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
  refine ⟨m, Nat.find_min hex (by omega), ?_⟩
  have := Nat.find_spec hex
  rw [hm, pow_succ'] at this
  rwa [smul_smul]
end SpecialisationDegrees

theorem specialProper_of_affTriv (hAT : AffTriv) : SpecialProper := by
  intro k _ _ D dv κ _ _ G f _ _ _ _ L act ρ hcomm hl hcount hhom0 hone hmulact haddact hρinj hρadd hρlin
  by_contra hG
  obtain ⟨N, i, LN, h, A, fA, LA, a, q, hci, hNa, hNc, hNs, hNcomm, hi, hAb, hAs, hAc, hq, hqsurj, hqf, hqqc, hker,
    hg, hh⟩ := chevalley_structure κ f L hcomm D.g hG
  have hhom : ∀ (b : D.O) {T : SmallScheme₄} (t : T ⟶ Sp κ) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) (act b) = L.mul t (NeronModelInfra.schemeHomOverComp x (act b)) (NeronModelInfra.schemeHomOverComp y (act b)) :=
    fun b T t x y => Subtype.ext (hhom0 b t x y)
  have htriv : ∀ b, NeronModelInfra.schemeHomOverComp (NeronModelInfra.schemeHomOverComp (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) (act b)) q = LA.one (i ≫ f) := fun b =>
    hAT κ N (i ≫ f) LN hNcomm h A fA LA hAc a hAb _ (fun t x y => psi_hom hhom hi hq b t x y)
  obtain ⟨α, hαi, hαh, hα1, hαm, hαa⟩ := exists_lift_action_to_subgroup hhom hone hmulact haddact hi hker htriv
  obtain ⟨β, hβq, hβh, hβ1, hβm, hβa⟩ := exists_descend_action_to_quotient hhom hone hmulact haddact hq hker htriv
  have hgpos := D.g_pos
  have hrk := D.rk
  have hnt := fun (m : ℕ) (hm : (m : κ) ≠ 0) => no_tors (O := D.O) (i ≫ f) LN hNcomm h α hαh hα1 hαm hαa
    (by omega) m hm
  haveI := center_finite D
  haveI := center_free D
  let Y : AbS κ a := abelianSchemeOfGroupLaw hAc hAb
  obtain ⟨ιO, hιO⟩ := exists_ring (Y := Y) β hβh hβ1 hβm hβa
  let ιZ : D.Z →+* End Y := ιO.comp (Subring.subtype _)
  set cO : D.O := (dv.c : D.O) with hcO
  have hl0 : ∀ n : ℕ, ((dv.l ^ n : ℕ) : κ) ≠ 0 := fun n => by push_cast; exact pow_ne_zero _ hl
  have hd : 0 < Module.finrank ℤ D.Z := Module.finrank_pos
  have hcard0 : Nat.card {x : T1 D dv.l dv.c // cO • x = 0} ≠ 0 := by
    intro h0
    rw [h0, zero_pow hd.ne'] at hcount
    exact (pow_ne_zero _ (pow_ne_zero _ dv.prime.ne_zero)) hcount.symm
  haveI hfin : Finite {x : T1 D dv.l dv.c // cO • x = 0} := Nat.finite_of_card_ne_zero hcard0
  have hn : ∀ x : {x : T1 D dv.l dv.c // cO • x = 0}, ∃ n : ℕ, dv.l ^ n • (x.1 : T1 D dv.l dv.c) = 0 := fun x => by
    obtain ⟨n, h1, -⟩ := x.1.2
    exact ⟨n, Subtype.ext h1⟩
  choose nn hnn using hn
  obtain ⟨s₀, hs₀⟩ := (Set.finite_range nn).bddAbove
  set vv := padicValNat dv.l (Algebra.norm ℤ dv.c).natAbs with hvv
  set s := s₀ + vv + 1 with hs
  have hks : ∀ x : T1 D dv.l dv.c, cO • x = 0 → dv.l ^ s • x = 0 := fun x hx => by
    have h1 : nn ⟨x, hx⟩ ≤ s := by
      have := hs₀ (Set.mem_range_self (⟨x, hx⟩ : {x : T1 D dv.l dv.c // cO • x = 0})); omega
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le h1
    rw [hr, add_comm, pow_add, mul_smul, show dv.l ^ nn ⟨x, hx⟩ • x = 0 from hnn ⟨x, hx⟩, smul_zero]
  obtain ⟨c', w, M, A', B, hc', hM, hMκ, hw, hnorm⟩ := exists_c' (κ := κ) dv.c_ne dv.prime hl s
  have hN : Algebra.norm ℤ dv.c ≠ 0 := Algebra.norm_ne_zero_iff.2 dv.c_ne
  obtain ⟨hN'0, hv⟩ := val_eq dv.prime hN (s := s) (by omega) hnorm
  have hc'x : ∀ x : T1 D dv.l dv.c, cO • x = 0 → (c' : D.O) • x = 0 := fun x hx => by
    have hcast : (c' : D.O) = (A' : D.O) * cO + (B : D.O) * ((dv.l ^ s : ℕ) : D.O) := by
      rw [hc']; push_cast; rw [Int.cast_comm (B : ℤ)]
    rw [hcast, add_smul, mul_smul, mul_smul, hx, smul_zero, zero_add, Nat.cast_smul_eq_nsmul, hks x hx, smul_zero]
  let i' : SchemeHomOver (i ≫ f) f := ⟨i, rfl⟩
  have hρ0 : ρ 0 = L.one _ := idem (by rw [← hρadd, add_zero])
  have hρn : ∀ (n : ℕ) (x : T1 D dv.l dv.c), ρ (n • x) = L.nsmul _ n (ρ x) := fun n x => by
    induction n with
    | zero => rw [zero_smul, hρ0]; rfl
    | succ n ih => rw [succ_nsmul, hρadd, ih]; rfl
  have hone_i : NeronModelInfra.schemeHomOverComp (LN.one (𝟙 (Sp κ))) i' = L.one _ := idem (by
    rw [← hi, LN.one_mul])
  have hinc : ∀ (n : ℕ) (y : SchemeHomOver (𝟙 (Sp κ)) (i ≫ f)), NeronModelInfra.schemeHomOverComp (LN.nsmul _ n y) i' = L.nsmul _ n (NeronModelInfra.schemeHomOverComp y i') :=
    fun n y => by
    induction n with
    | zero => exact hone_i
    | succ n ih => rw [LN.nsmul_succ, hi, ih, L.nsmul_succ]
  let θ₀ : T1 D dv.l dv.c →+ Y.Pt (𝟙 (Sp κ)) := AddMonoidHom.mk' (fun x => NeronModelInfra.schemeHomOverComp (ρ x) q) (fun x y => by
    change NeronModelInfra.schemeHomOverComp (ρ (x + y)) q = LA.mul _ (NeronModelInfra.schemeHomOverComp (ρ x) q) (NeronModelInfra.schemeHomOverComp (ρ y) q)
    rw [hρadd, hq])
  have hθinj : ∀ x : T1 D dv.l dv.c, (∃ n : ℕ, dv.l ^ n • x = 0) → θ₀ x = 0 → x = 0 := by
    rintro x ⟨n, hn⟩ h0
    obtain ⟨y, hy⟩ := (hker _ (ρ x)).1 h0
    have t1 : LN.IsTorsionPoint _ (dv.l ^ n) y := by
      rw [LN.isTorsionPoint_def]
      apply eq_of_incl i
      refine (hinc _ y).trans ?_
      rw [hy, ← hρn, hn, hρ0]
      exact hone_i.symm
    have y1 := hnt (dv.l ^ n) (hl0 n) y t1
    apply hρinj
    rw [hρ0, ← hy, y1]
    exact hone_i
  let b' := ιZ c'
  have hγ : ιZ w * b' = (M : End Y) := by rw [← map_mul, hw, map_natCast]
  obtain ⟨hfinK, hcardK⟩ := card_ker Y hMκ hγ
  let Kc : AddSubgroup (Y.Pt (𝟙 (Sp κ))) := (Hom.app (End.h b') (𝟙 _)).ker
  let Tc : AddSubgroup (T1 D dv.l dv.c) :=
    { carrier := {x | cO • x = 0}
      zero_mem' := smul_zero _
      add_mem' := fun {a b} ha hb => by
        change cO • (a + b) = 0
        rw [smul_add, show cO • a = 0 from ha, show cO • b = 0 from hb, add_zero]
      neg_mem' := fun {a} ha => by
        change cO • (-a) = 0
        rw [smul_neg, show cO • a = 0 from ha, neg_zero] }
  have hθmem : ∀ x : Tc, θ₀ x.1 ∈ Kc := fun x => by
    have e1 : NeronModelInfra.schemeHomOverComp (NeronModelInfra.schemeHomOverComp (ρ x.1) q) (β c') = NeronModelInfra.schemeHomOverComp (ρ ((c' : D.O) • x.1)) q := by
      have e2 : NeronModelInfra.schemeHomOverComp q (β c') = NeronModelInfra.schemeHomOverComp (act c') q := Subtype.ext (hβq c')
      have e3 : ρ ((c' : D.O) • x.1) = NeronModelInfra.schemeHomOverComp (ρ x.1) (act c') := Subtype.ext (hρlin _ _)
      rw [schemeHomOverComp_assoc₂, e2, ← schemeHomOverComp_assoc₂, e3]
    rw [hc'x x.1 x.2] at e1
    have e4 : NeronModelInfra.schemeHomOverComp (ρ 0) q = θ₀ 0 := rfl
    rw [e4, map_zero] at e1
    have e5 : (End.h b').1 = β c' := hιO _
    change Hom.app (End.h b') (𝟙 _) (θ₀ x.1) = 0
    refine Eq.trans ?_ e1
    apply Subtype.ext
    change _ ≫ (End.h b').1.1 = _
    rw [e5]
    rfl
  let θ : Tc →+ Kc := (θ₀.comp Tc.subtype).codRestrict Kc hθmem
  have inj : Function.Injective θ := (injective_iff_map_eq_zero θ).2 fun x hx => by
    have h0 : θ₀ x.1 = 0 := congrArg Subtype.val hx
    exact Subtype.ext (hθinj x.1 ⟨nn ⟨x.1, x.2⟩, hnn ⟨x.1, x.2⟩⟩ h0)
  have dvd := AddSubgroup.card_dvd_of_injective θ inj
  have cK : Nat.card Kc = Y.L.endDegree (End.h b').1 := hcardK
  have cT : Nat.card Tc = Nat.card {x : T1 D dv.l dv.c // cO • x = 0} := rfl
  rw [cK, cT] at dvd
  have hDeg := degCen_holds D.Z κ a Y ιZ c'
  have hC2 : 1 < Nat.card {x : T1 D dv.l dv.c // cO • x = 0} := by
    obtain ⟨x, hxT, hx0⟩ := (Submodule.ne_bot_iff _).1 dv.ne
    have hxT' := hxT
    obtain ⟨n, -, hn⟩ := hxT'
    obtain ⟨m, hm1, hm2⟩ := exists_nonzero cO x hx0 hn
    have hmem : cO ^ m • x ∈ T1 D dv.l dv.c := (T1 D dv.l dv.c).smul_mem _ hxT
    rw [Finite.one_lt_card_iff_nontrivial]
    refine ⟨⟨⟨⟨_, hmem⟩, Subtype.ext hm2⟩, ⟨0, smul_zero _⟩, fun h => hm1 ?_⟩⟩
    exact congrArg (fun z : {x : T1 D dv.l dv.c // cO • x = 0} => ((z.1 : T1 D dv.l dv.c) : D.V ⧸ D.Λ)) h
  exact final_count dv.prime hd hcount dvd hDeg (Int.natAbs_ne_zero.2 hN'0) hv (by omega) hC2
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian WithConv
noncomputable section
namespace UnitaryShimuraModels
open RelativeGroupLaw SpecialisationDegrees HopfAlgebraTranslation
namespace SpecialisationDegrees

theorem const_fin {κ : Type} [Field κ] [IsAlgClosed κ] {N F : SmallScheme₄} [IsIntegral N] (fN : N ⟶ Sp κ) (fF : F ⟶ Sp κ)
    [IsFinite fF] (ψ : N ⟶ F) (hψ : ψ ≫ fF = fN) (e : Sp κ ⟶ N) (he : e ≫ fN = 𝟙 _) : ψ = fN ≫ e ≫ ψ := by
  haveI : IsAffine F := isAffine_of_isAffineHom fF
  apply ext_of_isAffine
  apply CommRingCat.hom_ext
  ext c
  let iso := Scheme.ΓSpecIso (CommRingCat.of κ)
  letI algN : Algebra κ Γ(N, ⊤) := (iso.inv ≫ fN.appTop).hom.toAlgebra
  have hfin : (fF.appTop).hom.Finite := IsFinite.finite_app fF ⊤ (isAffineOpen_top _)
  obtain ⟨p, hp, hp0⟩ := hfin.to_isIntegral c
  set b : Γ(N, ⊤) := ψ.appTop.hom c with hb
  have e1 : ∀ z, ψ.appTop.hom (fF.appTop.hom z) = fN.appTop.hom z := fun z => by
    have := Scheme.Hom.comp_appTop ψ fF
    rw [hψ] at this
    rw [this]; rfl
  have hbi : IsIntegral κ b := by
    refine ⟨p.map iso.hom.hom, hp.map _, ?_⟩
    have h2 := congrArg ψ.appTop.hom hp0
    rw [map_zero, Polynomial.hom_eval₂] at h2
    rw [Polynomial.eval₂_map]
    refine Eq.trans ?_ h2
    congr 1
    ext z
    change fN.appTop.hom (iso.inv.hom (iso.hom.hom z)) = ψ.appTop.hom (fF.appTop.hom z)
    rw [e1]
    congr 1
    exact iso.hom_inv_id_apply z
  have hirr := minpoly.irreducible hbi
  have hdeg := IsAlgClosed.degree_eq_one_of_irreducible κ hirr
  obtain ⟨r, hr⟩ := minpoly.mem_range_of_degree_eq_one κ b hdeg
  have hr' : fN.appTop.hom (iso.inv.hom r) = b := hr
  have e2 : ∀ z, e.appTop.hom (fN.appTop.hom z) = z := fun z => by
    have := Scheme.Hom.comp_appTop e fN
    rw [he] at this
    have h3 := congrArg (fun t => t.hom z) this
    simpa using h3.symm
  change b = (fN ≫ e ≫ ψ).appTop.hom c
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
  change b = fN.appTop.hom (e.appTop.hom b)
  rw [← hr', e2]
end SpecialisationDegrees

theorem affTriv_holds : AffTriv := by
  intro κ _ _ N _ _ fN LN hc h _ A fA LA hAc a _ hA ψ hψ
  haveI : Smooth fN := SmoothOfRelativeDimension.smooth h fN
  haveI : LocallyOfFiniteType fN := inferInstance
  haveI : IsIntegral N := isIntegral_of_smooth_of_preconnectedSpace fN
  haveI : IsSeparated fA := hA.proper.toIsSeparated
  letI algN : Algebra κ Γ(N, ⊤) := ((Scheme.ΓSpecIso (CommRingCat.of κ)).inv ≫ fN.appTop).hom.toAlgebra
  obtain ⟨H, _instR, _instH, hft, hfl, hcocomm, iso, e, hept, hemul, henat⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_hopfAlgebra_algEquiv_globalSections_of_isAffineHom
      LN (fun t x y => hc t x y)
  haveI := hcocomm
  haveI := hft
  haveI : ConnectedSpace (PrimeSpectrum H) := by
    refine conn_of_iso (N := N) H (N.isoSpec ≪≫ ?_)
    exact Scheme.Spec.mapIso (iso.toRingEquiv.toCommRingCatIso).op
  have hsm := locally_smooth fN h H algN rfl iso
  obtain ⟨hfree, hfin, -⟩ :=
    HopfAlgebra.free_and_finite_and_finrank_groupLike_le_of_locally_isStandardSmoothOfRelativeDimension κ H h hsm
  haveI := hfree
  haveI := hfin
  haveI : IsReduced H := isReduced_of_injective iso.toRingEquiv.toRingHom iso.injective
  set t₀ : Sp κ ⟶ Sp κ := Spec.map (CommRingCat.ofHom (algebraMap κ κ)) with ht₀
  have hone : ∀ {T : SmallScheme₄} (t : T ⟶ Sp κ), NeronModelInfra.schemeHomOverComp (LN.one t) ψ = LA.one t := fun t => idem (by
    rw [← hψ, LN.one_mul])
  have hnsm : ∀ {T : SmallScheme₄} (t : T ⟶ Sp κ) (n : ℕ) (x : SchemeHomOver t fN),
      NeronModelInfra.schemeHomOverComp (LN.nsmul t n x) ψ = LA.nsmul t n (NeronModelInfra.schemeHomOverComp x ψ) := fun t n x => by
    induction n with
    | zero => exact hone t
    | succ n ih => rw [LN.nsmul_succ, hψ, ih, LA.nsmul_succ]
  have he1 : e κ 1 = LN.one t₀ := equiv_one LN _ (e κ) (hemul κ)
  let K : Subgroup (HopfAlgebraTranslation.Pt κ H) :=
    { carrier := {φ | NeronModelInfra.schemeHomOverComp (e κ φ) ψ = LA.one t₀}
      mul_mem' := fun {a b} ha hb => by
        change NeronModelInfra.schemeHomOverComp (e κ (a * b)) ψ = _
        rw [hemul, hψ, show NeronModelInfra.schemeHomOverComp (e κ a) ψ = _ from ha, show NeronModelInfra.schemeHomOverComp (e κ b) ψ = _ from hb, LA.one_mul]
      one_mem' := by
        change NeronModelInfra.schemeHomOverComp (e κ 1) ψ = _
        rw [he1, hone]
      inv_mem' := fun {a} ha => by
        change NeronModelInfra.schemeHomOverComp (e κ a⁻¹) ψ = _
        have h1 : NeronModelInfra.schemeHomOverComp (e κ (a * a⁻¹)) ψ = LA.one t₀ := by rw [_root_.mul_inv_cancel, he1, hone]
        rw [hemul, hψ, show NeronModelInfra.schemeHomOverComp (e κ a) ψ = _ from ha, LA.one_mul] at h1
        exact h1 }
  have curve : ∀ (B : Type) [CommRing B] [Algebra κ B] (lam : H →ₐ[κ] B) (b : Sp κ ⟶ A),
      (e B (toConv lam)).1 ≫ ψ.1 = Spec.map (CommRingCat.ofHom (algebraMap κ B)) ≫ b →
      ∀ σ₀ σ₁ : B →ₐ[κ] κ, toConv (σ₀.comp lam) = 1 → toConv (σ₁.comp lam) ∈ K := by
    intro B _ _ lam b hb σ₀ σ₁ h0
    have hσ : ∀ σ : B →ₐ[κ] κ, (e κ (toConv (σ.comp lam))).1 ≫ ψ.1 = t₀ ≫ b := fun σ => by
      have h1 := henat B κ σ (toConv lam)
      have h2 : (e κ (toConv (σ.comp lam))).1 = _ := h1
      rw [h2, Category.assoc, hb, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 3
      exact σ.comp_algebraMap
    apply Subtype.ext
    have h3 := hσ σ₀
    rw [h0] at h3
    have h4 : (e κ 1).1 ≫ ψ.1 = (LA.one t₀).1 := by
      rw [he1]; exact congrArg Subtype.val (hone t₀)
    exact (hσ σ₁).trans (h3.symm.trans h4)
  have hL : ∀ (lam : H →ₐ[κ] LaurentPolynomial κ) (c : κˣ), toConv ((evL 1).comp lam) = 1 →
      toConv ((evL c).comp lam) ∈ K := fun lam c h0 => by
    have hφ : ((e (LaurentPolynomial κ) (toConv lam)).1 ≫ ψ.1) ≫ fA =
        Spec.map (CommRingCat.ofHom (algebraMap κ (LaurentPolynomial κ))) := by
      rw [Category.assoc, ψ.2]; exact (e _ _).2
    obtain ⟨b, -, hb⟩ := hA.exists_eq_comp_of_hom_spec_laurentPolynomial _ hφ
    exact curve _ lam b hb _ _ h0
  have ext_pt : ∀ Φ : SchemeHomOver fN fA, (∀ x : SchemeHomOver t₀ fN, NeronModelInfra.schemeHomOverComp x Φ = LA.one t₀) → Φ = LA.one fN := by
    intro Φ hΦ
    have ht : t₀ = 𝟙 (Sp κ) := specMap_self κ
    apply SchemeHomOver.ext_of_forall_point_of_isReduced_of_isAlgClosed κ
    intro x
    let x' : SchemeHomOver t₀ fN := ⟨x.1, x.2.trans ht.symm⟩
    have h1 := congrArg Subtype.val (hΦ x')
    have h2 := congrArg Subtype.val (groupLaw_one_naturality (L := LA) x')
    exact h1.trans h2.symm
  rcases CharP.exists κ with ⟨p, hpc⟩
  rcases CharP.char_is_prime_or_zero κ p with hp | rfl
  · obtain ⟨s, hs⟩ := HopfAlgebraTranslation.pow_mem (κ := κ) (H := H) hp K hL
    set n := p ^ s with hn
    have hF : LA.nsmul fN n ψ = LA.one fN := by
      apply ext_pt
      intro x
      have h1 := hs ((e κ).symm x)
      have h2 : NeronModelInfra.schemeHomOverComp (e κ (((e κ).symm x) ^ n)) ψ = LA.one t₀ := h1
      rw [equiv_pow LN _ (e κ) (hemul κ), Equiv.apply_symm_apply, hnsm] at h2
      exact (LA.nsmul_natural fN t₀ x.1 x.2 n ψ).trans h2
    obtain ⟨hfinK, -⟩ := RelativeGroupLaw.isFinite_flat_schemeKerStr_and_schemeNsmul_of_abelianSchemePropertyBundle
      LA hAc hA a n (pow_ne_zero _ hp.ne_zero)
    have hcond : ψ.1 ≫ LA.schemeNsmul n = fN ≫ (LA.one (𝟙 (Sp κ))).1 := by
      rw [← RelativeGroupLaw.coe_nsmul_eq_comp_schemeNsmul, hF]
      exact (congrArg Subtype.val (groupLaw_one_naturality (L := LA) (⟨fN, Category.comp_id _⟩ : SchemeHomOver fN (𝟙 (Sp κ))))).symm
    let ψ' : N ⟶ LA.schemeKer n := pullback.lift ψ.1 fN hcond
    have hc' := const_fin fN (LA.schemeKerStr n) ψ' (pullback.lift_snd _ _ _) (LN.one (𝟙 (Sp κ))).1
      (LN.one (𝟙 (Sp κ))).2
    have h3 := congrArg (· ≫ pullback.fst (LA.schemeNsmul n) (LA.one (𝟙 (Sp κ))).1) hc'
    simp only [ψ', Category.assoc, pullback.lift_fst] at h3
    have h4 : (LN.one (𝟙 (Sp κ))).1 ≫ ψ.1 = (LA.one (𝟙 (Sp κ))).1 := congrArg Subtype.val (hone _)
    rw [h4] at h3
    apply Subtype.ext
    exact h3.trans (congrArg Subtype.val (groupLaw_one_naturality (L := LA) (⟨fN, Category.comp_id _⟩ : SchemeHomOver fN (𝟙 (Sp κ)))))
  · haveI : CharZero κ := CharP.charP_to_charZero κ
    have hA' : ∀ (lam : H →ₐ[κ] Polynomial κ) (c : κ), toConv ((Polynomial.aeval (0 : κ)).comp lam) = 1 →
        toConv ((Polynomial.aeval c).comp lam) ∈ K := fun lam c h0 => by
      have hφ : ((e (Polynomial κ) (toConv lam)).1 ≫ ψ.1) ≫ fA =
          Spec.map (CommRingCat.ofHom (algebraMap κ (Polynomial κ))) := by
        rw [Category.assoc, ψ.2]; exact (e _ _).2
      obtain ⟨b, -, hb⟩ := hA.exists_eq_comp_of_hom_spec_polynomial _ hφ
      exact curve _ lam b hb _ _ h0
    apply ext_pt
    intro x
    have h1 := HopfAlgebraTranslation.all_mem (κ := κ) (H := H) K hL hA' ((e κ).symm x)
    have h2 : NeronModelInfra.schemeHomOverComp (e κ ((e κ).symm x)) ψ = LA.one t₀ := h1
    rwa [Equiv.apply_symm_apply] at h2

theorem specialProper_holds : SpecialProper := specialProper_of_affTriv affTriv_holds
end UnitaryShimuraModels
end
end
