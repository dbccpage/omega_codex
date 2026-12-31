import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeCorrespondences.PositiveMultiplierIsogeny
import Gln.Functoriality.SmallRank.Schemes.SmoothOverDedekind.RegularStalks
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.HeckeMaps
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.AdmissibleGeometricPoints
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Smooth.StalkNormal
import Gln.Functoriality.SmallRank.Schemes.GeometricFibreCompactification.SpreadingOut
import Gln.Functoriality.SmallRank.Schemes.SmoothOverDedekind.SmoothnessSpreading
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.KottwitzConditionDescent
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryCorrespondences.InvariantDerivations
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.PreimageOrder
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Isogenies
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.HodgeBundleFrames
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.HodgeBundle
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryHeckeMaps.IsogenyPoints
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.HasseMatrixBaseChange
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryHeckeMaps.Composition
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.ThetaCocycle
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryHeckeMaps.ValuativeExtension
import Gln.Functoriality.SmallRank.Schemes.ProjectiveSpace.ProjectiveLineGluing
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.GoodReductionIsogeny
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryHeckeMaps.ForgetfulMap
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.HasseInvariantIsogeny
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.ObjectExtension
import Gln.Functoriality.SmallRank.Schemes.GeometricFibreCompactification.QuasiAffineCharts
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField Polynomial
open scoped TensorProduct nonZeroDivisors
noncomputable section
namespace MiddleDegreeVanishing.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
def FiniteBirationalIsIso : Prop := ∀ (R K : Type) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  (X XK Z : SmallScheme₄) (f : X ⟶ Sp R) (fK : XK ⟶ Sp K) (j : XK ⟶ X) (q : Z ⟶ X) (s : XK ⟶ Z),
  IsPullback j fK f (spm (algebraMap R K)) → Smooth f → IsFinite q → Flat (q ≫ f) →
  IsPullback s fK (q ≫ f) (spm (algebraMap R K)) → s ≫ q = j → IsIso q
namespace FiniteBirationalGraphMap
theorem core {R A B : Type} [CommRing R] [IsDomain R] [CommRing A] [CommRing B] [Algebra R A] [Algebra A B] [Algebra R B]
    [IsScalarTower R A B] [Module.Finite A B] (tA : ∀ r : R, r ≠ 0 → ∀ a : A, r • a = 0 → a = 0)
    (tB : ∀ r : R, r ≠ 0 → ∀ b : B, r • b = 0 → b = 0) (h1 : Function.Injective (algebraMap A B))
    (h2 : ∀ b : B, ∃ (r : R) (a : A), r ≠ 0 ∧ r • b = algebraMap A B a)
    (hm : ∀ (m : Ideal A) [m.IsMaximal], IsDomain (Localization.AtPrime m) ∧
      IsIntegrallyClosed (Localization.AtPrime m)) : Function.Bijective (algebraMap A B) := by
  refine ⟨h1, fun b => ?_⟩
  obtain ⟨r, a, hr, hb⟩ := h2 b
  set s : A := algebraMap R A r with hs
  have hsb : algebraMap A B s * b = algebraMap A B a := by
    rw [← hb, Algebra.smul_def, hs, ← IsScalarTower.algebraMap_apply]
  obtain ⟨p, hp, hpb⟩ := Algebra.IsIntegral.isIntegral (R := A) b
  have hroot : eval₂ (RingHom.id A) a (scaleRoots p s) = 0 := by
    apply h1
    have h3 := scaleRoots_eval₂_mul (p := p) (algebraMap A B) b s
    rw [hpb, mul_zero, hsb] at h3
    rw [map_zero, ← h3, hom_eval₂]
    simp
  let J : Ideal A :=
    { carrier := {x | ∃ y, x * a = s * y}
      add_mem' := fun {x x'} ⟨y, hy⟩ ⟨y', hy'⟩ => ⟨y + y', by rw [add_mul, hy, hy', mul_add]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := fun c x ⟨y, hy⟩ => ⟨c * y, by
        rw [smul_eq_mul, mul_assoc, hy, mul_left_comm]⟩ }
  have hJ : J = ⊤ := by
    by_contra hne
    obtain ⟨m, hmax, hJm⟩ := Ideal.exists_le_maximal J hne
    obtain ⟨hd, hi⟩ := hm m
    let L := Localization.AtPrime m
    let F := FractionRing L
    let f : L →+* F := algebraMap L F
    let g : A →+* L := algebraMap A L
    have hf : Function.Injective f := IsFractionRing.injective L F
    have hs0 : g s ≠ 0 := fun h => by
      obtain ⟨c, hc⟩ := (IsLocalization.map_eq_zero_iff m.primeCompl L s).1 h
      have : (c : A) = 0 := tA r hr _ (by
        rw [Algebra.smul_def, ← hs, mul_comm]; exact hc)
      exact c.2 (this ▸ m.zero_mem)
    have hfs : f (g s) ≠ 0 := fun h => hs0 (hf (by rw [h, map_zero]))
    let x : F := f (g a) / f (g s)
    have hx : f (g s) * x = f (g a) := mul_div_cancel₀ _ hfs
    have hxr : eval₂ f x (p.map g) = 0 := by
      have h3 := scaleRoots_eval₂_mul (p := p.map g) f x (g s)
      rw [hx] at h3
      have h4 : eval₂ f (f (g a)) (scaleRoots (p.map g) (g s)) = 0 := by
        rw [← map_scaleRoots p s g (by rw [hp.leadingCoeff, map_one]; exact one_ne_zero), eval₂_map]
        have := hom_eval₂ (scaleRoots p s) (RingHom.id A) (f.comp g) a
        rw [hroot, map_zero, RingHom.comp_id] at this
        exact this.symm
      rw [h4] at h3
      exact (mul_eq_zero.1 h3.symm).resolve_left (pow_ne_zero _ hfs)
    have hxi : IsIntegral L x := ⟨p.map g, hp.map g, hxr⟩
    obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.1 hxi
    have hst : g s * t = g a := hf (by rw [map_mul, ht, hx])
    obtain ⟨y, u, rfl⟩ := IsLocalization.exists_mk'_eq m.primeCompl t
    have h5 : g (s * y) = g (a * u) := by
      rw [map_mul, map_mul, ← hst, mul_assoc, IsLocalization.mk'_spec]
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists m.primeCompl L).1 h5
    have hcu : (c * u : A) ∈ J := ⟨c * y, by
      have : (c : A) * (s * y) = c * (a * u) := hc
      linear_combination -this⟩
    exact (m.primeCompl.mul_mem c.2 u.2) (hJm hcu)
  obtain ⟨a', ha'⟩ : (1 : A) ∈ J := hJ ▸ Submodule.mem_top
  refine ⟨a', ?_⟩
  have : r • (algebraMap A B a' - b) = 0 := by
    rw [smul_sub, hb, Algebra.smul_def, IsScalarTower.algebraMap_apply R A B, ← hs, ← map_mul, ← one_mul a, ha']
    simp [hs]
  exact sub_eq_zero.1 (tB r hr _ this)
theorem spec_case {R K A B : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B] [Module.Finite A B] [Module.Flat R A]
    [Module.Flat R B] {W : SmallScheme₄} (j : W ⟶ Sp A) (fK : W ⟶ Sp K) (s : W ⟶ Sp B)
    (hj : IsPullback j fK (spm (algebraMap R A)) (spm (algebraMap R K)))
    (hs : IsPullback s fK (spm (algebraMap R B)) (spm (algebraMap R K))) (e : s ≫ spm (algebraMap A B) = j)
    (hm : ∀ (m : Ideal A) [m.IsMaximal], IsDomain (Localization.AtPrime m) ∧
      IsIntegrallyClosed (Localization.AtPrime m)) : Function.Bijective (algebraMap A B) := by
  have pA := isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct R K A).flip
  have pB := isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct R K B).flip
  let g : K ⊗[R] A →ₐ[K] K ⊗[R] B := Algebra.TensorProduct.map (AlgHom.id K K) (IsScalarTower.toAlgHom R A B)
  let ψ := Spec.map (CommRingCat.ofHom g.toRingHom)
  have hψ : ψ = (hs.isoIsPullback _ _ pB).inv ≫ (hj.isoIsPullback _ _ pA).hom := by
    apply pA.hom_ext
    · rw [Category.assoc, IsPullback.isoIsPullback_hom_fst, ← e, IsPullback.isoIsPullback_inv_fst_assoc, ← Spec.map_comp,
        ← Spec.map_comp]
      congr 1
    · rw [Category.assoc, IsPullback.isoIsPullback_hom_snd, IsPullback.isoIsPullback_inv_snd, ← Spec.map_comp]
      congr 1
      ext a
      simp [g]
  have hbij : Function.Bijective g := by
    have : IsIso ψ := by rw [hψ]; infer_instance
    exact isIso_SpecMap_iff.1 this
  let mA : A →ₗ[R] K ⊗[R] A := TensorProduct.mk R K A 1
  let mB : B →ₗ[R] K ⊗[R] B := TensorProduct.mk R K B 1
  have lA : IsLocalizedModule R⁰ mA :=
    (isLocalizedModule_iff_isBaseChange R⁰ K mA).2 (TensorProduct.isBaseChange R A K)
  have lB : IsLocalizedModule R⁰ mB :=
    (isLocalizedModule_iff_isBaseChange R⁰ K mB).2 (TensorProduct.isBaseChange R B K)
  have hg : ∀ a, g (mA a) = mB (algebraMap A B a) := fun a => by simp [g, mA, mB]
  have tA : ∀ r : R, r ≠ 0 → ∀ a : A, r • a = 0 → a = 0 := fun r hr a h => by
    simpa [hr] using h
  have tB : ∀ r : R, r ≠ 0 → ∀ b : B, r • b = 0 → b = 0 := fun r hr a h => by
    simpa [hr] using h
  refine core tA tB (fun a a' h => ?_) (fun b => ?_) hm
  · have h2 : mA a = mA a' := hbij.1 (by rw [hg, hg, h])
    obtain ⟨c, hc⟩ := (IsLocalizedModule.eq_iff_exists R⁰ mA).1 h2
    have h3 : (c : R) • (a - a') = 0 := by rw [smul_sub]; exact sub_eq_zero.2 hc
    exact sub_eq_zero.1 (tA c (nonZeroDivisors.ne_zero c.2) _ h3)
  · obtain ⟨y, hy⟩ := hbij.2 (mB b)
    obtain ⟨⟨a, r⟩, hr⟩ := IsLocalizedModule.surj R⁰ mA y
    have h2 : mB ((r : R) • b) = mB (algebraMap A B a) := by
      rw [← hg, ← hr, map_smul, ← hy]
      exact (map_smul (g.restrictScalars R) (r : R) y).symm
    obtain ⟨c, hc⟩ := (IsLocalizedModule.eq_iff_exists R⁰ mB).1 h2
    refine ⟨c * r, (c : R) • a, mul_ne_zero (nonZeroDivisors.ne_zero c.2) (nonZeroDivisors.ne_zero r.2), ?_⟩
    rw [mul_smul]
    exact hc.trans (map_smul (IsScalarTower.toAlgHom R A B) (c : R) a).symm
theorem aff_case {R K : Type} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    {X XK Z : SmallScheme₄} [IsAffine X] (f : X ⟶ Sp R) (fK : XK ⟶ Sp K) (j : XK ⟶ X) (q : Z ⟶ X) (s : XK ⟶ Z)
    (hj : IsPullback j fK f (spm (algebraMap R K))) [Smooth f] [IsFinite q] [Flat (q ≫ f)]
    (hs : IsPullback s fK (q ≫ f) (spm (algebraMap R K))) (e : s ≫ q = j) : IsIso q := by
  have : IsAffine Z := isAffine_of_isAffineHom q
  let ρ : R →+* Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom
  let φ : Γ(X, ⊤) →+* Γ(Z, ⊤) := q.appTop.hom
  let _ : Algebra R Γ(X, ⊤) := ρ.toAlgebra
  let _ : Algebra Γ(X, ⊤) Γ(Z, ⊤) := φ.toAlgebra
  let _ : Algebra R Γ(Z, ⊤) := (φ.comp ρ).toAlgebra
  have : IsScalarTower R Γ(X, ⊤) Γ(Z, ⊤) := .of_algebraMap_eq' rfl
  have hf : X.isoSpec.inv ≫ f = spm (algebraMap R Γ(X, ⊤)) := by
    have h := Scheme.isoSpec_inv_naturality f
    rw [← h, Scheme.isoSpec_Spec_inv]
    exact (Spec.map_comp _ _).symm
  have hq : Z.isoSpec.inv ≫ q = spm (algebraMap Γ(X, ⊤) Γ(Z, ⊤)) ≫ X.isoSpec.inv :=
    (Scheme.isoSpec_inv_naturality q).symm
  have hf' : Z.isoSpec.inv ≫ q ≫ f = spm (algebraMap R Γ(Z, ⊤)) := by
    rw [← Category.assoc, hq, Category.assoc, hf]
    exact (Spec.map_comp _ _).symm
  have : Module.Finite Γ(X, ⊤) Γ(Z, ⊤) := q.finite_appTop
  have : Module.Flat R Γ(X, ⊤) := by
    have : Flat (spm (algebraMap R Γ(X, ⊤))) := hf ▸ inferInstance
    exact Flat.SpecMap_iff.1 this
  have : Module.Flat R Γ(Z, ⊤) := by
    have : Flat (spm (algebraMap R Γ(Z, ⊤))) := hf' ▸ inferInstance
    exact Flat.SpecMap_iff.1 this
  have hj' : IsPullback (j ≫ X.isoSpec.hom) fK (spm (algebraMap R Γ(X, ⊤))) (spm (algebraMap R K)) :=
    hj.of_iso (Iso.refl _) X.isoSpec (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp [← hf]) (by simp)
  have hs' : IsPullback (s ≫ Z.isoSpec.hom) fK (spm (algebraMap R Γ(Z, ⊤))) (spm (algebraMap R K)) :=
    hs.of_iso (Iso.refl _) Z.isoSpec (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp [← hf']) (by simp)
  have e' : (s ≫ Z.isoSpec.hom) ≫ spm (algebraMap Γ(X, ⊤) Γ(Z, ⊤)) = j ≫ X.isoSpec.hom := by
    rw [← e, Category.assoc, Category.assoc, ← cancel_mono X.isoSpec.inv]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [← hq, Iso.hom_inv_id_assoc]
  have hb := spec_case (R := R) (K := K) _ fK _ hj' hs' e' fun m _ => by
    let y : PrimeSpectrum Γ(X, ⊤) := ⟨m, inferInstance⟩
    have hy : (isAffineOpen_top X).fromSpec y ∈ (⊤ : X.Opens) := trivial
    have hl := (isAffineOpen_top X).isLocalization_stalk' y hy
    let := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨(isAffineOpen_top X).fromSpec y, hy⟩ : (⊤ : X.Opens))
    have hl' : IsLocalization m.primeCompl (X.presheaf.stalk ((isAffineOpen_top X).fromSpec y)) := hl
    let ee := IsLocalization.algEquiv m.primeCompl (X.presheaf.stalk ((isAffineOpen_top X).fromSpec y))
      (Localization.AtPrime m)
    let e₀ := (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv
    have : IsDomain Γ(Sp R, ⊤) := e₀.toMulEquiv.isDomain
    have : IsIntegrallyClosed Γ(Sp R, ⊤) := IsIntegrallyClosed.of_equiv e₀.symm
    obtain ⟨h1, h2⟩ := Smooth.isDomain_and_isIntegrallyClosed_stalk f ((isAffineOpen_top X).fromSpec y)
    exact ⟨ee.symm.toRingEquiv.toMulEquiv.isDomain, IsIntegrallyClosed.of_equiv ee.toRingEquiv⟩
  have : IsIso (spm (algebraMap Γ(X, ⊤) Γ(Z, ⊤))) := isIso_SpecMap_iff.2 hb
  have h3 : q = Z.isoSpec.hom ≫ spm (algebraMap Γ(X, ⊤) Γ(Z, ⊤)) ≫ X.isoSpec.inv := by rw [← hq, Iso.hom_inv_id_assoc]
  rw [h3]
  infer_instance
end FiniteBirationalGraphMap
theorem finiteBirationalIsIso_holds₂ : FiniteBirationalIsIso := by
  intro R K _ _ _ _ _ X XK Z f fK j q s hj hsm hfin hfl hs e
  subst e
  refine (MorphismProperty.isomorphisms.iff q).1 (IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict fun x => ?_)
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) (by simp)
  refine ⟨U, hx, ?_⟩
  have : IsAffine U := hU
  have h2 := (isPullback_morphismRestrict s (q ⁻¹ᵁ U)).paste_vert hs
  have e1 : (q ⁻¹ᵁ U).ι ≫ q ≫ f = q ∣_ U ≫ U.ι ≫ f := by rw [morphismRestrict_ι_assoc]
  rw [e1] at h2
  have : Flat (q ∣_ U ≫ U.ι ≫ f) := e1 ▸ inferInstance
  exact FiniteBirationalGraphMap.aff_case (U.ι ≫ f) _ _ (q ∣_ U) _ ((isPullback_morphismRestrict (s ≫ q) U).paste_vert hj) h2
    (morphismRestrict_comp s q U).symm
namespace FiniteBirationalGraphMap
variable {k : Type} [Field k] [NumberField k] {D : Dat k}
theorem quasiProjective_structureMap {i : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R} (S : Sh i s₀) : IsFiniteOverQuasiProjective S.f := by
  obtain ⟨m, M, h, j, hh, hj, hq, e⟩ := S.qp
  have := S.cl
  exact ⟨m, M, S.c ≫ h, j, inferInstance, hj, hq, by rw [Category.assoc, e]⟩
theorem fin_f {i : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R} (S : Sh i s₀) :
    LocallyOfFiniteType S.f ∧ QuasiCompact S.f ∧ IsSeparated S.f :=
  ⟨(HeckeMaps.locallyOfFiniteType_and_isSeparated_of_qProj (quasiProjective_structureMap S)).1, ShimuraModelExistence.of_qproj _ (quasiProjective_structureMap S), (HeckeMaps.locallyOfFiniteType_and_isSeparated_of_qProj (quasiProjective_structureMap S)).2⟩
theorem graph_map (gc : GraphClosed) (cl : _root_.UnitaryShimuraModels.FlatClosureGenericFibre) (cp : FlatCorrValuativeProper) (hc : HeckeClosureQuasiFinite) {i i' : Lev D} {δ : D.G}
    {R : Type} [CommRing R] [IsDedekindDomain R] [CharZero R] {K : Type} [Field K] [Algebra R K] [IsFractionRing R K]
    {s₀ : 𝓞 k →+* R} {S : Sh i s₀} {S' : Sh i' s₀} {SK : Sh i ((algebraMap R K).comp s₀)}
    {S'K : Sh i' ((algebraMap R K).comp s₀)} {jM : SK.M ⟶ S.M} {j : SK.X ⟶ S.X} {jM' : S'K.M ⟶ S'.M} {j' : S'K.X ⟶ S'.X}
    {aK : S'K.X ⟶ SK.X} (hd : HeckeModelHypotheses₂ δ S S' SK S'K jM j jM' j' aK)
    (hMa : ∃ M : ℕ, 0 < M ∧ IsUnit (M : R) ∧ ∀ y ∈ D.Λ, M • δ • y ∈ D.Λ ∧ M • δ⁻¹ • y ∈ D.Λ) (hsm : Smooth S'.f) :
    ∃ a : S'.X ⟶ S.X, a ≫ S.f = S'.f ∧ j' ≫ a = aK ≫ j := by
  obtain ⟨-, -, -, -, -, -, ⟨hpb, -, -⟩, ⟨hpb', -, -⟩, ⟨ha1, -⟩, -⟩ := id hd
  obtain ⟨hl, hq, hs⟩ := fin_f S
  obtain ⟨hl', hq', hs'⟩ := fin_f S'
  obtain ⟨-, -, hsK'⟩ := fin_f SK
  have h₁ : j' ≫ S'.f = (aK ≫ j) ≫ S.f := by
    rw [hpb'.w, Category.assoc aK j S.f, hpb.w, ← Category.assoc aK, ha1]
  have h₂ : pullback.lift j' (aK ≫ j) h₁ ≫ pullback.fst S'.f S.f ≫ S'.f = S'K.f ≫ spm (algebraMap R K) := by
    rw [pullback.lift_fst_assoc, hpb'.w]
  have hg := gc R K S'.X S.X S'K.X SK.X S'.f S.f S'K.f SK.f j' j aK hpb' hpb hsK' ha1 h₁ h₂
  obtain ⟨Z, c, jZ, hcl, hjc, hZpb, hfl⟩ := (cl R K).1 (pullback S'.f S.f) S'K.X (pullback.fst S'.f S.f ≫ S'.f)
    S'K.f (pullback.lift j' (aK ≫ j) h₁) h₂ hg
  have e1 : jZ ≫ c ≫ pullback.fst S'.f S.f = j' := by rw [← Category.assoc, hjc, pullback.lift_fst]
  have e2 : jZ ≫ c ≫ pullback.snd S'.f S.f = aK ≫ j := by rw [← Category.assoc, hjc, pullback.lift_snd]
  obtain ⟨exists_place_above₆, hdvr⟩ := hc k D i i' δ R K s₀ S S' SK S'K jM j jM' j' aK Z c jZ hd hsm hMa hcl e1 e2 hZpb hfl
  have hw : (c ≫ pullback.snd S'.f S.f) ≫ S.f = (c ≫ pullback.fst S'.f S.f) ≫ S'.f := by
    simp only [Category.assoc, pullback.condition]
  have hsym : pullback.lift _ _ hw = c ≫ (pullbackSymmetry S'.f S.f).hom := by
    apply pullback.hom_ext <;> simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd,
      pullbackSymmetry_hom_comp_fst, pullbackSymmetry_hom_comp_snd]
  have hpr : IsProper (c ≫ pullback.fst S'.f S.f) := cp R S'.X S.X Z S'.f S.f _ _ hw (quasiProjective_structureMap S) hl
    (by rw [hsym]; infer_instance) (by simpa only [Category.assoc] using hfl)
    (fun T L _ _ _ _ _ _ _ x z s hx hs hz => by
      simpa only [Category.assoc] using hdvr T L x z s hx hs (by simpa only [Category.assoc] using hz))
  have : LocallyQuasiFinite (c ≫ pullback.fst S'.f S.f) := locallyQuasiFinite_iff_finite_preimage_singleton.2 exists_place_above₆
  have hI : IsIso (c ≫ pullback.fst S'.f S.f) := finiteBirationalIsIso_holds₂ R K S'.X S'K.X Z S'.f S'K.f j' _ jZ hpb' hsm
    (IsFinite.of_isProper_of_locallyQuasiFinite _) (by simpa only [Category.assoc] using hfl)
    (by simpa only [Category.assoc] using hZpb) e1
  have e3 : j' ≫ inv (c ≫ pullback.fst S'.f S.f) = jZ := by
    rw [← e1, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  refine ⟨inv (c ≫ pullback.fst S'.f S.f) ≫ c ≫ pullback.snd S'.f S.f, ?_, ?_⟩
  · simp only [Category.assoc, ← pullback.condition]
    rw [← Category.assoc c, IsIso.inv_hom_id_assoc]
  · rw [← Category.assoc, e3, e2]
end FiniteBirationalGraphMap
theorem heckeMapExtends_q (cp : FlatCorrValuativeProper) (hc : HeckeClosureQuasiFinite) : HeckeMapExtends := by
  intro k _ _ D i i' δ R _ _ _ K _ _ _ s₀ S S' SK S'K jM j jM' j' aK hd hMa _ hsm
  exact FiniteBirationalGraphMap.graph_map graphClosed_holds₂ clos_holds cp hc hd hMa hsm
end MiddleDegreeVanishing.SG
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace MiddleDegreeVanishing.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
theorem heckeMapsOverDedekind_of_extension (hF : HeckeMapsOverField) (se : ShEx) (cl : _root_.UnitaryShimuraModels.FlatClosureGenericFibre) (gc : GraphClosed)
    (cp : FlatCorrValuativeProper) (hc : HeckeClosureQuasiFinite) (he : HeckeExtensionOverDedekind) : HeckeMapsOverDedekind := by
  intro k _ _ D i i' δ R _ _ _ s₀ S S' hs₀ hi hi' hK hm hm' hsmS hsm hMa
  let K := FractionRing R
  obtain ⟨SK, jM, j, hpb, hc1, hpt⟩ := ((se k D i R s₀ hs₀ hi).2 S).1 K (nonZeroDivisors R)
  obtain ⟨S'K, jM', j', hpb', hc1', hpt'⟩ := ((se k D i' R s₀ hs₀ hi').2 S').1 K (nonZeroDivisors R)
  have : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective R K)
  have hsK : Function.Injective ((algebraMap R K).comp s₀) := (IsFractionRing.injective R K).comp hs₀
  have hMaK : ∃ M : ℕ, 0 < M ∧ IsUnit (M : K) ∧ ∀ y ∈ D.Λ, M • δ • y ∈ D.Λ ∧ M • δ⁻¹ • y ∈ D.Λ := by
    obtain ⟨M, hM0, hMu, hMl⟩ := hMa
    exact ⟨M, hM0, by simpa using hMu.map (algebraMap R K), hMl⟩
  obtain ⟨aK, ha1, -, -, hpts, hiso⟩ := hF k D i i' δ K ((algebraMap R K).comp s₀) SK S'K hsK hK hMaK
    (fun x hx => IsUnit.mk0 x hx)
  have hd : HeckeModelHypotheses₂ δ S S' SK S'K jM j jM' j' aK :=
    ⟨hs₀, hi, hi', hK, hm, hm', ⟨hpb, hc1, hpt⟩, ⟨hpb', hc1', hpt'⟩, ⟨ha1, fun Ω _ _ _ s p p' u u' x _ => hpts Ω s p p' u u' x⟩, hiso⟩
  obtain ⟨a, ha, hj⟩ := FiniteBirationalGraphMap.graph_map gc cl cp hc hd hMa hsm
  obtain ⟨hfin, het, hpt2, hiso2⟩ := he k D i i' δ R K s₀ S S' SK S'K jM j jM' j' aK a hd hMa hsmS hsm ha hj
  exact ⟨a, ha, hfin, het, hpt2.2, hiso2⟩
end MiddleDegreeVanishing.SG
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace MiddleDegreeVanishing.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
namespace GaloisActionHeckeMaps
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i i' : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R}

theorem exists_infiniteLevelPoint_of_injective (S : Sh i s₀) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : R →+* Ω)
    (hi : Function.Injective s) (hd : IsUnit (s₀ D.dis)) (y : Sp Ω ⟶ S.X) (hy : y ≫ S.f = spm s) :
    ∃ (p : InfiniteLevelPoint₃ D (s.comp s₀)) (u : NaiveModuliObject₃ i Ω), IsImageAtLevel₃ i p u ∧ y ≫ S.c = S.pt s u := by
  obtain ⟨u, hu⟩ := S.pt_surj s (y ≫ S.c) (by simpa [Sh.f] using hy)
  have hA := (S.adm s u hi).1 ⟨y, hu.symm⟩
  obtain ⟨p, hp⟩ := ((Done.levelStructureCalculus_holds₃ k D Ω (s.comp s₀) i (hd.map s)).1 u).1 hA
  exact ⟨p, u, hp, hu.symm⟩

theorem heckePointDescription_one_id (S : Sh i s₀) (hd : IsUnit (s₀ D.dis)) : HeckePointDescription S S 1 (𝟙 S.X) := by
  refine ⟨Category.id_comp _, fun Ω _ _ _ s p p' u u' x _ hr hl hl' hx => ?_⟩
  rw [Category.id_comp, hx, S.pt_iff]
  exact ((Done.levelStructureCalculus_holds₃ k D Ω (s.comp s₀) i (hd.map s)).2.2 p p' u u' hl hl').2 ⟨1, i.K.one_mem, hr⟩

theorem hecke_map_point_eq {S : Sh i s₀} {S' : Sh i' s₀} {δ : D.G} {a : S'.X ⟶ S.X} (h : HeckePointDescription S S' δ a) {Ω : Type} [Field Ω]
    [IsAlgClosed Ω] [CharZero Ω] (s : R →+* Ω) (hi : Function.Injective s) {p p' : InfiniteLevelPoint₃ D (s.comp s₀)} {u : NaiveModuliObject₃ i' Ω}
    {u' : NaiveModuliObject₃ i Ω} {x : Sp Ω ⟶ S'.X} (hr : Rel δ p p') (hl : IsImageAtLevel₃ i' p u) (hl' : IsImageAtLevel₃ i p' u') (hx : x ≫ S'.c = S'.pt s u) :
    (x ≫ a) ≫ S.c = S.pt s u' := by
  rw [Category.assoc]; exact h.2 Ω s p p' u u' x hi hr hl hl' hx

theorem lat_one {a : D.G} (ha : a ∈ i.K) :
    ∃ M : ℕ, 0 < M ∧ IsUnit (M : R) ∧ ∀ y ∈ D.Λ, M • a • y ∈ D.Λ ∧ M • a⁻¹ • y ∈ D.Λ :=
  ⟨1, one_pos, by simp, fun y hy => ⟨by simpa using (ha.1 y).2 hy, by simpa using ((i.K.inv_mem ha).1 y).2 hy⟩⟩

theorem mem_level_of_fixed_point_charZero (S' : Sh i' s₀) (hd : IsUnit (s₀ D.dis)) (hle : i'.K ≤ i.K) {a : D.G} (ha : a ∈ i.K)
    {m : S'.X ⟶ S'.X} (hm : HeckePointDescription S' S' a⁻¹ m) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : R →+* Ω)
    (hi : Function.Injective s) (y : Sp Ω ⟶ S'.X) (hy : y ≫ S'.f = spm s) (hf : y ≫ m = y) : a ∈ i'.K := by
  obtain ⟨p, u, hl, hu⟩ := exists_infiniteLevelPoint_of_injective S' s hi hd y hy
  have hd' := hd.map s
  obtain ⟨p', hr⟩ := Done.act k D Ω (s.comp s₀) p a⁻¹ hd'
  obtain ⟨u', hl'⟩ := Done.entry k D Ω (s.comp s₀) i' p'
  have h1 := hecke_map_point_eq hm s hi hr hl hl' hu
  rw [hf, hu, S'.pt_iff] at h1
  obtain ⟨b, hb, hb'⟩ := ((Done.levelStructureCalculus_holds₃ k D Ω (s.comp s₀) i' hd').2.2 p p' u u' hl hl').1 h1
  have rc := Done.relCalc k D Ω (s.comp s₀)
  have h2 := rc.2.1 _ _ p p' p hb' (rc.2.2.1 _ p p' hr)
  have h3 := rc.2.2.2.2.2 i _ p (i.K.mul_mem (hle hb) (by simpa using ha)) h2
  have : a = b⁻¹ := by simpa using (eq_inv_of_mul_eq_one_right h3)
  rw [this]; exact i'.K.inv_mem hb

theorem trans0 (S : Sh i s₀) (S' : Sh i' s₀) (hd : IsUnit (s₀ D.dis)) {P : S'.X ⟶ S.X} (hP : HeckePointDescription S S' 1 P)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : R →+* Ω) (hi : Function.Injective s)
    (y y' : Sp Ω ⟶ S'.X) (hy : y ≫ S'.f = spm s) (hy' : y' ≫ S'.f = spm s) (he : y' ≫ P = y ≫ P) :
    ∃ a ∈ i.K, ∀ m : S'.X ⟶ S'.X, HeckePointDescription S' S' a m → y ≫ m = y' := by
  obtain ⟨p, u, hl, hu⟩ := exists_infiniteLevelPoint_of_injective S' s hi hd y hy
  obtain ⟨p', u', hl', hu'⟩ := exists_infiniteLevelPoint_of_injective S' s hi hd y' hy'
  have hd' := hd.map s
  have rc := Done.relCalc k D Ω (s.comp s₀)
  obtain ⟨v, hv⟩ := Done.entry k D Ω (s.comp s₀) i p
  obtain ⟨v', hv'⟩ := Done.entry k D Ω (s.comp s₀) i p'
  have h1 := hecke_map_point_eq hP s hi (rc.1 p) hl hv hu
  have h2 := hecke_map_point_eq hP s hi (rc.1 p') hl' hv' hu'
  rw [he, h1, S.pt_iff] at h2
  obtain ⟨a, ha, hr⟩ := ((Done.levelStructureCalculus_holds₃ k D Ω (s.comp s₀) i hd').2.2 p p' v v' hv hv').1 h2
  refine ⟨a, ha, fun m hm => ?_⟩
  have h3 := hecke_map_point_eq hm s hi hr hl hl' hu
  have := S'.cl
  exact (cancel_mono S'.c).1 (by rw [h3, hu'])
end GaloisActionHeckeMaps
open GaloisActionHeckeMaps

theorem galois_action_of_hecke_maps (hHR : HeckeR) (hHC : HeckeCompR) : GalAct := by
  intro k _ _ D i i' R _ _ _ s₀ S S' P hinj hok hok' hu hu' hsS hsm hle hnorm hP
  have hd : IsUnit (s₀ D.dis) := hok.2.2
  let N := i'.K.subgroupOf i.K
  have hN : N.Normal := ⟨fun b hb a => by
    rw [Subgroup.mem_subgroupOf] at hb ⊢; exact hnorm a.1 a.2 b.1 hb⟩
  have hex : ∀ a : i.K, ∃ m, HeckePointDescription S' S' a.1⁻¹ m := fun a => by
    obtain ⟨m, h1, -, -, h2, -⟩ := hHR k D i' i' a.1⁻¹ R s₀ S' S' hinj hok' hok'
      (fun b hb => by simpa using hnorm a.1 a.2 b hb) (Or.inl inferInstance) hu' hu' hsm hsm
      (lat_one (i.K.inv_mem a.2))
    exact ⟨m, h1, h2⟩
  choose m hm using hex
  let π := QuotientGroup.mk' N
  let σ : (i.K ⧸ N) → (S'.X ⟶ S'.X) := fun d => m (Quotient.out d)
  have hid := heckePointDescription_one_id S' hd
  have hσ : ∀ a : i.K, HeckePointDescription S' S' a.1⁻¹ (σ (π a)) := fun a => by
    have hmem : (Quotient.out (π a))⁻¹ * a ∈ N := QuotientGroup.eq.1 (QuotientGroup.out_eq' (π a))
    have hmem' := hnorm _ (Quotient.out (π a)).2 _ (Subgroup.mem_subgroupOf.1 hmem)
    have e := hHC k D R s₀ i' i' i' S' S' S' (Quotient.out (π a)).1⁻¹ 1 a.1⁻¹ _ _ _ hinj hok' hok' hok'
      (hm (Quotient.out (π a))) hid (hm a) (by simpa [mul_assoc] using hmem')
    rw [Category.comp_id] at e
    show HeckePointDescription S' S' a.1⁻¹ (m _)
    rw [e]; exact hm a
  have hmul : ∀ a b : i.K, σ (π a * π b) = σ (π b) ≫ σ (π a) := fun a b => by
    rw [← map_mul]
    exact (hHC k D R s₀ i' i' i' S' S' S' b.1⁻¹ a.1⁻¹ (a * b).1⁻¹ _ _ _ hinj hok' hok' hok' (hσ b) (hσ a)
      (hσ (a * b)) (by simp [mul_assoc, i'.K.one_mem])).symm
  have hone : σ 1 = 𝟙 _ := by
    have e := hHC k D R s₀ i' i' i' S' S' S' (1 : i.K).1⁻¹ 1 1 _ _ _ hinj hok' hok' hok' (hσ 1) hid hid
      (by simp [i'.K.one_mem])
    rwa [Category.comp_id, map_one] at e
  have hsur : Function.Surjective π := QuotientGroup.mk'_surjective N
  have ovr : ∀ d, σ d ≫ P = P := fun d => by
    obtain ⟨a, rfl⟩ := hsur d
    exact hHC k D R s₀ i' i' i S' S' S a.1⁻¹ 1 1 _ _ _ hinj hok' hok' hok (hσ a) hP hP
      (by simp)
  obtain ⟨P₀, h1, hfin, het, h2, -⟩ := hHR k D i i' 1 R s₀ S S' hinj hok hok'
    (fun b hb => by simpa using hle hb) (Or.inl inferInstance) hu hu' hsS hsm (lat_one i.K.one_mem)
  obtain rfl : P = P₀ := by
    simpa using hHC k D R s₀ i' i' i S' S' S 1 1 1 _ _ P₀ hinj hok' hok' hok hid hP ⟨h1, h2⟩
      (by simp [i.K.one_mem])
  have := S'.flat
  have hfix : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (s : R →+* Ω) (y : Sp Ω ⟶ S'.X), Function.Injective s →
      y ≫ S'.f = spm s → ∀ d₁ d₂, y ≫ σ d₁ = y ≫ σ d₂ → d₁ = d₂ := fun Ω _ _ s y hi hy d₁ d₂ he => by
    have : CharZero Ω := charZero_of_injective_ringHom hi
    obtain ⟨b, rfl⟩ := hsur d₁
    obtain ⟨c, rfl⟩ := hsur d₂
    have e1 : σ (π b⁻¹ * π b) = 𝟙 _ := by rw [← map_mul, inv_mul_cancel, map_one, hone]
    have e2 : y ≫ σ (π (b⁻¹ * c)) = y := by
      rw [map_mul, hmul, ← Category.assoc, ← he, Category.assoc, ← hmul, e1, Category.comp_id]
    have e3 := mem_level_of_fixed_point_charZero S' hd hle (b⁻¹ * c).2 (hσ _) s hi y hy e2
    exact QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 e3)
  refine ⟨i.K ⧸ N, inferInstance, π, σ, hsur, fun a => ?_, ⟨ovr, hone, fun d d' => ?_, fun y y' hy => ?_⟩, hσ⟩
  · exact (QuotientGroup.eq_one_iff a).trans Subgroup.mem_subgroupOf
  · obtain ⟨a, rfl⟩ := hsur d
    obtain ⟨b, rfl⟩ := hsur d'
    exact hmul a b
  · refine tors_of_gen P σ ovr S'.f (fun Ω _ _ s y y' hi hy he => ?_) y y' hy
    have : CharZero Ω := charZero_of_injective_ringHom hi
    have hy' : y' ≫ S'.f = spm s := by rw [← h1, ← Category.assoc, he, Category.assoc, h1, hy]
    obtain ⟨a, ha, hr⟩ := trans0 S S' hd ⟨h1, h2⟩ s hi y y' hy hy' he
    have h3 : HeckePointDescription S' S' a (σ (π (⟨a, ha⟩ : i.K)⁻¹)) := by
      have := hσ (⟨a, ha⟩ : i.K)⁻¹
      simpa using this
    exact ⟨_, hr _ h3, fun d hd' => hfix Ω s y hi hy _ _ (hd'.trans (hr _ h3).symm)⟩
end MiddleDegreeVanishing.SG
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
noncomputable section
namespace MiddleDegreeVanishing.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.FiniteAlgebraDimension
namespace HasseMatrixOrdinary
variable {κ : Type} [Field κ] {g : ℕ} {X X' : AbS κ g} {σ : κ →+* κ} {gA : X'.A ⟶ X.A} {F : Hom X X'}
  {ℓ : ℕ}

theorem ker_ord (hF : IsIsog F) : ∃ n, Ord X (fun _ _ _ x => Hom.app F _ x = 0) n := by
  obtain ⟨hf, hfl, -⟩ := hF
  haveI := hf
  haveI := hfl
  obtain ⟨𝒦, _, _, k₀, h1, h2, h3, h4⟩ := FiniteSubgroupOrder.ker_rep X X' F (X'.L.one (𝟙 (Sp κ))).1
    (X'.L.one (𝟙 (Sp κ))).2 fun T _ _ => (congrArg Subtype.val (X'.L.one_natural (𝟙 _)
      (spm (algebraMap κ T)) (spm (algebraMap κ T)) (Category.comp_id _))).symm
  exact ⟨_, 𝒦, _, _, k₀, h1, h2, rfl, fun T _ _ x => ⟨h3 T x, h4 T⟩⟩

theorem frob_tan (hp : ℓ.Prime) (hℓ : (ℓ : κ) = 0) (hb : IsBC σ X X' gA) (hF : IsFrob gA ℓ F) (d : X.Lie)
    (v : d.V) : Hom.app F _ (tv d v) = 0 := by
  obtain ⟨σ₂, hσ₂⟩ := FrobeniusKernelOrder.frob_ex hp hℓ (DualNumber κ)
  refine FrobeniusKernelOrder.frob_tau hb hF hσ₂ d (FiniteAlgebraDimension.dualNumberEpsIdeal κ) FiniteAlgebraDimension.dualNumberEpsIdeal_mul_self₂ (fun t ht => ?_) _
  have h2 : t * t = 0 := by
    have := Ideal.mul_mem_mul ht ht
    rwa [FiniteAlgebraDimension.dualNumberEpsIdeal_mul_self₂, Ideal.mem_bot] at this
  rw [hσ₂, ← Nat.sub_add_cancel hp.two_le, pow_add, pow_two, h2, mul_zero]

theorem ker_grp {Y : AbS κ g} (φ : Hom X Y) : PointSubfunctor₂.IsGrp (X := X) (fun _ _ _ x => Hom.app φ _ x = 0) :=
  fun T _ _ => ⟨map_zero _, fun x y hx hy => (map_sub (Hom.app φ _) x y).trans (by rw [hx, hy, sub_self])⟩

theorem frob_ord (hp : ℓ.Prime) (hℓ : (ℓ : κ) = 0) (hb : IsBC σ X X' gA) (hF : IsFrob gA ℓ F)
    (hFi : IsIsog F) (d : X.Lie) (bs : Module.Basis (Fin g) κ d.V) :
    Ord X (fun _ _ _ x => Hom.app F _ x = 0) (ℓ ^ g) := by
  obtain ⟨n, hn⟩ := ker_ord hFi
  obtain ⟨A, _, _, x₀, _, hA, r⟩ := ord_rep hn
  obtain ⟨ε, hε⟩ := r.ex (T := κ) (x := 0) (map_zero _)
  obtain ⟨σ', hσ'⟩ := FrobeniusKernelOrder.frob_ex hp hℓ A
  have hq : ∀ u, ε u = 0 → u ^ ℓ = 0 := fun u hu => by
    have := FrobeniusKernelOrder.frob_rep hb hF hσ' r hε (AlgHom.id κ A) (by rw [map_id]; exact r.self) u hu
    simpa using this
  have hup := DualNumberTangentRankBound.upper d r ε hε hp.pos hq ⊤ (fun v _ => Submodule.mem_top)
  have hlow := DerivedPatching.tangent_lowerBound_holds κ ℓ g n g X d _ bs hp hℓ (ker_grp F) hn bs.linearIndependent
    (fun i h => by rw [DifferentialTangentAction.tan_eq d h]; exact frob_tan hp hℓ hb hF d _)
  rw [hA, finrank_top, Module.finrank_eq_card_basis bs, Fintype.card_fin] at hup
  rwa [le_antisymm hup hlow] at hn

theorem exists_basis_of_tangent_baseChange₂ {T T' : Type} [CommRing T] [CommRing T'] {ψ : T →+* T'} {Y : AbS T g} {Y' : AbS T' g}
    {a : Y'.A ⟶ Y.A} (hb : IsBC ψ Y Y' a) (d : Y.Lie) (d' : Y'.Lie) {I : Type} (b : Module.Basis I T d.V)
    (b' : I → d'.V) (h : IsTangentBaseChange ψ d d' a b b') : ∃ B : Module.Basis I T' d'.V, ∀ j, B j = b' j := by
  letI : Algebra T T' := ψ.toAlgebra
  obtain ⟨e, he, -⟩ := Om.tan_e (X := Y) (X₁ := Y') (gA := a) hb d d'
  refine ⟨(Algebra.TensorProduct.basis T' b).map e, fun j => ?_⟩
  rw [Module.Basis.map_apply, Algebra.TensorProduct.basis_apply]
  exact Om.tan_uniq hb (he _) (Om.tangentBaseChange_iff_forall.1 h j)

theorem frob_bij [IsAlgClosed κ] (hσ : ∀ y, σ y = y ^ ℓ) (hp : ℓ.Prime) (hb : IsBC σ X X' gA)
    (hF : IsFrob gA ℓ F) : Function.Bijective (Hom.app F (spm (algebraMap κ κ))) := by
  have hsj : Function.Surjective σ := fun y => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq y hp.pos
    exact ⟨z, by rw [hσ, hz]⟩
  let e := RingEquiv.ofBijective σ ⟨σ.injective, hsj⟩
  have h4 : spm e.symm.toRingHom ≫ spm σ = 𝟙 _ := by
    rw [← Cl.specMap_comp_eq₁₃]
    have : e.symm.toRingHom.comp σ = RingHom.id κ := RingHom.ext fun y => e.symm_apply_apply y
    rw [this]; simp [spm]
  have h5 : spm σ ≫ spm e.symm.toRingHom = 𝟙 _ := by
    rw [← Cl.specMap_comp_eq₁₃]
    have : σ.comp e.symm.toRingHom = RingHom.id κ := RingHom.ext fun y => e.apply_symm_apply y
    rw [this]; simp [spm]
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
  · have e1 := hF κ σ x hσ
    have e2 := hF κ σ (0 : X.P κ) hσ
    rw [hx] at e1
    rw [map_zero] at e2
    have h3 : spm σ ≫ x.1 = spm σ ≫ (0 : X.P κ).1 := e1.symm.trans e2
    refine Subtype.ext ?_
    have := congrArg (spm e.symm.toRingHom ≫ ·) h3
    simpa only [← Category.assoc, h4, Category.id_comp] using this
  · have hy : (spm e.symm.toRingHom ≫ y.1 ≫ gA) ≫ X.f = spm (algebraMap κ κ) := by
      have h6 : spm (algebraMap κ κ) = 𝟙 (Sp κ) := by simp [spm]
      rw [Category.assoc, Category.assoc, hb.pb.w, ← Category.assoc y.1, y.2, h6, Category.id_comp, h4]
    let x : X.P κ := ⟨spm e.symm.toRingHom ≫ y.1 ≫ gA, hy⟩
    refine ⟨x, Subtype.ext (hb.pb.hom_ext ?_ ?_)⟩
    · rw [hF κ σ x hσ]
      show spm σ ≫ spm e.symm.toRingHom ≫ y.1 ≫ gA = _
      rw [← Category.assoc, h5, Category.id_comp]
    · rw [(Hom.app F _ x).2, y.2]

theorem det_iff {V₁ V₂ : Type} [AddCommGroup V₁] [Module κ V₁] [AddCommGroup V₂] [Module κ V₂]
    (B : Module.Basis (Fin g) κ V₁) (b : Module.Basis (Fin g) κ V₂) (D : V₁ →ₗ[κ] V₂)
    (M : Matrix (Fin g) (Fin g) κ) (hM : ∀ j, D (B j) = ∑ l, M l j • b l) :
    M.det ≠ 0 ↔ ∀ v, D v = 0 → v = 0 := by
  have hm : LinearMap.toMatrix B b D = M := by
    ext l j
    simp [LinearMap.toMatrix_apply, hM j, Finsupp.single_apply]
  have key : ∀ v, M.mulVec (B.repr v) = b.repr (D v) := fun v => by
    rw [← hm]; exact LinearMap.toMatrix_mulVec_repr B b D v
  refine ⟨fun h v hv => ?_, fun h h0 => ?_⟩
  · by_contra hne
    refine h (Matrix.exists_mulVec_eq_zero_iff.1 ⟨B.repr v, fun e => hne ?_, ?_⟩)
    · exact B.repr.injective (by ext j; simpa using congrFun e j)
    · rw [key, hv]; simp
  · obtain ⟨c, hc, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have e1 : (B.repr (B.equivFun.symm c) : Fin g → κ) = c := B.equivFun.apply_symm_apply c
    have e2 := key (B.equivFun.symm c)
    rw [e1, hc0] at e2
    have e3 : D (B.equivFun.symm c) = 0 := b.repr.injective (by
      ext l; simpa using (congrFun e2 l).symm)
    have e4 := h _ e3
    exact hc (by rw [← e1, e4]; simp)
end HasseMatrixOrdinary
open HasseMatrixOrdinary
theorem hasseOrd_loc : HasseOrd := by
  intro κ _ _ g ℓ X e b M hp hl ⟨σ, X', gA, F, V, e', b', DV, hσ, bc, hF, hVF, ht, hD, hM⟩
  have hℓ := hp.pos
  obtain ⟨hFi, hFV⟩ := isogOf_holds κ g X X' F V ℓ hℓ hVF
  obtain ⟨hVi, -⟩ := isogOf_holds κ g X' X V F ℓ hℓ hFV
  have hFo := frob_ord hp hl bc hF hFi e b
  obtain ⟨n, hn⟩ := ker_ord hVi
  haveI := hFi.1
  haveI := hFi.2.1
  have tor : ∀ (T : Type) [CommRing T] [Algebra κ T] (x : X.P T),
      Hom.app V _ (Hom.app F _ x) = Hom.app (ℓ • Hom.id X) _ x := fun T _ _ x => by
    rw [← hVF, Hom.comp_app]
  have h2 : Ord X (fun _ _ _ x => Hom.app (ℓ • Hom.id X) _ x = 0) (ℓ ^ g * n) := by
    have := MiddleDegreeVanishing.PreimageOrderFiniteFlat.ord_pre_field X X' F _ _ hFo _ hn
    simpa only [tor] using this
  have h3 := FiniteSubgroupOrder.ord_unique X h2 (MiddleDegreeVanishing.OrderAtPlaceMultiplicativity.ord_tors X hℓ)
  have hn' : n = ℓ ^ g := by
    have hpos : 0 < ℓ ^ g := pow_pos hℓ g
    refine Nat.eq_of_mul_eq_mul_left hpos ?_
    rw [h3, ← pow_add, two_mul]
  subst hn'
  have hfs := (finSub_holds₂ κ g X' e' _ _ hn).2.2.2.1 (ker_grp V)
  obtain ⟨B, hB⟩ := exists_basis_of_tangent_baseChange₂ bc e e' b b' ht
  have hc : Nat.card {x : X.P κ // ℓ • x = 0} = Nat.card {y : X'.P κ // Hom.app V _ y = 0} :=
    Nat.card_congr (Equiv.subtypeEquiv (Equiv.ofBijective _ (frob_bij hσ hp bc hF)) fun x => by
      show _ ↔ Hom.app V _ (Hom.app F _ x) = 0
      rw [tor, Cl.app_nsmul_id])
  rw [hc, hfs, det_iff B b DV M (fun j => by rw [hB]; exact hM j)]
  refine forall_congr' fun v => imp_congr_left ?_
  refine ⟨fun h h' => ?_, fun h => tangentVector_injective e ?_⟩
  · rw [DifferentialTangentAction.tan_eq e' h']
    show Hom.app V _ (tv e' v) = 0
    rw [app_tv_eq_tv_of_isD hD, h, map_zero]
  · have h1 := h DifferentialTangentAction.span_sq
    rw [DifferentialTangentAction.tan_eq e' DifferentialTangentAction.span_sq] at h1
    rw [← app_tv_eq_tv_of_isD hD, map_zero]
    exact h1
end MiddleDegreeVanishing.SG
end
end
section
noncomputable section
open NumberField
namespace ModularityOverCMFields.HodgeFrameComparison
open MiddleDegreeVanishing.SG
def lieFramesOfHodgeBundleFrameData {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D} {R : Type} [CommRing R]
    {s₀ : 𝓞 k →+* R} {S : Sh i s₀} {ω : _root_.UnitaryShimuraModels.Coc S.X} (o : HodgeBundleFrameData₂ S ω) : HodgeBundleLieFrames₂ S ω :=
  ⟨o.str, o.u, o.hu, o.d, o.f, o.chg⟩
end ModularityOverCMFields.HodgeFrameComparison
namespace MiddleDegreeVanishing.SG
theorem hodgeLineBundleExists_of_shimura_exists (sx : ShEx) (ob : ObjectBaseChangeCompatibility) : HodgeLineBundleExists := by
  intro k _ _ D i R _ _ s₀ S hi hok
  obtain ⟨ω, ⟨o⟩⟩ := hodgeBundleExists_of_shimura_exists sx ob k D i R s₀ S hi hok
  exact ⟨ω, ⟨ModularityOverCMFields.HodgeFrameComparison.lieFramesOfHodgeBundleFrameData o⟩⟩
end MiddleDegreeVanishing.SG
end
end
section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian NumberField
noncomputable section
namespace MiddleDegreeVanishing.SG.DenominatorDivisibility
open _root_.UnitaryShimuraModels IsogenyThroughLevelPoints
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {δ : D.G}

theorem den_dvd {M : ℕ} (h1 : ∀ y ∈ D.Λ, M • δ • y ∈ D.Λ) {c : ℚ} (hc : D.Sim δ c) : c.den ∣ M ^ 2 := by
  obtain ⟨u, hu⟩ := hc
  have h : ∀ y ∈ D.Λ, (M ^ 2) • c • y ∈ D.Λ := fun y hy => (D.perf _).2 fun y' hy' => by
    have e : D.ψ (M • δ • y) (M • δ • y') = 0 := (D.perf _).1 (h1 y hy) _ (h1 y' hy')
    simp only [map_nsmul, AddMonoidHom.nsmul_apply, hu] at e
    have e' : u ((M ^ 2) • D.ψ (c • y) y') = 0 := by rw [map_nsmul, pow_two, mul_smul]; exact e
    rw [map_nsmul, AddMonoidHom.nsmul_apply]
    exact (map_eq_zero_iff u u.injective).1 e'
  have hg : 0 < 2 * D.g := by have := D.g_pos; omega
  let j₀ : Fin (2 * D.g) := ⟨0, hg⟩
  have hs : ∑ j, (Pi.single j₀ ((M : ℤ) ^ 2 * c.num) : Fin (2 * D.g) → ℤ) j • D.e j =
      c.den • ((M ^ 2) • c • D.e j₀) := by
    rw [Finset.sum_eq_single j₀ (fun j _ hj => by simp [hj]) (by simp), Pi.single_eq_same,
      ← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, smul_smul,
      ← Int.cast_smul_eq_zsmul ℚ]
    congr 1
    have := Rat.mul_den_eq_num c
    push_cast
    rw [← this]; ring
  have hd := D.e_ind c.den _ _ (h _ (D.e_mem j₀)) hs j₀
  rw [Pi.single_eq_same, Int.natCast_dvd, Int.natAbs_mul] at hd
  have := c.reduced.symm.dvd_of_dvd_mul_right hd
  simpa [Int.natAbs_pow] using this

theorem exists_constants_of_primes_dvd {M : ℕ} (hM : 0 < M) (h : ∀ y ∈ D.Λ, M • δ • y ∈ D.Λ ∧ M • δ⁻¹ • y ∈ D.Λ) (j : Lev D) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ (∀ p : ℕ, p.Prime → p ∣ M₀ → p ∣ M * (j.n * j.m)) ∧ ∀ L, M₀ ∣ L → Nonempty (Cst δ j L) := by
  obtain ⟨c, uc, hc0, hc⟩ := D.G_sim δ
  have hc₂ : 0 < c.num.natAbs := Int.natAbs_pos.2 (Rat.num_ne_zero.2 hc0.ne')
  have he : ((M ^ 2 * c.den : ℕ) : ℚ) * c = M ^ 2 * (c.num.natAbs : ℕ) := by
    rw [Nat.cast_natAbs, abs_of_pos (Rat.num_pos.2 hc0), ← Rat.mul_den_eq_num]; push_cast; ring
  obtain ⟨t, ht⟩ := den_dvd (fun y hy => (h y hy).1) (⟨uc, hc⟩ : D.Sim δ c)
  refine ⟨M ^ 2 * c.den * (M * (j.n * j.m * M)), by have := c.den_pos; have := j.hm; have := j.hn; positivity,
    fun p hp hd => hp.dvd_of_dvd_pow (n := 6) (hd.trans ⟨t * (j.n * j.m) ^ 5, ?_⟩),
    fun L hd => ⟨⟨M, M, M ^ 2 * c.den, c.num.natAbs, c, hM, fun y hy => (h y hy).2, fun y hy => (h y hy).1,
      ⟨uc, hc⟩, hc0, hc₂, he, (Dvd.intro _ rfl).trans hd, (Dvd.intro_left _ rfl).trans hd⟩⟩⟩
  have : M ^ 2 * c.den * (M * (j.n * j.m * M)) * (t * (j.n * j.m) ^ 5) = M ^ 2 * (c.den * t) * M * M * (j.n * j.m) ^ 6 := by
    ring
  rw [this, ← ht]; ring
end MiddleDegreeVanishing.SG.DenominatorDivisibility
namespace MiddleDegreeVanishing.SG
open _root_.UnitaryShimuraModels IsogenyThroughLevelPoints DenominatorDivisibility
open _root_.MiddleDegreeVanishing.SG.PELLevelCondition
open _root_.MiddleDegreeVanishing.SG.Lvc
theorem isogeny_points_bounded_constants (bcE : AbelianSchemeBaseChangeExists) (bcH : HomBaseChange) (isog : IsogOf) (fac : Factor) (ob : ObjectBaseChangeCompatibility) (rc : RelCalc) (ac : Act)
    (en : Entry) (lc : LevelStructureCalculus) (ds : _root_.UnitaryShimuraModels.HeckeMaps.Desc) (rg : Rigid) (se : ShEx) (ef : EtFor) : IsogPtsN := by
  intro k _ _ D i i' δ K _ _ s₀ S S' a hs₀ hK ha M hM₀ hMδ
  obtain ⟨M₁, hM₁, hp, H₁⟩ := exists_constants_of_primes_dvd hM₀ hMδ i
  have hn' : 0 < i'.n := by have := i'.hn; omega
  have hM : 0 < M₁ * (i'.n * i'.m) := by have := i'.hm; positivity
  obtain ⟨d₂⟩ := H₁ (M₁ * (i'.n * i'.m)) (dvd_mul_right _ _)
  obtain ⟨d₁, e₁⟩ := cst_one (M := M₁ * (i'.n * i'.m)) i' (dvd_mul_left _ _)
  obtain ⟨S₁⟩ := Hk.nonempty_shimuraIntegralModel se hs₀ (i'.full _ hM)
  obtain ⟨π, hπ, hf, he, hs⟩ := ef k D i' _ hM K s₀ S₁ S' hs₀
  let X : HeckeIsogenyCoverData S S' δ a _ hM := ⟨⟨bcE, bcH, isog, fac, ob, rc, ac, en, lc, ds, rg⟩, hs₀, hK, ha, S₁, π, hπ, hf, he, hs, d₁, e₁, d₂⟩
  have hm : d₂.m ∣ M₁ * (i'.n * i'.m) := ((dvd_mul_left d₂.m (i.n * i.m)).mul_left d₂.n₀).trans d₂.hd₂
  refine ⟨_, _ * d₂.m, hM, Nat.mul_pos hM d₂.hm, fun p pp hd => ?_, by rw [pow_two]; exact mul_dvd_mul_left _ hm,
    fun T _ x s u u' _ _ _ hu hv => ?_⟩
  · rcases (Nat.Prime.dvd_mul pp).1 hd with h | h
    · exact (hp p pp h).mul_right _
    · exact h.mul_left _
  obtain ⟨φ, ψ, h1, h2, h3, h4, h5⟩ := X.main x s u u' hu hv
  rw [pow_two]
  exact ⟨φ, ψ, h1, h2, h3, h4, fun Ω _ _ _ σ v v' g g' φΩ p p' θ θ' _ bu bv e r hp hq =>
    h5 Ω σ _ rfl v v' g g' φΩ p p' θ θ' (S'.pt_bc s σ u v g bu) (S.pt_bc s σ u' v' g' bv) (.isLevelBaseChange_of_baseChange bu) (.isLevelBaseChange_of_baseChange bv) e r hp hq⟩
end MiddleDegreeVanishing.SG
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace MiddleDegreeVanishing.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
namespace HeckeMapEquality
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R}

theorem pt_eq {i i' : Lev D} {S : Sh i s₀} {S' : Sh i' s₀} {δ : D.G} {a b : S'.X ⟶ S.X} (o : i'.Ok s₀)
    (ha : HeckePointDescription S S' δ a) (hb : HeckePointDescription S S' δ b) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : R →+* Ω)
    (hs : Function.Injective s) (x : Sp Ω ⟶ S'.X) (hx : x ≫ S'.f = spm s) : x ≫ a = x ≫ b := by
  have hd : IsUnit ((s.comp s₀) D.dis) := o.2.2.map s
  obtain ⟨u, hu⟩ := S'.pt_surj s (x ≫ S'.c) (by rw [Category.assoc]; exact hx)
  obtain ⟨p, hp⟩ := ((Done.levelStructureCalculus_holds₃ k D Ω (s.comp s₀) i' hd).1 u).1 ((S'.adm s u hs).1 ⟨x, hu.symm⟩)
  obtain ⟨q, r⟩ := act_holds₂ k D Ω (s.comp s₀) p δ hd
  obtain ⟨v, l⟩ := Done.entry k D Ω (s.comp s₀) i q
  have := S.cl
  rw [← cancel_mono S.c]
  simp only [Category.assoc]
  rw [ha.2 Ω s p q u v x hs r hp l hu.symm, hb.2 Ω s p q u v x hs r hp l hu.symm]

theorem hk_eq [IsDedekindDomain R] [CharZero R] {i i' : Lev D} {S : Sh i s₀} {S' : Sh i' s₀} {δ : D.G}
    {a b : S'.X ⟶ S.X} (o : i'.Ok s₀) (ha : HeckePointDescription S S' δ a) (hb : HeckePointDescription S S' δ b) : a = b := by
  have := S'.red
  have := S.cl
  have : Flat S'.f := S'.flat
  have : IsSeparated S.f := (_root_.UnitaryShimuraModels.HeckeMaps.locallyOfFiniteType_and_isSeparated_of_qProj (_root_.UnitaryShimuraModels.ShimuraModelExistence.qproj_closedImmersion_comp S.c S.π S.qp)).2
  have dn := ((clos_holds R (FractionRing R)).2 S'.X _ S'.f _ _
    (IsPullback.of_hasPullback S'.f (spm (algebraMap R (FractionRing R))))).2.1
  suffices IsDominant (equalizer.ι a b) from
    ext_of_isDominant_of_isSeparated S.f (ha.1.trans hb.1.symm) (equalizer.ι _ _) (equalizer.condition _ _)
  refine ⟨fun z => ?_⟩
  obtain ⟨y, hy, hy₀⟩ := dn z
  refine closure_mono (Set.singleton_subset_iff.2 ?_) (specializes_iff_mem_closure.1 hy)
  obtain ⟨Ω, _, _, s, w, t, hs, hw, ht⟩ := HeckeCompositionPoints.geo S'.f y hy₀
  have : CharZero Ω := charZero_of_injective_ringHom hs
  exact ⟨(equalizer.lift w (pt_eq o ha hb s hs w hw)).base t, by
    rw [← Scheme.Hom.comp_apply, equalizer.lift_ι]; exact ht⟩
end HeckeMapEquality

open HomBaseChangeLift HeckeMapEquality in
theorem heckeMapAffineIsogeny_of_overDedekind (hD : HeckeMapsOverDedekind) : HeckeMapAffineIsogeny := by
  intro k _ _ D i i' δ R _ _ _ s₀ S S' a hs hi hi' hm hm' sm sm' hK hA h
  obtain ⟨b, f, _, -, p, c⟩ := hD k D i i' δ R s₀ S S' hs hi hi' hK hm hm' sm sm' hA
  obtain rfl : a = b := hk_eq hi' h ⟨f, p⟩
  exact ⟨inferInstance, c⟩
end MiddleDegreeVanishing.SG
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace MiddleDegreeVanishing.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS

theorem thetaLoc_of_thetaLocU (h : HomBaseChangeLift.ThetaLocU) : ThetaLoc :=
  fun k _ _ D i i' δ R _ _ _ s₀ S S' ω o p₁ p₂ h1 h2 h3 h4 h5 hs hs' h6 h7 hp₁ hp₂ hM =>
    h k D i i' δ R s₀ S S' ω o p₁ p₂ h1 h2 h3 h4 h5 hs hs' h6 h7 hM hp₁ hp₂

theorem isogeny_determinant_glues (ob : ObjectBaseChangeCompatibility) (hD : HeckeMapsOverDedekind) (lc : LevelStructureCalculus) (en : Entry) (ac : Act) (rc : RelCalc) :
    ThetaGlob :=
  thetaGlob_of (thetaLoc_of_thetaLocU (thetaLocU_of_heckeMapAffineIsogeny ob (heckeMapAffineIsogeny_of_overDedekind hD))) section_eq_of_eq_at_charZero_points hom_ext_of_marked_point_charZero ob lc en ac rc

end MiddleDegreeVanishing.SG
end
end
section

namespace MiddleDegreeVanishing.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS

theorem main_goodIso : GoodIso := good_reduction_of_isogenous₂ (objectExtension_of_objectBaseChange Done.object_baseChange_holds₂)

theorem main_desc : _root_.UnitaryShimuraModels.HeckeMaps.Desc := _root_.UnitaryShimuraModels.HeckeMaps.desc_of_glue glue_holds₂

theorem main_heckeFullWithoutProperTarget : HeckeFullWithoutProperTarget :=
  heckeFullLevelNonProper_holds₂ bcEx_holds bcHom_holds isogOf_holds factor_holds Done.object_baseChange_holds₂ Done.relCalc Done.act Done.entry
    Done.levelStructureCalculus_holds₃ Done.shEx main_goodIso

theorem main_isogPts : IsogPts :=
  isogeny_clause_hecke_maps_char_zero bcEx_holds bcHom_holds isogOf_holds factor_holds Done.object_baseChange_holds₂ Done.relCalc Done.act Done.entry
    Done.levelStructureCalculus_holds₃ main_desc rigid_holds₂ Done.shEx Done.etFor

theorem main_heckeMapsOverField : HeckeMapsOverField :=
  heckeMapsOverField_of_isogeny_points main_heckeFullWithoutProperTarget main_isogPts Done.etFor etTrick_holds glue_holds₂ Done.relCalc Done.act
    Done.entry Done.levelStructureCalculus_holds₃ Done.shEx main_desc

theorem main_flatCorrValuativeProper : FlatCorrValuativeProper := flatCorrValuativeProper_of_criterion MiddleDegreeVanishing.HeckeCorrespondence.propCrit UniformisedCompactification.cmpAll

theorem main_heckeClosureQuasiFinite : HeckeClosureQuasiFinite :=
  heckeClosureQuasiFinite_holds₂ bcEx_holds bcHom_holds isogOf_holds factor_holds Done.object_baseChange_holds₂ Done.relCalc Done.act Done.entry
    Done.levelStructureCalculus_holds₃ Done.shEx clos_holds forgetfulMap_etale_holds main_goodIso

theorem main_heckeMapsOverDedekind (hExt : HeckeExtensionOverDedekind) : HeckeMapsOverDedekind :=
  heckeMapsOverDedekind_of_extension main_heckeMapsOverField Done.shEx clos_holds graphClosed_holds₂ main_flatCorrValuativeProper main_heckeClosureQuasiFinite hExt

theorem main_heckeR (hExt : HeckeExtensionOverDedekind) : HeckeR := hecke_maps_of_field_of_dedekind main_heckeMapsOverField (main_heckeMapsOverDedekind hExt)

theorem main_heckeCompR : HeckeCompR :=
  heckeMap_comp_over_dedekind clos_holds Done.levelStructureCalculus_holds₃ Done.entry Done.relCalc

theorem main_corEx (hExt : HeckeExtensionOverDedekind) (hTG : ThetaGlob) : CorEx :=
  correspondence_exists_of_hecke_maps (main_heckeR hExt) (galois_action_of_hecke_maps (main_heckeR hExt) main_heckeCompR)
    Done.object_baseChange_holds₂ hTG heckeMapSurjective_holds₂ main_heckeCompR level_finiteness_holds

theorem main_hasse :
    HasseIsog ∧ HasseVal ∧ HasseOrd ∧ HodgeLineBundleExists ∧ SmoothSpreadsGenericFibre ∧ SmoothDescendsField ∧ GoodIso :=
  ⟨hasse_invariant_isogeny, hasseVal_of_hasseIsog₂ hasse_invariant_isogeny Done.object_baseChange_holds₂, hasseOrd_loc,
    hodgeLineBundleExists_of_shimura_exists Done.shEx Done.object_baseChange_holds₂, smSpread, smDesc, main_goodIso⟩

end MiddleDegreeVanishing.SG

end
section

namespace MiddleDegreeVanishing.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS

theorem main_isogPtsN : IsogPtsN :=
  isogeny_points_bounded_constants bcEx_holds bcHom_holds isogOf_holds factor_holds Done.object_baseChange_holds₂ Done.relCalc Done.act Done.entry
    Done.levelStructureCalculus_holds₃ main_desc rigid_holds₂ Done.shEx Done.etFor

theorem main_heckeExtensionOverDedekind (hHS : HomSpread) : HeckeExtensionOverDedekind :=
  heckeExtensionOverDedekind_of_overField forgetfulMap_etale_holds main_heckeCompR etTrick_holds Done.shEx main_heckeMapsOverField
    (heckeMapExtends_q main_flatCorrValuativeProper main_heckeClosureQuasiFinite) (isogenyExtension_over_ring_of_homSpread main_isogPtsN Done.object_baseChange_holds₂ bcHom_holds hHS)

theorem main_thetaGlob (hHS : HomSpread) : ThetaGlob :=
  isogeny_determinant_glues Done.object_baseChange_holds₂ (main_heckeMapsOverDedekind (main_heckeExtensionOverDedekind hHS)) Done.levelStructureCalculus_holds₃ Done.entry
    Done.act Done.relCalc

theorem main_heckeR_open (hHS : HomSpread) : HeckeR := main_heckeR (main_heckeExtensionOverDedekind hHS)

theorem main_corEx_open (hHS : HomSpread) : CorEx :=
  main_corEx (main_heckeExtensionOverDedekind hHS) (main_thetaGlob hHS)

end MiddleDegreeVanishing.SG

end
