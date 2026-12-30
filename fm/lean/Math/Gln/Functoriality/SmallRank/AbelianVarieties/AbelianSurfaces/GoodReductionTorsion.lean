import Gln.Functoriality.SmallRank.Assembly.AbelianSurfaces.PotentiallyAbelian
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSurfaces.GroupObjectPullback
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
open CategoryTheory Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open GoodReductionJacobian.RelativeGroupLaw
open scoped MonObj Obj Pointwise
noncomputable section
namespace AbelianSurfaceModularity
namespace GoodModelCharpoly
open SystemToSurfaceStatement (toQ)
variable {A : Over (Spec (.of ℚ))} [GrpObj A]
theorem act_mul (s t : Γ) (x : Pts A) : act (s * t) x = act s (act t x) := Over.OverMorphism.ext (by
  simp only [act, Over.comp_left, Over.homMk_left]
  rw [← Category.assoc, ← Spec.map_comp]; rfl)
theorem act_one (x : Pts A) : act 1 x = x := Over.OverMorphism.ext (by
  simp only [act, Over.comp_left, Over.homMk_left]
  exact (congrArg (· ≫ x.left) (Spec.map_id _)).trans (Category.id_comp _))
def aE (s : Γ) : Pts A ≃* Pts A := ⟨⟨act s, act s⁻¹, fun x => by rw [← act_mul, _root_.inv_mul_cancel, act_one],
  fun x => by rw [← act_mul, _root_.mul_inv_cancel, act_one]⟩, fun _ _ => MonObj.comp_mul _ _ _⟩
theorem act_automorphism_eq_automorphism_act_conj (g s : Γ) (x : Pts A) : act s (aE g x) = aE g (act (g⁻¹ * s * g) x) := by
  show act s (act g x) = act g _
  rw [← act_mul, ← act_mul]; congr 1; group
theorem hasCharpoly_of_conj {n : ℕ} {f : ℤ[X]} (g s : Γ) (h : HasCharpoly A n (g⁻¹ * s * g) f) : HasCharpoly A n s f := by
  obtain ⟨e, M, i, r, m, a, c⟩ := h
  refine ⟨fun b => aE g (e b), M, (aE g).injective.comp i, ?_, fun _ _ => by simp only [m, map_mul],
    fun b => by rw [act_automorphism_eq_automorphism_act_conj, a], c⟩
  ext x
  obtain ⟨y, rfl⟩ := (aE g).surjective x
  have := Set.ext_iff.1 r y
  simpa [← map_pow] using this

theorem model {R : Type} [CommRing R] [Algebra R ℚ] (hR : Sub R) (𝒜 : Over (Spec (.of R))) [GrpObj 𝒜]
    (h1 : SmoothOfRelativeDimension 2 𝒜.hom) (h2 : IsProper 𝒜.hom) (h3 : GeometricallyConnected 𝒜.hom)
    (e : (Over.pullback (AV.sp R ℚ)).obj 𝒜 ≅ A) [IsMonHom e.hom] :
    ∃ (B : AbelianSchemeOfDim R 2) (E : Additive (Pts A) ≃+ B.L.AlgPoints B.hc Qb), ∀ (s : Γ) (sK : Qb →ₐ[R] Qb), (∀ z, sK z = s z) →
      ∀ x, E (.ofMul (act s x)) = AlgPoints.map sK (E (.ofMul x)) := by
  let : GrpObj (Over.mk 𝒜.hom) := ‹GrpObj 𝒜›
  have ab : AbelianSchemePropertyBundle R 𝒜.hom := ⟨SmoothOfRelativeDimension.smooth 2 _, h2,
    fun s => 𝒜.hom.isConnected_preimage_singleton s, ⟨relativeGroupLawOfGrpObj R 𝒜.hom⟩⟩
  have sb : ∀ {X : Scheme.{0}} (a b : X ⟶ Spec (.of R)), a = b := fun _ _ =>
    ext_to_Spec (CommRingCat.hom_ext (hR _ _ _))
  let F := Over.pullback (AV.sp R ℚ)
  let u : pt Qbar ⟶ F.obj (Over.mk (AV.sp R Qb)) :=
    Over.homMk (pullback.lift (𝟙 _) (pt Qbar).hom (sb _ _)) (Subsingleton.elim _ _)
  let b : (Over.mk (AV.sp R Qb) ⟶ 𝒜) → Pts A := fun y => u ≫ F.map y ≫ e.hom
  let c : Pts A → (Over.mk (AV.sp R Qb) ⟶ 𝒜) := fun x => Over.homMk ((x ≫ e.inv).left ≫ pullback.fst _ _) (sb _ _)
  have cb : ∀ y, c (b y) = y := fun y => Over.OverMorphism.ext (by
    simp [b, c, u, F]
    erw [pullback.lift_fst, pullback.lift_fst_assoc, Category.id_comp])
  have ci : Function.Injective c := fun x y h => (cancel_mono e.inv).1 (Over.OverMorphism.ext
    (pullback.hom_ext (congrArg Over.Hom.left h) (Subsingleton.elim _ _)))
  have bm : ∀ y z, b (y * z) = b y * b z := fun y z => by
    simp only [b, Functor.map_mul, MonObj.mul_comp, MonObj.comp_mul]
  refine ⟨⟨_, 𝒜.hom, relativeGroupLawOfGrpObj R 𝒜.hom, ab.isCommutative _, ab, h1⟩, AddEquiv.symm
    ⟨⟨fun y => .ofMul (b (schemeHomOverToOverHom (AlgPoints.toPoint y))),
      fun x => AlgPoints.ofPoint (overHomToSchemeHomOver (g := AV.sp R Qb) (f := 𝒜.hom) (c x.toMul)),
      fun y => congrArg (overHomToSchemeHomOver (g := AV.sp R Qb) (f := 𝒜.hom)) (cb _), fun x => ci (cb _)⟩,
      fun y z => bm _ _⟩, fun s sK hs x => AlgPoints.toPoint_injective (Subtype.ext ?_)⟩
  have : sK.toRingHom = (s : Qb →+* Qb) := RingHom.ext hs
  rw [AlgPoints.toPoint_map_coe, this]
  exact (congrArg (· ≫ pullback.fst _ _) (Category.assoc _ _ _)).trans (Category.assoc _ _ _)
end GoodModelCharpoly
open GoodModelCharpoly IsobaricTransportTorsionCharpoly in
theorem good : T.TorsionAtGoodPrime := by
  rintro A _ v ⟨𝒜, _, h1, h2, h3, e, _⟩
  have mx : ∀ P : Ideal Zb, P.IsPrime → P.under (𝓞 ℚ) = v.asIdeal → P.IsMaximal := fun P _ h =>
    CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap P (by have := v.isMaximal; rwa [← h] at this)
  by_cases hx : ∃ P : Ideal Zb, P.IsPrime ∧ P.under (𝓞 ℚ) = v.asIdeal
  swap
  · exact ⟨0, fun P _ _ a b => (hx ⟨P, a, b⟩).elim⟩
  obtain ⟨P, hP, hv⟩ := hx
  have := mx P hP hv
  have hR : GoodModelCharpoly.Sub (IntegersLocalizedAtPrime v) := fun S _ a b => IsLocalization.ringHom_ext v.asIdeal.primeCompl
    ((RingHom.cancel_right Rat.ringOfIntegersEquiv.symm.surjective).1 (RingHom.ext_int _ _))
  have : IsDedekindDomain (IntegersLocalizedAtPrime v) := IsLocalization.AtPrime.isDedekindDomain (𝓞 ℚ) v.asIdeal _
  obtain ⟨p, hp, hpP⟩ := EllipticTateModule.NonDihedralAuxiliaryChoice.exP (mx P hP hv)
  obtain ⟨B, E, hE⟩ := model hR 𝒜 h1 h2 h3 e
  obtain ⟨f, hf⟩ := core hR B P (IsLocalization.lift (M := v.asIdeal.primeCompl)
    (g := (algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing P)).comp (algebraMap (𝓞 ℚ) Zb)) fun y =>
      IsLocalization.map_units (UnitarySimilitudeShimura.ClosureValuationRing P) (⟨_, fun h => y.2 (hv.le h)⟩ : P.primeCompl)) hp hpP
  have hq : Ideal.absNorm v.asIdeal = p := by rw [← hv, ← nrm]; exact DworkFamily.M.MonodromyResidueSums.card_bot P p hp hpP
  refine ⟨f, fun P' σ n hP' hv' hn => ?_⟩
  obtain ⟨g, -, rfl⟩ := trans_primes ⊥ P P'
    (Ideal.comap_injective_of_surjective m0 m0_surj (by rw [← under_m0, ← under_m0, hv, hv']))
  let s := g⁻¹ * σ * g
  let sK : Qb →ₐ[IntegersLocalizedAtPrime v] Qb :=
    ⟨(s : Qb →+* Qb), RingHom.congr_fun (hR _ ((s : Qb →+* Qb).comp (algebraMap _ _)) (algebraMap _ _))⟩
  have tr : ∀ m, (∀ x : Zb, σ • x - x ^ m ∈ g • P) → ∀ z : Zb, s • z - z ^ m ∈ P := fun m h z => by
    simpa [s, smul_sub, smul_pow', mul_smul] using Ideal.mem_pointwise_smul_iff_inv_smul_mem.1 (h (g • z))
  obtain ⟨k1, k2⟩ := hf s sK n (fun _ => rfl) fun h => hn (Ideal.mem_pointwise_smul_iff_inv_smul_mem.2 (by
    rwa [show g⁻¹ • (n : Zb) = n from map_natCast (MulSemiringAction.toRingHom G Zb g⁻¹) n]))
  refine ⟨fun h y hy => ?_, fun h => hasCharpoly_of_conj g σ (hasCharpoly_of_equiv E (hE s sK fun _ => rfl) (k2 (tr p (hq ▸ h))))⟩
  obtain ⟨y, rfl⟩ := (aE g).surjective y
  rw [← map_pow, EmbeddingLike.map_eq_one_iff] at hy
  rw [act_automorphism_eq_automorphism_act_conj]
  refine congrArg _ (Additive.ofMul.injective (E.injective ((hE s sK (fun _ => rfl) y).trans
    (k1 (by simpa using tr 1 (by simpa using h)) _ ?_))))
  rw [← map_nsmul, ← ofMul_pow, hy]
  exact map_zero E
end AbelianSurfaceModularity
