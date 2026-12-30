import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.WeilCohomology
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.ChartPointsAgree
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.ChartAlgHom
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.BaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Smooth.StalkNormal
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry UnitarySimilitudeShimura
noncomputable section
namespace PerfectRingCohomology
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type} [CommRing R] {X : SmallScheme₃}
abbrev StandardGrading (R : Type) [CommRing R] (r : ℕ) := MvPolynomial.homogeneousSubmodule (Fin (r + 1)) R
abbrev PP (R : Type) [CommRing R] (r : ℕ) : SmallScheme₃ := Proj (StandardGrading R r)
def Sec (_ : X ⟶ Sp R) (U : X.Opens) : Type := Γ(X, U)
instance (f : X ⟶ Sp R) (U : X.Opens) : CommRing (Sec f U) := inferInstanceAs (CommRing Γ(X, U))
instance (f : X ⟶ Sp R) (U : X.Opens) : Algebra R (Sec f U) :=
  RingHom.toAlgebra (R := R) (S := Sec f U)
    ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ f.appLE ⊤ U (le_top.trans_eq rfl)).hom
def Sec.res (f : X ⟶ Sp R) {U V : X.Opens} (h : V ≤ U) : Sec f U →ₐ[R] Sec f V :=
  { (X.presheaf.map (homOfLE h).op).hom with
    commutes' := fun a => by
      change ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ f.appLE ⊤ U (le_top.trans_eq rfl) ≫
        X.presheaf.map (homOfLE h).op).hom a = _
      erw [Scheme.Hom.appLE_map]; rfl }
structure FiniteMapToProjectiveSpace (f : X ⟶ Sp R) (r : ℕ) where
  π : X ⟶ PP R r
  finπ : IsFinite π
  hπ : π ≫ ProjSpace.π R r = f
  U : Fin (r + 1) → X.Opens
  U_eq : ∀ j, U j = π ⁻¹ᵁ Proj.basicOpen (StandardGrading R r) (MvPolynomial.X j)
  t : ∀ j, Fin (r + 1) → Sec f (U j)
  t_eq : ∀ j k, t j k = π.appLE _ (U j) (U_eq j).le
    (Proj.awayToSection (StandardGrading R r) (MvPolynomial.X j) (ProjSpace.ratio R r j k))
  aff : ∀ j, IsAffineOpen (U j)
  cov : ⨆ j, U j = ⊤
  one : ∀ j, t j j = 1
  bas : ∀ j k, X.basicOpen (U := U j) (t j k) = U j ⊓ U k
  coc : ∀ j k l (V : X.Opens) (hj : V ≤ U j) (hk : V ≤ U k),
    Sec.res f hj (t j l) = Sec.res f hj (t j k) * Sec.res f hk (t k l)
  fin : ∀ j, (MvPolynomial.aeval (R := R) (t j)).toRingHom.Finite
namespace FiniteMapToProjectiveSpace
variable {f : X ⟶ Sp R} {r : ℕ} (P : FiniteMapToProjectiveSpace f r)
def ChartIntersection (J : Finset (Fin (r + 1))) : X.Opens := J.inf P.U
abbrev W (J : Finset (Fin (r + 1))) : Type := Sec f (P.ChartIntersection J)
theorem UJ_le_U_of_mem {J : Finset (Fin (r + 1))} {j} (h : j ∈ J) : P.ChartIntersection J ≤ P.U j := Finset.inf_le h
theorem UJ_le_UJ_of_subset {J J' : Finset (Fin (r + 1))} (h : J ⊆ J') : P.ChartIntersection J' ≤ P.ChartIntersection J := Finset.inf_mono h
def ρ {J J' : Finset (Fin (r + 1))} (h : J ⊆ J') : P.W J →ₐ[R] P.W J' := Sec.res f (P.UJ_le_UJ_of_subset h)
def coordinateRatio {J : Finset (Fin (r + 1))} {j} (h : j ∈ J) (k : Fin (r + 1)) : P.W J :=
  Sec.res f (P.UJ_le_U_of_mem h) (P.t j k)
def Charted (d : ℕ) : Prop := ∀ j, ∃ T : Fin d → Sec f (P.U j), (∀ i, IsUnit (T i)) ∧
  (MvPolynomial.aeval (R := R) T).toRingHom.Etale
def Indep : Prop := ∀ j, AlgebraicIndependent R fun i : Fin r => P.t j (j.succAbove i)
end FiniteMapToProjectiveSpace

def RingFormOfFiniteMap : Prop := ∀ {R : Type} [CommRing R] {X : SmallScheme₃} (f : X ⟶ Sp R) (r : ℕ) (π : X ⟶ PP R r),
  IsFinite π → π ≫ ProjSpace.π R r = f → ∃ P : FiniteMapToProjectiveSpace f r, P.π = π
def ChartRingFunctoriality : Prop := ∀ {R : Type} [CommRing R] {X : SmallScheme₃} (f : X ⟶ Sp R) (r : ℕ) (P : FiniteMapToProjectiveSpace f r),
  (∀ J, P.ρ (Finset.Subset.refl J) = AlgHom.id R _) ∧
  (∀ (J J' J'' : Finset (Fin (r + 1))) (h : J ⊆ J') (h' : J' ⊆ J''), (P.ρ h').comp (P.ρ h) = P.ρ (h.trans h')) ∧
  (∀ J, P.ChartIntersection J = P.π ⁻¹ᵁ Proj.basicOpen (StandardGrading R r) (∏ k ∈ J, MvPolynomial.X k)) ∧
  ∃ ha : ∀ J : Finset (Fin (r + 1)), J.Nonempty → IsAffineOpen (P.ChartIntersection J),
    (∀ (J : Finset (Fin (r + 1))) (hJ : J.Nonempty), (ha J hJ).fromSpec ≫ f = spectrumMap₂ (algebraMap R (P.W J))) ∧
    (∀ (J J' : Finset (Fin (r + 1))) (hJ : J.Nonempty) (hJ' : J'.Nonempty), IsPullback
      (spectrumMap₂ (P.ρ (Finset.subset_union_left (s₁ := J) (s₂ := J'))).toRingHom)
      (spectrumMap₂ (P.ρ (Finset.subset_union_right (s₁ := J) (s₂ := J'))).toRingHom)
      (ha J hJ).fromSpec (ha J' hJ').fromSpec) ∧
    (∀ (J J' : Finset (Fin (r + 1))) j (hj : j ∈ J) (h : J ⊆ J'), letI := (P.ρ h).toRingHom.toAlgebra
      IsLocalization.Away (∏ k ∈ J', P.coordinateRatio hj k) (P.W J')) ∧
    (∀ J j (hj : j ∈ J), letI := (Sec.res f (P.UJ_le_U_of_mem hj)).toRingHom.toAlgebra
      IsLocalization.Away (∏ k ∈ J, P.t j k) (P.W J)) ∧
    (∀ J : Finset (Fin _), J.Nonempty → ∀ h, ((Proj.awayToSection (StandardGrading R r) (∏ k ∈ J, MvPolynomial.X k)) ≫
      P.π.appLE _ (P.ChartIntersection J) h).hom.Finite) ∧
    (∀ J : Finset (Fin _), J.Nonempty → Smooth f → Algebra.Smooth R (P.W J)) ∧
    (∀ J : Finset (Fin _), J.Nonempty → IsIntegral X → P.Indep → Nontrivial R → IsDomain (P.W J))
def ExistsChartedCover : Prop := ∀ {R : Type} [CommRing R] {X : SmallScheme₃} (f : X ⟶ Sp R) (d : ℕ), SP d f →
  ∃ (r : ℕ) (P : FiniteMapToProjectiveSpace f r), P.Charted d
def ProjectiveNoetherNormalization : Prop := ∀ {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {X : SmallScheme₃} (f : X ⟶ Sp R)
  (d : ℕ), SP d f → IsIntegral X → ∃ P : FiniteMapToProjectiveSpace f d, P.Indep
def form (R : Type) [CommRing R] {A : Type} [CommRing A] [Algebra R A] {d : ℕ} (w : A) (v : Fin d → A) :
    ⋀[A]^d Ω[A⁄R] := w • exteriorPower.ιMulti A d fun i => KaehlerDifferential.D R A (v i)
def TopFormFunctionalIntegral : Prop := ∀ {R : Type} [CommRing R] [IsDomain R] [CharZero R] {X : SmallScheme₃} (f : X ⟶ Sp R)
  (d : ℕ) (P : FiniteMapToProjectiveSpace f d), IsIntegral X → P.Indep →
  ∃ τ : (⋀[P.W Finset.univ]^d Ω[P.W Finset.univ⁄R]) →ₗ[R] R,
    (∀ J : Finset (Fin _), J.Nonempty → J ≠ Finset.univ → ∀ (w : P.W J) (v : Fin d → P.W J),
      τ (form R (P.ρ (Finset.subset_univ J) w) fun i => P.ρ (Finset.subset_univ J) (v i)) = 0) ∧
    τ (form R (∏ i : Fin d, P.coordinateRatio (Finset.mem_univ i.succ) 0)
      fun i => P.coordinateRatio (Finset.mem_univ 0) i.succ) ≠ 0
end PerfectRingCohomology
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry UnitarySimilitudeShimura HomogeneousLocalization
noncomputable section
namespace PerfectRingCohomology.T
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
variable {R : Type} [CommRing R] {X : SmallScheme₃} (f : X ⟶ Sp R)
theorem res_res {U V W : X.Opens} (h : V ≤ U) (h' : W ≤ V) (a : Sec f U) :
    Sec.res f h' (Sec.res f h a) = Sec.res f (h'.trans h) a := by
  change (X.presheaf.map (homOfLE h).op ≫ X.presheaf.map (homOfLE h').op).hom a = _
  rw [← Functor.map_comp]; rfl
theorem res_self {U : X.Opens} (h : U ≤ U) (a : Sec f U) : Sec.res f h a = a := by
  change (X.presheaf.map (𝟙 _)).hom a = _
  rw [CategoryTheory.Functor.map_id]; rfl
theorem basicOpen_section_restrict {U V : X.Opens} (h : V ≤ U) (a : Sec f U) :
    X.basicOpen (U := V) (Sec.res f h a) = V ⊓ X.basicOpen (U := U) a := X.basicOpen_res a (homOfLE h).op
theorem unit_res {U V : X.Opens} (h : V ≤ U) (a : Sec f U) (ha : V ≤ X.basicOpen (U := U) a) :
    IsUnit (Sec.res f h a) := by
  have := (X.toRingedSpace.isUnit_res_basicOpen (U := U) a).map (Sec.res f ha)
  exact (res_res f (X.basicOpen_le (U := U) a) ha a) ▸ this
theorem toSpec_res {U V : X.Opens} (h : V ≤ U) :
    V.toSpecΓ ≫ spectrumMap₂ (Sec.res f h).toRingHom = X.homOfLE h ≫ U.toSpecΓ :=
  Scheme.Opens.toSpecΓ_SpecMap_presheaf_map _ _ h
theorem toSpec_alg (U : X.Opens) : U.toSpecΓ ≫ spectrumMap₂ (algebraMap R (Sec f U)) = U.ι ≫ f := by
  change U.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ f.appLE ⊤ U _) = _
  rw [Spec.map_comp, Scheme.Opens.toSpecΓ_SpecMap_appLE_assoc]
  simp [Scheme.Hom.resLE]
theorem toSpec_pre (U : X.Opens) (a : Sec f U) :
    U.ι ''ᵁ (U.toSpecΓ ⁻¹ᵁ PrimeSpectrum.basicOpen (R := Γ(X, U)) a) = X.basicOpen (U := U) a := by
  rw [Scheme.Opens.toSpecΓ_preimage_basicOpen, Scheme.Hom.image_preimage_eq_opensRange_inf,
    Scheme.Opens.opensRange_ι, inf_eq_right.2 (X.basicOpen_le _)]
theorem toSpec_inj {A : Type} [CommRing A] (U : X.Opens) (a b : A →+* Sec f U)
    (h : U.toSpecΓ ≫ spectrumMap₂ a = U.toSpecΓ ≫ spectrumMap₂ b) : a = b := by
  have h2 := congrArg Scheme.Hom.appTop h
  simp only [Scheme.Hom.comp_appTop, Scheme.Opens.toSpecΓ_appTop] at h2
  erw [Scheme.ΓSpecIso_naturality_assoc, Scheme.ΓSpecIso_naturality_assoc] at h2
  rw [cancel_epi, cancel_mono] at h2
  exact congr(($h2).hom)
variable {r : ℕ} (π : X ⟶ PP R r)
def ψ (F : MvPolynomial (Fin (r + 1)) R) (V : X.Opens) (h : V ≤ π ⁻¹ᵁ Proj.basicOpen (StandardGrading R r) F) :
    Away (StandardGrading R r) F →+* Sec f V := (Proj.awayToSection (StandardGrading R r) F ≫ π.appLE _ V h).hom
theorem res_ψ (F) {V V' : X.Opens} (h) (h' : V' ≤ V) (a) :
    Sec.res f h' (ψ f π F V h a) = ψ f π F V' (h'.trans h) a := by
  change (Proj.awayToSection (StandardGrading R r) F ≫ π.appLE _ V h ≫ X.presheaf.map (homOfLE h').op).hom a = _
  rw [Scheme.Hom.appLE_map]; rfl
theorem ι_π (F) {n} (hF : F ∈ StandardGrading R r n) (hn : 0 < n) (V : X.Opens) (h) :
    V.toSpecΓ ≫ spectrumMap₂ (ψ f π F V h) ≫ Proj.awayι _ F hF hn = V.ι ≫ π := by
  change V.toSpecΓ ≫ Spec.map (Proj.awayToSection (StandardGrading R r) F ≫ π.appLE _ V h) ≫ _ = _
  rw [Spec.map_comp, Category.assoc, Scheme.Opens.toSpecΓ_SpecMap_appLE_assoc, Proj.awayι,
    ← Scheme.Hom.resLE_comp_ι _ h]
  congr 1
  rw [← Category.assoc, ← Category.assoc]
  change ((Proj.basicOpenIsoSpec _ F hF hn).hom ≫ _) ≫ _ = _
  rw [Iso.hom_inv_id, Category.id_comp]
theorem ψ_awayMap (F G x) {n} (hG : G ∈ StandardGrading R r n) (hx : x = F * G) (V : X.Opens) (h h') (a) :
    ψ f π x V h (awayMap _ hG hx a) = ψ f π F V h' a := by
  change (CommRingCat.ofHom (awayMap _ hG hx) ≫ Proj.awayToSection (StandardGrading R r) x ≫ π.appLE _ V h).hom a = _
  rw [Proj.awayMap_awayToSection_assoc, Scheme.Hom.map_appLE]; rfl
theorem ψ_alg (hπ : π ≫ ProjSpace.π R r = f) (j) (V : X.Opens) (h) (a : R) :
    ψ f π (MvPolynomial.X j) V h (algebraMap R _ a) = algebraMap R _ a := by
  have := toSpec_inj f V ((ψ f π (MvPolynomial.X j) V h).comp (algebraMap R _)) (algebraMap R _) (by
    rw [toSpec_alg, ← hπ, ← Category.assoc V.ι, ← ι_π f π _ (ProjSpace.X_mem_one R r j) one_pos V h,
      Category.assoc, Category.assoc, ProjSpace.awayι_comp_π, ← Spec.map_comp]; rfl)
  exact congr($this a)
theorem basicOpen_ψ (F G) {n m} (hF : F ∈ StandardGrading R r n) (hn : 0 < n) (hG : G ∈ StandardGrading R r m) (hm : 0 < m)
    (V : X.Opens) (h) : X.basicOpen (U := V) (ψ f π F V h (Away.isLocalizationElem hF hG)) =
      V ⊓ π ⁻¹ᵁ Proj.basicOpen (StandardGrading R r) G := by
  have e (W : X.Opens) : V ⊓ W = V.ι ''ᵁ (V.ι ⁻¹ᵁ W) := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, V.opensRange_ι]
  rw [← toSpec_pre, e,
    ← Scheme.Hom.comp_preimage, ← ι_π f π F hF hn V h, Scheme.Hom.comp_preimage,
    Scheme.Hom.comp_preimage, Proj.awayι_preimage_basicOpen _ hF hn hG hm]
  rfl
theorem aeval_hom {σ A : Type} [CommRing A] [Algebra R A] {G : MvPolynomial σ R} {n}
    (hG : G.IsHomogeneous n) (c : A) (x : σ → A) :
    MvPolynomial.aeval (fun i => c * x i) G = c ^ n * MvPolynomial.aeval x G := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have : ∑ i ∈ e.support, e i = n := by
    have := hG (MvPolynomial.mem_support_iff.mp he)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]; ring
theorem mk_eq (j) {n} (G) (hG : G ∈ StandardGrading R r (n • 1)) :
    Away.mk (StandardGrading R r) (ProjSpace.X_mem_one R r j) n G hG = MvPolynomial.aeval (ProjSpace.ratio R r j) G := by
  apply val_injective
  let L := Localization.Away (MvPolynomial.X j : MvPolynomial (Fin (r + 1)) R)
  let v : Away (StandardGrading R r) (MvPolynomial.X j) →ₐ[R] L := { algebraMap _ L with commutes' := fun _ => rfl }
  let c : L := Localization.mk 1 ⟨MvPolynomial.X j, Submonoid.mem_powers _⟩
  change _ = v _
  have h1 : (fun i => v (ProjSpace.ratio R r j i)) =
      fun i => c * IsScalarTower.toAlgHom R (MvPolynomial (Fin (r + 1)) R) L (MvPolynomial.X i) := by
    funext i
    change (ProjSpace.ratio R r j i).val = c * Localization.mk _ 1
    simp only [ProjSpace.ratio, c, Away.val_mk]
    erw [Localization.mk_mul]; simp
  rw [MvPolynomial.comp_aeval_apply, h1, aeval_hom (n := n) (by simpa using hG),
    ← MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_X_left_apply]
  change _ = c ^ n * Localization.mk _ 1
  simp only [c, Away.val_mk]
  erw [Localization.mk_pow, Localization.mk_mul]; simp
theorem awayMap_ratio_mul_awayMap_ratio (j k l : Fin (r + 1)) :
    awayMap _ (ProjSpace.X_mem_one R r k) rfl (ProjSpace.ratio R r j l) =
    awayMap _ (ProjSpace.X_mem_one R r k) rfl (ProjSpace.ratio R r j k) *
    awayMap _ (ProjSpace.X_mem_one R r j) (mul_comm _ _) (ProjSpace.ratio R r k l) := by
  apply val_injective
  simp only [ProjSpace.ratio, awayMap_mk, val_mul, Away.val_mk, Localization.mk_mul]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp; ring⟩
def ψa (hπ : π ≫ ProjSpace.π R r = f) (j) (V : X.Opens)
    (h : V ≤ π ⁻¹ᵁ Proj.basicOpen (StandardGrading R r) (MvPolynomial.X j)) :
    Away (StandardGrading R r) (MvPolynomial.X j) →ₐ[R] Sec f V :=
  { ψ f π (MvPolynomial.X j) V h with commutes' := ψ_alg f π hπ j V h }
theorem ψ_mk (hπ : π ≫ ProjSpace.π R r = f) (j) (V : X.Opens) (h) {n} (G) (hG) :
    ψ f π _ V h (Away.mk (StandardGrading R r) (ProjSpace.X_mem_one R r j) n G hG) =
      MvPolynomial.aeval (fun k => ψ f π _ V h (ProjSpace.ratio R r j k)) G := by
  rw [mk_eq]; exact MvPolynomial.comp_aeval_apply _ (ψa f π hπ j V h) G
theorem basicOpen_homogeneousForm_eq (hπ : π ≫ ProjSpace.π R r = f) (j) (V : X.Opens) (h) {n} (hn : 0 < n) (G)
    (hG : G ∈ StandardGrading R r n) :
    X.basicOpen (U := V) (MvPolynomial.aeval (fun k => ψ f π _ V h (ProjSpace.ratio R r j k)) G :
      Sec f V) = V ⊓ π ⁻¹ᵁ Proj.basicOpen (StandardGrading R r) G := by
  rw [← basicOpen_ψ f π _ G (ProjSpace.X_mem_one R r j) one_pos hG hn V h, ψ_mk f π hπ, pow_one]
theorem ψ_fin [IsFinite π] (F) {n} (hF : F ∈ StandardGrading R r n) (hn : 0 < n) (V : X.Opens) (h)
    (e : V = π ⁻¹ᵁ Proj.basicOpen (StandardGrading R r) F) : (ψ f π F V h).Finite := by
  subst e
  refine RingHom.Finite.comp (g := (π.appLE _ _ h).hom) ?_ (RingHom.Finite.of_surjective _
    (ConcreteCategory.bijective_of_isIso (Proj.basicOpenIsoAway _ F hF hn).hom).2)
  rw [← Scheme.Hom.app_eq_appLE]
  exact π.finite_app _ (Proj.isAffineOpen_basicOpen _ F hF hn)
theorem ringFormOfFiniteMap_holds : RingFormOfFiniteMap := by
  intro R _ X f r π _ hπ
  refine ⟨⟨π, ‹_›, hπ, _, fun _ => rfl, fun j k => ψ f π _ _ le_rfl (ProjSpace.ratio R r j k),
    fun _ _ => rfl, fun j => (Proj.isAffineOpen_basicOpen _ _ (ProjSpace.X_mem_one R r j) one_pos).preimage π,
    π.iSup_preimage_eq_top (Proj.iSup_basicOpen_eq_top _ _ (ProjSpace.irrelevant_le_span_X R r)),
    fun j => by rw [ProjSpace.ratio_self, map_one], fun j k => ?_, fun j k l V hj hk => ?_, fun j => ?_⟩, rfl⟩
  · rw [← basicOpen_homogeneousForm_eq f π hπ j _ le_rfl one_pos _ (ProjSpace.X_mem_one R r k), MvPolynomial.aeval_X]
  · have h : V ≤ π ⁻¹ᵁ Proj.basicOpen (StandardGrading R r) (MvPolynomial.X j * MvPolynomial.X k) := by
      rw [Proj.basicOpen_mul]; exact le_inf hj hk
    rw [res_ψ, res_ψ, res_ψ, ← ψ_awayMap f π _ _ _ (ProjSpace.X_mem_one R r k) rfl V h,
      ← ψ_awayMap f π _ _ _ (ProjSpace.X_mem_one R r k) rfl V h,
      ← ψ_awayMap f π _ _ _ (ProjSpace.X_mem_one R r j) (mul_comm _ _) V h, awayMap_ratio_mul_awayMap_ratio, map_mul]
  · have : (MvPolynomial.aeval fun k => ψ f π _ _ le_rfl (ProjSpace.ratio R r j k)) =
        (ψa f π hπ j _ le_rfl).comp (MvPolynomial.aeval (ProjSpace.ratio R r j)) :=
      (MvPolynomial.comp_aeval _ (ψa f π hπ j _ le_rfl)).symm
    rw [this]
    refine RingHom.Finite.comp (g := ψ f π _ _ le_rfl)
      (ψ_fin f π _ (ProjSpace.X_mem_one R r j) one_pos _ _ rfl) (RingHom.Finite.of_surjective _ ?_)
    have := ProjSpace.adjoin_range_ratio R r j
    rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.range_eq_top] at this
    exact this
end PerfectRingCohomology.T
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry UnitarySimilitudeShimura HomogeneousLocalization
noncomputable section
namespace PerfectRingCohomology.T
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
variable {R : Type} [CommRing R] {X : SmallScheme₃} {f : X ⟶ Sp R} {r : ℕ} (P : FiniteMapToProjectiveSpace f r)
theorem basicOpen_section_prod {U : X.Opens} {ι : Type} (s : Finset ι) (a : ι → Sec f U) :
    X.basicOpen (U := U) (∏ i ∈ s, a i : Sec f U) = U ⊓ s.inf fun i => X.basicOpen (U := U) (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.inf_empty, inf_top_eq]; exact X.basicOpen_one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.inf_insert]
    refine (X.basicOpen_mul (U := U) _ _).trans ?_
    rw [ih, inf_left_comm]
theorem loc_res {U V : X.Opens} (hU : IsAffineOpen U) (a : Sec f U) (h : V ≤ U)
    (e : V = X.basicOpen (U := U) a) :
    letI := (Sec.res f h).toRingHom.toAlgebra; IsLocalization.Away a (Sec f V) := by
  subst e; exact hU.isLocalization_basicOpen a
theorem UJ_eq_basicOpen_of_inf_eq (J J' : Finset (Fin (r + 1))) {j} {V : X.Opens} (hj : V ≤ P.U j) (e : V ⊓ P.ChartIntersection J' = P.ChartIntersection J) :
    P.ChartIntersection J = X.basicOpen (U := V) (∏ k ∈ J', Sec.res f hj (P.t j k) : Sec f V) := by
  rw [basicOpen_section_prod, ← e]
  simp only [basicOpen_section_restrict, P.bas]
  refine le_antisymm (le_inf inf_le_left (Finset.le_inf fun k hk => le_inf inf_le_left
    (le_inf (inf_le_left.trans hj) (inf_le_right.trans (P.UJ_le_U_of_mem hk)))))
    (le_inf inf_le_left (Finset.le_inf fun k hk => inf_le_right.trans ((Finset.inf_le hk).trans
      (inf_le_right.trans inf_le_right))))
theorem UJ_eq_basicOpen_of_mem {J : Finset (Fin (r + 1))} {j} (hj : j ∈ J) :
    P.ChartIntersection J = X.basicOpen (U := P.U j) (∏ k ∈ J, P.t j k : Sec f _) := by
  have := UJ_eq_basicOpen_of_inf_eq P J J (le_refl (P.U j)) (inf_eq_right.2 (P.UJ_le_U_of_mem hj))
  simpa only [res_self] using this
theorem isAffineOpen_UJ_of_nonempty {J : Finset (Fin (r + 1))} (h : J.Nonempty) : IsAffineOpen (P.ChartIntersection J) := by
  obtain ⟨j, hj⟩ := h
  rw [UJ_eq_basicOpen_of_mem P hj]; exact (P.aff j).basicOpen _
theorem UJ_eq_preimage_basicOpen_prod_X (J : Finset (Fin (r + 1))) :
    P.ChartIntersection J = P.π ⁻¹ᵁ Proj.basicOpen (StandardGrading R r) (∏ k ∈ J, MvPolynomial.X k) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [FiniteMapToProjectiveSpace.ChartIntersection]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Proj.basicOpen_mul, Scheme.Hom.preimage_inf, ← ih, ← P.U_eq]
    exact Finset.inf_insert
theorem from_alg {U : X.Opens} (hU : IsAffineOpen U) : hU.fromSpec ≫ f = spectrumMap₂ (algebraMap R (Sec f U)) := by
  rw [IsAffineOpen.fromSpec, Category.assoc, ← toSpec_alg, IsAffineOpen.isoSpec_inv_toSpecΓ_assoc]
theorem isPullback_restrict_fromSpec {U V W : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hW : IsAffineOpen W)
    (e : W = U ⊓ V) (h1 : W ≤ U) (h2 : W ≤ V) :
    IsPullback (spectrumMap₂ (Sec.res f h1).toRingHom) (spectrumMap₂ (Sec.res f h2).toRingHom) hU.fromSpec hV.fromSpec := by
  subst e
  refine (isPullback_opens_inf U V).of_iso hW.isoSpec hU.isoSpec hV.isoSpec (Iso.refl _) ?_ ?_ ?_ ?_
  · exact (toSpec_res f h1).symm
  · exact (toSpec_res f h2).symm
  · simp [IsAffineOpen.isoSpec_hom]
  · simp [IsAffineOpen.isoSpec_hom]
theorem sec_smooth [Smooth f] {U : X.Opens} (hU : IsAffineOpen U) : Algebra.Smooth R (Sec f U) := by
  have : Smooth (spectrumMap₂ (algebraMap R (Sec f U))) := by rw [← from_alg hU]; infer_instance
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)] at this
  exact RingHom.smooth_algebraMap.1 this
theorem nonempty_of {U : X.Opens} [Nontrivial (Sec f U)] : Nonempty U := by
  by_contra h
  have : U = ⊥ := by ext x; exact ⟨fun hx => (h ⟨⟨x, hx⟩⟩).elim, fun hx => hx.elim⟩
  subst this
  exact not_subsingleton (Sec f ⊥) (inferInstanceAs (Subsingleton Γ(X, ⊥)))
theorem nonempty_UJ_of_indep [IsIntegral X] [Nontrivial R] (h : P.Indep) (J : Finset (Fin (r + 1))) :
    Nonempty (P.ChartIntersection J) := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨⟨Classical.arbitrary X, trivial⟩⟩
  | insert i s hi ih =>
    have := (h i).algebraMap_injective.nontrivial
    obtain ⟨x, hx⟩ := nonempty_of (f := f) (U := P.U i)
    obtain ⟨y, hy⟩ := ih
    obtain ⟨z, hz⟩ := nonempty_preirreducible_inter (P.U i).2 (P.ChartIntersection s).2 ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨⟨z, by rw [FiniteMapToProjectiveSpace.ChartIntersection, Finset.inf_insert]; exact hz⟩⟩
theorem sec_dom [IsIntegral X] (U : X.Opens) [Nonempty U] : IsDomain (Sec f U) :=
  inferInstanceAs (IsDomain Γ(X, U))
theorem chartRingFunctoriality_holds : ChartRingFunctoriality := by
  intro R _ X f r P
  refine ⟨fun J => AlgHom.ext fun a => res_self f _ a, fun J J' J'' h h' => AlgHom.ext fun a =>
    res_res f _ _ a, UJ_eq_preimage_basicOpen_prod_X P, fun J hJ => isAffineOpen_UJ_of_nonempty P hJ, fun J hJ => from_alg _, fun J J' hJ hJ' =>
    isPullback_restrict_fromSpec _ _ (isAffineOpen_UJ_of_nonempty P (hJ.mono Finset.subset_union_left)) Finset.inf_union _ _,
    fun J J' j hj h => loc_res (isAffineOpen_UJ_of_nonempty P ⟨j, hj⟩) _ _ (UJ_eq_basicOpen_of_inf_eq P J' J' _ (inf_eq_right.2 (P.UJ_le_UJ_of_subset h))),
    fun J j hj => loc_res (P.aff j) _ _ (UJ_eq_basicOpen_of_mem P hj), fun J hJ h => ?_,
    fun J hJ _ => sec_smooth (isAffineOpen_UJ_of_nonempty P hJ), fun J _ _ h _ => ?_⟩
  · have := P.finπ
    refine ψ_fin f P.π _ (n := ∑ _k ∈ J, 1) ?_ (by simpa using hJ) _ h (UJ_eq_preimage_basicOpen_prod_X P J)
    exact SetLike.prod_mem_graded _ _ _ fun k _ => ProjSpace.X_mem_one R r k
  · have := nonempty_UJ_of_indep P h J
    exact sec_dom _
end PerfectRingCohomology.T
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry UnitarySimilitudeShimura HomogeneousLocalization
noncomputable section
namespace PerfectRingCohomology.T
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
variable {R : Type} [CommRing R] {X : SmallScheme₃} {f : X ⟶ Sp R} {r : ℕ}
theorem glue {ι : Type} (V : ι → X.Opens) (cov : ⨆ a, V a = ⊤) (a : ∀ α, Fin (r + 1) → Sec f (V α))
    (i : ι → Fin (r + 1)) (hu : ∀ α, IsUnit (a α (i α)))
    (hp : ∀ α β k l (W : X.Opens) (hα : W ≤ V α) (hβ : W ≤ V β),
      Sec.res f hα (a α k) * Sec.res f hβ (a β l) = Sec.res f hα (a α l) * Sec.res f hβ (a β k)) :
    ∃ π : X ⟶ PP R r, π ≫ ProjSpace.π R r = f ∧
      ∀ α k, V α ⊓ π ⁻¹ᵁ Proj.basicOpen (StandardGrading R r) (MvPolynomial.X k) = X.basicOpen (U := V α) (a α k) := by
  choose φ hφ using fun α => ProjSpace.exists_algHom_away_apply_ratio_eq R r (i α)
    (fun k => a α k * ↑(hu α).unit⁻¹) (by simp)
  let g : ∀ α, (V α).toScheme ⟶ PP R r := fun α => (V α).toSpecΓ ≫ spectrumMap₂ (φ α).toRingHom ≫
    Proj.awayι _ _ (ProjSpace.X_mem_one R r (i α)) one_pos
  have hg (α β) : X.homOfLE (inf_le_left : V α ⊓ V β ≤ _) ≫ g α = X.homOfLE inf_le_right ≫ g β := by
    simp only [g]
    rw [← Category.assoc, ← toSpec_res f, ← Category.assoc (X.homOfLE _), ← toSpec_res f,
      Category.assoc, Category.assoc]
    congr 1
    rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    have e := hp α β (i β) (i α) _ inf_le_left inf_le_right
    have e' (l) := hp α β l (i β) _ inf_le_left inf_le_right
    have e'' := hp α β (i α) (i β) _ inf_le_left inf_le_right
    refine ProjSpace.specMap_comp_awayInclusion_eq_of_forall_apply_ratio_mul_eq R r
      (Sec f (V α ⊓ V β)) (fun k => Sec.res f inf_le_left (a α k)) (i α) (i β) ((hu α).map _) ?_
      ((Sec.res f inf_le_left).comp (φ α)) ((Sec.res f inf_le_right).comp (φ β)) (fun l => ?_) fun l => ?_
    · exact isUnit_of_mul_isUnit_left (e'' ▸ ((hu α).map _).mul ((hu β).map _))
    · simp only [AlgHom.comp_apply, hφ, ← map_mul]; congr 1; rw [mul_assoc]; simp
    · simp only [AlgHom.comp_apply, hφ, map_mul]
      refine ((hu β).map (Sec.res f (inf_le_right : V α ⊓ V β ≤ _))).mul_right_cancel ?_
      rw [e' l]
      have : Sec.res f (inf_le_right : V α ⊓ V β ≤ _) ↑(hu β).unit⁻¹ *
        Sec.res f inf_le_right (a β (i β)) = 1 := by rw [← map_mul]; simp
      linear_combination (Sec.res f inf_le_right (a β l) * Sec.res f inf_le_left (a α (i β))) * this
  let 𝒰 := X.openCoverOfIsOpenCover V cov
  let π : X ⟶ PP R r := 𝒰.glueMorphisms g fun α β => by
    rw [← cancel_epi (isPullback_opens_inf (V α) (V β)).isoPullback.hom]
    erw [IsPullback.isoPullback_hom_fst_assoc, IsPullback.isoPullback_hom_snd_assoc]
    exact hg α β
  have hπ (α) : (V α).ι ≫ π = g α := 𝒰.ι_glueMorphisms _ _ α
  refine ⟨π, 𝒰.hom_ext _ _ fun α => ?_, fun α k => ?_⟩
  · change (V α).ι ≫ _ = (V α).ι ≫ _
    rw [← Category.assoc, hπ, ← toSpec_alg]
    simp only [g, Category.assoc]
    rw [ProjSpace.awayι_comp_π, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 3
    exact (φ α).comp_algebraMap
  · have e (W : X.Opens) : V α ⊓ W = (V α).ι ''ᵁ ((V α).ι ⁻¹ᵁ W) := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, (V α).opensRange_ι]
    have e2 : X.basicOpen (U := V α) (a α k) =
        X.basicOpen (U := V α) (φ α (Away.isLocalizationElem (ProjSpace.X_mem_one R r (i α))
          (ProjSpace.X_mem_one R r k))) := by
      rw [Away.isLocalizationElem, mk_eq, pow_one, MvPolynomial.aeval_X, hφ]
      refine Eq.symm ((X.basicOpen_mul (U := V α) _ _).trans ?_)
      rw [X.basicOpen_of_isUnit (U := V α) (Units.isUnit (hu α).unit⁻¹), inf_eq_left]
      exact X.basicOpen_le _
    rw [e2, ← toSpec_pre f, e, ← Scheme.Hom.comp_preimage, hπ]
    simp only [g]
    rw [Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage,
      Proj.awayι_preimage_basicOpen _ _ one_pos (ProjSpace.X_mem_one R r k) one_pos]
    rfl
def IsSec (P : FiniteMapToProjectiveSpace f r) (n : ℕ) (s : ∀ k, Sec f (P.U k)) : Prop :=
  ∀ k l (W : X.Opens) (hk : W ≤ P.U k) (hl : W ≤ P.U l),
    Sec.res f hk (s k) = Sec.res f hk (P.t k l) ^ n * Sec.res f hl (s l)
theorem newCov (P : FiniteMapToProjectiveSpace f r) {r' : ℕ} (n : ℕ) (s : Fin (r' + 1) → ∀ k, Sec f (P.U k))
    (hs : ∀ a, IsSec P n (s a)) (V : Fin (r' + 1) → X.Opens) (aff : ∀ a, IsAffineOpen (V a))
    (hV : ∀ a k, V a ⊓ P.U k = X.basicOpen (U := P.U k) (s a k)) (cov : ⨆ a, V a = ⊤) :
    ∃ P' : FiniteMapToProjectiveSpace f r', ∀ a, P'.U a = V a := by
  let B : Fin (r' + 1) × Fin (r + 1) → X.Opens := fun x => V x.1 ⊓ P.U x.2
  have hB : ⨆ x, B x = ⊤ := by
    simp only [B]; rw [iSup_prod]; simp only [← inf_iSup_eq, P.cov, inf_top_eq, cov]
  obtain ⟨π, hπ, h⟩ := glue (f := f) B hB (fun x b => Sec.res f inf_le_right (s b x.2)) (fun x => x.1)
    (fun x => unit_res f _ _ (hV _ _).le) (fun x y k l W hx hy => by
      beta_reduce
      erw [res_res, res_res, res_res, res_res]
      rw [hs k x.2 y.2 W _ (hy.trans inf_le_right), hs l x.2 y.2 W _ (hy.trans inf_le_right)]; ring)
  have e (a) : π ⁻¹ᵁ Proj.basicOpen (StandardGrading R r') (MvPolynomial.X a) = V a := by
    have h2 (x) : B x ⊓ π ⁻¹ᵁ Proj.basicOpen (StandardGrading R r') (MvPolynomial.X a) = B x ⊓ V a := by
      rw [h, basicOpen_section_restrict, ← hV]
      exact le_antisymm (inf_le_inf_left _ inf_le_left) (le_inf inf_le_left (le_inf inf_le_right
        (inf_le_left.trans inf_le_right)))
    rw [← top_inf_eq (V a), ← hB, iSup_inf_eq]; simp only [← h2]
    rw [← iSup_inf_eq, hB, top_inf_eq]
  have := P.finπ
  have : IsProper f := by rw [← P.hπ]; infer_instance
  have : IsProper (π ≫ ProjSpace.π R r') := by rwa [hπ]
  have : IsProper π := IsProper.of_comp π (ProjSpace.π R r')
  have : IsAffineHom π := by
    refine isAffineHom_of_forall_exists_isAffineOpen _ fun x => ?_
    have hx : x ∈ ⨆ j, Proj.basicOpen (StandardGrading R r') (MvPolynomial.X j) := by
      rw [Proj.iSup_basicOpen_eq_top _ _ (ProjSpace.irrelevant_le_span_X R r')]; trivial
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1 hx
    exact ⟨_, hj, Proj.isAffineOpen_basicOpen _ _ (ProjSpace.X_mem_one R r' j) one_pos, e j ▸ aff j⟩
  obtain ⟨P', rfl⟩ := ringFormOfFiniteMap_holds f r' π (IsFinite.iff_isProper_and_isAffineHom.2 ⟨‹_›, ‹_›⟩) hπ
  exact ⟨P', fun a => (P'.U_eq a).trans (e a)⟩
end PerfectRingCohomology.T
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry UnitarySimilitudeShimura CharactersWithLocalConditions NumberField IsDedekindDomain
noncomputable section
namespace PerfectRingCohomology
def Pieces {R Ω : Type} [CommRing R] [CommRing Ω] {X : SmallScheme₃} (f : X ⟶ Sp R) (φ : R →+* Ω) (d : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (V : I → X.Opens), ⨆ i, V i = ⊤ ∧ (∀ i j, i ≠ j → V i ⊓ V j = ⊥) ∧
    ∀ i, SP d ((V i).ι ≫ f) ∧ IsIntegral (V i) ∧ IsIntegral (bc ((V i).ι ≫ f) φ)
def SmoothProjectiveBaseChange : Prop := ∀ {R R₁ : Type} [CommRing R] [CommRing R₁] {X X₁ : SmallScheme₃} (f : X ⟶ Sp R) (ψ : R →+* R₁)
  (a : X₁ ⟶ X) (f₁ : X₁ ⟶ Sp R₁) (d : ℕ), IsPullback a f₁ f (spectrumMap₂ ψ) → SP d f → SP d f₁
def NormalDomainExtension : Prop := ∀ {R Ω : Type} [CommRing R] [Field Ω] {X : SmallScheme₃} (f : X ⟶ Sp R) (φ : R →+* Ω) (d : ℕ),
  SP d f → ∃ S : Finset Ω, ∀ (R₁ : Type) [CommRing R₁] [IsDomain R₁] [IsIntegrallyClosed R₁]
    (ψ : R →+* R₁) (φ₁ : R₁ →+* Ω), Function.Injective φ₁ → φ₁.comp ψ = φ →
    (∀ s ∈ S, ∃ a b, φ₁ b ≠ 0 ∧ s * φ₁ b = φ₁ a) →
    ∀ {X₁ : SmallScheme₃} (a : X₁ ⟶ X) (f₁ : X₁ ⟶ Sp R₁), IsPullback a f₁ f (spectrumMap₂ ψ) → Pieces f₁ φ₁ d
def NormalDomainExtensionAtPlace : Prop := ∀ (k : Fld) [FiniteDimensional ℚ k] (w : HeightOneSpectrum (𝓞 k)) (v : Over k w)
  {X : SmallScheme₃} (f : X ⟶ Sp (LocalizedIntegers w)) (d : ℕ), SP d f →
  ∃ (k₁ : Fld) (_ : k ≤ k₁) (_ : FiniteDimensional ℚ k₁) (w₁ : HeightOneSpectrum (𝓞 k₁)) (v₁ : Over k₁ w₁)
    (ψ : LocalizedIntegers w →+* LocalizedIntegers w₁), v₁.P = v.P ∧ (LocalizedIntegers.toQ w₁).comp ψ = LocalizedIntegers.toQ w ∧
    Pieces (pullback.snd f (spectrumMap₂ ψ)) (LocalizedIntegers.toQ w₁) d
end PerfectRingCohomology
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry UnitarySimilitudeShimura
noncomputable section
namespace PerfectRingCohomology.T
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
theorem smooth_projective_base_change : SmoothProjectiveBaseChange := by
  intro R R₁ _ _ X X₁ f ψ a f₁ d h ⟨h1, M, i, hi, hπ⟩
  have := smoothOfRelativeDimension_isStableUnderBaseChange d
  refine ⟨MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension d) h h1, ?_⟩
  let _ := ψ.toAlgebra
  have hP := ProjSpace.isPullback_map R R₁ M
  let j := hP.lift (a ≫ i) f₁ (by rw [Category.assoc, hπ]; exact h.w)
  have e : j ≫ ProjSpace.π R₁ M = f₁ := hP.lift_snd _ _ _
  refine ⟨M, j, MorphismProperty.of_isPullback (P := @IsFinite) (IsPullback.of_bot (v₁₁ := j) (v₁₂ := i) (h₁₁ := a)
    (by rw [e, hπ]; exact h) (hP.lift_fst _ _ _).symm hP) hi, e⟩
theorem stalk_dom {R : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] {X : SmallScheme₃} (f : X ⟶ Sp R)
    [Smooth f] (x : X) : IsDomain (X.presheaf.stalk x) := by
  let e := (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv
  have : IsDomain Γ(Sp R, ⊤) := e.toMulEquiv.isDomain
  have : IsIntegrallyClosed Γ(Sp R, ⊤) := IsIntegrallyClosed.of_equiv e.symm
  exact (Smooth.isDomain_and_isIntegrallyClosed_stalk f x).1
theorem comp_eq {X : SmallScheme₃} (hd : ∀ x : X, IsDomain (X.presheaf.stalk x)) {Z Z' : Set X}
    (h : Z ∈ irreducibleComponents X) (h' : Z' ∈ irreducibleComponents X) {x} (hx : x ∈ Z) (hx' : x ∈ Z') :
    Z = Z' := by
  have := hd x
  have hG : IsIrreducible (closure {y : X | y ⤳ x}) := by
    rw [← Scheme.range_fromSpecStalk, ← Set.image_univ]
    exact ((IrreducibleSpace.isIrreducible_univ _).image _
      (X.fromSpecStalk x).continuous.continuousOn).closure
  have key {Z : Set X} (h : Z ∈ irreducibleComponents X) (hx : x ∈ Z) : Z = closure {y : X | y ⤳ x} := by
    have hg := h.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ h)
    have : Z ⊆ closure {y : X | y ⤳ x} :=
      hg.def ▸ closure_mono (Set.singleton_subset_iff.2 (hg.specializes hx))
    exact this.antisymm (h.2 hG this)
  rw [key h hx, key h' hx']
theorem comp_open {X : SmallScheme₃} (hd : ∀ x : X, IsDomain (X.presheaf.stalk x)) {I : Type} [Finite I]
    (Z : I → Set X) (h : ∀ i, Z i ∈ irreducibleComponents X) (hc : ∀ x, ∃ i, x ∈ Z i) (i) : IsOpen (Z i) := by
  have : (Z i)ᶜ = ⋃ j : {j // Z j ≠ Z i}, Z j := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_iUnion]
    refine ⟨fun hx => ?_, fun ⟨j, hj⟩ hx => j.2 (comp_eq hd (h _) (h _) hj hx)⟩
    obtain ⟨j, hj⟩ := hc x
    exact ⟨⟨j, fun e => hx (e ▸ hj)⟩, hj⟩
  rw [← isClosed_compl_iff, this]
  exact isClosed_iUnion_of_finite fun j => isClosed_of_mem_irreducibleComponents _ (h _)
theorem int_open {X : SmallScheme₃} (hd : ∀ x : X, IsDomain (X.presheaf.stalk x)) (V : X.Opens)
    (h : IsIrreducible (V : Set X)) : IsIntegral V := by
  have : IrreducibleSpace V := isIrreducible_iff_irreducibleSpace.mp h
  have : IsReduced X := isReduced_of_isReduced_stalk X
  exact isIntegral_of_irreducibleSpace_of_isReduced _
theorem smoothProper_clopen {R : Type} [CommRing R] {X : SmallScheme₃} {f : X ⟶ Sp R} {d} (h : SP d f) (V : X.Opens)
    (hV : IsClosed (V : Set X)) : SP d (V.ι ≫ f) := by
  obtain ⟨h1, M, i, hi, hπ⟩ := h
  have : IsClosedImmersion V.ι := .of_isPreimmersion _ (by rwa [V.range_ι])
  have h2 : SmoothOfRelativeDimension (0 + d) (V.ι ≫ f) := inferInstance
  exact ⟨zero_add d ▸ h2, M, V.ι ≫ i, inferInstance, by rw [Category.assoc, hπ]⟩
theorem denseRange_baseChange_of_smooth {R Ω : Type} [CommRing R] [IsDomain R] [Field Ω] {X Y : SmallScheme₃} (f : X ⟶ Sp R) [Smooth f]
    (φ : R →+* Ω) (hφ : Function.Injective φ) {g : Y ⟶ X} {s : Y ⟶ Sp Ω} (h : IsPullback g s f (spectrumMap₂ φ)) :
    DenseRange g := by
  refine dense_iff_inter_open.2 fun U hU ⟨x, hx⟩ => ?_
  have h1 : IsOpen (f '' U) := f.isOpenMap U hU
  let p : Sp Ω := (⊥ : PrimeSpectrum Ω)
  have h2 : spectrumMap₂ φ p = (⊥ : PrimeSpectrum R) := PrimeSpectrum.ext (Ideal.comap_bot_of_injective φ hφ)
  have h3 : spectrumMap₂ φ p ⤳ f x := by
    rw [h2]; exact (PrimeSpectrum.le_iff_specializes _ _).1 bot_le
  obtain ⟨y, hy, e⟩ := h3.mem_open h1 ⟨x, hx, rfl⟩
  obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback h y p e
  exact ⟨y, hy, z, hz⟩
end PerfectRingCohomology.T
end
end
