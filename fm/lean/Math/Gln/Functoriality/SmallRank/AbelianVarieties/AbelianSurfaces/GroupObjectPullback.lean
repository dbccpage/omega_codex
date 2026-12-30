import Gln.Functoriality.SmallRank.Statements.AbelianSurfaces.GoodPrimes
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSurfaces.WeilBound
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RelativeGroupLaw.JacobianGroupObject
import Gln.Functoriality.SmallRank.GaloisRepresentations.AbelianSurfaces.SystemDefs
import Gln.Functoriality.SmallRank.NumberFields.QuadraticCMExtensions.GaloisGroups
import Gln.Functoriality.SmallRank.GaloisRepresentations.AbelianSurfaces.OrdinaryPieces
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.EqualTracesConjugate
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.QuadraticDescent
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.TorsionFields
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSurfaces.QuasiProjective
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GroupLawDescent.JacobianAbelianSchemeFinitelyGeneratedModel
import Gln.Functoriality.SmallRank.GaloisRepresentations.AbelianSurfaces.IdelicHilbertNinety
section
open CategoryTheory Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.Functor
open scoped MonObj Obj MonoidalCategory
noncomputable section
namespace AbelianSurfaceModularity
namespace GroupObjectPullbackPoints

section Tr
variable {S' S : Scheme.{0}} (w : S' ⟶ S) (M : Over S) [MonObj M]

def tr {T : Over S'} (a : T ⟶ (Over.pullback w).obj M) : Over.mk (T.hom ≫ w) ⟶ M :=
  Over.homMk (a.left ≫ pullback.fst M.hom w) (by
    have h := Over.w a
    simp only [Over.mk_hom, Category.assoc, pullback.condition]
    rw [← Category.assoc]
    exact congrArg (· ≫ w) h)

theorem tr_mul {T : Over S'} (a b : T ⟶ (Over.pullback w).obj M) :
    tr w M (a * b) = tr w M a * tr w M b := by
  apply Over.OverMorphism.ext
  rw [Hom.mul_def, Hom.mul_def, Functor.obj.μ_def]
  have key : (lift a b).left ≫ (LaxMonoidal.μ (Over.pullback w) M M).left ≫
      pullback.fst (M ⊗ M).hom w = (lift (tr w M a) (tr w M b)).left := by
    apply pullback.hom_ext
    · simp only [Category.assoc, Over.lift_left]
      erw [Over.μ_pullback_left_fst_fst]
      simp only [tr, Over.homMk_left]
      erw [pullback.lift_fst_assoc, pullback.lift_fst]
    · simp only [Category.assoc, Over.lift_left]
      erw [Over.μ_pullback_left_fst_snd]
      simp only [tr, Over.homMk_left]
      erw [pullback.lift_snd_assoc, pullback.lift_snd]
  have hm : ((Over.pullback w).map μ[M]).left ≫ pullback.fst M.hom w = pullback.fst (M ⊗ M).hom w ≫ μ[M].left :=
    pullback.lift_fst _ _ _
  change ((lift a b).left ≫ (LaxMonoidal.μ (Over.pullback w) M M).left ≫ ((Over.pullback w).map μ[M]).left) ≫ _ =
    (lift (tr w M a) (tr w M b)).left ≫ μ[M].left
  rw [← key]
  simp only [Category.assoc, hm]
end Tr

theorem isMonHom_of {P A : Over (Spec (.of ℚ))} [MonObj P] [GrpObj A] (f : P ⟶ A)
    (h : ∀ (T : Over (Spec (.of ℚ))) (a b : T ⟶ P), (a * b) ≫ f = (a ≫ f) * (b ≫ f)) : IsMonHom f where
  one_hom := by
    have h1 := h _ (1 : 𝟙_ _ ⟶ P) 1
    rw [mul_one, left_eq_mul] at h1
    simpa [Hom.one_def] using h1
  mul_hom := by
    have h1 := h _ (fst P P) (snd P P)
    rw [Hom.mul_def, Hom.mul_def, lift_fst_snd, Category.id_comp, lift_fst_comp_snd_comp] at h1
    exact h1
end GroupObjectPullbackPoints
end AbelianSurfaceModularity
end
end
section
open CategoryTheory Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.Functor
open scoped MonObj Obj MonoidalCategory
noncomputable section
namespace AbelianSurfaceModularity
namespace GroupObjectPullbackPoints

@[reducible] def gr (A : Over (Spec (.of ℚ))) [GrpObj A] : GrpObj (Over.mk A.hom) := ‹GrpObj A›
attribute [local instance] gr

theorem good_aux (A : Over (Spec (.of ℚ))) [GrpObj A] (v : RamanujanSelberg.Pl ℚ) {R : Type} [CommRing R] [Algebra R ℚ]
    {X₀ : Scheme.{0}} {f₀ : X₀ ⟶ Spec (.of R)} (L₀ : RelativeGroupLaw R f₀) {π : A.left ⟶ X₀}
    (hπ : IsPullback π A.hom f₀ (Spec.map (CommRingCat.ofHom (algebraMap R ℚ))))
    (hs : SmoothOfRelativeDimension 2 f₀) (hp : IsProper f₀) (hc : GeometricallyConnected f₀)
    (hm : ∀ {T' : Scheme.{0}} (t : T' ⟶ Spec (.of ℚ)) (x y : SchemeHomOver t A.hom),
      ((relativeGroupLawOfGrpObj ℚ A.hom).mul t x y).1 ≫ π =
        (L₀.mul (t ≫ Spec.map (CommRingCat.ofHom (algebraMap R ℚ)))
          ⟨x.1 ≫ π, by rw [Category.assoc, hπ.w, ← Category.assoc, x.2]⟩
          ⟨y.1 ≫ π, by rw [Category.assoc, hπ.w, ← Category.assoc, y.2]⟩).1)
    (φ : R →+* IntegersLocalizedAtPrime v) (hφ : (algebraMap (IntegersLocalizedAtPrime v) ℚ).comp φ = algebraMap R ℚ) : Good A v := by
  obtain ⟨g, hg, -, -⟩ := L₀.exists_grpObj_eq
  let := g
  let j : Spec (.of (IntegersLocalizedAtPrime v)) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom φ)
  let w : Spec (.of ℚ) ⟶ Spec (.of (IntegersLocalizedAtPrime v)) := Spec.map (CommRingCat.ofHom (algebraMap (IntegersLocalizedAtPrime v) ℚ))
  have hj : w ≫ j = Spec.map (CommRingCat.ofHom (algebraMap R ℚ)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hφ]
  have h1 : IsPullback (pullback.fst (pullback.snd f₀ j) w ≫ pullback.fst f₀ j) (pullback.snd (pullback.snd f₀ j) w) f₀
      (Spec.map (CommRingCat.ofHom (algebraMap R ℚ))) :=
    hj ▸ (IsPullback.of_hasPullback _ _).paste_horiz (IsPullback.of_hasPullback _ _)
  let e' := h1.isoIsPullback _ _ hπ
  have e1 : e'.hom ≫ π = pullback.fst (pullback.snd f₀ j) w ≫ pullback.fst f₀ j := h1.isoIsPullback_hom_fst _ _ hπ
  have e2 : e'.hom ≫ A.hom = pullback.snd (pullback.snd f₀ j) w := h1.isoIsPullback_hom_snd _ _ hπ
  let e : (Over.pullback w).obj ((Over.pullback j).obj (Over.mk f₀)) ≅ A := Over.isoMk e' e2
  have hst := smoothOfRelativeDimension_isStableUnderBaseChange (n := 2)
  refine ⟨(Over.pullback j).obj (Over.mk f₀), inferInstance, MorphismProperty.of_isPullback (.of_hasPullback f₀ j) hs,
    inferInstanceAs (IsProper (pullback.snd f₀ j)), inferInstanceAs (GeometricallyConnected (pullback.snd f₀ j)), e, ?_⟩
  apply isMonHom_of
  intro T a b
  apply Over.OverMorphism.ext
  apply hπ.hom_ext
  · have k1 : tr j (Over.mk f₀) (tr w _ (a * b)) = tr j (Over.mk f₀) (tr w _ a) * tr j (Over.mk f₀) (tr w _ b) := by
      rw [tr_mul, tr_mul]
    have k4 := congrArg Subtype.val (hg ((T.hom ≫ w) ≫ j) (tr j (Over.mk f₀) (tr w _ a)) (tr j (Over.mk f₀) (tr w _ b)))
    have k3 := hm T.hom ⟨(a ≫ e.hom).left, by simpa using Over.w (a ≫ e.hom)⟩
      ⟨(b ≫ e.hom).left, by simpa using Over.w (b ≫ e.hom)⟩
    have k5 : ∀ c : T ⟶ (Over.pullback w).obj ((Over.pullback j).obj (Over.mk f₀)),
        (c ≫ e.hom).left ≫ π = (tr j (Over.mk f₀) (tr w _ c)).left := fun c => by
      change (c.left ≫ e'.hom) ≫ π = (c.left ≫ pullback.fst _ _) ≫ pullback.fst _ _
      rw [Category.assoc, e1, Category.assoc]
      rfl
    refine (k5 _).trans ?_
    rw [k1, Hom.mul_def]
    refine k4.trans (.trans ?_ k3.symm)
    exact AbelianVarietySpreadingOut.mul_congr L₀ (by rw [Category.assoc, hj]) _ _ _ _ (k5 a).symm (k5 b).symm
  · rw [Over.w, Over.w]
end GroupObjectPullbackPoints
end AbelianSurfaceModularity
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open EllipticTateModule (IsOpenKernelHom ez um IsComplexConjugation₄ SplC normOfPlaceUnder IsQuadraticExtensionFld Full)
open scoped Classical Matrix Pointwise
noncomputable section
namespace AbelianSurfaceModularity
namespace SystemCharacterData
structure QuadraticEndomorphismCaseData (S : Sys) (F k M : Fld) (t v : S.E) (b b' : ℤ) (c : G) (δ δ' : M) (χ : G → M) (n : ℕ) : Prop where
  st : S.IsTraceZeroSquareRoot t b
  sv : S.IsTraceZeroSquareRoot v b'
  cc : IsComplexConjugation₄ c
  cv : S.a c v = v
  vt : v * t = -(t * v)
  qd : IsQuadraticExtensionFld ⊥ F
  cF : c ∉ Gal F
  pos : ∀ g ∈ Gal F, S.a g t = t
  neg : ∀ g, g ∉ Gal F → S.a g t = -t
  fdM : FiniteDimensional ℚ M
  dd : δ ^ 2 = b
  dd' : δ' ^ 2 = b'
  hom : IsHom (Gal F) χ
  n0 : 0 < n
  pw : ∀ g, χ g ^ n = 1
  fdk : FiniteDimensional ℚ k
  le : F ≤ k
  triv : ∀ g ∈ Gal k, χ g = 1 ∧ S.a g v = v
  rel : ∀ g ∈ Gal F, ∃ m x y : ℤ, m ≠ 0 ∧ m • S.a g v = x • v + y • (t * v) ∧ m * χ (c * g * c) = χ g * (x + y * δ)
def DescentCharacterExists : Prop := ∀ S : Sys, S.SystemConsequences → S.Gamma → ∃ F k M t v b b' c δ δ' χ n, QuadraticEndomorphismCaseData S F k M t v b b' c δ δ' χ n
def InducedRepresentationModular : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (F : Fld) (c : G) (θ : G → (Ql l)ˣ), IsQuadraticExtensionFld ⊥ F → IsComplexConjugation₄ c →
  c ∉ Gal F → IsOpenKernelHom (Gal F) θ → (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ g ∈ Ine P ⊓ Gal F, θ g = 1) →
  ∃ I : Rep 2 (Ql l), IsHom (Gal ⊥) I ∧ IsPureOfWeight₅ 0 ⊥ I ∧ Mod 0 ι ⊥ I ∧
    ∀ g, (I g).val.trace = if g ∈ Gal F then (θ g : Ql l) + θ (c * g * c) else 0
def CoefficientIntegralityPurity : Prop := ∀ (l : ℕ) [Fact l.Prime] (M : Fld) (lam : M →+* ℚ_[l]) (a d : M) (Q : ℤ[X]) (q N : ℕ), 0 < N →
  Q.Monic → Pure q Q → (∀ z : Ql l, z ^ 2 - algebraMap ℚ_[l] (Ql l) (lam a) * z + algebraMap ℚ_[l] (Ql l) (lam d) = 0 →
    ∃ y : Ql l, aeval y Q = 0 ∧ z ^ N = y ^ N) →
  (IsIntegral ℤ a ∧ IsIntegral ℤ d) ∧ ∀ (σ : M →+* ℂ) (α : ℂ), α ^ 2 - σ a * α + σ d = 0 → ‖α‖ = √q
end SystemCharacterData
end AbelianSurfaceModularity
end
end
section
open Polynomial Matrix
noncomputable section
namespace AbelianSurfaceModularity
namespace GammaCaseSystemMember

theorem ext_hom {Γ A : Type} [Group Γ] [Monoid A] (H : Subgroup Γ) (c : Γ) (s : Γ → A) (cc : c * c = 1) (cH : c ∉ H)
    (two : ∀ g h, g ∉ H → h ∉ H → g * h ∈ H) (h1 : ∀ g, ∀ h ∈ H, s (g * h) = s g * s h) (h2 : s c * s c = s 1)
    (h3 : ∀ g ∈ H, s g * s c = s c * s (c * g * c)) (g h : Γ) : s (g * h) = s g * s h := by
  by_cases hh : h ∈ H
  · exact h1 g h hh
  have k : ∀ x, c * (c * x) = x := fun x => by rw [← mul_assoc, cc, one_mul]
  have n : ∀ x ∈ H, c * x * c ∈ H := fun x hx => two _ _ (fun e => cH ((H.mul_mem_cancel_right hx).1 e)) cH
  have hc : ∀ x, s (x * c) = s x * s c := fun x => by
    by_cases hx : x ∈ H
    · rw [h3 x hx, ← h1 _ _ (n x hx), mul_assoc c x c, k]
    · have := two _ _ cH hx
      conv_rhs => rw [← k x, h1 _ _ this, mul_assoc, h3 _ this, ← mul_assoc, h2, ← h1 _ _ (n _ this), one_mul, k]
  have := two _ _ cH hh
  conv_rhs => rw [← k h, h1 _ _ this, ← mul_assoc, ← hc, ← h1 _ _ this, mul_assoc, k]

theorem split {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [CharZero R] (e : SquareMatrix₄ 4 R) (he : e * e = e)
    (ht : e.trace = 2) : ∃ (j : Matrix (Fin 4) (Fin 2) R) (p : Matrix (Fin 2) (Fin 4) R), p * j = 1 ∧ j * p = e := by
  obtain ⟨r, B⟩ := Submodule.basisOfPid (Pi.basisFun R (Fin 4)) (LinearMap.range e.toLin')
  let j := LinearMap.toMatrix' ((LinearMap.range e.toLin').subtype ∘ₗ B.equivFun.symm.toLinearMap)
  let p := LinearMap.toMatrix' (B.equivFun.toLinearMap ∘ₗ e.toLin'.rangeRestrict)
  have h1 : p * j = 1 := by
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    refine congrArg _ (LinearMap.ext fun w => ?_)
    obtain ⟨y, hy⟩ := (B.equivFun.symm w).2
    have : e.toLin'.rangeRestrict (B.equivFun.symm w) = B.equivFun.symm w :=
      Subtype.ext (by rw [← hy]; simp [he])
    exact (congrArg B.equivFun this).trans (B.equivFun.apply_symm_apply w)
  have h2 : j * p = e := by
    rw [← LinearMap.toMatrix'_comp]
    refine (congrArg _ (LinearMap.ext fun w => ?_)).trans (LinearMap.toMatrix'_toLin' e)
    exact congrArg Subtype.val (B.equivFun.symm_apply_apply _)
  have h3 : r = 2 := by
    rw [← h2, trace_mul_comm, h1] at ht
    simpa using (Nat.cast_injective (R := R)) (by simpa using ht : ((r : ℕ) : R) = ((2 : ℕ) : R))
  subst h3
  exact ⟨j, p, h1, h2⟩

section
variable {K : Type} [Field K] {m n : ℕ}
theorem root_iff (A : SquareMatrix₄ n K) (z : K) : z ∈ A.charpoly.roots ↔ (scalar (Fin n) z - A).det = 0 := by
  rw [mem_roots A.charpoly_monic.ne_zero, IsRoot, eval_charpoly]

theorem root_sub {A : SquareMatrix₄ n K} {B : SquareMatrix₄ m K} {j : Matrix (Fin n) (Fin m) K} {p : Matrix (Fin m) (Fin n) K}
    (h : p * j = 1) (e : A * j = j * B) {z : K} (hz : z ∈ B.charpoly.roots) : z ∈ A.charpoly.roots := by
  rw [root_iff, ← exists_mulVec_eq_zero_iff] at hz ⊢
  obtain ⟨w, w0, hw⟩ := hz
  refine ⟨j *ᵥ w, fun h0 => w0 (by rw [← one_mulVec w, ← h, ← mulVec_mulVec, h0, mulVec_zero]), ?_⟩
  have : (scalar (Fin n) z - A) * j = j * (scalar (Fin m) z - B) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, e, scalar_apply, scalar_apply, ← smul_eq_diagonal_mul, ← smul_eq_mul_diagonal]
  rw [mulVec_mulVec, this, ← mulVec_mulVec, hw, mulVec_zero]

theorem sq_fac (A : SquareMatrix₄ n K) (y : K) :
    (scalar (Fin n) (y ^ 2) - A * A).det = (scalar (Fin n) y - A).det * (scalar (Fin n) y + A).det := by
  rw [← det_mul, map_pow, sub_mul, mul_add, mul_add, (scalar_commute y (fun _ => Commute.all _ _) A).eq, sq]
  congr 1; abel

theorem root_pow [IsAlgClosed K] {A : SquareMatrix₄ n K} {B : SquareMatrix₄ m K} {j : Matrix (Fin n) (Fin m) K} {p : Matrix (Fin m) (Fin n) K}
    (h : p * j = 1) {x : K} {N : ℕ} (hN : 0 < N) (hx : x ^ N = 1) (e : (x • (A * A)) * j = j * (B * B)) {z : K}
    (hz : z ∈ B.charpoly.roots) : ∃ y ∈ A.charpoly.roots, z ^ (2 * N) = y ^ (2 * N) := by
  have x0 : x ≠ 0 := fun h => by simp [h, hN.ne'] at hx
  have h1 := root_sub h e (z := z ^ 2) (by rw [root_iff, sq_fac, (root_iff _ _).1 hz, zero_mul])
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (z ^ 2 / x) two_pos
  have hz : z ^ 2 = x * y ^ 2 := by rw [hy]; field_simp
  have h2 : scalar (Fin n) (z ^ 2) - x • (A * A) = x • (scalar (Fin n) (y ^ 2) - A * A) := by
    rw [smul_sub, hz, map_mul, scalar_apply x, ← smul_eq_diagonal_mul]
  rw [root_iff, h2, det_smul, sq_fac] at h1
  have h3 : z ^ (2 * N) = y ^ (2 * N) := by rw [pow_mul, hz, mul_pow, hx, one_mul, pow_mul]
  rcases mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ x0)) with h | h
  · exact ⟨y, (root_iff _ _).2 h, h3⟩
  · refine ⟨-y, (root_iff _ _).2 ?_, by rw [h3, Even.neg_pow (even_two_mul N)]⟩
    rw [map_neg, sub_eq_add_neg, ← neg_add, det_neg, h, mul_zero]
end

theorem two_mul_det_eq_trace_sq_sub {R : Type} [CommRing R] (A : SquareMatrix₄ 2 R) : 2 * A.det = A.trace ^ 2 - (A * A).trace := by
  simp only [det_fin_two, trace_fin_two, mul_apply, Fin.sum_univ_two]; ring

theorem tr0 {R : Type} [CommRing R] [IsDomain R] [CharZero R] {T A : SquareMatrix₄ 4 R} {b : ℤ} (hb : b ≠ 0) (hT : T * T = b)
    (h : T * A = -(A * T)) : A.trace = 0 := by
  have e : (T * (T * A)).trace = -(T * (T * A)).trace := by
    conv_lhs => rw [h, mul_neg, trace_neg, ← mul_assoc, trace_mul_comm]
  rw [← mul_assoc, hT, ← zsmul_eq_mul, trace_smul, zsmul_eq_mul, eq_neg_iff_add_eq_zero, ← two_mul] at e
  simpa [hb] using e

end GammaCaseSystemMember
end AbelianSurfaceModularity
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open EllipticTateModule (IsOpenKernelHom ez um IsComplexConjugation₄ SplC normOfPlaceUnder IsQuadraticExtensionFld Full)
open scoped Classical Matrix Pointwise
noncomputable section
namespace AbelianSurfaceModularity
namespace TwistedRankTwoSystem

structure H (S : Sys) (t v : S.E) (b b' : ℤ) (c : G) : Prop where
  st : S.IsTraceZeroSquareRoot t b
  sv : S.IsTraceZeroSquareRoot v b'
  ct : S.a c t = -t
  cv : S.a c v = v
  vt : v * t = -(t * v)
  rg : ∀ g, ∃ f : S.E ≃+* S.E, ∀ x, S.a g x = f x
  mu : ∀ g h x, S.a (g * h) x = S.a g (S.a h x)
  tf : ∀ (n : ℤ) (x : S.E), n ≠ 0 → n • x = 0 → x = 0
  ti : ∀ x y : ℤ, (x : S.E) + y • t = 0 → x = 0

def IsActionCoordinates (S : Sys) (t v : S.E) (g : G) (m x y : ℤ) : Prop := m ≠ 0 ∧ m • S.a g v = x • v + y • (t * v)

variable {S : Sys} {t v : S.E} {b b' : ℤ} {c g k : G} {m x y m' x' y' : ℤ}

theorem ci (h : H S t v b b' c) {n : ℤ} (e : (n : S.E) = 0) : n = 0 := h.ti n 0 (by simpa using e)

theorem tn (h : H S t v b b' c) : -t ≠ t := by
  intro e
  have h2 : (2 : ℤ) • t = 0 := by rw [two_smul]; nth_rw 1 [← e]; simp
  have h3 := h.tf 2 t (by norm_num) h2
  have := h.st.2.1
  rw [h3, zero_mul] at this
  exact h.st.1 (ci h this.symm)

theorem ind (h : H S t v b b' c) (e : x • v + y • (t * v) = 0) : x = 0 ∧ y = 0 := by
  have h1 : ((x : S.E) + y • t) * v = 0 := by
    rw [add_mul, smul_mul_assoc, ← zsmul_eq_mul]; exact e
  have h2 : b' • ((x : S.E) + y • t) = 0 := by
    have : ((x : S.E) + y • t) * (v * v) = 0 := by rw [← mul_assoc, h1, zero_mul]
    rw [h.sv.2.1] at this
    rw [zsmul_eq_mul' ((x : S.E) + y • t) b']; exact this
  have h3 := h.tf b' _ h.sv.1 h2
  have hx := h.ti x y h3
  refine ⟨hx, ?_⟩
  by_contra hy
  rw [hx] at h3
  have h4 := h.tf y t hy (by simpa using h3)
  have h5 := h.st.2.1
  rw [h4, zero_mul] at h5
  exact h.st.1 (ci h h5.symm)

theorem uniq (h : H S t v b b' c) (e : IsActionCoordinates S t v g m x y) (e' : IsActionCoordinates S t v g m' x' y') :
    m' * x = m * x' ∧ m' * y = m * y' := by
  have k : m' • (x • v + y • (t * v)) = m • (x' • v + y' • (t * v)) := by rw [← e.2, ← e'.2, smul_comm]
  have := ind h (x := m' * x - m * x') (y := m' * y - m * y') (by
    rw [smul_add, smul_add] at k
    simp only [sub_smul, mul_smul]
    rw [sub_add_sub_comm, k, sub_self])
  exact ⟨sub_eq_zero.1 this.1, sub_eq_zero.1 this.2⟩

theorem mul_mul_eq_sq_smul (h : H S t v b b' c) : t * (t * v) = b • v := by
  rw [← mul_assoc, h.st.2.1, ← zsmul_eq_mul]

theorem frobeniusTrace_type_mul (h : H S t v b b' c) (hg : S.a g t = t) (e : IsActionCoordinates S t v g m x y) (e' : IsActionCoordinates S t v k m' x' y') :
    IsActionCoordinates S t v (g * k) (m * m') (x * x' + b * y * y') (x * y' + y * x') := by
  refine ⟨mul_ne_zero e.1 e'.1, ?_⟩
  obtain ⟨f, hf⟩ := h.rg g
  have hft : f t = t := by rw [← hf]; exact hg
  have k1 : m' • S.a (g * k) v = x' • S.a g v + y' • (t * S.a g v) := by
    rw [h.mu, hf (S.a k v), ← map_zsmul, e'.2, map_add, map_zsmul, map_zsmul, map_mul, hft, ← hf v]
  have k2 : m • (t * S.a g v) = x • (t * v) + y • (b • v) := by
    rw [← mul_smul_comm, e.2, mul_add, mul_smul_comm, mul_smul_comm, mul_mul_eq_sq_smul h]
  rw [mul_smul, k1, smul_add, smul_comm m x', smul_comm m y', e.2, k2]
  module

theorem cj (h : H S t v b b' c) (e : IsActionCoordinates S t v g m x y) : IsActionCoordinates S t v (c * g * c) m x (-y) := by
  refine ⟨e.1, ?_⟩
  obtain ⟨f, hf⟩ := h.rg c
  have hft : f t = -t := by rw [← hf]; exact h.ct
  have hfv : f v = v := by rw [← hf]; exact h.cv
  rw [h.mu, h.mu, h.cv, hf (S.a g v), ← map_zsmul, e.2, map_add, map_zsmul, map_zsmul, map_mul, hft, hfv]
  simp

theorem nrm (h : H S t v b b' c) (e : IsActionCoordinates S t v g m x y) : x ^ 2 - b * y ^ 2 = m ^ 2 := by
  obtain ⟨f, hf⟩ := h.rg g
  have w2 : S.a g v * S.a g v = (b' : S.E) := by rw [hf, ← map_mul, h.sv.2.1, map_intCast]
  have a1 : v * v = b' • (1 : S.E) := by rw [h.sv.2.1, zsmul_one]
  have a2 : v * (t * v) = -(b' • t) := by rw [← mul_assoc, h.vt, neg_mul, mul_assoc, h.sv.2.1, zsmul_eq_mul']
  have a3 : t * v * v = b' • t := by rw [mul_assoc, h.sv.2.1, zsmul_eq_mul']
  have a4 : t * v * (t * v) = -((b * b') • (1 : S.E)) := by
    rw [mul_assoc, ← mul_assoc v, h.vt, neg_mul, mul_neg, mul_assoc, h.sv.2.1, ← mul_assoc, h.st.2.1,
      ← Int.cast_mul, zsmul_one]
  have e1 : (x • v + y • (t * v)) * (x • v + y • (t * v)) = ((x ^ 2 - b * y ^ 2) * b') • (1 : S.E) := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, a1, a2, a3, a4]
    module
  have e2 : (m • S.a g v) * (m • S.a g v) = (m * m * b') • (1 : S.E) := by
    simp only [smul_mul_assoc, mul_smul_comm, w2]
    rw [← zsmul_one]; module
  rw [e.2, e1] at e2
  simp only [zsmul_one] at e2
  have e3 := ci h (n := (x ^ 2 - b * y ^ 2) * b' - m * m * b') (by rw [Int.cast_sub, e2, sub_self])
  have e4 : (x ^ 2 - b * y ^ 2 - m ^ 2) * b' = 0 := by linear_combination e3
  exact sub_eq_zero.1 ((mul_eq_zero.1 e4).resolve_right h.sv.1)

def z (S : Sys) (t v : S.E) (d : Qb) (g : G) : Qb :=
  if h : ∃ p : ℤ × ℤ × ℤ, IsActionCoordinates S t v g p.1 p.2.1 p.2.2 then
    ((h.choose.2.1 : Qb) + h.choose.2.2 * d) / h.choose.1 else 1

theorem z_eq (h : H S t v b b' c) (e : IsActionCoordinates S t v g m x y) (d : Qb) : z S t v d g = (x + y * d) / m := by
  have hx : ∃ p : ℤ × ℤ × ℤ, IsActionCoordinates S t v g p.1 p.2.1 p.2.2 := ⟨(m, x, y), e⟩
  rw [z, dif_pos hx]
  obtain ⟨u1, u2⟩ := uniq h hx.choose_spec e
  have n0 : ((hx.choose.1 : ℤ) : Qb) ≠ 0 := Int.cast_ne_zero.2 hx.choose_spec.1
  have n1 : (m : Qb) ≠ 0 := Int.cast_ne_zero.2 e.1
  have a1 : (m : Qb) * hx.choose.2.1 = hx.choose.1 * x := by exact_mod_cast u1
  have a2 : (m : Qb) * hx.choose.2.2 = hx.choose.1 * y := by exact_mod_cast u2
  rw [div_eq_div_iff n0 n1]
  linear_combination a1 + d * a2

theorem z_mul (h : H S t v b b' c) {d : Qb} (hd : d ^ 2 = b) (hg : S.a g t = t) (e : IsActionCoordinates S t v g m x y)
    (e' : IsActionCoordinates S t v k m' x' y') : z S t v d (g * k) = z S t v d g * z S t v d k := by
  rw [z_eq h (frobeniusTrace_type_mul h hg e e'), z_eq h e, z_eq h e', div_mul_div_comm]
  push_cast
  congr 1
  linear_combination (-(y : Qb) * y') * hd

theorem z_neg (h : H S t v b b' c) {d : Qb} (hd : d ^ 2 = b) (e : IsActionCoordinates S t v g m x y) :
    z S t v d g * z S t v (-d) g = 1 := by
  have n1 : (m : Qb) ≠ 0 := Int.cast_ne_zero.2 e.1
  have a : (x : Qb) ^ 2 - b * y ^ 2 = m ^ 2 := by exact_mod_cast nrm h e
  rw [z_eq h e, z_eq h e]
  field_simp
  linear_combination a - (y : Qb) ^ 2 * hd

def u (S : Sys) (t v : S.E) (d : Qb) (g : G) : Qbˣ :=
  if hz : z S t v d g = 0 then 1 else Units.mk0 _ hz

theorem u_val (h : H S t v b b' c) {d : Qb} (hd : d ^ 2 = b) (e : IsActionCoordinates S t v g m x y) :
    (u S t v d g : Qb) = z S t v d g := by
  have : z S t v d g ≠ 0 := fun h0 => by simpa [h0] using z_neg h hd e
  simp [u, this]

theorem u_hom (h : H S t v b b' c) {d : Qb} (hd : d ^ 2 = b) {H' : Subgroup G} (pos : ∀ g ∈ H', S.a g t = t)
    (ex : ∀ g ∈ H', ∃ m x y, IsActionCoordinates S t v g m x y) : IsHom H' (u S t v d) := by
  intro g hg k hk
  obtain ⟨m, x, y, e⟩ := ex g hg
  obtain ⟨m', x', y', e'⟩ := ex k hk
  exact Units.ext (by
    rw [Units.val_mul, u_val h hd (frobeniusTrace_type_mul h (pos g hg) e e'), u_val h hd e, u_val h hd e', z_mul h hd (pos g hg) e e'])

theorem u_one (h : H S t v b b' c) {d : Qb} (hd : d ^ 2 = b) (hv : S.a g v = v) : u S t v d g = 1 := by
  have e : IsActionCoordinates S t v g 1 1 0 := ⟨one_ne_zero, by simp [hv]⟩
  exact Units.ext (by rw [u_val h hd e, z_eq h e]; simp)

theorem rel_q {A B Z d : Qb} (hd : d ^ 2 = b) (e : IsActionCoordinates S t v g m x y) (a : x ^ 2 - b * y ^ 2 = m ^ 2)
    (hA : A = Z * B) (hZ : Z = (x + y * -d) / m) : m * B = A * (x + y * d) := by
  have n1 : (m : Qb) ≠ 0 := Int.cast_ne_zero.2 e.1
  have a' : (x : Qb) ^ 2 - b * y ^ 2 = m ^ 2 := by exact_mod_cast a
  rw [hA, hZ]
  field_simp
  linear_combination (-B) * a' + (B * y ^ 2) * hd

end TwistedRankTwoSystem
end AbelianSurfaceModularity
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open EllipticTateModule (IsOpenKernelHom ez um IsComplexConjugation₄ SplC normOfPlaceUnder IsQuadraticExtensionFld Full)
open scoped Classical Matrix Pointwise
noncomputable section
namespace AbelianSurfaceModularity
namespace TwistedRankTwoSystem

theorem c_sq {c : G} (h : IsComplexConjugation₄ c) : c * c = 1 := by
  obtain ⟨φ, hφ⟩ := h
  ext z
  exact φ.injective (by simp [hφ])

theorem gb (g : G) : g ∈ Gal ⊥ := by
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
  obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
  exact g.commutes q

theorem gl {k k' : Fld} (e : k ≤ k') {g : G} (h : g ∈ Gal k') : g ∈ Gal k :=
  (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 h x (e hx)

theorem power_mem_aux (K : Fld) [FiniteDimensional ℚ K] : ∃ n : ℕ, 0 < n ∧ ∀ g : G, g ^ n ∈ Gal K := by
  have := BaseChangeAndInduction.Q.fin_idx K
  exact ⟨(Gal K).index.factorial, Nat.factorial_pos _, fun g =>
    Subgroup.pow_mem_of_index_ne_zero_of_dvd Subgroup.FiniteIndex.index_ne_zero g
      fun m h0 h1 => Nat.dvd_factorial h0 h1⟩

def AdjoinRootsOfUnityField (d d' : Qb) (n : ℕ) : Fld :=
  IntermediateField.adjoin ℚ ((insert d (insert d' (nthRootsFinset n (1 : Qb))) : Finset Qb) : Set Qb)

theorem finiteDimensional_Mf (d d' : Qb) (n : ℕ) : FiniteDimensional ℚ (AdjoinRootsOfUnityField d d' n) :=
  IntermediateField.finiteDimensional_adjoin fun _ _ => Algebra.IsIntegral.isIntegral _

theorem left_mem_Mf (d d' : Qb) (n : ℕ) : d ∈ AdjoinRootsOfUnityField d d' n := IntermediateField.subset_adjoin _ _ (by simp)
theorem right_mem_Mf (d d' : Qb) (n : ℕ) : d' ∈ AdjoinRootsOfUnityField d d' n := IntermediateField.subset_adjoin _ _ (by simp)
theorem rootOfUnity_mem_adjoinRootsOfUnityField (d d' : Qb) {n : ℕ} (h : 0 < n) {w : Qb} (e : w ^ n = 1) : w ∈ AdjoinRootsOfUnityField d d' n :=
  IntermediateField.subset_adjoin _ _ (by simp [mem_nthRootsFinset h, e])

theorem system_endomorphism_eq_zero_of_zsmul_eq_zero (S : Sys) (ok : S.SystemConsequences) (n : ℤ) (x : S.E) (hn : n ≠ 0) (e : n • x = 0) : x = 0 := by
  refine ok.inj 2 ?_
  have : n • S.τ 2 x = 0 := by rw [← map_zsmul, e, map_zero]
  rw [map_zero]
  ext i j
  have h2 := congrFun (congrFun this i) j
  simp only [Matrix.smul_apply, Matrix.zero_apply, zsmul_eq_mul] at h2
  exact (mul_eq_zero.1 h2).resolve_left (Int.cast_ne_zero.2 hn)

theorem system_int_eq_zero_of_add_zsmul_eq_zero (S : Sys) {t : S.E} {b : ℤ} (st : S.IsTraceZeroSquareRoot t b) (x y : ℤ) (e : (x : S.E) + y • t = 0) : x = 0 := by
  have h : (S.τ 2 ((x : S.E) + y • t)).trace = (S.τ 2 0).trace := by rw [e]
  have h1 : (x : S.E) = x • (1 : S.E) := by simp
  rw [h1, map_add, map_zsmul, map_zsmul, map_one, map_zero, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_one, st.2.2 2, Matrix.trace_zero] at h
  simp only [Fintype.card_fin, smul_zero, add_zero, zsmul_eq_mul] at h
  have : x * 4 = 0 := by exact_mod_cast h
  omega

end TwistedRankTwoSystem
open TwistedRankTwoSystem in
theorem SystemCharacterData.eta (hP : T.EndomorphismActionPieces) (h9 : T.HilbertNinetyCharacters) : SystemCharacterData.DescentCharacterExists := by
  rintro S ok ⟨t, b, v, b', c, st, sv, cc, ct, cv, vt, pm, ex⟩
  obtain ⟨⟨rg, -, mu, fx⟩, -⟩ := hP S ok
  have h : H S t v b b' c := ⟨st, sv, ct, cv, vt, rg, mu, system_endomorphism_eq_zero_of_zsmul_eq_zero S ok, system_int_eq_zero_of_add_zsmul_eq_zero S st⟩
  have c2 : c * c = 1 := c_sq cc
  have cin : c⁻¹ = c := inv_eq_of_mul_eq_one_left c2
  obtain ⟨F, fdF, hF⟩ := fx t
  obtain ⟨Nv, fdv, hNv⟩ := fx v
  have neg : ∀ g, g ∉ Gal F → S.a g t = -t := fun g hg => (pm g).resolve_left fun e => hg ((hF g).2 e)
  have an : ∀ g, S.a g (-t) = -S.a g t := fun g => by
    obtain ⟨f, hf⟩ := rg g
    rw [hf, hf, map_neg]
  have cF : c ∉ Gal F := fun e => tn h (ct.symm.trans ((hF c).1 e))
  have qd : IsQuadraticExtensionFld ⊥ F := ⟨bot_le, fdF, fun g _ k _ hg hk => (hF _).2 (by
    rw [mu, neg k hk, an, neg g hg, neg_neg]), c, gb c, cF⟩
  have cg : ∀ g ∈ Gal F, c * g * c ∈ Gal F := fun g hg => (hF _).2 (by
    rw [mu, mu, ct, an, (hF g).1 hg, an, ct, neg_neg])
  have pos : ∀ g ∈ Gal F, S.a g t = t := fun g hg => (hF g).1 hg
  have ex' : ∀ g ∈ Gal F, ∃ m x y, IsActionCoordinates S t v g m x y := fun g hg => ex g (pos g hg)
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (b : Qb) (n := 2) (by norm_num)
  obtain ⟨d', hd'⟩ := IsAlgClosed.exists_pow_nat_eq (b' : Qb) (n := 2) (by norm_num)
  have hn : (-d) ^ 2 = (b : Qb) := by rw [neg_sq, hd]
  have fz : IsOpenKernelHom (Gal F) (u S t v (-d)) := ⟨u_hom h hn pos ex', Nv, fdv, fun g hg =>
    u_one h hn ((hNv g).1 hg.2)⟩
  obtain ⟨χ₀, ⟨hom0, Nc, fdc, tr0⟩, rel0⟩ := h9 F c _ qd cc cF fz (fun g hg => by
    rw [cin]
    obtain ⟨m, x, y, e⟩ := ex' g hg
    refine Units.ext ?_
    rw [Units.val_mul, u_val h hn e, u_val h hn (cj h e), z_eq h e, z_eq h (cj h e), Units.val_one]
    have := z_neg h hd e
    rw [z_eq h e, z_eq h e] at this
    rw [← this]; push_cast; ring)
  have := fdF; have := fdc; have := fdv
  obtain ⟨n, n0, hpw⟩ := power_mem_aux (F ⊔ Nc)
  have one0 : χ₀ 1 = 1 := tr0 1 (one_mem _)
  have powc : ∀ g ∈ Gal F, ∀ j : ℕ, χ₀ (g ^ j) = χ₀ g ^ j := fun g hg j => by
    induction j with
    | zero => simpa using one0
    | succ j ih => rw [pow_succ, hom0 _ (pow_mem hg j) _ hg, ih, pow_succ]
  let χ₁ : G → Qbˣ := fun g => if g ∈ Gal F then χ₀ g else 1
  have pw₁ : ∀ g, χ₁ g ^ n = 1 := fun g => by
    by_cases hg : g ∈ Gal F
    · simp only [χ₁, if_pos hg]
      rw [← powc g hg n]
      exact tr0 _ ⟨pow_mem hg n, gl le_sup_right (hpw g)⟩
    · simp [χ₁, hg]
  have mem : ∀ g, (χ₁ g : Qb) ∈ AdjoinRootsOfUnityField d d' n := fun g => rootOfUnity_mem_adjoinRootsOfUnityField d d' n0 (by rw [← Units.val_pow_eq_pow_val, pw₁, Units.val_one])
  refine ⟨F, F ⊔ Nc ⊔ Nv, AdjoinRootsOfUnityField d d' n, t, v, b, b', c, ⟨d, left_mem_Mf d d' n⟩, ⟨d', right_mem_Mf d d' n⟩,
    fun g => ⟨χ₁ g, mem g⟩, n, st, sv, cc, cv, vt, qd, cF, pos, neg, finiteDimensional_Mf d d' n, ?_, ?_, ?_, n0, ?_, inferInstance, le_sup_left.trans le_sup_left, ?_, ?_⟩
  · exact Subtype.ext (by simpa using hd)
  · exact Subtype.ext (by simpa using hd')
  · intro g hg k hk
    exact Subtype.ext (by simp [χ₁, hg, hk, mul_mem hg hk, hom0 g hg k hk])
  · intro g
    exact Subtype.ext (by simpa using congrArg Units.val (pw₁ g))
  · intro g hg
    have h1 : g ∈ Gal F := gl (le_sup_left.trans le_sup_left) hg
    have h2 : g ∈ Gal Nc := gl (le_sup_right.trans le_sup_left) hg
    have h3 : g ∈ Gal Nv := gl le_sup_right hg
    exact ⟨Subtype.ext (by simp [χ₁, h1, tr0 g ⟨h1, h2⟩]), (hNv g).1 h3⟩
  · intro g hg
    obtain ⟨m, x, y, e⟩ := ex' g hg
    refine ⟨m, x, y, e.1, e.2, Subtype.ext ?_⟩
    have hr := rel0 g hg
    rw [cin] at hr
    have key := rel_q (A := χ₀ g) (B := χ₀ (c * g * c)) (Z := u S t v (-d) g) hd e (nrm h e)
      (by rw [← Units.val_mul, ← hr]) (by rw [u_val h hn e, z_eq h e])
    simpa [χ₁, hg, cg g hg] using key
end AbelianSurfaceModularity
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open EllipticTateModule (IsOpenKernelHom ez um IsComplexConjugation₄ SplC normOfPlaceUnder IsQuadraticExtensionFld Full)
noncomputable section
namespace AbelianSurfaceModularity
namespace IndexTwoCharacterInduction

theorem lift_root {K : Type} [Field K] [Algebra ℚ K] (f : Qb →+* K) {Q : ℚ[X]} (h0 : Q ≠ 0) {y : K}
    (h : aeval y Q = 0) : ∃ y₀ : Qb, f y₀ = y ∧ aeval y₀ Q = 0 := by
  have s : (Q.map (algebraMap ℚ Qb)).Splits := IsAlgClosed.splits _
  have n0 : Q.map (algebraMap ℚ Qb) ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℚ Qb).injective).2 h0
  have e : f.comp (algebraMap ℚ Qb) = algebraMap ℚ K := RingHom.ext_rat _ _
  have hy : y ∈ ((Q.map (algebraMap ℚ Qb)).map f).roots := by
    rw [mem_roots ((Polynomial.map_ne_zero_iff f.injective).2 n0), map_map, e, IsRoot, eval_map_algebraMap]
    exact h
  rw [s.roots_map f, Multiset.mem_map] at hy
  obtain ⟨y₀, h₀, rfl⟩ := hy
  refine ⟨y₀, rfl, ?_⟩
  have := (mem_roots n0).1 h₀
  rwa [IsRoot, eval_map_algebraMap] at this

theorem lift_int {K : Type} [Field K] [Algebra ℚ K] (f : Qb →+* K) {Q : ℤ[X]} (hm : Q.Monic) {y : K}
    (h : aeval y Q = 0) : ∃ y₀ : Qb, f y₀ = y ∧ aeval y₀ Q = 0 := by
  obtain ⟨y₀, a, b⟩ := lift_root f (Q := Q.map (algebraMap ℤ ℚ)) (hm.map _).ne_zero (by rwa [aeval_map_algebraMap])
  exact ⟨y₀, a, by rwa [aeval_map_algebraMap] at b⟩

theorem ex_ext {K : Type} [Field K] [IsAlgClosed K] (M : Fld) (f : M →+* K) : ∃ f' : Qb →+* K, ∀ x : M, f' x = f x := by
  letI : Algebra M K := f.toAlgebra
  haveI : Algebra.IsAlgebraic M Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) M
  exact ⟨(IsAlgClosed.lift : Qb →ₐ[M] K).toRingHom, fun x => (IsAlgClosed.lift : Qb →ₐ[M] K).commutes x⟩

theorem ex_h (φ φ' : Qb →+* ℂ) : ∃ h : G, ∀ z, φ' z = φ (h z) := by
  have r : ∀ z, ∃ y, φ y = φ' z := fun z => by
    obtain ⟨y, e, -⟩ := lift_root φ (minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R := ℚ) z)) (y := φ' z) (by
      have := congrArg φ'.toRatAlgHom (minpoly.aeval ℚ z)
      rw [map_zero, ← aeval_algHom_apply] at this
      exact this)
    exact ⟨y, e⟩
  choose t ht using r
  let h' : Qb →+* Qb :=
    { toFun := t
      map_one' := φ.injective (by simp [ht])
      map_mul' := fun a b => φ.injective (by simp [ht])
      map_zero' := φ.injective (by simp [ht])
      map_add' := fun a b => φ.injective (by simp [ht]) }
  exact ⟨AlgEquiv.ofBijective h'.toRatAlgHom (Algebra.IsAlgebraic.algHom_bijective _), fun z => (ht z).symm⟩

section
variable {l : ℕ} [Fact l.Prime] {M : Fld} {lam : M →+* ℚ_[l]} {a d : M} {Q : ℤ[X]} {N : ℕ}

theorem exists_root_pow_eq_of_quadratic_root (hm : Q.Monic)
    (h : ∀ z : Ql l, z ^ 2 - algebraMap ℚ_[l] (Ql l) (lam a) * z + algebraMap ℚ_[l] (Ql l) (lam d) = 0 →
      ∃ y : Ql l, aeval y Q = 0 ∧ z ^ N = y ^ N) {x : Qb} (hx : x ^ 2 - a * x + d = 0) :
    ∃ y : Qb, aeval y Q = 0 ∧ x ^ N = y ^ N := by
  obtain ⟨f, hf⟩ := ex_ext M ((algebraMap ℚ_[l] (Ql l)).comp lam)
  obtain ⟨y, hy, e⟩ := h (f x) (by
    have := congrArg f hx
    simpa [hf] using this)
  obtain ⟨y₀, rfl, h₀⟩ := lift_int f hm hy
  exact ⟨y₀, h₀, f.injective (by simpa using e)⟩
end

theorem pure_root {q : ℕ} {Q : ℤ[X]} (hP : Pure q Q) {N : ℕ} (hN : 0 < N) (f : Qb →+* ℂ) {x y : Qb}
    (hy : aeval y Q = 0) (e : x ^ N = y ^ N) : ‖f x‖ = √q := by
  have h1 : ‖f y‖ = √q := hP _ (by
    have := aeval_algHom_apply f.toIntAlgHom y Q
    rw [hy, map_zero] at this
    exact this)
  have h2 : ‖f x‖ ^ N = ‖f y‖ ^ N := by rw [← norm_pow, ← norm_pow, ← map_pow, ← map_pow, e]
  rw [← h1]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hN.ne').1 h2

theorem coefficientIntegralityPurity_holds : SystemCharacterData.CoefficientIntegralityPurity := by
  intro l _ M lam a d Q q N hN hm hP h
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq ((a : Qb) ^ 2 - 4 * d) two_pos
  obtain ⟨x, hx⟩ : ∃ x : Qb, x ^ 2 - a * x + d = 0 := ⟨(a + w) / 2, by linear_combination hw / 4⟩
  have hx' : ((a : Qb) - x) ^ 2 - a * (a - x) + d = 0 := by linear_combination hx
  have hd : (d : Qb) = x * (a - x) := by linear_combination hx
  have ha : (a : Qb) = x + (a - x) := by ring
  have hi : ∀ {t : Qb}, t ^ 2 - a * t + d = 0 → IsIntegral ℤ t := fun ht => by
    obtain ⟨y, hy, e⟩ := exists_root_pow_eq_of_quadratic_root hm h ht
    exact IsIntegral.of_pow hN (e ▸ (IsIntegral.pow ⟨Q, hm, by simpa [aeval_def] using hy⟩ N))
  have ia : IsIntegral ℤ (a : Qb) := ha ▸ (hi hx).add (hi hx')
  have id : IsIntegral ℤ (d : Qb) := hd ▸ (hi hx).mul (hi hx')
  refine ⟨⟨(CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap M Qb).injective).1 ia,
    (CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap M Qb).injective).1 id⟩, fun σ α hα => ?_⟩
  obtain ⟨f, hf⟩ := ex_ext M σ
  have hp : ∀ {t : Qb}, t ^ 2 - a * t + d = 0 → ‖f t‖ = √q := fun ht => by
    obtain ⟨y, hy, e⟩ := exists_root_pow_eq_of_quadratic_root hm h ht
    exact pure_root hP hN f hy e
  have e1 : σ a = f x + f (a - x) := by rw [← hf, ← map_add, ← ha]
  have e2 : σ d = f x * f (a - x) := by rw [← hf, ← map_mul, ← hd]
  have : (α - f x) * (α - f (a - x)) = 0 := by rw [e1, e2] at hα; linear_combination hα
  rcases mul_eq_zero.1 this with t | t
  · rw [sub_eq_zero.1 t]; exact hp hx
  · rw [sub_eq_zero.1 t]; exact hp hx'
end IndexTwoCharacterInduction
end AbelianSurfaceModularity
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField Filter
open EllipticTateModule (IsOpenKernelHom ez um IsComplexConjugation₄ SplC normOfPlaceUnder IsQuadraticExtensionFld Full)
open scoped Classical Matrix Pointwise
noncomputable section
namespace AbelianSurfaceModularity
variable {l n : ℕ} [Fact l.Prime]
def Uni (k : Fld) (P : Ideal Zb) (r : Rep n (Ql l)) : Prop := ∀ g ∈ Ine P ⊓ Gal k, (r g).val.charpoly = (X - 1) ^ n
def LiesOverPrimeNe (l p : ℕ) (P : Ideal Zb) : Prop := p.Prime ∧ l ≠ p ∧ (p : Zb) ∈ P
def IsExactlyModularAt (p w : ℕ) (ι : Ql l ≃+* ℂ) (k : Fld) [NumberField k] (r : Rep n (Ql l)) : Prop := ∃ S : RamanujanSelberg.RealIsobaricSum k, S.Unitary ∧
  S.rank = n ∧ (∃ t : (k →+* ℂ) → Multiset ℂ, ∀ τ, S.HasIsobaricInfinitesimalCharacter τ (t τ) ∧ t (ComplexEmbedding.conjugate τ) = (t τ).map (-·) ∧
    ∀ z ∈ t τ, ∃ a : ℕ, a ≤ w ∧ z = (w : ℂ) / 2 - a) ∧
  ∃ B : Finset ℕ, ∀ P hP, Off B P ∨ (LiesOverPrimeNe l p P ∧ Uni k P r) → ∀ φ, IsFrob k P φ → ∃ a, S.HasIsobaricSatakeParameters (TotallyRealModularity.pl k P hP) a ∧
    a.map (fun z : ℂ => ((√(normOfPlaceUnder k P) : ℝ) : ℂ) ^ w * z) = ((r φ).val.charpoly.map ι.toRingHom).roots
def Sys.MdC (S : Sys) (p : ℕ) : Prop := ∃ (l : ℕ) (_ : Fact l.Prime) (ι : Ql l ≃+* ℂ), l ≠ p ∧ IsExactlyModularAt p 1 ι ⊥ (up (S.ρ l))
def Sys.IsUnramifiedOverPrime (S : Sys) (p : ℕ) : Prop := ∀ (l : ℕ) [Fact l.Prime] (P : Ideal Zb), P.IsMaximal → LiesOverPrimeNe l p P → Unram ⊥ P (S.ρ l)
def IsWeightTwoModularExact (p : ℕ) {k : Fld} [NumberField k] (ι : Ql l ≃+* ℂ) (R : Rep 2 (Ol l)) : Prop := ∃ π : AutomorphicRepresentationsGL.Cusp k (Fin 2),
  QuaternionJacquetLanglands.IsWeightTwo π ∧ ∃ B : Finset ℕ, ∀ P hP, Off B P ∨ LiesOverPrimeNe l p P → PolarisedDeformation.Sph π P ∧ PolarisedDeformation.UnramifiedWithFrobeniusCharpoly ι k P R (TotallyRealModularity.hp2 π P hP)
open CategoryTheory in
def ModularityTwoHalves : Prop := ∀ (A : Over (AlgebraicGeometry.Spec (.of ℚ))) [GrpObj A], IsProperSurface A →
  PotentiallyAbelian A ∨ EndRealNeInt A → ∃ T, ModularOff A T
open CategoryTheory in
def S3Good : Prop := ∀ (A : Over (AlgebraicGeometry.Spec (.of ℚ))) [GrpObj A], IsProperSurface A →
  PotentiallyAbelian A → ModularOff A {v | ¬ Good A v}
namespace T
def InducedUnipotentInertia : Prop := ∀ (l n n' : ℕ) [Fact l.Prime] (k k' : Fld) (r : Rep n (Ql l)) (r' : Rep n' (Ql l)) (P : Ideal Zb),
  0 < n' → k ≤ k' → FiniteDimensional ℚ k' → IsHom (Gal k) r → IsHom (Gal k') r' → IsInd k k' r' r → P.IsMaximal →
  Uni k P r → ∀ g ∈ Gal k, Ine (g • P) ⊓ Gal k ≤ Gal k' ∧ Uni k' (g • P) r'
def M1c : Prop := ∀ (p l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (k : Fld) [NumberField k] (χ : G → (Ql l)ˣ)
  (m : Ideal Zb → ℤ) (w : ℕ), IsContinuousFinitelyRamified k (WeilDeligneTheory.r1 χ) → HasInertiaType k χ m → IsPureOfWeight₅ w k (WeilDeligneTheory.r1 χ) →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → 0 ≤ m P ∧ m P ≤ w) → IsExactlyModularAt p w ι k (WeilDeligneTheory.r1 χ)
def ModularSumInductionExact : Prop := ∀ (p l n n' : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (w : ℕ) (k : Fld) [NumberField k] (r : Rep n (Ql l))
  (r' : Rep n' (Ql l)), (n = 0 → IsExactlyModularAt p w ι k r) ∧ (∀ (n'' : ℕ) (r'' : Rep n'' (Ql l)), IsExactlyModularAt p w ι k r' →
    IsExactlyModularAt p w ι k r'' → (∀ g ∈ Gal k, (r g).val.charpoly = (r' g).val.charpoly * (r'' g).val.charpoly) → IsExactlyModularAt p w ι k r) ∧
  ∀ (k' : Fld) [NumberField k'], TR k → k ≤ k' → TR k' ∨ IsCMSubfield₂ k' → IsContinuousFinitelyRamified k r → IsContinuousFinitelyRamified k' r' → IsInd k k' r' r →
    IsExactlyModularAt p w ι k' r' → IsExactlyModularAt p w ι k r
def MTc : Prop := ∀ (p l n n' n'' : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (w w' : ℕ) (k : Fld) [NumberField k]
  (r : Rep n (Ql l)) (r' : Rep n' (Ql l)) (r'' : Rep n'' (Ql l)), TR k ∨ IsCMSubfield₂ k → IsHom (Gal k) r → IsHom (Gal k) r' →
  IsHom (Gal k) r'' → IsPureOfWeight₅ w' k r'' → (∀ g ∈ Gal k, (r g).val.trace = (r' g).val.trace * (r'' g).val.trace) →
  (∀ P : Ideal Zb, P.IsMaximal → LiesOverPrimeNe l p P → Uni k P r → Uni k P r' ∧ Uni k P r'') →
  IsExactlyModularAt p w ι k r' → IsExactlyModularAt p w' ι k r'' → IsExactlyModularAt p (w + w') ι k r
def MAc : Prop := ∀ (p l n : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (k : Fld) [NumberField k] (r : Rep n (Ql l)),
  TR k ∨ IsCMSubfield₂ k → 0 < n → IsOpenKernelHom (Gal k) r → Irr (Gal k) r →
  Group.IsSolvable (Subgroup.closure (r '' (Gal k : Set G))) → IsExactlyModularAt p 0 ι k r
def CMTypeCharacterExact : Prop := ∀ (p l : ℕ) [Fact l.Prime] (k : Fld) (m : Ideal Zb → ℤ), IsCMSubfield₂ k →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → (m P = 0 ∨ m P = 1) ∧ (∀ g ∈ Gal k, m (g • P) = m P) ∧
    ∀ c, IsComplexConjugation₄ c → m P + m (c • P) = 1) → (∀ P : Ideal Zb, P.IsMaximal → LiesOverPrimeNe l p P → Ine P ≤ Gal k) →
  ∃ ψ : G → (Ql l)ˣ, IsContinuousFinitelyRamified k (WeilDeligneTheory.r1 ψ) ∧ HasInertiaType k ψ m ∧ IsPureOfWeight₅ 1 k (WeilDeligneTheory.r1 ψ) ∧
    ∀ P : Ideal Zb, P.IsMaximal → LiesOverPrimeNe l p P → ∀ g ∈ Ine P, ψ g = 1
def PAc : Prop := ∀ (p l n : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (r : Rep n (Ql l)), IsContinuousFinitelyRamified ⊥ r → InertiaEigenvaluesOneOrCyclotomic ⊥ r → IsPureOfWeight₅ 1 ⊥ r →
  PAb ⊥ r → (n ≤ 3 ∨ n = 4 ∧ ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → ∀ φ, IsFrob ⊥ P φ →
    ∃ f : ℤ[X], (r φ).val.charpoly = f.map (Int.castRingHom _)) → IsExactlyModularAt p 1 ι ⊥ r
def I3c : Prop := ∀ (S : Sys) (p : ℕ), S.Ok → (∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ (l : ℕ) [Fact l.Prime], ∀ g ∈ Gal N,
  ∀ h ∈ Gal N, S.ρ l g * S.ρ l h = S.ρ l h * S.ρ l g) → S.MdC p
def OrdinaryFontaineMazurAtPrime (p : ℕ) : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (k k' : Fld) [NumberField k] (ι : Ql l ≃+* ℂ) (s : Rep 2 ℤ_[l]),
  C < l → TR k → TR k' → SolStep k k' → SplC l k' → IsContinuousFinitelyRamified k (up s) → (∀ g ∈ Gal k', (s g).val.det = ez l g) → IsOrdinaryDistinguished₂ k s →
  Full k' s → (∀ P : Ideal Zb, P.IsMaximal → LiesOverPrimeNe l p P → Unram k P s) → IsWeightTwoModularExact (k := k) p ι (EllipticTateModule.du s)
def MWc : Prop := ∀ (p l : ℕ) [Fact l.Prime] (k : Fld) [NumberField k] (ι : Ql l ≃+* ℂ) (s : Rep 2 ℤ_[l]), TR k →
  IsHom (Gal k) s → IsPureOfWeight₅ 1 k (up s) → IsWeightTwoModularExact (k := k) p ι (EllipticTateModule.du s) → IsExactlyModularAt p 1 ι k (up s)
def ExactModularityRankTwoSystem (p : ℕ) : Prop := ∀ (k M : Fld) [NumberField k] (a d : Ideal Zb → M) (B : Finset ℕ), TR k → IsIntegralPureCoefficients k M a d B →
  ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ c : ℕ, ∃ b : ℕ, ∀ (l : ℕ) [Fact l.Prime] (lam : M →+* ℚ_[l]) (s : Rep 2 ℤ_[l])
    (ι : Ql l ≃+* ℂ), b < l → SplC l N → Bdd B c l → M2 k M a d B lam s →
    (∀ P : Ideal Zb, P.IsMaximal → LiesOverPrimeNe l p P → Unram k P s) → PAb k (up s) ∨ IsExactlyModularAt p 1 ι k (up s)
def InvariantCharIsDirichletOnInertia : Prop := ∀ (p : ℕ) (F : Fld) (c : G) (χ : G → Qbˣ), p.Prime → IsQuadraticExtensionFld ⊥ F → IsComplexConjugation₄ c → c ∉ Gal F → IsOpenKernelHom (Gal F) χ →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Ine P ≤ Gal F ∧ ∀ g ∈ Ine P, χ g = χ (c * g * c⁻¹)) →
  ∃ ξ : G → Qbˣ, IsOpenKernelHom (Gal ⊥) ξ ∧ ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∀ g ∈ Ine P, χ g = ξ g
def GammaCaseCharacterExact : Prop := ∀ (p : ℕ) (S : Sys), S.SystemConsequences → S.Gamma → S.IsUnramifiedOverPrime p → ∃ F k M t v b b' c δ δ' χ n,
  SystemCharacterData.QuadraticEndomorphismCaseData S F k M t v b b' c δ δ' χ n ∧ ∀ P : Ideal Zb, P.IsMaximal → p.Prime → (p : Zb) ∈ P →
    Ine P ≤ Gal F ∧ ∀ g ∈ Ine P, χ g = 1 ∧ S.a g v = v
def QuadraticInductionModularExact : Prop := ∀ (p l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (F : Fld) (c : G) (θ : G → (Ql l)ˣ), IsQuadraticExtensionFld ⊥ F → IsComplexConjugation₄ c →
  c ∉ Gal F → IsOpenKernelHom (Gal F) θ → (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ g ∈ Ine P ⊓ Gal F, θ g = 1) →
  (∀ P : Ideal Zb, P.IsMaximal → LiesOverPrimeNe l p P → Ine P ≤ Gal F ∧ ∀ g ∈ Ine P, θ g = 1) →
  ∃ I : Rep 2 (Ql l), IsHom (Gal ⊥) I ∧ IsPureOfWeight₅ 0 ⊥ I ∧ IsExactlyModularAt p 0 ι ⊥ I ∧ (∀ P : Ideal Zb, P.IsMaximal → LiesOverPrimeNe l p P → Uni ⊥ P I) ∧
    ∀ g, (I g).val.trace = if g ∈ Gal F then (θ g : Ql l) + θ (c * g * c) else 0
def BetaCaseModularExact (p : ℕ) : Prop := ∀ S : Sys, S.SystemConsequences → S.IsUnramifiedOverPrime p → S.Beta → S.MdC p
def GammaCaseModularExact (p : ℕ) : Prop := ∀ S : Sys, S.SystemConsequences → S.IsUnramifiedOverPrime p → S.Gamma → S.MdC p
def I4c (p : ℕ) : Prop := ∀ (S : Sys) c u, S.Ok → S.IsUnramifiedOverPrime p → S.IsRealNonscalarEndomorphism c u → S.MdC p
def IsobaricSumGluing : Prop := ∀ (T : Set (RamanujanSelberg.Pl ℚ)) (s : RamanujanSelberg.Pl ℚ → Multiset ℂ) (t : Multiset ℂ) (S₀ : RamanujanSelberg.RealIsobaricSum ℚ), S₀.Unitary →
  (∀ τ, S₀.HasIsobaricInfinitesimalCharacter τ t) → (∀ᶠ v in cofinite, S₀.HasIsobaricSatakeParameters v (s v)) →
  (∀ v ∉ T, ∃ S : RamanujanSelberg.RealIsobaricSum ℚ, S.Unitary ∧ (∀ᶠ w in cofinite, S.HasIsobaricSatakeParameters w (s w)) ∧ S.HasIsobaricSatakeParameters v (s v)) →
  ∃ S : RamanujanSelberg.RealIsobaricSum ℚ, S.Unitary ∧ S.rank = S₀.rank ∧ (∀ τ, S.HasIsobaricInfinitesimalCharacter τ t) ∧ ∀ v ∉ T, S.HasIsobaricSatakeParameters v (s v)
def IsobaricLFunctionEntire : Prop := ∀ (T : Set (RamanujanSelberg.Pl ℚ)) (s : RamanujanSelberg.Pl ℚ → Multiset ℂ) (t : Multiset ℂ) (S : RamanujanSelberg.RealIsobaricSum ℚ), T.Finite → S.Unitary →
  (∀ τ, S.HasIsobaricInfinitesimalCharacter τ t) → (∀ z ∈ t, z.re ≠ 0) → (∀ v ∉ T, S.HasIsobaricSatakeParameters v (s v)) → ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ ∀ x : ℂ,
    3 / 2 < x.re → HasProd (fun v : {v // v ∉ T} => ((s v.1).map fun α => 1 - α * (RamanujanSelberg.q v.1 : ℂ) ^ (1 / 2 - x)).prod⁻¹) (L x)
open CategoryTheory MonObj in
def TorsionAtGoodPrime : Prop := ∀ (A : Over (AlgebraicGeometry.Spec (.of ℚ))) [GrpObj A] (v : RamanujanSelberg.Pl ℚ), Good A v → ∃ f : ℤ[X],
  ∀ (P : Ideal (𝓞 Qbar)) (σ : Γ) (n : ℕ), P.IsPrime → P.under (𝓞 ℚ) = v.asIdeal → (n : 𝓞 Qbar) ∉ P →
    ((∀ x, σ • x - x ∈ P) → ∀ y : Pts A, y ^ n = 1 → act σ y = y) ∧
    ((∀ x, σ • x - x ^ Ideal.absNorm v.asIdeal ∈ P) → HasCharpoly A n σ f)
open CategoryTheory in
def BadPrimesFinite : Prop := ∀ (A : Over (AlgebraicGeometry.Spec (.of ℚ))) [GrpObj A], IsProperSurface A → {v | ¬ Good A v}.Finite
def MainLImplication : Prop := I3c → I4c 0 → IsobaricLFunctionEntire → ModularityTwoHalves
def GoodPrimesImplication : Prop := I3c → IsobaricSumGluing → IsobaricLFunctionEntire → TorsionAtGoodPrime → BadPrimesFinite → S3Good
def EF : Prop := I3c → (∀ p, I4c p) → IsobaricSumGluing → IsobaricLFunctionEntire → TorsionAtGoodPrime → BadPrimesFinite → Final
end T
end AbelianSurfaceModularity
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open EllipticTateModule (IsOpenKernelHom ez um IsComplexConjugation₄ SplC normOfPlaceUnder IsQuadraticExtensionFld Full)
open scoped Classical Matrix Pointwise
noncomputable section
namespace AbelianSurfaceModularity
namespace ExactModularityIrreducibleCase
open PotentiallyAbelianModularity
variable {l : ℕ} [Fact l.Prime]

theorem isExactlyModularAt_of_not_unipotent {n : ℕ} {p w : ℕ} {ι : Ql l ≃+* ℂ} {k : Fld} [NumberField k] {r : Rep n (Ql l)}
    (h : IsExactlyModularAt 0 w ι k r) (hn : ∀ P : Ideal Zb, P.IsMaximal → LiesOverPrimeNe l p P → ¬ Uni k P r) : IsExactlyModularAt p w ι k r := by
  obtain ⟨S, u, e, t, B, hB⟩ := h
  refine ⟨S, u, e, t, B, fun P hP o φ f => hB P hP (o.imp id fun h => ?_) φ f⟩
  exact absurd h.2 (hn P hP h.1)

theorem ind_self {n : ℕ} (r : Rep n (Ql l)) : IsInd ⊥ ⊥ r r :=
  ⟨1, fun _ => 1, fun _ => Gal_bot 1, fun g hg => ⟨0, by simpa using hg, fun i _ => Subsingleton.elim _ _⟩,
    fun g hg => by simp [hg]⟩

theorem uni_one {k : Fld} {P : Ideal Zb} {ψ : G → (Ql l)ˣ} (h : ∀ g ∈ Ine P, ψ g = 1) :
    Uni k P (WeilDeligneTheory.r1 ψ) := fun g hg => by
  rw [r1_one.2 (h g hg.1)]
  simp [Matrix.charpoly]

theorem uni_tw {n : ℕ} {k : Fld} {P : Ideal Zb} {ψ : G → (Ql l)ˣ} {r : Rep n (Ql l)}
    (h : ∀ g ∈ Ine P, ψ g = 1) (hu : Uni k P r) : Uni k P (TensorProductLifting.tw r fun g => (ψ g)⁻¹) := fun g hg => by
  rw [tw_val, h g hg.1]
  simpa using hu g hg

theorem irr_step (hC : T.CliffordInducedFromType) (hP : T.CMTypeCharacterExact) (hF : T.UnramifiedAtLFiniteOrder) (h1 : T.M1c) (hS : T.ModularSumInductionExact) (hT : T.MTc)
    (hA : T.MAc) (hL : T.RationalProjTraceSoluble) (hR : T.RationalProjectiveTraces₂) (hI' : T.InducedUnipotentInertia) (p : ℕ) {n : ℕ} (ι : Ql l ≃+* ℂ) (r : Rep n (Ql l))
    (hn : 0 < n) (hr : IsContinuousFinitelyRamified ⊥ r) (hI : Irr (Gal ⊥) r) (ho : InertiaEigenvaluesOneOrCyclotomic ⊥ r) (hw : IsPureOfWeight₅ 1 ⊥ r) (hp : PAb ⊥ r)
    (hc : n ≤ 3 ∨ n = 4 ∧ ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → ∀ φ, IsFrob ⊥ P φ →
      ∃ f : ℤ[X], (r φ).val.charpoly = f.map (Int.castRingHom _))
    (hU : ∀ P : Ideal Zb, P.IsMaximal → LiesOverPrimeNe l p P → Uni ⊥ P r) : IsExactlyModularAt p 1 ι ⊥ r := by
  obtain ⟨k, N, n', r', m, χ, hk, h2, hq, -, hr', hi, hind, hm, hkN, hN, hχ, hd⟩ :=
    hC l n r hn hr hI ho hw hp
  have hfd : FiniteDimensional ℚ k := by
    obtain ⟨F, -, q, -⟩ := hk
    exact q.fd
  have : NumberField k := { to_finiteDimensional := hfd }
  have hpos := n_pos hn hr hind
  have hin : ∀ P : Ideal Zb, P.IsMaximal → LiesOverPrimeNe l p P → Ine P ≤ Gal k ∧ Uni k P r' := fun P hP o => by
    have := hI' l n n' ⊥ k r r' P hpos bot_le hfd hr.hom hr'.hom hind hP (hU P hP o) 1 (Gal_bot 1)
    rw [one_smul] at this
    exact ⟨fun g hg => this.1 ⟨hg, Gal_bot g⟩, this.2⟩
  obtain ⟨ψ, pr, pt, pw, p1⟩ := hP p l k m hk hm fun P hP o => (hin P hP o).1
  have hψ := r1_hom.1 pr.hom
  let r₀ : Rep n' (Ql l) := TensorProductLifting.tw r' fun g => (ψ g)⁻¹
  have hz : IsOpenKernelHom (Gal k) r₀ := tw_fz hN hr'.hom hψ hd fun i =>
    (hF l N _ hN).1 (isContinuousFinitelyRamified_mul_inv (hχ i).1 (isContinuousFinitelyRamified_mono hkN pr)) (hasInertiaType_mul_inv_zero hkN (hχ i).2 pt)
  have hrel : ∀ g, (r' g).val = (ψ g : Ql l) • (r₀ g).val := fun g => by
    rw [tw_val, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
  have hn4 : n ≤ 4 := by rcases hc with h | ⟨h, -⟩ <;> omega
  have hsol : Group.IsSolvable (Subgroup.closure (r₀ '' (Gal k : Set G))) := by
    have : n' = 1 ∨ n' = 2 := by omega
    rcases this with rfl | rfl
    · exact sol1 _
    · rcases hc with h | ⟨rfl, hB⟩
      · omega
      · exact fz_sol2 hL hz (hR l k r r₀ r' ψ m (hq (by norm_num)) hk hr hz pr pt pw
          (fun g _ => hrel g) hind hB)
  have m0 : IsExactlyModularAt p 0 ι k r₀ := hA p l n' ι k r₀ (Or.inr hk) hpos hz (tw_irr hi) hsol
  have m1 : IsExactlyModularAt p 1 ι k (WeilDeligneTheory.r1 ψ) := h1 p l ι k ψ m 1 pr pt pw fun P hP lP => by
    rcases (hm P hP lP).1 with h | h <;> simp [h]
  have mt : IsExactlyModularAt p (0 + 1) ι k r' := hT p l n' n' 1 ι 0 1 k r' r₀ (WeilDeligneTheory.r1 ψ) (Or.inr hk) hr'.hom hz.1 pr.hom pw
    (fun g _ => by rw [hrel, Matrix.trace_smul, r1_val]; simp [mul_comm])
    (fun P hP o u => ⟨uni_tw (p1 P hP o) u, uni_one (p1 P hP o)⟩) m0 m1
  exact (hS p l n n' ι 1 ⊥ r r').2.2 k tr_bot bot_le (Or.inr hk) hr hr' hind mt

theorem irr_all (hC : T.CliffordInducedFromType) (hP : T.CMTypeCharacterExact) (hF : T.UnramifiedAtLFiniteOrder) (h1 : T.M1c) (hS : T.ModularSumInductionExact) (hT : T.MTc)
    (hA : T.MAc) (hL : T.RationalProjTraceSoluble) (hR : T.RationalProjectiveTraces₂) (hI' : T.InducedUnipotentInertia) (p : ℕ) {n : ℕ} (ι : Ql l ≃+* ℂ) (r : Rep n (Ql l))
    (hn : 0 < n) (hr : IsContinuousFinitelyRamified ⊥ r) (hI : Irr (Gal ⊥) r) (ho : InertiaEigenvaluesOneOrCyclotomic ⊥ r) (hw : IsPureOfWeight₅ 1 ⊥ r) (hp : PAb ⊥ r)
    (hc : n ≤ 3 ∨ n = 4 ∧ ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → ∀ φ, IsFrob ⊥ P φ →
      ∃ f : ℤ[X], (r φ).val.charpoly = f.map (Int.castRingHom _)) : IsExactlyModularAt p 1 ι ⊥ r := by
  by_cases hE : ∃ P : Ideal Zb, P.IsMaximal ∧ LiesOverPrimeNe l p P ∧ Uni ⊥ P r
  · obtain ⟨P₀, m₀, o₀, u₀⟩ := hE
    refine irr_step hC hP hF h1 hS hT hA hL hR hI' p ι r hn hr hI ho hw hp hc fun P hP o => ?_
    obtain ⟨g, rfl⟩ := same_bot o₀.1 m₀ hP o₀.2.2 o.2.2
    exact (hI' l n n ⊥ ⊥ r r P₀ hn bot_le inferInstance hr.hom hr.hom (ind_self r) m₀ u₀ g (Gal_bot g)).2
  · refine isExactlyModularAt_of_not_unipotent (irr_step hC hP hF h1 hS hT hA hL hR hI' 0 ι r hn hr hI ho hw hp hc
      fun P _ o => absurd o.1 Nat.not_prime_zero) fun P hP o u => hE ⟨P, hP, o, u⟩
end ExactModularityIrreducibleCase
end AbelianSurfaceModularity
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open AutomorphicRepresentationsGL (Cusp)
open PolarisedDeformation (Sph UnramifiedWithFrobeniusCharpoly)
open EllipticTateModule (IsOpenKernelHom IsEllipticCurveOver GoodAt TorIso Cen E₁ IsValuationRingOf SplC)
open EllipticTateModule (ez)
noncomputable section
namespace TotallyRealModularity.AbelianSurfaceAuxiliary
def HoldsAtPlacesOver (p : ℕ) (q : Ideal Zb → Prop) : Prop := ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → q P
def IsRelativelyUnramifiedAt (p : ℕ) (F K : Fld) : Prop := HoldsAtPlacesOver p fun P => Ine P ⊓ Gal F ≤ Gal K
def AuxiliaryFieldExistsTwoPrimes : Prop := ∀ (l p : ℕ) (F N N' : Fld), l.Prime → p.Prime → l ≠ p → TR F → UnramIn l F → FiniteDimensional ℚ N →
    FiniteDimensional ℚ N' → UnramIn l N → GalOver F N' → IsRelativelyUnramifiedAt p F N' → ∃ E : Fld, SolStep F E ∧ TR E ∧ UnramIn l E ∧ IsRelativelyUnramifiedAt p
    F E ∧ HoldsAtPlacesOver l (fun P => loc E P ≤ Gal N) ∧ HoldsAtPlacesOver p fun P => loc E P ≤ Gal N'
def CurveP : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (p : ℕ) (F : Fld) (r : Rep 2 (ZMod l)), C < l → p.Prime → l ≠ p →
    TR F → UnramIn l F → IsOpenKernelHom (Gal F) r → (∀ g ∈ Gal F, (r g).val.det = eb l g) → IsPotentiallyPeuRamifiee F r → HoldsAtPlacesOver p (fun P => Unram F P r)
    → ∃ (k : Fld) (A : WeierstrassCurve Qb), GalOver F k ∧ TR k ∧ UnramIn l k ∧ IsRelativelyUnramifiedAt p F k ∧ IsEllipticCurveOver k A ∧ TorIso k (Gal k) A
    r ∧ HoldsAtPlacesOver l (fun P => ∃ a, GoodAt k A P a) ∧ HoldsAtPlacesOver p fun P => ∃ a, GoodAt k A P a
def SolubleTowerTwoPrimes : Prop := ∀ (l p : ℕ) (F F' N₀ : Fld) (U : Set (Ideal Zb)) (B : Finset ℕ), l.Prime → p.Prime → l ≠ 2 → TR F' →
    GalOver F F' → UnramIn l F' → FiniteDimensional ℚ N₀ → (∀ P ∈ U, P.IsMaximal ∧ (l : Zb) ∉ P ∧ (p : Zb) ∉ P ∧ ¬ Off B
    P) → (∀ P ∈ U, ∀ g ∈ Gal F, g • P ∈ U) → ∃ K E₀ : Fld, GalOver F K ∧ F' ≤ K ∧ IsAdmissibleBasePair K E₀ ∧ UnramIn l K ∧ SplC l E₀ ∧
    SplC p E₀ ∧ HoldsAtPlacesOver p (fun P => loc F' P ≤ Gal K) ∧ ∀ P ∈ U, loc K P ≤ Gal N₀ ⊓ Gal E₀
def ResidualPotentialModularityAtP : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (p : ℕ) (F N₀ : Fld) (ι : Ql l ≃+* ℂ) (r : Rep 2 (ZMod l)) (B₀ :
    Finset ℕ), p.Prime → l ≠ p → TR F → C < l → UnramIn l F → IsBigResidualCyclotomicDet F r → IsPotentiallyPeuRamifiee F r → HoldsAtPlacesOver p (fun P => Unram F P r) → l ∉
    B₀ → p ∉ B₀ → FiniteDimensional ℚ N₀ → ∃ (K E₀ : Fld) (_ : NumberField K) (U : Set (Ideal Zb)) (π : Cusp K (Fin 2)),
    PotentialModularityDatum ι F K E₀ U r π ∧ (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B₀ P → P ∈ U) ∧ (∀ P ∈ U, loc K P ≤ Gal N₀) ∧ IsRelativelyUnramifiedAt p F K ∧
    SplC p E₀ ∧ HoldsAtPlacesOver p (· ∉ U)
def PotentialModularityLiftAtP : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (p : ℕ) (F : Fld) (ι : Ql l ≃+* ℂ) (R : Rep 2 (Ol l)) (r : Rep 2
    (ZMod l)), p.Prime → l ≠ p → TR F → C < l → UnramIn l F → CrystallineLiftDatum F R r → IsPotentiallyPeuRamifiee F r → HoldsAtPlacesOver p (fun P => Unram F P R) → ∃
    (K E₀ : Fld) (_ : NumberField K) (π : Cusp K (Fin 2)), GalOver F K ∧ TR K ∧ ImaginaryQuadratic E₀ ∧ IsRelativelyUnramifiedAt p F K ∧ SplC p E₀ ∧ Irr (Gal
    (K ⊔ E₀)) (red R) ∧ QuaternionJacquetLanglands.IsWeightTwo π ∧ AtS ι E₀ π R ∧ HoldsAtPlacesOver p (Sph π)
def Down : Prop := ∀ (l : ℕ) [Fact l.Prime] (p : ℕ) (F K E₀ : Fld) [NumberField F] [NumberField K] (ι : Ql l ≃+* ℂ) (R :
    Rep 2 (Ol l)) (π : Cusp F (Fin 2)) (π' : Cusp K (Fin 2)), TR F → TR K → GalOver F K → ImaginaryQuadratic E₀ → IsRelativelyUnramifiedAt p F K → SplC p E₀
    → IsRep (Gal F) R → Irr (Gal (K ⊔ E₀)) (red R) → QuaternionJacquetLanglands.IsWeightTwo π → QuaternionJacquetLanglands.IsWeightTwo π' → (∃ B : Finset ℕ, ∀ P hP, Off B P → Sph π P ∧
    UnramifiedWithFrobeniusCharpoly ι F P R (hp2 π P hP)) → AtS ι E₀ π' R → HoldsAtPlacesOver p (Sph π') → HoldsAtPlacesOver p (Sph π)
def Par : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] (ι : Ql l ≃+* ℂ) (R : Rep 2 (Ol l)) (π : Cusp F
    (Fin 2)), TR F → IsRep (Gal F) R → Irr (Gal F) (red R) → QuaternionJacquetLanglands.IsWeightTwo π → (∃ B : Finset ℕ, ∀ P hP, Off B P → Sph π P ∧
    UnramifiedWithFrobeniusCharpoly ι F P R (hp2 π P hP)) → ∀ P hP, (l : Zb) ∉ P → Sph π P → UnramifiedWithFrobeniusCharpoly ι F P R (hp2 π P hP)
def Ker : Prop := ∀ (l : ℕ) [Fact l.Prime] (k k' : Fld) (s : Rep 2 ℤ_[l]), TR k' → k ≤ k' → IsHom (Gal k) s → (∀ g ∈ Gal
    k', (s g).val.det = ez l g) → ∃ k₀ : Fld, k₀ ≤ k' ∧ SolStep k k₀ ∧ ∀ g, g ∈ Gal k₀ ↔ g ∈ Gal k ∧ (s g).val.det = ez
    l g
end TotallyRealModularity.AbelianSurfaceAuxiliary
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open EllipticTateModule (IsOpenKernelHom ez um IsComplexConjugation₄ SplC normOfPlaceUnder IsQuadraticExtensionFld Full)
open scoped Classical Matrix Pointwise
noncomputable section
namespace AbelianSurfaceModularity
namespace IndexTwoCharacterInduction
variable {l n : ℕ} [Fact l.Prime] {k : Fld}

theorem gb (g : G) : g ∈ Gal ⊥ := EllipticTateModule.TorsionGaloisAction.mem_Gal.2 fun x hx => by
  obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
  exact g.commutes q

theorem hom_pow {A : Type} [Group A] {H : Subgroup G} {r : G → A} (h : IsHom H r) {g : G} (hg : g ∈ H) (m : ℕ) :
    r (g ^ m) = r g ^ m := by
  have h1 : r 1 = 1 := by simpa using h 1 (one_mem _) 1 (one_mem _)
  induction m with
  | zero => simpa using h1
  | succ m ih => rw [pow_succ, h _ (pow_mem hg m) _ hg, ih, pow_succ]

theorem root_one {K : Type} [Field K] {A : SquareMatrix₄ n K} {m : ℕ} (hm : A ^ m = 1) {z : K} (hz : z ∈ A.charpoly.roots) :
    z ^ m = 1 := by
  rw [mem_roots A.charpoly_monic.ne_zero, IsRoot, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at hz
  obtain ⟨v, v0, hv⟩ := hz
  have h1 : A *ᵥ v = z • v := by
    rw [Matrix.sub_mulVec, sub_eq_zero] at hv
    rw [← hv, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, Matrix.smul_mulVec, Matrix.one_mulVec]
  have h2 : ∀ j : ℕ, (A ^ j) *ᵥ v = z ^ j • v := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, h1, smul_smul, pow_succ]
  have h3 := h2 m
  rw [hm, Matrix.one_mulVec] at h3
  have h4 : (z ^ m - 1) • v = 0 := by rw [sub_smul, ← h3, one_smul, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 h4).resolve_right v0)

theorem wt0 {r : Rep n (Ql l)} (hz : IsOpenKernelHom (Gal k) r) : IsPureOfWeight₅ 0 k r := by
  obtain ⟨h, N, fN, hN⟩ := hz
  refine ⟨∅, fun P _ _ φ hφ z hr ι => ?_⟩
  have := WeilDeligneTheory.finiteIndex_gal_of_finiteDimensional N
  obtain ⟨m, m0, -, hm⟩ := (Gal N).exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero φ
  have e : (r φ).val ^ m = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← hom_pow h hφ.1, hN _ ⟨pow_mem hφ.1 m, hm⟩, Units.val_one]
  have := root_one e hr
  rw [pow_zero]
  exact Complex.norm_eq_one_of_pow_eq_one (n := m) (by rw [← map_pow, this, map_one]) (by omega)

theorem rp0 {r : Rep n (Ql l)} (hz : IsOpenKernelHom (Gal k) r) : IsContinuousFinitelyRamified k r := by
  obtain ⟨h, N, fN, hN⟩ := hz
  refine ⟨h, fun g hg => ?_, ?_⟩
  · have ho : IsOpen ((fun u => g⁻¹ * u) ⁻¹' (Gal N : Set G)) :=
      (IntermediateField.fixingSubgroup_isOpen N).preimage (continuous_const.mul continuous_id)
    refine ContinuousWithinAt.congr_of_eventuallyEq (continuousWithinAt_const (b := (r g).val)) ?_ rfl
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds (by simp [one_mem])), self_mem_nhdsWithin]
      with u hu hk
    have e1 : r (g⁻¹ * u) = 1 := hN _ ⟨(Gal k).mul_mem ((Gal k).inv_mem hg) hk, hu⟩
    have e := h g hg _ ((Gal k).mul_mem ((Gal k).inv_mem hg) hk)
    rw [mul_inv_cancel_left, e1, mul_one] at e
    rw [e]
  · obtain ⟨B, hB⟩ := AutomorphicRepresentationsGL.ae_Ine_le_gal fN
    exact ⟨B, fun P hP hO g hg => hN g ⟨hg.2, hB P hP hO hg.1⟩⟩

theorem ext_hom {Γ A : Type} [Group Γ] [Monoid A] (H : Subgroup Γ) (c : Γ) (s : Γ → A) (cc : c * c = 1) (cH : c ∉ H)
    (two : ∀ g h, g ∉ H → h ∉ H → g * h ∈ H) (h1 : ∀ g, ∀ h ∈ H, s (g * h) = s g * s h) (h2 : s c * s c = s 1)
    (h3 : ∀ g ∈ H, s g * s c = s c * s (c * g * c)) (g h : Γ) : s (g * h) = s g * s h := by
  by_cases hh : h ∈ H
  · exact h1 g h hh
  have k : ∀ x, c * (c * x) = x := fun x => by rw [← mul_assoc, cc, one_mul]
  have n : ∀ x ∈ H, c * x * c ∈ H := fun x hx => two _ _ (fun e => cH ((H.mul_mem_cancel_right hx).1 e)) cH
  have hc : ∀ x, s (x * c) = s x * s c := fun x => by
    by_cases hx : x ∈ H
    · rw [h3 x hx, ← h1 _ _ (n x hx), mul_assoc c x c, k]
    · have := two _ _ cH hx
      conv_rhs => rw [← k x, h1 _ _ this, mul_assoc, h3 _ this, ← mul_assoc, h2, ← h1 _ _ (n _ this), one_mul, k]
  have := two _ _ cH hh
  conv_rhs => rw [← k h, h1 _ _ this, ← mul_assoc, ← hc, ← h1 _ _ this, mul_assoc, k]

end IndexTwoCharacterInduction
end AbelianSurfaceModularity
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open EllipticTateModule (IsOpenKernelHom ez um IsComplexConjugation₄ SplC normOfPlaceUnder IsQuadraticExtensionFld Full)
open scoped Classical Matrix Pointwise
noncomputable section
namespace AbelianSurfaceModularity
namespace IndexTwoCharacterInduction
variable {l : ℕ} [Fact l.Prime] {F : Fld} {c : G} {θ : G → (Ql l)ˣ}

def mI (F : Fld) (c : G) (θ : G → (Ql l)ˣ) (g : G) : SquareMatrix₄ 2 (Ql l) :=
  if g ∈ Gal F then !![(θ g : Ql l), 0; 0, θ (c * g * c)] else !![0, (θ (g * c) : Ql l); θ (c * g), 0]
theorem mI_eq_diagonal_of_mem_Gal {g : G} (h : g ∈ Gal F) : mI F c θ g = !![(θ g : Ql l), 0; 0, θ (c * g * c)] := if_pos h
theorem mI_eq_antidiagonal_of_not_mem_Gal {g : G} (h : g ∉ Gal F) : mI F c θ g = !![0, (θ (g * c) : Ql l); θ (c * g), 0] := if_neg h

theorem cc2 (hc : IsComplexConjugation₄ c) : c * c = 1 := by
  obtain ⟨φ, hφ⟩ := hc
  refine AlgEquiv.ext fun z => φ.injective ?_
  show φ (c (c z)) = φ z
  rw [hφ, hφ, star_star]

structure I2 (F : Fld) (c : G) : Prop where
  cc : c * c = 1
  cF : c ∉ Gal F
  two : ∀ g h, g ∉ Gal F → h ∉ Gal F → g * h ∈ Gal F

section
variable (D : I2 F c)
include D
theorem kk (x : G) : c * (c * x) = x := by rw [← mul_assoc, D.cc, one_mul]
theorem lm (g : G) : c * g ∈ Gal F ↔ g ∉ Gal F :=
  ⟨fun h hg => D.cF (((Gal F).mul_mem_cancel_right hg).1 h), D.two _ _ D.cF⟩
theorem rm (g : G) : g * c ∈ Gal F ↔ g ∉ Gal F :=
  ⟨fun h hg => D.cF (((Gal F).mul_mem_cancel_left hg).1 h), fun h => D.two _ _ h D.cF⟩
theorem cm (g : G) : c * g * c ∈ Gal F ↔ g ∈ Gal F := by rw [rm D, lm D, not_not]

variable (hh : IsHom (Gal F) θ)
include hh
theorem t1 : ((θ 1 : (Ql l)ˣ) : Ql l) = 1 := by
  have := hom_pow hh (one_mem _) 0
  rw [pow_zero, pow_zero] at this
  rw [this, Units.val_one]
theorem inducedMatrix_one₃ : mI F c θ 1 = 1 := by
  rw [mI_eq_diagonal_of_mem_Gal (one_mem _), mul_one, D.cc, t1 D hh, Matrix.one_fin_two]
theorem mI_self_eq_swap : mI F c θ c = !![0, 1; 1, 0] := by rw [mI_eq_antidiagonal_of_not_mem_Gal D.cF, D.cc, t1 D hh]
theorem inducedMatrix_mul₄ (g h : G) : mI F c θ (g * h) = mI F c θ g * mI F c θ h := by
  have hv : ∀ x ∈ Gal F, ∀ y ∈ Gal F, ((θ (x * y) : (Ql l)ˣ) : Ql l) = θ x * θ y := fun x hx y hy => by
    rw [hh x hx y hy, Units.val_mul]
  refine ext_hom (Gal F) c _ D.cc D.cF D.two (fun g h hh' => ?_) ?_ (fun g hg => ?_) g h
  · by_cases hg : g ∈ Gal F
    · have e : c * (g * h) * c = (c * g * c) * (c * h * c) := by simp only [mul_assoc, kk D]
      rw [mI_eq_diagonal_of_mem_Gal (mul_mem hg hh'), mI_eq_diagonal_of_mem_Gal hg, mI_eq_diagonal_of_mem_Gal hh', Matrix.mul_fin_two, e, hv _ hg _ hh',
        hv _ ((cm D g).2 hg) _ ((cm D h).2 hh')]
      simp
    · have e1 : g * h * c = (g * c) * (c * h * c) := by simp only [mul_assoc, kk D]
      have e2 : c * (g * h) = (c * g) * h := (mul_assoc _ _ _).symm
      have hgh : g * h ∉ Gal F := fun e => hg (((Gal F).mul_mem_cancel_right hh').1 e)
      rw [mI_eq_antidiagonal_of_not_mem_Gal hgh, mI_eq_antidiagonal_of_not_mem_Gal hg, mI_eq_diagonal_of_mem_Gal hh', Matrix.mul_fin_two, e1, e2, hv _ ((rm D g).2 hg) _ ((cm D h).2 hh'),
        hv _ ((lm D g).2 hg) _ hh']
      simp
  · rw [mI_self_eq_swap D hh, inducedMatrix_one₃ D hh, Matrix.mul_fin_two, Matrix.one_fin_two]
    simp
  · have e : c * (c * g * c) * c = g := by simp only [mul_assoc, kk D, D.cc, mul_one]
    rw [mI_self_eq_swap D hh, mI_eq_diagonal_of_mem_Gal hg, mI_eq_diagonal_of_mem_Gal ((cm D g).2 hg), e, Matrix.mul_fin_two, Matrix.mul_fin_two]
    simp
end

def iH (D : I2 F c) (hh : IsHom (Gal F) θ) : G →* SquareMatrix₄ 2 (Ql l) :=
  { toFun := mI F c θ, map_one' := inducedMatrix_one₃ D hh, map_mul' := inducedMatrix_mul₄ D hh }
def iR (D : I2 F c) (hh : IsHom (Gal F) θ) : Rep 2 (Ql l) := fun g => (iH D hh).toHomUnits g
theorem iR_val_eq_mI (D : I2 F c) (hh : IsHom (Gal F) θ) (g : G) : (iR D hh g).val = mI F c θ g := rfl

theorem trace_iR_eq_ite (D : I2 F c) (hh : IsHom (Gal F) θ) (g : G) :
    (iR D hh g).val.trace = if g ∈ Gal F then (θ g : Ql l) + θ (c * g * c) else 0 := by
  rw [iR_val_eq_mI]
  by_cases hg : g ∈ Gal F
  · rw [mI_eq_diagonal_of_mem_Gal hg, if_pos hg, Matrix.trace_fin_two_of]
  · rw [mI_eq_antidiagonal_of_not_mem_Gal hg, if_neg hg, Matrix.trace_fin_two_of, add_zero]

theorem Fz_iR_of_Fz (D : I2 F c) (fF : FiniteDimensional ℚ F) (hz : IsOpenKernelHom (Gal F) θ) : IsOpenKernelHom (Gal ⊥) (iR D hz.1) := by
  refine ⟨fun a _ b _ => map_mul (iH D hz.1).toHomUnits a b, ?_⟩
  obtain ⟨N, fN, hN⟩ := hz.2
  refine ⟨(F ⊔ N) ⊔ N.map (c : Qb →ₐ[ℚ] Qb), inferInstance, fun g hg => Units.ext ?_⟩
  have gK := EllipticTateModule.TorsionGaloisAction.mem_Gal.1 hg.2
  have gF : g ∈ Gal F := EllipticTateModule.TorsionGaloisAction.mem_Gal.2 fun x hx => gK x ((le_sup_of_le_left le_sup_left : F ≤ (F ⊔ N) ⊔ N.map (c : Qb →ₐ[ℚ] Qb)) hx)
  have gN : g ∈ Gal N := EllipticTateModule.TorsionGaloisAction.mem_Gal.2 fun x hx => gK x ((le_sup_of_le_left le_sup_right : N ≤ (F ⊔ N) ⊔ N.map (c : Qb →ₐ[ℚ] Qb)) hx)
  have gC : c * g * c ∈ Gal N := EllipticTateModule.TorsionGaloisAction.mem_Gal.2 fun x hx => by
    have h1 : c x ∈ (F ⊔ N) ⊔ N.map (c : Qb →ₐ[ℚ] Qb) :=
      (le_sup_right : N.map (c : Qb →ₐ[ℚ] Qb) ≤ _) ((IntermediateField.mem_map _).2 ⟨x, hx, rfl⟩)
    show c (g (c x)) = x
    rw [gK _ h1]
    exact congrArg (fun t : G => t x) D.cc
  rw [iR_val_eq_mI, mI_eq_diagonal_of_mem_Gal gF, hN _ ⟨gF, gN⟩, hN _ ⟨(cm D g).2 gF, gC⟩, Units.val_one, Units.val_one, Matrix.one_fin_two]

theorem r1_val (χ : G → (Ql l)ˣ) (g : G) : (WeilDeligneTheory.r1 χ g).val = Matrix.diagonal fun _ => (χ g : Ql l) := rfl

theorem r1_fz (hz : IsOpenKernelHom (Gal F) θ) : IsOpenKernelHom (Gal F) (WeilDeligneTheory.r1 θ) := by
  refine ⟨fun a ha b hb => Units.ext ?_, ?_⟩
  · rw [Units.val_mul, r1_val, r1_val, r1_val, Matrix.diagonal_mul_diagonal, hz.1 a ha b hb, Units.val_mul]
  · obtain ⟨N, fN, hN⟩ := hz.2
    exact ⟨N, fN, fun g hg => Units.ext (by rw [r1_val, hN g hg]; simp)⟩

theorem r1_tr (g : G) : (WeilDeligneTheory.r1 θ g).val.trace = θ g := by
  rw [r1_val]; simp [Matrix.trace]

theorem cmf (hQ : IsQuadraticExtensionFld ⊥ F) (D : I2 F c) (hc : IsComplexConjugation₄ c) : IsCMSubfield₂ F := by
  refine ⟨⊥, EllipticTateModule.NonDihedralAuxiliaryChoice.tr_bot, hQ, fun c' hc' hm => ?_⟩
  obtain ⟨φ, hφ⟩ := hc
  obtain ⟨φ', hφ'⟩ := hc'
  obtain ⟨h, e⟩ := ex_h φ φ'
  have e1 : h * c' = c * h := AlgEquiv.ext fun z => φ.injective (by
    show φ (h (c' z)) = φ (c (h z))
    rw [← e, hφ', hφ, e])
  have h1 : h * c' ∈ Gal F ↔ h ∈ Gal F := (Gal F).mul_mem_cancel_right hm
  rw [e1, lm D] at h1
  tauto

theorem ind_ind (D : I2 F c) (hh : IsHom (Gal F) θ) : IsInd ⊥ F (WeilDeligneTheory.r1 θ) (iR D hh) := by
  have ci : c⁻¹ = c := inv_eq_of_mul_eq_one_left D.cc
  refine ⟨2, ![1, c], fun i => gb _, fun g _ => ?_, fun g _ => ?_⟩
  · by_cases hg : g ∈ Gal F
    · refine ⟨0, by simpa using hg, fun i hi' => ?_⟩
      fin_cases i
      · rfl
      · have : c * g ∈ Gal F := by simpa [ci] using hi'
        exact absurd hg ((lm D g).1 this)
    · refine ⟨1, by simpa [ci] using (lm D g).2 hg, fun i hi' => ?_⟩
      fin_cases i
      · exact absurd (by simpa using hi') hg
      · rfl
  · rw [trace_iR_eq_ite, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, inv_one, one_mul, mul_one, r1_tr, ci]
    by_cases hg : g ∈ Gal F
    · rw [if_pos hg, if_pos hg, if_pos ((cm D g).2 hg)]
    · rw [if_neg hg, if_neg hg, if_neg (fun e => hg ((cm D g).1 e)), add_zero]

theorem induction_of_modularSumInduction (h1 : T.M1) (hS : T.ModularSumInduction) : SystemCharacterData.InducedRepresentationModular := by
  intro l _ ι F c θ hQ hc hcF hz hI
  haveI := hQ.fd
  haveI : NumberField F := { to_finiteDimensional := hQ.fd }
  have D : I2 F c := ⟨cc2 hc, hcF, fun g h => hQ.two g (gb g) h (gb h)⟩
  have fI := Fz_iR_of_Fz D hQ.fd hz
  have fR := r1_fz hz
  have md := h1 l ι F θ 0 0 (rp0 fR) (fun P hP hl g hg => by simpa using hI P hP hl g hg) (wt0 fR)
  have := (hS l 2 1 ι 0 ⊥ (iR D hz.1) (WeilDeligneTheory.r1 θ)).2.2 F EllipticTateModule.NonDihedralAuxiliaryChoice.tr_bot bot_le (Or.inr (cmf hQ D hc))
    (rp0 fI) (rp0 fR) (ind_ind D hz.1) md
  exact ⟨_, fI.1, wt0 fI, this, trace_iR_eq_ite D hz.1⟩
end IndexTwoCharacterInduction
end AbelianSurfaceModularity
end
end
section
namespace AbelianSurfaceModularity
theorem SystemCharacterData.ind (h1 : T.M1) (hS : T.ModularSumInduction) : SystemCharacterData.InducedRepresentationModular := IndexTwoCharacterInduction.induction_of_modularSumInduction h1 hS
theorem SystemCharacterData.coefficientIntegralityPurity_holds₂ : SystemCharacterData.CoefficientIntegralityPurity := IndexTwoCharacterInduction.coefficientIntegralityPurity_holds
end AbelianSurfaceModularity
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open EllipticTateModule (IsOpenKernelHom ez um IsComplexConjugation₄ SplC normOfPlaceUnder IsQuadraticExtensionFld Full)
open scoped Classical Matrix Pointwise
noncomputable section
namespace AbelianSurfaceModularity
namespace InvariantCharDirichletTwist

theorem inertia_fixes_endomorphism {S : Sys} {p : ℕ} (ok : S.SystemConsequences) (hU : S.IsUnramifiedOverPrime p) (hp : p.Prime) {P : Ideal Zb} (hP : P.IsMaximal)
    (hm : (p : Zb) ∈ P) {g : G} (hg : g ∈ Ine P) (x : S.E) : S.a g x = x := by
  obtain ⟨l, hl, hl'⟩ := Nat.exists_infinite_primes (p + 1)
  haveI : Fact l.Prime := ⟨hl'⟩
  have h1 : S.ρ l g = 1 := hU l P hP ⟨hp, by omega, hm⟩ g ⟨hg, TwistedRankTwoSystem.gb g⟩
  have h2 := ok.eqv l g x
  rw [h1] at h2
  simp only [Units.val_one, mul_one, one_mul] at h2
  exact ok.inj l h2

theorem tw {F : Fld} {c : G} {η χ ξ : G → Qbˣ} (hz : IsOpenKernelHom (Gal F) χ) (hξ : IsOpenKernelHom (Gal ⊥) ξ)
    (rel : ∀ g ∈ Gal F, χ g = η g * χ (c * g * c⁻¹)) : ∃ χ₂ : G → Qbˣ, IsOpenKernelHom (Gal F) χ₂ ∧
      (∀ g ∈ Gal F, χ₂ g = η g * χ₂ (c * g * c⁻¹)) ∧ ∀ g, χ₂ g = χ g * (ξ g)⁻¹ := by
  obtain ⟨h1, N, fN, t1⟩ := hz
  obtain ⟨h2, N', fN', t2⟩ := hξ
  have := fN
  have := fN'
  have one : ξ 1 = 1 := t2 1 (one_mem _)
  have cj : ∀ g, ξ (c * g * c⁻¹) = ξ g := fun g => by
    have e := h2 c (TwistedRankTwoSystem.gb c) c⁻¹ (TwistedRankTwoSystem.gb _)
    rw [mul_inv_cancel, one] at e
    rw [h2 _ (TwistedRankTwoSystem.gb _) _ (TwistedRankTwoSystem.gb _), h2 _ (TwistedRankTwoSystem.gb _) _ (TwistedRankTwoSystem.gb _), mul_comm (ξ c), mul_assoc, ← e, mul_one]
  refine ⟨fun g => χ g * (ξ g)⁻¹, ⟨fun a ha b hb => ?_, N ⊔ N', inferInstance, fun g hg => ?_⟩, fun g hg => ?_, fun _ => rfl⟩
  · simp only
    rw [h1 a ha b hb, h2 a (TwistedRankTwoSystem.gb a) b (TwistedRankTwoSystem.gb b), mul_inv]
    exact mul_mul_mul_comm _ _ _ _
  · simp only
    rw [t1 g ⟨hg.1, TwistedRankTwoSystem.gl le_sup_left hg.2⟩, t2 g ⟨TwistedRankTwoSystem.gb g, TwistedRankTwoSystem.gl le_sup_right hg.2⟩]
    simp
  · simp only
    rw [cj, rel g hg, mul_assoc]

end InvariantCharDirichletTwist

open TwistedRankTwoSystem in
theorem gammaCaseCharacterExact_of (hP : T.EndomorphismActionPieces) (h9 : T.HilbertNinetyCharacters) (hT : T.InvariantCharIsDirichletOnInertia) : T.GammaCaseCharacterExact := by
  rintro p S ok ⟨t, b, v, b', c, st, sv, cc, ct, cv, vt, pm, ex⟩ hU
  obtain ⟨⟨rg, -, mu, fx⟩, -⟩ := hP S ok
  have h : H S t v b b' c := ⟨st, sv, ct, cv, vt, rg, mu, system_endomorphism_eq_zero_of_zsmul_eq_zero S ok, system_int_eq_zero_of_add_zsmul_eq_zero S st⟩
  have c2 : c * c = 1 := c_sq cc
  have cin : c⁻¹ = c := inv_eq_of_mul_eq_one_left c2
  obtain ⟨F, fdF, hF⟩ := fx t
  obtain ⟨Nv, fdv, hNv⟩ := fx v
  have neg : ∀ g, g ∉ Gal F → S.a g t = -t := fun g hg => (pm g).resolve_left fun e => hg ((hF g).2 e)
  have an : ∀ g, S.a g (-t) = -S.a g t := fun g => by
    obtain ⟨f, hf⟩ := rg g
    rw [hf, hf, map_neg]
  have cF : c ∉ Gal F := fun e => tn h (ct.symm.trans ((hF c).1 e))
  have qd : IsQuadraticExtensionFld ⊥ F := ⟨bot_le, fdF, fun g _ k _ hg hk => (hF _).2 (by
    rw [mu, neg k hk, an, neg g hg, neg_neg]), c, gb c, cF⟩
  have cg : ∀ g ∈ Gal F, c * g * c ∈ Gal F := fun g hg => (hF _).2 (by
    rw [mu, mu, ct, an, (hF g).1 hg, an, ct, neg_neg])
  have pos : ∀ g ∈ Gal F, S.a g t = t := fun g hg => (hF g).1 hg
  have ex' : ∀ g ∈ Gal F, ∃ m x y, IsActionCoordinates S t v g m x y := fun g hg => ex g (pos g hg)
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (b : Qb) (n := 2) (by norm_num)
  obtain ⟨d', hd'⟩ := IsAlgClosed.exists_pow_nat_eq (b' : Qb) (n := 2) (by norm_num)
  have hn : (-d) ^ 2 = (b : Qb) := by rw [neg_sq, hd]
  have fz : IsOpenKernelHom (Gal F) (u S t v (-d)) := ⟨u_hom h hn pos ex', Nv, fdv, fun g hg =>
    u_one h hn ((hNv g).1 hg.2)⟩
  obtain ⟨χ₃, fz3, rel3⟩ := h9 F c _ qd cc cF fz (fun g hg => by
    rw [cin]
    obtain ⟨m, x, y, e⟩ := ex' g hg
    refine Units.ext ?_
    rw [Units.val_mul, u_val h hn e, u_val h hn (cj h e), z_eq h e, z_eq h (cj h e), Units.val_one]
    have := z_neg h hd e
    rw [z_eq h e, z_eq h e] at this
    rw [← this]; push_cast; ring)
  have fix : ∀ P : Ideal Zb, P.IsMaximal → p.Prime → (p : Zb) ∈ P → ∀ g ∈ Ine P, ∀ x, S.a g x = x :=
    fun P hM pp hm g hg x => InvariantCharDirichletTwist.inertia_fixes_endomorphism ok hU pp hM hm hg x
  have inF : ∀ P : Ideal Zb, P.IsMaximal → p.Prime → (p : Zb) ∈ P → Ine P ≤ Gal F :=
    fun P hM pp hm g hg => (hF g).2 (fix P hM pp hm g hg t)
  obtain ⟨ξ, fξ, hξ⟩ : ∃ ξ : G → Qbˣ, IsOpenKernelHom (Gal ⊥) ξ ∧ ∀ P : Ideal Zb, P.IsMaximal → p.Prime → (p : Zb) ∈ P →
      ∀ g ∈ Ine P, χ₃ g = ξ g := by
    by_cases pp : p.Prime
    · obtain ⟨ξ, f, e⟩ := hT p F c χ₃ pp qd cc cF fz3 (fun P hM hm => ⟨inF P hM pp hm, fun g hg => by
        rw [rel3 g (inF P hM pp hm hg), u_one h hn (fix P hM pp hm g hg v), one_mul]⟩)
      exact ⟨ξ, f, fun P hM _ hm g hg => e P hM hm g hg⟩
    · exact ⟨fun _ => 1, ⟨fun _ _ _ _ => by simp, ⊥, inferInstance, fun _ _ => rfl⟩, fun _ _ q => absurd q pp⟩
  obtain ⟨χ₀, ⟨hom0, Nc, fdc, tr0⟩, rel0, e0⟩ := InvariantCharDirichletTwist.tw fz3 fξ rel3
  have := fdF; have := fdc; have := fdv
  obtain ⟨n, n0, hpw⟩ := power_mem_aux (F ⊔ Nc)
  have one0 : χ₀ 1 = 1 := tr0 1 (one_mem _)
  have powc : ∀ g ∈ Gal F, ∀ j : ℕ, χ₀ (g ^ j) = χ₀ g ^ j := fun g hg j => by
    induction j with
    | zero => simpa using one0
    | succ j ih => rw [pow_succ, hom0 _ (pow_mem hg j) _ hg, ih, pow_succ]
  let χ₁ : G → Qbˣ := fun g => if g ∈ Gal F then χ₀ g else 1
  have pw₁ : ∀ g, χ₁ g ^ n = 1 := fun g => by
    by_cases hg : g ∈ Gal F
    · simp only [χ₁, if_pos hg]
      rw [← powc g hg n]
      exact tr0 _ ⟨pow_mem hg n, gl le_sup_right (hpw g)⟩
    · simp [χ₁, hg]
  have mem : ∀ g, (χ₁ g : Qb) ∈ AdjoinRootsOfUnityField d d' n := fun g => rootOfUnity_mem_adjoinRootsOfUnityField d d' n0 (by rw [← Units.val_pow_eq_pow_val, pw₁, Units.val_one])
  refine ⟨F, F ⊔ Nc ⊔ Nv, AdjoinRootsOfUnityField d d' n, t, v, b, b', c, ⟨d, left_mem_Mf d d' n⟩, ⟨d', right_mem_Mf d d' n⟩,
    fun g => ⟨χ₁ g, mem g⟩, n, ⟨st, sv, cc, cv, vt, qd, cF, pos, neg, finiteDimensional_Mf d d' n, ?_, ?_, ?_, n0, ?_, inferInstance,
      le_sup_left.trans le_sup_left, ?_, ?_⟩, fun P hM pp hm => ⟨inF P hM pp hm, fun g hg => ⟨?_, fix P hM pp hm g hg v⟩⟩⟩
  · exact Subtype.ext (by simpa using hd)
  · exact Subtype.ext (by simpa using hd')
  · intro g hg k hk
    exact Subtype.ext (by simp [χ₁, hg, hk, mul_mem hg hk, hom0 g hg k hk])
  · intro g
    exact Subtype.ext (by simpa using congrArg Units.val (pw₁ g))
  · intro g hg
    have h1 : g ∈ Gal F := gl (le_sup_left.trans le_sup_left) hg
    have h2 : g ∈ Gal Nc := gl (le_sup_right.trans le_sup_left) hg
    have h3 : g ∈ Gal Nv := gl le_sup_right hg
    exact ⟨Subtype.ext (by simp [χ₁, h1, tr0 g ⟨h1, h2⟩]), (hNv g).1 h3⟩
  · intro g hg
    obtain ⟨m, x, y, e⟩ := ex' g hg
    refine ⟨m, x, y, e.1, e.2, Subtype.ext ?_⟩
    have hr := rel0 g hg
    rw [cin] at hr
    have key := rel_q (A := χ₀ g) (B := χ₀ (c * g * c)) (Z := u S t v (-d) g) hd e (nrm h e)
      (by rw [← Units.val_mul, ← hr]) (by rw [u_val h hn e, z_eq h e])
    simpa [χ₁, hg, cg g hg] using key
  · have e1 : χ₀ g = 1 := by rw [e0, hξ P hM pp hm g hg, mul_inv_cancel]
    exact Subtype.ext (by simp [χ₁, inF P hM pp hm hg, e1])

open IndexTwoCharacterInduction in
theorem quadraticInductionModularExact_of (h1 : T.M1c) (hS : T.ModularSumInductionExact) : T.QuadraticInductionModularExact := by
  intro p l _ ι F c θ hQ hc hcF hz hI hO
  haveI := hQ.fd
  haveI : NumberField F := { to_finiteDimensional := hQ.fd }
  have D : I2 F c := ⟨cc2 hc, hcF, fun g h => hQ.two g (gb g) h (gb h)⟩
  have fI := Fz_iR_of_Fz D hQ.fd hz
  have fR := r1_fz hz
  have md := h1 p l ι F θ 0 0 (rp0 fR) (fun P hP hl g hg => by simpa using hI P hP hl g hg) (wt0 fR)
    (fun _ _ _ => by simp)
  have := (hS p l 2 1 ι 0 ⊥ (iR D hz.1) (WeilDeligneTheory.r1 θ)).2.2 F EllipticTateModule.NonDihedralAuxiliaryChoice.tr_bot bot_le (Or.inr (cmf hQ D hc))
    (rp0 fI) (rp0 fR) (ind_ind D hz.1) md
  refine ⟨_, fI.1, wt0 fI, this, fun P hP ho g hg => ?_, trace_iR_eq_ite D hz.1⟩
  have gF := (hO P hP ho).1 hg.1
  have e1 : θ g = 1 := (hO P hP ho).2 g hg.1
  have e2 : θ (c * g * c) = 1 := by
    have ci : c⁻¹ = c := inv_eq_of_mul_eq_one_left D.cc
    have := (hO (c • P) (EllipticTateModule.BigImagePersistence.max_smul hP c) ⟨ho.1, ho.2.1, EllipticTateModule.BigImagePersistence.nat_smul ho.2.2 c⟩).2 _
      (EllipticTateModule.BigImagePersistence.conj_mem_inertia_smul₉ c hg.1)
    rwa [ci] at this
  rw [iR_val_eq_mI, mI_eq_diagonal_of_mem_Gal gF, e1, e2, Units.val_one, ← Matrix.one_fin_two, Matrix.charpoly_one]
  simp
end AbelianSurfaceModularity
end
end
section
open CategoryTheory Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian NumberField
noncomputable section
namespace AbelianSurfaceModularity
namespace GroupObjectPullbackPoints

abbrev W (v : RamanujanSelberg.Pl ℚ) : Subalgebra (𝓞 ℚ) ℚ :=
  Localization.subalgebra.ofField ℚ v.asIdeal.primeCompl v.asIdeal.primeCompl_le_nonZeroDivisors

theorem fg_le (T : Subalgebra ℤ ℚ) (hT : T.FG) : ∃ N : ℕ, N ≠ 0 ∧ ∀ v : RamanujanSelberg.Pl ℚ, (N : 𝓞 ℚ) ∉ v.asIdeal →
    ∀ x ∈ T, x ∈ W v := by
  obtain ⟨s, rfl⟩ := hT
  refine ⟨∏ x ∈ s, x.den, Finset.prod_ne_zero_iff.2 fun x _ => x.den_ne_zero, fun v hv x hx => ?_⟩
  have hle : Algebra.adjoin ℤ (s : Set ℚ) ≤ (W v).restrictScalars ℤ := Algebra.adjoin_le fun y hy => by
    have hd : (y.den : 𝓞 ℚ) ∉ v.asIdeal := fun h => hv (Ideal.mem_of_dvd _
      (Nat.cast_dvd_cast (Finset.dvd_prod_of_mem (fun z : ℚ => z.den) hy)) h)
    change ∃ (a b : 𝓞 ℚ) (_ : b ∈ v.asIdeal.primeCompl), y = algebraMap _ ℚ a * (algebraMap _ ℚ b)⁻¹
    refine ⟨(y.num : 𝓞 ℚ), (y.den : 𝓞 ℚ), hd, ?_⟩
    simp [← div_eq_mul_inv, Rat.num_div_den]
  exact hle hx

theorem fin_of (N : ℕ) (hN : N ≠ 0) : {v : RamanujanSelberg.Pl ℚ | (N : 𝓞 ℚ) ∈ v.asIdeal}.Finite := by
  have h0 : Ideal.span {(N : 𝓞 ℚ)} ≠ ⊥ := by simpa using hN
  refine (Ideal.finite_factors h0).subset fun v hv => ?_
  simpa [Ideal.dvd_span_singleton] using hv
end GroupObjectPullbackPoints
attribute [local instance] GroupObjectPullbackPoints.gr

theorem finb : T.BadPrimesFinite := by
  intro A _ hP
  have hA := proj A hP.smooth hP.connected hP.proper
  obtain ⟨T, hfg, -, X₀, f₀, L₀, π, hπ, hb, hgc, -, hm⟩ :=
    RelativeGroupLaw.exists_fg_subalgebra_abelianSchemePropertyBundle_isPullback_of_isNoetherianRing (A₀ := ℤ)
      (relativeGroupLawOfGrpObj ℚ A.hom) (SystemToSurfaceStatement.bundle hA) ∅
  obtain ⟨x, -⟩ := ((SystemToSurfaceStatement.bundle hA).connectedFibres (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℚ)).nonempty
  obtain ⟨N, hN, h⟩ := GroupObjectPullbackPoints.fg_le T hfg
  refine (GroupObjectPullbackPoints.fin_of N hN).subset fun v hv => ?_
  by_contra hn
  exact hv (GroupObjectPullbackPoints.good_aux A v L₀ hπ (AbelianVarietySpreadingOut.relDim hπ hb x 2 hP.smooth) hb.proper hgc (fun t x y => hm t x y)
    (RingHom.codRestrict (algebraMap T ℚ) (GroupObjectPullbackPoints.W v) fun y => h v hn _ y.2) rfl)
end AbelianSurfaceModularity
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open EllipticTateModule (IsOpenKernelHom ez um IsComplexConjugation₄ SplC normOfPlaceUnder IsQuadraticExtensionFld Full)
open scoped Classical Matrix Pointwise
noncomputable section
namespace AbelianSurfaceModularity
namespace BetaCaseExactModularity
open BetaCaseModularity
variable {M : Fld} {l : ℕ} [Fact l.Prime] {S : Sys}

theorem unr {p : ℕ} (hu : S.IsUnramifiedOverPrime p) {H : Fld} {t : S.E} {β : ℤ_[l]} {s : Rep 2 ℤ_[l]} (ps : S.IsEigenlatticeAction (Gal H) t β s)
    (P : Ideal Zb) (hm : P.IsMaximal) (ho : LiesOverPrimeNe l p P) : Unram H P s := fun g hg => by
  obtain ⟨j, ji, -, jh⟩ := ps
  have e := jh g hg.2
  rw [hu l P hm ho g ⟨hg.1, gb g⟩] at e
  refine Units.ext (inj_mul ji ?_).symm
  simpa using e

theorem modC_of_ordinary_potentiallyAbelian {p : ℕ} (hd : T.ORD) (hA : T.PAc) (h : S.SystemConsequences) (so : S.Ord l) (ι : Ql l ≃+* ℂ)
    (pa : PAb ⊥ (up (S.ρ l))) : IsExactlyModularAt p 1 ι ⊥ (up (S.ρ l)) :=
  hA p l 4 ι _ (hd S l h).1.1 ((hd S l h).2 so).1 (hd S l h).1.2 pa (.inr ⟨rfl, insert l S.B, fun P hm ho φ f =>
    ⟨S.Q P, charpoly_frobenius_eq_map_intCast h.toOk hm (fun p hp => ho p (Finset.mem_insert_of_mem hp))
      (ho l (Finset.mem_insert_self _ _) Fact.out) f⟩⟩)

theorem core {p : ℕ} (hP : T.EndomorphismActionPieces) (hO : T.PieceOddDeterminant) (hD : T.WeightTwoCharIsCyclotomic) (hR : T.PiecesOrdinary) (hG : T.ExactModularityRankTwoSystem p) (hs : T.OrdinaryDistinguishedPrimes) (hd : T.ORD)
    (hA : T.PAc) (hS : T.ModularSumInductionExact) (h : S.SystemConsequences) (hu : S.IsUnramifiedOverPrime p) {t : S.E} {b : ℤ} {c : G} (q : S.IsTraceZeroSquareRoot t b) (hc : IsComplexConjugation₄ c) {F : Fld}
    (tF : TR F) (hcF : ∀ c, IsComplexConjugation₄ c → c ∈ Gal F) (hf : ∀ g ∈ Gal F, S.a g t = t) (hn : ∀ g, g ∉ Gal F → S.a g t = -t)
    (hQ : F = ⊥ ∨ IsQuadraticExtensionFld ⊥ F) : S.MdC p := by
  have fk := tF.1
  have := PerfectRingCohomology.Z.nf F
  obtain ⟨δ₀, hδ₀⟩ : ∃ δ : Qb, δ ^ 2 = b := IsAlgClosed.exists_pow_nat_eq (b : Qb) (by norm_num)
  let M : Fld := IntermediateField.adjoin ℚ {δ₀}
  have fM : FiniteDimensional ℚ M := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral δ₀)
  let δ : M := ⟨δ₀, IntermediateField.mem_adjoin_simple_self ℚ δ₀⟩
  have hδ : δ ^ 2 = b := Subtype.ext (by simpa [δ] using hδ₀)
  have hδ' : (-δ) ^ 2 = (b : M) := by rwa [neg_sq]
  obtain ⟨N₁, f₁, g₁⟩ := hG F M (aP S t F δ) (dP S t F δ) S.B tF (cf hP h q fk hf fM hδ)
  obtain ⟨N₂, f₂, g₂⟩ := hG F M (aP S t F (-δ)) (dP S t F (-δ)) S.B tF (cf hP h q fk hf fM hδ')
  have fN : FiniteDimensional ℚ ↥(N₁ ⊔ N₂ ⊔ M ⊔ F) := by
    have : FiniteDimensional ℚ ↥(N₁ ⊔ N₂) := IntermediateField.finiteDimensional_sup _ _
    have : FiniteDimensional ℚ ↥(N₁ ⊔ N₂ ⊔ M) := IntermediateField.finiteDimensional_sup _ _
    exact IntermediateField.finiteDimensional_sup _ _
  obtain ⟨c₀, hc₀⟩ := hs S (N₁ ⊔ N₂ ⊔ M ⊔ F) S.B h fN
  obtain ⟨b₁, B₁⟩ := g₁ c₀
  obtain ⟨b₂, B₂⟩ := g₂ c₀
  obtain ⟨l, lp, lb, sN, sB, so, sd⟩ := hc₀ (max (max b₁ b₂) p)
  have : Fact l.Prime := ⟨lp⟩
  obtain ⟨ι⟩ : Nonempty (Ql l ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota l
  have lb₀ : max b₁ b₂ < l := lt_of_le_of_lt (le_max_left _ _) lb
  have lpn : l ≠ p := (lt_of_le_of_lt (le_max_right _ _) lb).ne'
  have sF : SplC l F := spl le_sup_right sN
  have sM : SplC l M := spl (le_sup_left.trans' le_sup_right) sN
  have s1 : SplC l N₁ := spl (le_sup_left.trans (le_sup_left.trans le_sup_left)) sN
  have s2 : SplC l N₂ := spl (le_sup_right.trans (le_sup_left.trans le_sup_left)) sN
  obtain ⟨lam⟩ := TotallyRealModularity.ResidualImagePowerSums.ex_lam fM sM
  have e2 : (lam δ) ^ 2 = b := by rw [← map_pow, hδ, map_intCast]
  have n1 : ‖lam δ‖ ≤ 1 := by
    have : ‖lam δ‖ ^ 2 ≤ 1 := by rw [← norm_pow, e2]; first | exact Padic.norm_int_le_one b | simpa using PadicInt.norm_le_one (b : ℤ_[l])
    nlinarith [norm_nonneg (lam δ)]
  let β : ℤ_[l] := ⟨lam δ, n1⟩
  have hl : lam δ = β := rfl
  have e3 : (β : ℚ_[l]) ^ 2 = b := e2
  have hβ : β ^ 2 = b := Subtype.ext (by push_cast; exact e3)
  have hβ' : (-β) ^ 2 = b := by rwa [neg_sq]
  have hl' : lam (-δ) = ((-β : ℤ_[l]) : ℚ_[l]) := by simp [hl]
  obtain ⟨⟨s₁, p₁⟩, -⟩ := ((hP S h).2 l F t b q hf).2 β hβ
  obtain ⟨⟨s₂, p₂⟩, -⟩ := ((hP S h).2 l F t b q hf).2 (-β) hβ'
  have p₂' : S.IsEigenlatticeAction (Gal F) t (- -β) s₁ := by rwa [neg_neg]
  have r₁ := B₁ l lam s₁ ι (lt_of_le_of_lt (le_max_left _ _) lb₀) s1 sB
    (m2 hP hO hD hR hd h q hc hcF fk hf lam hl hβ so sd sF p₁ p₂) (unr hu p₁)
  have r₂ := B₂ l lam s₂ ι (lt_of_le_of_lt (le_max_right _ _) lb₀) s2 sB
    (m2 hP hO hD hR hd h q hc hcF fk hf lam hl' hβ' so sd sF p₂ p₂') (unr hu p₂)
  obtain ⟨R₁, T₁, I₁⟩ := pieces_trace_and_induced hP h q hf hβ p₁ p₂
  obtain ⟨R₂, -, I₂⟩ := pieces_trace_and_induced hP h q hf hβ' p₂ p₂'
  obtain ⟨O₁, W₁⟩ := pf hP hd h q fk hf so hβ p₁ p₂
  obtain ⟨O₂, W₂⟩ := pf hP hd h q fk hf so hβ' p₂ p₂'
  rcases hQ with rfl | qd
  · have m₁ : IsExactlyModularAt p 1 ι ⊥ (up s₁) := r₁.elim (fun pa => hA p l 2 ι _ R₁ O₁ W₁ pa (.inl (by norm_num))) id
    have m₂ : IsExactlyModularAt p 1 ι ⊥ (up s₂) := r₂.elim (fun pa => hA p l 2 ι _ R₂ O₂ W₂ pa (.inl (by norm_num))) id
    exact ⟨l, _, ι, lpn, (hS p l 4 2 ι 1 ⊥ _ (up s₁)).2.1 2 (up s₂) m₁ m₂ fun g hg => (T₁ g hg).1⟩
  · have tb : TR ⊥ := TotallyRealModularity.SLTwoPerfect.tr_of inferInstance fun c _ => gb c
    have RV := (hd S l h).1.1
    rcases r₁ with a₁ | m₁
    swap
    · exact ⟨l, _, ι, lpn, (hS p l 4 2 ι 1 ⊥ _ (up s₁)).2.2 F tb bot_le (.inl tF) RV R₁ (I₁ qd hn) m₁⟩
    rcases r₂ with a₂ | m₂
    swap
    · exact ⟨l, _, ι, lpn, (hS p l 4 2 ι 1 ⊥ _ (up s₂)).2.2 F tb bot_le (.inl tF) RV R₂ (I₂ qd hn) m₂⟩
    exact ⟨l, _, ι, lpn, modC_of_ordinary_potentiallyAbelian hd hA h so ι (potentiallyAbelian_of_charpoly_eq_mul (fun g hg => (T₁ g hg).1) a₁ a₂)⟩

end BetaCaseExactModularity
open BetaCaseModularity BetaCaseExactModularity

theorem betaCaseModularExact_of (p : ℕ) (hP : T.EndomorphismActionPieces) (hO : T.PieceOddDeterminant) (hD : T.WeightTwoCharIsCyclotomic) (hR : T.PiecesOrdinary) (hG : T.ExactModularityRankTwoSystem p) (hs : T.OrdinaryDistinguishedPrimes) (hd : T.ORD)
    (hA : T.PAc) (hS : T.ModularSumInductionExact) : T.BetaCaseModularExact p := by
  rintro S h hu ⟨t, b, c, q, hc, hct, hall⟩
  obtain ⟨⟨A0, A1, A2, A3⟩, -⟩ := hP S h
  have neg : ∀ g x, S.a g (-x) = - S.a g x := fun g x => by
    obtain ⟨f, hf⟩ := A0 g
    rw [hf, hf, map_neg]
  have cc : ∀ c', IsComplexConjugation₄ c' → S.a c' t = t := fun c' h' => by
    obtain ⟨x, rfl⟩ := cc_eq hc h'
    have key : S.a x⁻¹ (S.a x t) = t := by rw [← A2, inv_mul_cancel, A1]
    rw [A2, A2]
    rcases hall x with e | e
    · rw [e, hct]; rwa [e] at key
    · rw [e, neg, hct, ← e, key]
  by_cases all : ∀ g, S.a g t = t
  · exact core hP hO hD hR hG hs hd hA hS h hu q hc (TotallyRealModularity.SLTwoPerfect.tr_of inferInstance fun c _ => gb c) (fun c _ => gb c)
      (fun g _ => all g) (fun g hg => (hg (gb g)).elim) (.inl rfl)
  · obtain ⟨g₀, h₀⟩ := not_forall.1 all
    obtain ⟨F, fF, hF⟩ := A3 t
    have hn : ∀ g, g ∉ Gal F → S.a g t = -t := fun g hg => (hall g).resolve_left (mt (hF g).2 hg)
    have hcF : ∀ c, IsComplexConjugation₄ c → c ∈ Gal F := fun c' h' => (hF c').2 (cc c' h')
    refine core hP hO hD hR hG hs hd hA hS h hu q hc (TotallyRealModularity.SLTwoPerfect.tr_of fF hcF) hcF (fun g hg => (hF g).1 hg) hn
      (.inr ⟨bot_le, fF, fun g _ k _ hg hk => (hF _).2 ?_, g₀, gb g₀, mt (hF g₀).1 h₀⟩)
    rw [A2, hn k hk, neg, hn g hg, neg_neg]

theorem i4c (p : ℕ) (hK : T.SystemConsequencesHold) (hU : T.TraceFreePartSquare) (hL : T.CliffordStep) (hB : T.BetaCaseModularExact p) (hΓ : T.GammaCaseModularExact p) (hs : T.OrdinaryDistinguishedPrimes) (hd : T.ORD)
    (hA : T.PAc) : T.I4c p := by
  intro S c u h0 hup hu
  have h := hK S h0
  obtain ⟨u₀, b, q, hq⟩ := hU S c u h hu
  obtain ⟨c₀, hc₀⟩ := hs S ⊥ ∅ h inferInstance
  obtain ⟨l, lp, lb, -, -, so, -⟩ := hc₀ p
  have : Fact l.Prime := ⟨lp⟩
  obtain ⟨ι⟩ : Nonempty (Ql l ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota l
  by_cases pa : PAb ⊥ (up (S.ρ l))
  · exact ⟨l, _, ι, lb.ne', modC_of_ordinary_potentiallyAbelian hd hA h so ι pa⟩
  · rcases hL S l c u₀ b h so hu.1 q hq pa with e | e
    · exact hB S h hup e
    · exact hΓ S h hup e

end AbelianSurfaceModularity
end
end
section
open scoped NumberField Classical Topology Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R WeilDeligneTheory.A Filter
noncomputable section
namespace AbelianSurfaceModularity.InertiaCharacterGlobalization
def V (k : Fld) [NumberField k] : Subgroup (IdeleGroup₄ k) := IdelesUnitOutside₂ ∅ ⊓ ⨅ w, (Units.posSubgroup ℝ).comap
  ((Pi.evalMonoidHom _ w).comp ((MonoidHom.fst _ _).comp (MonoidHom.fst _ _)))
lemma mem_V {k : Fld} [NumberField k] {a : IdeleGroup₄ k} : a ∈ V k ↔ a ∈ IdelesUnitOutside₂ ∅ ∧ ∀ w, 0 < (a.1.1 w : ℝ) := by
  simp only [V, Subgroup.mem_inf, Subgroup.mem_iInf]; rfl
lemma V_nhds (k : Fld) [NumberField k] : (V k : Set (IdeleGroup₄ k)) ∈ 𝓝 1 := by
  filter_upwards [(isOpen_idelesUnitOutside ∅).mem_nhds (one_mem _), eventually_all.2 fun w : {w : InfinitePlace k // w.IsReal} =>
    (isOpen_lt (continuous_const (y := 0)) (show Continuous fun a : IdeleGroup₄ k => (a.1.1 w : ℝ) by fun_prop)).mem_nhds (x := 1)
      (show (0 : ℝ) < 1 from one_pos)]
    with u h1 h2
  exact mem_V.2 ⟨h1, h2⟩
lemma eq_one_of_prin_mem_V {x : (⊥ : Fld)ˣ} (h : principalIdele₄ _ x ∈ V ⊥) : x = 1 := by
  have a : ∀ x : (⊥ : Fld)ˣ, principalIdele₄ _ x ∈ V ⊥ → ∃ m : ℤ, (m : (⊥ : Fld)) = x := fun x h => by
    obtain ⟨y, e⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one _ _ fun w =>
      ((EllipticTateModule.ImaginaryQuadraticHeckeChar.valued_evI_prin_eq_valuation w x).symm.trans (mem_idelesUnitOutside₂.1 (mem_V.1 h).1 w id)).le
    obtain ⟨s, hs⟩ := (IntermediateField.botEquiv ℚ Qb).symm.surjective x
    have hs : algebraMap ℚ (⊥ : Fld) s = x := hs
    have : IsIntegral ℤ (algebraMap ℚ (⊥ : Fld) s) := by rw [hs, ← e]; exact y.2
    obtain ⟨m, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap ℚ _).injective).1 this)
    exact ⟨m, by simpa using hs⟩
  obtain ⟨m, e⟩ := a x h
  obtain ⟨n, e'⟩ := a x⁻¹ (by rw [map_inv]; exact inv_mem h)
  have : IsTotallyReal (⊥ : Fld) := IsTotallyReal.ofRingEquiv (IntermediateField.botEquiv ℚ Qb).symm.toRingEquiv
  obtain ⟨w⟩ : Nonempty (InfinitePlace (⊥ : Fld)) := inferInstance
  have p : 0 < InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal w) x := (mem_V.1 h).2 ⟨w, IsTotallyReal.isReal w⟩
  rw [← e, map_intCast] at p
  have : m = 1 := Int.eq_one_of_mul_eq_one_right (b := n) (by exact_mod_cast p.le)
    (Int.cast_injective (α := (⊥ : Fld)) (by simp [e, e']))
  exact Units.ext (by simp [← e, this])
lemma glob (v) (μ : (FinitePlaceCompletion v)ˣ →* Qbˣ) {s} (hs : s ∈ 𝓝 1) (h : ∀ a ∈ s, μ a = 1) : ∃ ν : IdeleGroup₄ (⊥ : Fld) →* Qbˣ,
    IsOpen (ν.ker : Set (IdeleGroup₄ (⊥ : Fld))) ∧ (∀ u, ν (principalIdele₄ _ u) = 1) ∧ ∀ b ∈ CompletionUnits v, ν (atF v b) = μ b := by
  obtain ⟨ν, e⟩ := EllipticTateModule.ImaginaryQuadraticHeckeChar.ext_hom ((V ⊥).subtype.coprod (principalIdele₄ _))
    ((μ.comp ((evI v).comp (V ⊥).subtype)).comp (MonoidHom.fst _ _)) fun ⟨u, x⟩ hx => by
      have hx : (u : IdeleGroup₄ (⊥ : Fld)) * principalIdele₄ _ x = 1 := hx
      obtain rfl := eq_one_of_prin_mem_V (x := x) (by rw [eq_inv_of_mul_eq_one_right hx]; exact inv_mem u.2)
      rw [map_one, mul_one] at hx
      show μ (evI v u) = 1
      rw [hx, map_one, map_one]
  have e1 : ∀ u ∈ V ⊥, ν u = μ (evI v u) := fun u hu => by simpa using e (⟨u, hu⟩, 1)
  refine ⟨ν, Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_, fun u => by simpa using e (1, u), fun b hb => ?_⟩
  · filter_upwards [V_nhds ⊥, (continuous_ideleComponent₄ v).continuousAt.preimage_mem_nhds (x := 1) (by rwa [map_one])] with u a b
    exact (e1 u a).trans (h _ b)
  · rw [e1 _ (mem_V.2 ⟨EllipticTateModule.ImaginaryQuadraticHeckeChar.atF_mem_US_empty (mem_completionUnits_iff_valued.1 hb), fun w => by rw [localIdele_fst₃]; exact one_pos⟩), (localIdele_spec v b).self]
lemma exists_weilGroup_extension_of_invariant_character {P : Ideal Zb} [P.IsMaximal] {χ : G → Qbˣ} (h : IsHom (LocalInertiaGroup ⊥ P) χ)
    (i : ∀ s, ∀ g ∈ LocalInertiaGroup ⊥ P, χ (s * g * s⁻¹) = χ g) : ∃ l : WW ⊥ P →* Qbˣ, ∀ g : WW ⊥ P, (g : G) ∈ LocalInertiaGroup ⊥ P → l g = χ g := by
  obtain ⟨f, hf⟩ := ex_frob ⊥ P
  refine ⟨MonoidHom.mk' (fun g => χ ((f ^ deg ⊥ P g)⁻¹ * g)) fun a b => ?_, fun g hg => by simp [deg_eq_zero_of_mem_localInertiaGroup hg]⟩
  have m := frob_dec hf a.2
  rw [← i (f ^ deg ⊥ P b)⁻¹ _ m, ← h _ (conj_II' (inv_mem (weilGroup_le_loc (zpow_mem (mem_weilGroup_of_isFrob hf) _))) m) _ (frob_dec hf b.2),
    Subgroup.coe_mul, deg_mul a.2 b.2]
  congr 1; group
lemma kw {P : Ideal Zb} [hP : P.IsMaximal] {χ : G → Qbˣ} (l : WW ⊥ P →* Qbˣ) (hl : ∀ g : WW ⊥ P, (g : G) ∈ LocalInertiaGroup ⊥ P → l g = χ g)
    (N : Fld) [FiniteDimensional ℚ N] (h : ∀ g ∈ LocalInertiaGroup ⊥ P, g ∈ Gal N → χ g = 1) : ∃ (ξ : Gal ⊥ →* Qbˣ) (M : Fld),
    FiniteDimensional ℚ M ∧ (∀ g : Gal ⊥, (g : G) ∈ Gal M → ξ g = 1) ∧ ∀ g : Gal ⊥, (g : G) ∈ LocalInertiaGroup ⊥ P → χ g = ξ g := by
  let x : Pt := ⟨⊥, inferInstance, CharactersWithLocalConditions.placeUnderMaximalIdeal₃ ⊥ P, P, hP, rfl⟩
  obtain ⟨μ, ⟨s, s1, s2⟩, hμ⟩ := fac_rec (x := x) ClassFieldsTheory.classFieldTheory_of_reciprocity l N fun g a b => (hl g a).trans (h g a b)
  obtain ⟨ν, o, pr, e⟩ := glob (CharactersWithLocalConditions.placeUnderMaximalIdeal₃ ⊥ P) μ s1 s2
  obtain ⟨ξ, M, fM, k1, k2⟩ := hecke_surj ClassFieldsTheory.classFieldTheory_of_reciprocity ν o (ClassFieldsTheory.B.fin_idx o (by rintro _ ⟨u, rfl⟩; exact pr u)) pr
  let _ : TopologicalSpace Qbˣ := ⊥
  have : DiscreteTopology Qbˣ := ⟨rfl⟩
  refine ⟨ξ, M, fM, k1, fun g m => ?_⟩
  have a := hecke_loc ClassFieldsTheory.classFieldTheory_of_reciprocity (IdelicHilbert90.cont fM k1) (CharactersWithLocalConditions.placeUnderMaximalIdeal₃ ⊥ P) P hP rfl ⟨_, localInertiaGroup_le_weilGroup m⟩ g _ rfl (localIdele_spec _ _)
  rw [k2] at a
  exact (hl ⟨_, localInertiaGroup_le_weilGroup m⟩ m).symm.trans ((hμ _).symm.trans
    ((e _ ((ord_weilReciprocityMap ClassFieldsTheory.classFieldTheory_of_reciprocity x _).trans (neg_eq_zero.2 (deg_eq_zero_of_mem_localInertiaGroup m)))).symm.trans a))
lemma tr {P : Ideal Zb} {χ : G → Qbˣ} (ξ : Gal ⊥ →* Qbˣ) (i : ∀ s, ∀ g ∈ LocalInertiaGroup ⊥ P, χ (s * g * s⁻¹) = χ g)
    (k : ∀ g : Gal ⊥, (g : G) ∈ LocalInertiaGroup ⊥ P → χ g = ξ g) (t : G) (g : Gal ⊥) (hg : (g : G) ∈ Ine (t • P)) : χ g = ξ g := by
  have m : t⁻¹ * g * t⁻¹⁻¹ ∈ LocalInertiaGroup ⊥ P := ⟨by simpa using EllipticTateModule.BigImagePersistence.conj_mem_inertia_smul₉ t⁻¹ hg, Gal_bot _⟩
  let u : Gal ⊥ := ⟨t⁻¹, Gal_bot _⟩
  have a := k (u * g * u⁻¹) m
  rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm] at a
  rw [← a, show (g : G) = t * (t⁻¹ * g * t⁻¹⁻¹) * t⁻¹ by group, i t _ m]; rfl
end AbelianSurfaceModularity.InertiaCharacterGlobalization
namespace AbelianSurfaceModularity
open InertiaCharacterGlobalization
theorem invariantCharIsDirichletOnInertia_holds : T.InvariantCharIsDirichletOnInertia := by
  rintro p F c χ hp q - hn ⟨h1, N, fN, h2⟩ h3
  have c1 : ∀ s ∈ Gal F, ∀ g ∈ Gal F, χ (s * g * s⁻¹) = χ g := fun s hs g hg => by
    have := h1 _ (mul_mem (mul_mem hs hg) (inv_mem hs)) _ hs
    rw [inv_mul_cancel_right, h1 _ hs _ hg, mul_comm] at this
    exact (mul_right_cancel this).symm
  obtain ⟨P, hP, pP⟩ := AutomorphyLiftingStatement.exists_over hp
  have i : ∀ s, ∀ g ∈ LocalInertiaGroup ⊥ P, χ (s * g * s⁻¹) = χ g := fun s g hg => by
    have m := (h3 P hP pP).1 hg.1
    by_cases hs : s ∈ Gal F
    · exact c1 s hs g m
    have := (h3 ((c⁻¹ * s) • P) (EllipticTateModule.BigImagePersistence.max_smul hP _) (by
      have := Ideal.smul_mem_pointwise_smul (c⁻¹ * s) _ P pP
      rwa [show (c⁻¹ * s) • (p : Zb) = p from map_natCast (MulSemiringAction.toRingHom G Zb _) p] at this)).2
      _ (EllipticTateModule.BigImagePersistence.conj_mem_inertia_smul₉ _ hg.1)
    rw [← c1 _ (q.two _ (Gal_bot c⁻¹) _ (Gal_bot s) (by rwa [inv_mem_iff]) hs) g m, this]
    exact congrArg χ (by group)
  obtain ⟨l, hl⟩ := exists_weilGroup_extension_of_invariant_character (fun a ha b hb => h1 a ((h3 P hP pP).1 ha.1) b ((h3 P hP pP).1 hb.1)) i
  obtain ⟨ξ, M, fM, k1, k2⟩ := kw l hl N fun g a b => h2 g ⟨(h3 P hP pP).1 a.1, b⟩
  refine ⟨fun g => ξ ⟨g, Gal_bot g⟩, ⟨fun a _ b _ => map_mul ξ ⟨a, Gal_bot a⟩ ⟨b, Gal_bot b⟩, M, fM,
    fun g hg => k1 ⟨g, Gal_bot g⟩ hg.2⟩, fun Q hQ pQ g hg => ?_⟩
  obtain ⟨t, rfl⟩ := same_bot hp hP hQ pP pQ
  exact tr ξ i k2 t ⟨g, Gal_bot g⟩ hg
end AbelianSurfaceModularity
end
end
