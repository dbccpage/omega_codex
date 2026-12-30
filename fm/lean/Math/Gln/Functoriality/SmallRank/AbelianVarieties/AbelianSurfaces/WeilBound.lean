import Mathlib
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.TorsionFields
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.WeilCohomology
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawPoints
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.ProjPresentation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativePicardZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.EndomorphismDegree.JacobianEulerCharacteristicLeadingCoefficient
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.EllipticCurve.TateModule
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianBaseChangeToField
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.TorsionSubschemes.JacobianKernelRank
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.TorsionSubschemes.JacobianTorsionPointCardinality
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Rigidity.JacobianEqOnPrimePowerTorsion
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.EndomorphismDegree.JacobianEtaleKernelCardinality
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MultiplicationMap.JacobianMultipleAsComposition
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RationalPoints.LiftAlongSurjective
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RationalPoints.FinitePointsOfFinite
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.GaloisRepresentations.TateModule.BasisAndProjectionSurjectiveTorsion
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Homomorphisms.JacobianExtensionFromGenericFibre
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Rigidity.JacobianPointedMorphismIsHomomorphism
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannRoch.JacobianEulerCharacteristicOfTensorPower
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianIntegralOverField
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.EulerCharacteristic.IsoInvariance
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.EulerCharacteristic.SectionsRankOfVanishing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisationKernel.FiniteOfFiniteBySections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.TensorPowerVanishing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SmoothRelativeDimension.KrullFibreDimension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.FibreSections.OverField
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafSections.NonvanishingAtPoint
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafSections.FiniteOfProper
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.ExistsInverseMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.TensorMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveEmbeddings.FiniteTensor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.Schemes.InvertibleTensorSection
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Smooth.RelativeDimensionPreconnected
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.NoetherianApproximation.DescendMorphism
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.PullbackMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.TheoremOfTheCube
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.SymmetricMultiplicationPullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.LocallyIsomorphicOnBase.IffIsoOverField
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.Pullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveEmbeddings.FinitePullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Homomorphisms.JacobianFiniteOfFiniteKernel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.CechCohomology.JacobianAffineCoverCardinality
section
open Polynomial Filter
namespace AbelianSurfaceModularity.WeilBoundNumerics
theorem low (q c : ℝ) (hq : 1 < q) (z : ℂ) (h : q < ‖z‖ ^ 2 ∨ c = 1) :
    ∀ᶠ k : ℕ in atTop, ∀ a : ℝ, 2 * q ^ k ≤ a → a ≤ 3 * q ^ k → c * q ^ k ≤ ‖z ^ (2 * k) + a‖ := by
  have q0 : 0 < q := by linarith
  by_cases hz : q < ‖z‖ ^ 2
  · filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div q0).2 hz)).eventually_ge_atTop (c + 3)]
      with k hk a h1 h2
    have t0 : 0 < q ^ k := by positivity
    have := norm_sub_norm_le (z ^ (2 * k)) (-(a : ℂ))
    rw [div_pow, le_div_iff₀ t0] at hk
    rw [sub_neg_eq_add, norm_neg, norm_pow, pow_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at this
    linarith
  · obtain rfl := h.resolve_left hz
    refine .of_forall fun k a h1 h2 => ?_
    have t0 : 0 < q ^ k := by positivity
    have := norm_sub_norm_le (a : ℂ) (-z ^ (2 * k))
    have h3 := pow_le_pow_left₀ (by positivity) (not_lt.1 hz) k
    rw [sub_neg_eq_add, norm_neg, norm_pow, pow_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
      add_comm] at this
    linarith
theorem up (q : ℝ) (g : ℕ) (hq : 1 < q) (R : Multiset ℂ) (hR : R.card = 2 * g)
    (h : ∀ k : ℕ, 0 < k → ∃ a : ℝ, 2 * q ^ k ≤ a ∧ a ≤ 3 * q ^ k ∧
      (R.map fun z : ℂ => ‖z ^ (2 * k) + (a : ℂ)‖).prod ≤ (21 * (q ^ k) ^ 2) ^ g) : ∀ z ∈ R, ‖z‖ ^ 2 ≤ q := by
  intro z hz
  by_contra! hc
  obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hz
  obtain ⟨k, ⟨h1, h2⟩, h3⟩ := (((low q (21 ^ g + 1) hq z (.inl hc)).and ((eventually_all_finset R.toFinset).2
    fun w _ => low q 1 hq w (.inr rfl))).and (eventually_gt_atTop 0)).exists
  obtain ⟨a, a1, a2, a3⟩ := h k h3
  have t0 : 0 < q ^ k := by positivity
  have := Multiset.prod_map_le_prod_map₀ (s := R) (fun _ => q ^ k) (fun z : ℂ => ‖z ^ (2 * k) + (a : ℂ)‖)
    (fun _ _ => t0.le) fun w hw => by simpa using h2 w (by simpa using hw) a a1 a2
  rw [Multiset.map_const', Multiset.prod_replicate] at this
  rw [Multiset.map_cons, Multiset.prod_cons, mul_pow, ← pow_mul (q ^ k), ← hR, Multiset.card_cons, pow_succ] at a3
  have h4 := mul_le_mul (h1 a a1 a2) this (by positivity) (norm_nonneg _)
  have : 0 < (q ^ k) ^ R.card * q ^ k := by positivity
  nlinarith
theorem num (q g : ℕ) (hq : 1 < q) (P : ℤ[X]) (hm : P.Monic) (hd : P.natDegree = 2 * g) (h0 : P.coeff 0 = q ^ g)
    (h : ∀ k : ℕ, 0 < k → ∃ a : ℕ, 2 * q ^ k ≤ a ∧ a ≤ 3 * q ^ k ∧
      |(X ^ (2 * k) + C (a : ℤ)).resultant P| ≤ (21 * ((q : ℤ) ^ k) ^ 2) ^ g) (z : ℂ) (hz : aeval z P = 0) :
    ‖z‖ = √q := by
  set P' := P.map (Int.castRingHom ℂ) with hP
  have hm' : P'.Monic := hm.map _
  have hd' : P'.natDegree = P.natDegree := hm.natDegree_map _
  have hs : P'.Splits := IsAlgClosed.splits _
  have hR : P'.roots.card = 2 * g := by rw [← hs.natDegree_eq_card_roots, hd', hd]
  have q1 : (1 : ℝ) < q := by exact_mod_cast hq
  have key : ∀ Q : ℤ[X], (P'.roots.map fun z => ‖aeval z Q‖).prod = ((|Q.resultant P| : ℤ) : ℝ) := fun Q => by
    have := resultant_eq_prod_eval P' (Q.map (Int.castRingHom ℂ)) Q.natDegree natDegree_map_le hs
    rw [hd', hP, resultant_map_map, ← hP, resultant_comm, hm'.leadingCoeff] at this
    have := congrArg (normHom (α := ℂ)) this
    rw [one_pow, one_mul, map_multiset_prod, Multiset.map_map] at this
    simpa [eval_map, aeval_def, Complex.norm_intCast] using this.symm
  have hu := up q g q1 _ hR fun k hk => by
    obtain ⟨a, a1, a2, a3⟩ := h k hk
    refine ⟨a, by exact_mod_cast a1, by exact_mod_cast a2, ?_⟩
    have := key (X ^ (2 * k) + C (a : ℤ))
    simp only [map_add, map_pow, aeval_X, map_natCast] at this a3
    push_cast [-Int.cast_abs]
    rw [this]; exact_mod_cast a3
  have hz' : z ∈ P'.roots := by
    rw [mem_roots hm'.ne_zero, IsRoot, hP, eval_map]; exact hz
  have h1 := key X
  have h2 : X.resultant P = P.coeff 0 := by
    have := resultant_X_pow_left P 1 _ le_rfl
    rw [pow_one, pow_one] at this; rwa [natDegree_X]
  rw [h2, h0] at h1
  obtain ⟨R, hR'⟩ := Multiset.exists_cons_of_mem hz'
  rw [hR'] at h1 hu hR
  have s0 : 0 < √(q : ℝ) := Real.sqrt_pos.2 (by linarith)
  have := Multiset.prod_map_le_prod_map₀ (s := R) (fun z => ‖z‖) (fun _ => √(q : ℝ)) (fun _ _ => norm_nonneg _)
    fun w hw => Real.le_sqrt_of_sq_le (hu w (by simp [hw]))
  refine le_antisymm (Real.le_sqrt_of_sq_le (hu z (by simp))) ?_
  rw [Multiset.map_const', Multiset.prod_replicate] at this
  have h3 : √(q : ℝ) * √(q : ℝ) ^ R.card = (q : ℝ) ^ g := by
    rw [← pow_succ', ← Multiset.card_cons z, hR, pow_mul, Real.sq_sqrt (by linarith)]
  simp only [aeval_X, Multiset.map_cons, Multiset.prod_cons, abs_pow, Nat.abs_cast, Int.cast_pow, Int.cast_natCast] at h1
  refine le_of_mul_le_mul_right ?_ (pow_pos s0 R.card)
  rw [h3, ← h1]
  gcongr
end AbelianSurfaceModularity.WeilBoundNumerics
end
section
open CategoryTheory Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open GoodReductionJacobian.RelativeGroupLaw
open scoped Classical Matrix
noncomputable section
namespace AbelianSurfaceModularity
structure AV (R : Type) [CommRing R] (g : ℕ) where
  X : Scheme.{0}
  f : X ⟶ Spec (CommRingCat.of R)
  L : RelativeGroupLaw R f
  hc : L.IsCommutative
  ab : AbelianSchemePropertyBundle R f
  sm : SmoothOfRelativeDimension g f
  M : X.Modules
  inv : Scheme.Modules.IsInvertible M
  amp : Scheme.Modules.ClosedImmersionBySections M f
def IsHomE {R : Type} [CommRing R] {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)
    (β : SchemeHomOver f f) : Prop := ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f),
  NeronModelInfra.schemeHomOverComp (L.mul t x y) β =
    L.mul t (NeronModelInfra.schemeHomOverComp x β) (NeronModelInfra.schemeHomOverComp y β)
def HasZeroDifferential {X : Scheme.{0}} (β : X ⟶ X) : Prop := ∀ x : X,
  (IsLocalRing.maximalIdeal (X.presheaf.stalk (β.base x))).map (β.stalkMap x).hom ≤
    IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ 2
class MapsIntoRat (R : Type) [CommRing R] [Algebra R Qb] : Prop where
  ex : ∀ r : R, ∃ q : ℚ, algebraMap R Qb r = q
instance : MapsIntoRat ℚ := ⟨fun r => ⟨r, eq_ratCast _ r⟩⟩
instance (R : Subalgebra ℤ ℚ) : MapsIntoRat R := ⟨fun r => ⟨r, eq_ratCast (algebraMap ℚ Qb) r⟩⟩
namespace AV
variable {R : Type} [CommRing R] {g : ℕ} (A : AV R g) (K : Type) [Field K] [Algebra R K]
abbrev sp (R K : Type) [CommRing R] [CommRing K] [Algebra R K] : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R K))
abbrev Pt : Type := A.L.AlgPoints A.hc K
abbrev fK := baseChangeStr (sp R K) A.f
abbrev BaseChangedGroupLaw : RelativeGroupLaw K (A.fK K) := A.L.baseChange (sp R K)
def Ind (β : SchemeHomOver (A.fK K) (A.fK K)) (φ : A.Pt K → A.Pt K) : Prop :=
  ∀ (x : A.Pt K) (y : Spec (CommRingCat.of K) ⟶ baseChangeScheme (sp R K) A.f), y ≫ A.fK K = 𝟙 _ →
    y ≫ pullback.fst _ _ = (AlgPoints.toPoint x).1 → y ≫ β.1 ≫ pullback.fst _ _ = (AlgPoints.toPoint (φ x)).1
def IsAlg (φ : Module.End ℤ (A.Pt K)) : Prop := ∃ β, IsHomE (A.BaseChangedGroupLaw K) β ∧ A.Ind K β φ
def mp {K : Type} [Field K] [Algebra R K] (σ : K →ₐ[R] K) : Module.End ℤ (A.Pt K) := (AlgPoints.map σ).toIntLinearMap
def act [Algebra R Qb] [MapsIntoRat R] (s : G) : Module.End ℤ (A.Pt Qb) :=
  A.mp ⟨(s : Qb →+* Qb), fun r => by obtain ⟨q, h⟩ := MapsIntoRat.ex r; rw [h]; exact map_ratCast (s : Qb →+* Qb) q⟩
end AV
def mat {l n : ℕ} [Fact l.Prime] {M : Type} [AddCommGroup M] (b : Module.Basis (Fin n) ℤ_[l] (TateModule l M))
    (φ : Module.End ℤ M) : Matrix (Fin n) (Fin n) ℤ_[l] :=
  LinearMap.toMatrix b b (TateModule.rep l M (Module.End ℤ M) φ)
def HasTorsionCardRank (l r : ℕ) (M : Type) [AddCommGroup M] : Prop :=
  ∀ n : ℕ, Nat.card (Submodule.torsionBy ℤ M ((l ^ n : ℕ) : ℤ)) = (l ^ n) ^ r
def IsFr {R K : Type} [CommRing R] [Field K] [Algebra R K] (p q : ℕ) (σ : K →ₐ[R] K) : Prop :=
  p.Prime ∧ (p : K) = 0 ∧ (∃ n, 0 < n ∧ q = p ^ n) ∧ ∀ x, σ x = x ^ q
def Cnt (K : Type) [Field K] {M : Type} [AddCommGroup M] (φ : Module.End ℤ M) (P : ℤ[X]) : Prop :=
  ∀ Q : ℤ[X], Q.Monic → ((Q.coeff 0 : ℤ) : K) ≠ 0 →
    (Q.resultant P ≠ 0 → Nat.card (LinearMap.ker (aeval φ Q)) = (Q.resultant P).natAbs) ∧
    (Q.resultant P = 0 → ¬ Finite (LinearMap.ker (aeval φ Q)))
def ComputesEndDegrees {K : Type} [Field K] {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of K)} (L : RelativeGroupLaw K f)
    (hc : L.IsCommutative) (β : SchemeHomOver f f) (P : ℤ[X]) : Prop :=
  (∀ Q : ℤ[X], Q.Monic → ((Q.coeff 0 : ℤ) : K) ≠ 0 → (L.endDegree (L.endAeval hc β Q) : ℤ) = Q.resultant P) ∧
  (L.endDegree β : ℤ) = P.coeff 0
def Pure (q : ℕ) (P : ℤ[X]) : Prop := ∀ z : ℂ, aeval z P = 0 → ‖z‖ = √q
structure Red {R : Type} [CommRing R] [Algebra R Qb] [MapsIntoRat R] {g : ℕ} (A : AV R g)
    (P : Ideal Zb) [P.IsMaximal] [Algebra R (UnitarySimilitudeShimura.primeResidueField P)] (σ : UnitarySimilitudeShimura.primeResidueField P →ₐ[R] UnitarySimilitudeShimura.primeResidueField P)
    (r : A.Pt Qb →+ A.Pt (UnitarySimilitudeShimura.primeResidueField P)) : Prop where
  frob : ∀ φ, IsFrob ⊥ P φ → ∀ x, r (A.act φ x) = A.mp σ (r x)
  ine : ∀ s ∈ Ine P, ∀ x, r (A.act s x) = r x
  inj : ∀ n : ℕ, (n : Zb) ∉ P → ∀ x, n • x = 0 → r x = 0 → x = 0
  sur : ∀ n : ℕ, n ≠ 0 → ∀ y, n • y = 0 → ∃ x, n • x = 0 ∧ r x = y
def IsRed {R : Type} [CommRing R] [Algebra R Qb] {g : ℕ} (A : AV R g) (P : Ideal Zb) [P.IsMaximal]
    [Algebra R (UnitarySimilitudeShimura.primeResidueField P)] (r : A.Pt Qb → A.Pt (UnitarySimilitudeShimura.primeResidueField P)) : Prop := ∃ ψ : R →+* UnitarySimilitudeShimura.ClosureValuationRing P,
  (UnitarySimilitudeShimura.ClosureValuationRing.toQ P).comp ψ = algebraMap R Qb ∧ (IsLocalRing.residue _).comp ψ = algebraMap R (UnitarySimilitudeShimura.primeResidueField P) ∧
  ∀ x, ∃ y : UnitarySimilitudeShimura.Sp (UnitarySimilitudeShimura.ClosureValuationRing P) ⟶ A.X, y ≫ A.f = UnitarySimilitudeShimura.spectrumMap₂ ψ ∧ UnitarySimilitudeShimura.spectrumMap₂ (UnitarySimilitudeShimura.ClosureValuationRing.toQ P) ≫ y = (AlgPoints.toPoint x).1 ∧
    UnitarySimilitudeShimura.spectrumMap₂ (IsLocalRing.residue _) ≫ y = (AlgPoints.toPoint (r x)).1
namespace T
def CharpolyByDegrees : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of K))
  (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (g : ℕ) (β : SchemeHomOver f f), AbelianSchemePropertyBundle K f →
  SmoothOfRelativeDimension g f → IsHomE L β → ∃ P : ℤ[X], P.Monic ∧ P.natDegree = 2 * g ∧ ComputesEndDegrees L hc β P
def AbelianBaseChangeBasics : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (A : AV R g) (K : Type) [Field K] [IsAlgClosed K] [Algebra R K],
  (A.BaseChangedGroupLaw K).IsCommutative ∧ AbelianSchemePropertyBundle K (A.fK K) ∧ SmoothOfRelativeDimension g (A.fK K) ∧
  (∀ n : ℕ, n ≠ 0 → (∀ y : A.Pt K, ∃ x, n • x = y) ∧ Finite (Submodule.torsionBy ℤ (A.Pt K) (n : ℤ))) ∧
  (∀ l : ℕ, l.Prime → (l : K) ≠ 0 → HasTorsionCardRank l (2 * g) (A.Pt K)) ∧
  (∃ E : Subring (Module.End ℤ (A.Pt K)), ∀ φ, φ ∈ E ↔ A.IsAlg K φ) ∧
  (∀ (l : ℕ) φ, l.Prime → (l : K) ≠ 0 → A.IsAlg K φ → (∀ (n : ℕ) x, l ^ n • x = 0 → φ x = 0) → φ = 0) ∧
  (∀ β, IsHomE (A.BaseChangedGroupLaw K) β → ∃ φ : Module.End ℤ (A.Pt K), A.Ind K β φ) ∧
  (∀ (σ : K ≃ₐ[R] K) φ, A.IsAlg K φ → A.IsAlg K (A.mp σ.toAlgHom * φ * A.mp σ.symm.toAlgHom)) ∧
  ∀ β (φ : Module.End ℤ (A.Pt K)) hc (P : ℤ[X]), IsHomE (A.BaseChangedGroupLaw K) β → A.Ind K β φ → ComputesEndDegrees (A.BaseChangedGroupLaw K) hc β P →
    (∀ Q : ℤ[X], ((Q.coeff 0 : ℤ) : K) ≠ 0 → Etale ((A.BaseChangedGroupLaw K).endKerStr ((A.BaseChangedGroupLaw K).endAeval hc β Q)) ) → Cnt K φ P
def FrobeniusEndomorphismPullback : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (A : AV R g) (K : Type) [Field K] [IsAlgClosed K] [Algebra R K]
  (p q : ℕ) (σ : K →ₐ[R] K), IsFr p q σ → ∃ β, IsHomE (A.BaseChangedGroupLaw K) β ∧ A.Ind K β (A.mp σ) ∧
    (∀ γ : SchemeHomOver (A.fK K) (A.fK K), HasZeroDifferential (β.1 ≫ γ.1)) ∧
    ∀ N : A.X.Modules, Scheme.Modules.IsInvertible N →
      Nonempty ((Scheme.Modules.pullback β.1).obj ((Scheme.Modules.pullback (pullback.fst A.f (AV.sp R K))).obj N) ≅
        ((Scheme.Modules.pullback (pullback.fst A.f (AV.sp R K))).obj N).tensorPow q)
def WeilBoundAbelianVariety : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (g : ℕ) (A : AV K g) (β : SchemeHomOver A.f A.f) (q : ℕ)
  (P : ℤ[X]), 1 < q → IsHomE A.L β → P.Monic → P.natDegree = 2 * g → ComputesEndDegrees A.L A.hc β P →
  Nonempty ((Scheme.Modules.pullback β.1).obj A.M ≅ A.M.tensorPow q) → Pure q P ∧ P.coeff 0 = q ^ g
def AbelianFiniteFieldFacts : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (A : AV R g) (K : Type) [Field K] [IsAlgClosed K] [Algebra R K]
  (p q : ℕ) (σ : K →ₐ[R] K), IsFr p q σ → ∀ ψ, A.IsAlg K ψ → ∃ P : ℤ[X], P.Monic ∧ P.natDegree = 2 * g ∧
    Cnt K (ψ * A.mp σ) P ∧ aeval (ψ * A.mp σ) P = 0 ∧ (ψ = 1 → Pure q P ∧ P.coeff 0 = q ^ g) ∧
    ∀ (l : ℕ) [Fact l.Prime] (b : Module.Basis (Fin (2 * g)) ℤ_[l] (TateModule l (A.Pt K))), l ≠ p →
      (mat b (ψ * A.mp σ)).charpoly = P.map (Int.castRingHom _)
def PRankGeUnitRoots : Prop := ∀ (M : Type) [AddCommGroup M] (p q : ℕ) [Fact p.Prime] (φ : Module.End ℤ M) (P : ℤ[X]), 1 < q →
  (∀ y : M, ∃ x, p • x = y) → Finite (Submodule.torsionBy ℤ M (p : ℤ)) → P.Monic → Pure q P → Cnt (ZMod p) φ P →
  ∃ r, HasTorsionCardRank p r M ∧ P.natDegree ≤ r + (P.map (Int.castRingHom (ZMod p))).rootMultiplicity 0
def AbelianSpreadingOut : Prop := ∀ (g : ℕ) (A : AV ℚ g), ∃ (R : Subalgebra ℤ ℚ) (A₀ : AV R g) (e : A.Pt Qb ≃+ A₀.Pt Qb), R.FG ∧
  (∀ s x, e (A.act s x) = A₀.act s (e x)) ∧ ∀ (φ : Module.End ℤ (A.Pt Qb)) (φ₀ : Module.End ℤ (A₀.Pt Qb)),
    (∀ x, e (φ x) = φ₀ (e x)) → (A.IsAlg Qb φ ↔ A₀.IsAlg Qb φ₀)
def AbelianPointReduction : Prop := ∀ (g : ℕ) (R : Subalgebra ℤ ℚ) (A : AV R g), R.FG → ∃ B : Finset ℕ, ∀ (p : ℕ) (P : Ideal Zb)
  [P.IsMaximal], Off B P → p.Prime → (p : Zb) ∈ P → IsAlgClosed (UnitarySimilitudeShimura.primeResidueField P) ∧ ∃ (_ : Algebra R (UnitarySimilitudeShimura.primeResidueField P))
    (σ : UnitarySimilitudeShimura.primeResidueField P →ₐ[R] UnitarySimilitudeShimura.primeResidueField P) (r : A.Pt Qb →+ A.Pt (UnitarySimilitudeShimura.primeResidueField P)), IsFr p p σ ∧ Red A P σ r ∧ IsRed A P r
def DefinedOverNumberFields : Prop := ∀ (g : ℕ) (R : Subalgebra ℤ ℚ) (A : AV R g),
  (∀ x : A.Pt Qb, ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ s ∈ Gal N, A.act s x = x) ∧
  ∀ β : SchemeHomOver (A.fK Qb) (A.fK Qb), ∃ (N : Fld) (_ : Algebra R N) (_ : IsScalarTower R N Qb),
    FiniteDimensional ℚ N ∧ ∃ β₀ : SchemeHomOver (A.fK N) (A.fK N), ∀ π : baseChangeScheme (AV.sp R Qb) A.f ⟶
      baseChangeScheme (AV.sp R N) A.f, π ≫ pullback.fst _ _ = pullback.fst _ _ →
      π ≫ A.fK N = A.fK Qb ≫ AV.sp N Qb → β.1 ≫ π = π ≫ β₀.1
def EndomorphismsReduce : Prop := ∀ (g : ℕ) (R : Subalgebra ℤ ℚ) (A : AV R g) φ, A.IsAlg Qb φ →
  (∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ s ∈ Gal N, A.act s * φ = φ * A.act s) ∧
  ∀ (P : Ideal Zb) [P.IsMaximal] [Algebra R (UnitarySimilitudeShimura.primeResidueField P)] (r : A.Pt Qb →+ A.Pt (UnitarySimilitudeShimura.primeResidueField P)), IsRed A P r →
    ∃ ψ, A.IsAlg (UnitarySimilitudeShimura.primeResidueField P) ψ ∧ ∀ x, r (φ x) = ψ (r x)
def PoincareProjector : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (A : AV R g) (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
  [Algebra R K] φ, A.IsAlg K φ → ∃ e, A.IsAlg K e ∧ ∃ n : ℕ, 0 < n ∧ e * φ = n • φ ∧ ∀ x, ∃ y, e x = φ y
end T
end AbelianSurfaceModularity
end
end
section
open CategoryTheory Limits AlgebraicGeometry GoodReductionJacobian Polynomial
open GoodReductionJacobian.RelativeGroupLaw
noncomputable section
namespace AbelianSurfaceModularity
namespace EndomorphismCompositionBasics
section G
variable {K : Type} [CommRing K] {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of K)}
  (G : RelativeGroupLaw K f)

theorem schemeHomOverComp_groupLaw_mul {T : Scheme.{0}} {t : T ⟶ Spec (CommRingCat.of K)} (x : NeronModelInfra.SchemeHomOver t f)
    (b c : NeronModelInfra.SchemeHomOver f f) : NeronModelInfra.schemeHomOverComp x (G.mul f b c) = G.mul t (NeronModelInfra.schemeHomOverComp x b) (NeronModelInfra.schemeHomOverComp x c) :=
  G.mul_natural f t x.1 x.2 b c

theorem schemeHomOverComp_groupLaw_one {T : Scheme.{0}} {t : T ⟶ Spec (CommRingCat.of K)} (x : NeronModelInfra.SchemeHomOver t f) :
    NeronModelInfra.schemeHomOverComp x (G.one f) = G.one t := G.one_natural f t x.1 x.2

theorem schemeHomOverComp_groupLaw_inv {T : Scheme.{0}} {t : T ⟶ Spec (CommRingCat.of K)} (x : NeronModelInfra.SchemeHomOver t f)
    (b : NeronModelInfra.SchemeHomOver f f) : NeronModelInfra.schemeHomOverComp x (G.inv f b) = G.inv t (NeronModelInfra.schemeHomOverComp x b) := by
  let _ := G.pointGroup t
  refine eq_inv_of_mul_eq_one_left (?_ : G.mul t _ _ = G.one t)
  rw [← schemeHomOverComp_groupLaw_mul, G.inv_mul_cancel, schemeHomOverComp_groupLaw_one]

theorem hom_id : IsHomE G (NeronModelInfra.schemeHomOverId f) := fun _ x y => by
  simp only [NeronModelInfra.schemeHomOverComp_id_right]

theorem hom_comp {b c : NeronModelInfra.SchemeHomOver f f} (hb : IsHomE G b) (hc : IsHomE G c) :
    IsHomE G (NeronModelInfra.schemeHomOverComp b c) := fun t x y => by
  simp only [← NeronModelInfra.schemeHomOverComp_assoc]
  rw [hb t, hc t]

theorem hom_mul (h : G.IsCommutative) {b c : NeronModelInfra.SchemeHomOver f f} (hb : IsHomE G b)
    (hc : IsHomE G c) : IsHomE G (G.mul f b c) := fun t x y => by
  simp only [schemeHomOverComp_groupLaw_mul]
  rw [hb t, hc t]
  let _ := G.pointCommGroup h t
  exact mul_mul_mul_comm (_ : NeronModelInfra.SchemeHomOver t f) _ _ _

theorem hom_inv (h : G.IsCommutative) {b : NeronModelInfra.SchemeHomOver f f} (hb : IsHomE G b) :
    IsHomE G (G.inv f b) := fun t x y => by
  simp only [schemeHomOverComp_groupLaw_inv]
  rw [hb t]
  let _ := G.pointCommGroup h t
  exact mul_inv (_ : NeronModelInfra.SchemeHomOver t f) _

theorem hom_one : IsHomE G (G.one f) := fun t x y => by
  simp only [schemeHomOverComp_groupLaw_one, G.one_mul]

theorem groupLaw_mul_congr {T : Scheme.{0}} {s s' : T ⟶ Spec (CommRingCat.of K)} (h : s = s')
    (a b : NeronModelInfra.SchemeHomOver s f) (a' b' : NeronModelInfra.SchemeHomOver s' f)
    (ha : a.1 = a'.1) (hb : b.1 = b'.1) : (G.mul s a b).1 = (G.mul s' a' b').1 := by
  subst h; rw [Subtype.ext ha, Subtype.ext hb]

theorem one_congr_base {T : Scheme.{0}} {s s' : T ⟶ Spec (CommRingCat.of K)} (h : s = s') :
    (G.one s).1 = (G.one s').1 := by subst h; rfl
end G

variable {R : Type} [CommRing R] {g : ℕ} (A : AV R g) (K : Type) [Field K] [Algebra R K]

def up (x : A.Pt K) : NeronModelInfra.SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) (A.fK K) :=
  ⟨pullback.lift (AlgPoints.toPoint x).1 (𝟙 _) (by rw [(AlgPoints.toPoint x).2, Category.id_comp]),
    pullback.lift_snd _ _ _⟩

def dn (y : NeronModelInfra.SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) (A.fK K)) : A.Pt K :=
  AlgPoints.ofPoint ⟨y.1 ≫ pullback.fst _ _, by
    rw [Category.assoc, pullback.condition, ← Category.assoc, y.2, Category.id_comp]⟩

variable {A K}
theorem up_fst (x : A.Pt K) : (up A K x).1 ≫ pullback.fst _ _ = (AlgPoints.toPoint x).1 :=
  pullback.lift_fst _ _ _

theorem dn_up (x : A.Pt K) : dn A K (up A K x) = x :=
  AlgPoints.toPoint_injective (Subtype.ext (up_fst x))

theorem sec_ext {y y' : NeronModelInfra.SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) (A.fK K)}
    (h : y.1 ≫ pullback.fst _ _ = y'.1 ≫ pullback.fst _ _) : y = y' :=
  Subtype.ext (pullback.hom_ext h (by rw [show _ ≫ pullback.snd _ _ = _ from y.2, show _ ≫ pullback.snd _ _ = _ from y'.2]))

theorem up_dn (y) : up A K (dn A K y) = y := sec_ext (up_fst _)

theorem up_inj {x x' : A.Pt K} (h : up A K x = up A K x') : x = x' := by
  rw [← dn_up x, h, dn_up]

theorem up_add (x x' : A.Pt K) : up A K (x + x') = (A.BaseChangedGroupLaw K).mul _ (up A K x) (up A K x') := by
  refine sec_ext ((up_fst _).trans ?_)
  refine Eq.trans ?_ (pullback.lift_fst _ _ _).symm
  exact groupLaw_mul_congr A.L (by rw [Category.id_comp]) _ _ _ _ (up_fst _).symm (up_fst _).symm

theorem up_zero : up A K 0 = (A.BaseChangedGroupLaw K).one _ := by
  refine sec_ext ((up_fst _).trans ?_)
  refine Eq.trans ?_ (pullback.lift_fst _ _ _).symm
  exact one_congr_base A.L (by rw [Category.id_comp])

theorem up_nsmul (n : ℕ) (x : A.Pt K) : up A K (n • x) = (A.BaseChangedGroupLaw K).nsmul _ n (up A K x) := by
  induction n with
  | zero => rw [zero_nsmul, up_zero]; rfl
  | succ n ih => rw [succ_nsmul, up_add, ih]; rfl

theorem ind_iff (b : NeronModelInfra.SchemeHomOver (A.fK K) (A.fK K)) (φ : A.Pt K → A.Pt K) :
    A.Ind K b φ ↔ ∀ x, up A K (φ x) = NeronModelInfra.schemeHomOverComp (up A K x) b := by
  refine ⟨fun h x => sec_ext ?_, fun h x y h1 h2 => ?_⟩
  · rw [up_fst]
    exact (h x _ (up A K x).2 (up_fst x)).symm.trans (Category.assoc _ _ _).symm |>.symm ▸ rfl
  · have : y = (up A K x).1 := pullback.hom_ext (h2.trans (up_fst x).symm) (by
      rw [show y ≫ pullback.snd _ _ = _ from h1, show _ ≫ pullback.snd _ _ = _ from (up A K x).2])
    rw [this, ← up_fst (φ x), h x]
    exact (Category.assoc _ _ _).symm

end EndomorphismCompositionBasics
end AbelianSurfaceModularity
end
end
section
open CategoryTheory Limits AlgebraicGeometry GoodReductionJacobian Polynomial
open GoodReductionJacobian.RelativeGroupLaw
noncomputable section
namespace AbelianSurfaceModularity
namespace EndomorphismCompositionBasics
variable {R : Type} [CommRing R] {g : ℕ} {A : AV R g} {K : Type} [Field K] [Algebra R K]

theorem up_neg (x : A.Pt K) : up A K (-x) = (A.BaseChangedGroupLaw K).inv _ (up A K x) := by
  let _ := (A.BaseChangedGroupLaw K).pointGroup (𝟙 (Spec (CommRingCat.of K)))
  refine eq_inv_of_mul_eq_one_left (?_ : (A.BaseChangedGroupLaw K).mul _ _ _ = (A.BaseChangedGroupLaw K).one _)
  rw [← up_add, neg_add_cancel, up_zero]

theorem alg_one : A.IsAlg K 1 := ⟨NeronModelInfra.schemeHomOverId _, hom_id _, (ind_iff _ _).2 fun x => by
  rw [NeronModelInfra.schemeHomOverComp_id_right]; rfl⟩

theorem alg_zero : A.IsAlg K 0 := ⟨(A.BaseChangedGroupLaw K).one _, hom_one _, (ind_iff _ _).2 fun x => by
  rw [schemeHomOverComp_groupLaw_one]; exact up_zero⟩

theorem alg_add (h : (A.BaseChangedGroupLaw K).IsCommutative) {φ ψ : Module.End ℤ (A.Pt K)} (h1 : A.IsAlg K φ)
    (h2 : A.IsAlg K ψ) : A.IsAlg K (φ + ψ) := by
  obtain ⟨b, hb, ib⟩ := h1
  obtain ⟨c, hc, ic⟩ := h2
  refine ⟨(A.BaseChangedGroupLaw K).mul _ b c, hom_mul _ h hb hc, (ind_iff _ _).2 fun x => ?_⟩
  rw [schemeHomOverComp_groupLaw_mul, ← (ind_iff _ _).1 ib x, ← (ind_iff _ _).1 ic x, ← up_add]; rfl

theorem alg_neg (h : (A.BaseChangedGroupLaw K).IsCommutative) {φ : Module.End ℤ (A.Pt K)} (h1 : A.IsAlg K φ) :
    A.IsAlg K (-φ) := by
  obtain ⟨b, hb, ib⟩ := h1
  refine ⟨(A.BaseChangedGroupLaw K).inv _ b, hom_inv _ h hb, (ind_iff _ _).2 fun x => ?_⟩
  rw [schemeHomOverComp_groupLaw_inv, ← (ind_iff _ _).1 ib x, ← up_neg]; rfl

theorem alg_mul {φ ψ : Module.End ℤ (A.Pt K)} (h1 : A.IsAlg K φ) (h2 : A.IsAlg K ψ) :
    A.IsAlg K (φ * ψ) := by
  obtain ⟨b, hb, ib⟩ := h1
  obtain ⟨c, hc, ic⟩ := h2
  refine ⟨NeronModelInfra.schemeHomOverComp c b, hom_comp _ hc hb, (ind_iff _ _).2 fun x => ?_⟩
  rw [← NeronModelInfra.schemeHomOverComp_assoc, ← (ind_iff _ _).1 ic x, ← (ind_iff _ _).1 ib]; rfl

def algRing (h : (A.BaseChangedGroupLaw K).IsCommutative) : Subring (Module.End ℤ (A.Pt K)) where
  carrier := {φ | A.IsAlg K φ}
  mul_mem' := alg_mul
  one_mem' := alg_one
  add_mem' := alg_add h
  zero_mem' := alg_zero
  neg_mem' := alg_neg h

theorem exists_ind {b : NeronModelInfra.SchemeHomOver (A.fK K) (A.fK K)} (hb : IsHomE (A.BaseChangedGroupLaw K) b) :
    ∃ φ : Module.End ℤ (A.Pt K), A.Ind K b φ := by
  refine ⟨(AddMonoidHom.mk' (fun x => dn A K (NeronModelInfra.schemeHomOverComp (up A K x) b)) fun x y => up_inj ?_).toIntLinearMap,
    (ind_iff _ _).2 fun x => up_dn _⟩
  rw [up_dn, up_add, up_add, hb, up_dn, up_dn]

theorem schemeHomOverComp_schemeHomOverNpow {b : NeronModelInfra.SchemeHomOver (A.fK K) (A.fK K)} {φ : Module.End ℤ (A.Pt K)} (ib : A.Ind K b φ)
    (x : A.Pt K) (i : ℕ) : NeronModelInfra.schemeHomOverComp (up A K x) (NeronModelInfra.schemeHomOverNpow b i) = up A K ((φ ^ i) x) := by
  induction i with
  | zero => simp [NeronModelInfra.schemeHomOverComp_id_right]
  | succ i ih =>
    rw [NeronModelInfra.schemeHomOverNpow_succ, ← NeronModelInfra.schemeHomOverComp_assoc, ih,
      pow_succ', ← (ind_iff _ _).1 ib]; rfl

theorem aeval_ind (h : (A.BaseChangedGroupLaw K).IsCommutative) {b : NeronModelInfra.SchemeHomOver (A.fK K) (A.fK K)}
    {φ : Module.End ℤ (A.Pt K)} (ib : A.Ind K b φ) (Q : ℤ[X]) (x : A.Pt K) :
    up A K (aeval φ Q x) = NeronModelInfra.schemeHomOverComp (up A K x) ((A.BaseChangedGroupLaw K).endAeval h b Q) := by
  let _ := (A.BaseChangedGroupLaw K).pointCommGroup h (A.fK K)
  let e : NeronModelInfra.SchemeHomOver (A.fK K) (A.fK K) →* Multiplicative (A.Pt K) :=
    { toFun := fun c => Multiplicative.ofAdd (dn A K (NeronModelInfra.schemeHomOverComp (up A K x) c))
      map_one' := by
        refine congrArg _ (up_inj ?_)
        rw [up_dn, up_zero]; exact schemeHomOverComp_groupLaw_one _ _
      map_mul' := fun c d => by
        rw [← ofAdd_add]
        refine congrArg _ (up_inj ?_)
        rw [up_add, up_dn, up_dn, up_dn]; exact schemeHomOverComp_groupLaw_mul _ _ _ _ }
  have he : ∀ i, e (NeronModelInfra.schemeHomOverNpow b i) = Multiplicative.ofAdd ((φ ^ i) x) := fun i => by
    change Multiplicative.ofAdd (dn A K _) = _
    rw [schemeHomOverComp_schemeHomOverNpow ib, dn_up]
  have key : aeval φ Q x = dn A K (NeronModelInfra.schemeHomOverComp (up A K x) ((A.BaseChangedGroupLaw K).endAeval h b Q)) := by
    change _ = Multiplicative.toAdd (e (∏ i ∈ Finset.range (Q.natDegree + 1),
      NeronModelInfra.schemeHomOverNpow b i ^ Q.coeff i))
    rw [map_prod, aeval_eq_sum_range, toAdd_prod, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zpow, he, toAdd_zpow, toAdd_ofAdd]; rfl
  rw [key, up_dn]

end EndomorphismCompositionBasics
end AbelianSurfaceModularity
end
end
section
open CategoryTheory Limits AlgebraicGeometry GoodReductionJacobian Polynomial
open GoodReductionJacobian.RelativeGroupLaw
noncomputable section
namespace AbelianSurfaceModularity
namespace EndomorphismCompositionBasics
variable {R : Type} [CommRing R] {g : ℕ} {A : AV R g} {K : Type} [Field K] [Algebra R K]

abbrev sM (a : K →ₐ[R] K) : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of K) :=
  Spec.map (CommRingCat.ofHom a.toRingHom)

theorem sM_comp_sp (a : K →ₐ[R] K) : sM a ≫ AV.sp R K = AV.sp R K := AlgPoints.specMap_comp_algebraMap a

theorem sM_comp_sM_eq_id {a b : K →ₐ[R] K} (h : ∀ x, a (b x) = x) : sM a ≫ sM b = 𝟙 _ := by
  rw [sM, sM, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have e : (a.toRingHom).comp b.toRingHom = RingHom.id K := RingHom.ext h
  rw [e, CommRingCat.ofHom_id]
  exact Spec.map_id _

variable (A K) in
def tw (s : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of K)) (hs : s ≫ AV.sp R K = AV.sp R K) :
    baseChangeScheme (AV.sp R K) A.f ⟶ baseChangeScheme (AV.sp R K) A.f :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ s) (by
    rw [Category.assoc, hs, pullback.condition])

theorem tw_fst (s) (hs : s ≫ AV.sp R K = AV.sp R K) : tw A K s hs ≫ pullback.fst _ _ = pullback.fst _ _ :=
  pullback.lift_fst _ _ _

theorem tw_snd (s) (hs : s ≫ AV.sp R K = AV.sp R K) :
    tw A K s hs ≫ pullback.snd _ _ = pullback.snd _ _ ≫ s := pullback.lift_snd _ _ _

theorem tw_mul (s) (hs : s ≫ AV.sp R K = AV.sp R K) {T : Scheme.{0}} {t t' : T ⟶ Spec (CommRingCat.of K)}
    (ht : t' = t ≫ s) (x y : NeronModelInfra.SchemeHomOver t (A.fK K)) (x' y' : NeronModelInfra.SchemeHomOver t' (A.fK K)) (hx : x'.1 = x.1 ≫ tw A K s hs)
    (hy : y'.1 = y.1 ≫ tw A K s hs) :
    ((A.BaseChangedGroupLaw K).mul t x y).1 ≫ tw A K s hs = ((A.BaseChangedGroupLaw K).mul t' x' y').1 := by
  have h1 : t ≫ AV.sp R K = t' ≫ AV.sp R K := by rw [ht, Category.assoc, hs]
  apply pullback.hom_ext
  · rw [Category.assoc, tw_fst]
    refine (pullback.lift_fst _ _ _).trans (Eq.trans ?_ (pullback.lift_fst _ _ _).symm)
    refine groupLaw_mul_congr A.L h1 _ _ _ _ ?_ ?_
    · change x.1 ≫ _ = x'.1 ≫ _
      rw [hx, Category.assoc, tw_fst]
    · change y.1 ≫ _ = y'.1 ≫ _
      rw [hy, Category.assoc, tw_fst]
  · rw [Category.assoc, tw_snd, ← Category.assoc]
    rw [show _ ≫ pullback.snd _ _ = _ from ((A.BaseChangedGroupLaw K).mul t x y).2,
      show _ ≫ pullback.snd _ _ = _ from ((A.BaseChangedGroupLaw K).mul t' x' y').2, ht]

theorem up_mp (a b : K →ₐ[R] K) (h : ∀ x, a (b x) = x) (x : A.Pt K) :
    (up A K (A.mp a x)).1 = sM a ≫ (up A K x).1 ≫ tw A K (sM b) (sM_comp_sp b) := by
  apply pullback.hom_ext
  · rw [up_fst, Category.assoc, Category.assoc, tw_fst, up_fst]; rfl
  · rw [show _ ≫ pullback.snd _ _ = _ from (up A K _).2, Category.assoc, Category.assoc, tw_snd,
      ← Category.assoc (up A K x).1, show _ ≫ pullback.snd _ _ = _ from (up A K x).2, Category.id_comp,
      sM_comp_sM_eq_id h]

theorem alg_conj (a b : K →ₐ[R] K) (h : ∀ x, a (b x) = x) (h' : ∀ x, b (a x) = x)
    {φ : Module.End ℤ (A.Pt K)} (hφ : A.IsAlg K φ) : A.IsAlg K (A.mp a * φ * A.mp b) := by
  obtain ⟨β, hβ, iβ⟩ := hφ
  have hab := sM_comp_sM_eq_id h
  have hba := sM_comp_sM_eq_id h'
  set U := tw A K (sM a) (sM_comp_sp a) with hU
  set V := tw A K (sM b) (sM_comp_sp b) with hV
  have ovr : (U ≫ β.1 ≫ V) ≫ A.fK K = A.fK K := by
    change _ ≫ pullback.snd _ _ = pullback.snd _ _
    rw [Category.assoc, Category.assoc, hV, tw_snd, ← Category.assoc β.1,
      show β.1 ≫ pullback.snd _ _ = _ from β.2, ← Category.assoc, hU]
    erw [tw_snd]
    rw [Category.assoc, hab, Category.comp_id]
  refine ⟨⟨U ≫ β.1 ≫ V, ovr⟩, ?_, (ind_iff _ _).2 fun x => ?_⟩
  · intro T t x y
    have ov : ∀ z : NeronModelInfra.SchemeHomOver t (A.fK K), (z.1 ≫ U) ≫ A.fK K = t ≫ sM a := fun z => by
      change _ ≫ pullback.snd _ _ = _
      rw [Category.assoc, hU, tw_snd, ← Category.assoc,
        show z.1 ≫ pullback.snd _ _ = _ from z.2]
    let x1 : NeronModelInfra.SchemeHomOver (t ≫ sM a) (A.fK K) := ⟨x.1 ≫ U, ov x⟩
    let y1 : NeronModelInfra.SchemeHomOver (t ≫ sM a) (A.fK K) := ⟨y.1 ≫ U, ov y⟩
    have e1 := tw_mul (sM a) (sM_comp_sp a) rfl x y x1 y1 rfl rfl
    have e2 := congrArg Subtype.val (hβ (t ≫ sM a) x1 y1)
    have e3 := tw_mul (sM b) (sM_comp_sp b) (t := t ≫ sM a) (t' := t)
      (by rw [Category.assoc, hab, Category.comp_id]) (NeronModelInfra.schemeHomOverComp x1 β) (NeronModelInfra.schemeHomOverComp y1 β)
      (NeronModelInfra.schemeHomOverComp x ⟨U ≫ β.1 ≫ V, ovr⟩) (NeronModelInfra.schemeHomOverComp y ⟨U ≫ β.1 ≫ V, ovr⟩)
      (by simp [x1, hV]) (by simp [y1, hV])
    apply Subtype.ext
    rw [← e3, ← e2, NeronModelInfra.schemeHomOverComp_coe, NeronModelInfra.schemeHomOverComp_coe, ← e1]
    simp only [Category.assoc]
    rfl
  · have e1 := up_mp a b h (φ (A.mp b x))
    have e2 := up_mp b a h' x
    apply Subtype.ext
    refine e1.trans ?_
    rw [(ind_iff _ _).1 iβ, NeronModelInfra.schemeHomOverComp_coe, e2]
    simp only [Category.assoc]
    rw [← Category.assoc (sM a), hab, Category.id_comp]
    rfl

end EndomorphismCompositionBasics
end AbelianSurfaceModularity
end
end
section
open CategoryTheory Limits AlgebraicGeometry GoodReductionJacobian Polynomial
open GoodReductionJacobian.RelativeGroupLaw
noncomputable section
namespace AbelianSurfaceModularity
namespace EndomorphismCompositionBasics
variable {R : Type} [CommRing R] {g : ℕ} {A : AV R g} {K : Type} [Field K] [Algebra R K]

theorem tors_iff (n : ℕ) (x : A.Pt K) :
    n • x = 0 ↔ (A.BaseChangedGroupLaw K).IsTorsionPoint (𝟙 (Spec (CommRingCat.of K))) n (up A K x) := by
  rw [isTorsionPoint_def, ← up_nsmul, ← up_zero]
  exact ⟨fun h => by rw [h], up_inj⟩

def torsEquiv (n : ℕ) : Submodule.torsionBy ℤ (A.Pt K) (n : ℤ) ≃
    {x : NeronModelInfra.SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) (A.fK K) //
      (A.BaseChangedGroupLaw K).IsTorsionPoint (𝟙 (Spec (CommRingCat.of K))) n x} where
  toFun x := ⟨up A K x.1, (tors_iff n _).1 (by
    have := (Submodule.mem_torsionBy_iff _ _).1 x.2
    rwa [natCast_zsmul] at this)⟩
  invFun y := ⟨dn A K y.1, (Submodule.mem_torsionBy_iff _ _).2 (by
    rw [natCast_zsmul, tors_iff, up_dn]; exact y.2)⟩
  left_inv x := Subtype.ext (dn_up _)
  right_inv y := Subtype.ext (up_dn _)

variable [IsAlgClosed K]

theorem div_fin (hc : (A.BaseChangedGroupLaw K).IsCommutative) (hA : AbelianSchemePropertyBundle K (A.fK K))
    (hs : SmoothOfRelativeDimension g (A.fK K)) (n : ℕ) (hn : n ≠ 0) :
    (∀ y : A.Pt K, ∃ x, n • x = y) ∧ Finite (Submodule.torsionBy ℤ (A.Pt K) (n : ℤ)) := by
  obtain ⟨hk, -, hf, -, hsu, -⟩ := (A.BaseChangedGroupLaw K).isFinite_schemeKerStr_and_finrank_eq_pow_and_finrank_schemeNsmul_eq_pow
    K (A.fK K) hc hA g n hn
  haveI : Surjective ((A.BaseChangedGroupLaw K).schemeNsmul n) := ⟨hsu⟩
  refine ⟨fun y => ?_, ?_⟩
  · obtain ⟨z, hz⟩ := exists_comp_eq_of_surjective_of_locallyOfFiniteType_of_isAlgClosed
      ((A.BaseChangedGroupLaw K).schemeNsmul n) (up A K y).1
    have hz' : z ≫ A.fK K = 𝟙 _ := by
      rw [← (up A K y).2, ← hz, Category.assoc, schemeNsmul_over]
    refine ⟨dn A K ⟨z, hz'⟩, up_inj (Subtype.ext ?_)⟩
    rw [up_nsmul, up_dn, coe_nsmul_eq_comp_schemeNsmul, hz]
  · haveI := finite_schemeHomOver_of_isFinite ((A.BaseChangedGroupLaw K).schemeKerStr n) K (𝟙 _)
    let m : {x : NeronModelInfra.SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) (A.fK K) //
        (A.BaseChangedGroupLaw K).IsTorsionPoint (𝟙 (Spec (CommRingCat.of K))) n x} →
        NeronModelInfra.SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) ((A.BaseChangedGroupLaw K).schemeKerStr n) := fun x =>
      ⟨pullback.lift x.1.1 (𝟙 _) (by
        rw [← coe_nsmul_eq_comp_schemeNsmul, x.2, Category.id_comp]), pullback.lift_snd _ _ _⟩
    have hm : Function.Injective m := fun x y h => Subtype.ext (Subtype.ext (by
      have h3 := congrArg (fun w => w.1 ≫ pullback.fst _ _) h
      exact (pullback.lift_fst _ _ _).symm.trans (h3.trans (pullback.lift_fst _ _ _))))
    haveI := Finite.of_injective m hm
    exact Finite.of_equiv _ (torsEquiv n).symm

theorem faith (hc : (A.BaseChangedGroupLaw K).IsCommutative) (hA : AbelianSchemePropertyBundle K (A.fK K))
    (l : ℕ) (φ : Module.End ℤ (A.Pt K)) (hl : l.Prime) (hlK : (l : K) ≠ 0) (hφ : A.IsAlg K φ)
    (h : ∀ (n : ℕ) x, l ^ n • x = 0 → φ x = 0) : φ = 0 := by
  obtain ⟨β, -, iβ⟩ := hφ
  have ib := (ind_iff _ _).1 iβ
  have e : β = (A.BaseChangedGroupLaw K).one _ := eq_of_forall_isTorsionPoint_pow_schemeHomOverComp_eq K (A.fK K) (A.BaseChangedGroupLaw K)
    hc hA l hl hlK _ _ fun j x hx => by
      rw [schemeHomOverComp_groupLaw_one, ← up_dn x, ← ib, h j _ ((tors_iff _ _).2 (by rwa [up_dn])), up_zero]
  refine LinearMap.ext fun x => up_inj ?_
  rw [ib, e, schemeHomOverComp_groupLaw_one, LinearMap.zero_apply, up_zero]

theorem cnt (hA : AbelianSchemePropertyBundle K (A.fK K)) (β : NeronModelInfra.SchemeHomOver (A.fK K) (A.fK K))
    (φ : Module.End ℤ (A.Pt K)) (hc : (A.BaseChangedGroupLaw K).IsCommutative) (P : ℤ[X]) (iβ : A.Ind K β φ)
    (hD : ComputesEndDegrees (A.BaseChangedGroupLaw K) hc β P)
    (he : ∀ Q : ℤ[X], ((Q.coeff 0 : ℤ) : K) ≠ 0 → Etale ((A.BaseChangedGroupLaw K).endKerStr ((A.BaseChangedGroupLaw K).endAeval hc β Q))) :
    Cnt K φ P := by
  intro Q hQ hQ0
  haveI := he Q hQ0
  haveI := hA.proper
  obtain ⟨-, hfin, hcard⟩ := isFinite_endKerStr_and_natCard_eq_endDegree_of_etale K (A.fK K) (A.BaseChangedGroupLaw K)
    ((A.BaseChangedGroupLaw K).endAeval hc β Q)
  let e : LinearMap.ker (aeval φ Q) ≃ {x : NeronModelInfra.SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) (A.fK K) //
      NeronModelInfra.schemeHomOverComp x ((A.BaseChangedGroupLaw K).endAeval hc β Q) = (A.BaseChangedGroupLaw K).one (𝟙 (Spec (CommRingCat.of K)))} :=
    { toFun := fun x => ⟨up A K x.1, by
        rw [← aeval_ind hc iβ, LinearMap.mem_ker.1 x.2, up_zero]⟩
      invFun := fun y => ⟨dn A K y.1, LinearMap.mem_ker.2 (up_inj (by
        rw [aeval_ind hc iβ, up_dn, y.2, up_zero]))⟩
      left_inv := fun x => Subtype.ext (dn_up _)
      right_inv := fun y => Subtype.ext (up_dn _) }
  have hk : Nat.card (LinearMap.ker (aeval φ Q)) = (A.BaseChangedGroupLaw K).endDegree ((A.BaseChangedGroupLaw K).endAeval hc β Q) :=
    (Nat.card_congr e).trans hcard
  have hd := hD.1 Q hQ hQ0
  haveI : Finite (LinearMap.ker (aeval φ Q)) := Finite.of_equiv _ e.symm
  refine ⟨fun _ => by rw [hk, ← hd, Int.natAbs_natCast], fun h0 => ?_⟩
  rw [h0] at hd
  have := Nat.card_pos (α := LinearMap.ker (aeval φ Q))
  omega

end EndomorphismCompositionBasics

theorem bas : T.AbelianBaseChangeBasics := by
  intro R _ g A K _ _ _
  have hc : (A.BaseChangedGroupLaw K).IsCommutative := RelativeGroupLaw.IsCommutative.baseChange (AV.sp R K) A.hc
  have hA : AbelianSchemePropertyBundle K (A.fK K) := A.ab.baseChange_of_field _
  have hs : SmoothOfRelativeDimension g (A.fK K) := by
    exact (smoothOfRelativeDimension_isStableUnderBaseChange (n := g)).of_isPullback
      (IsPullback.of_hasPullback A.f (AV.sp R K)) A.sm
  haveI := hs
  refine ⟨hc, hA, hs, EndomorphismCompositionBasics.div_fin hc hA hs, fun l _ hl n => ?_, ⟨EndomorphismCompositionBasics.algRing hc, fun φ => Iff.rfl⟩,
    fun l φ h1 h2 h3 h4 => EndomorphismCompositionBasics.faith hc hA l φ h1 h2 h3 h4, fun β hβ => EndomorphismCompositionBasics.exists_ind hβ,
    fun σ φ h => EndomorphismCompositionBasics.alg_conj _ _ (fun x => σ.apply_symm_apply x) (fun x => σ.symm_apply_apply x) h,
    fun β φ hc' P _ iβ hD he => EndomorphismCompositionBasics.cnt hA β φ hc' P iβ hD he⟩
  have hn : ((l ^ n : ℕ) : K) ≠ 0 := by
    rw [Nat.cast_pow]; exact pow_ne_zero _ hl
  exact (Nat.card_congr (EndomorphismCompositionBasics.torsEquiv (l ^ n))).trans
    (natCard_isTorsionPoint_eq_pow_of_natCast_ne_zero K (A.fK K) (A.BaseChangedGroupLaw K) hc hA g (l ^ n) hn)

end AbelianSurfaceModularity
end
end
section
open Polynomial
noncomputable section
namespace AbelianSurfaceModularity.IsobaricTransportTorsionCharpoly
variable {M : Type} [AddCommGroup M]
def HasTorsionCharpoly (φ : Module.End ℤ M) (f : ℤ[X]) (n : ℕ) : Prop :=
  ∃ (E : (Fin 4 → ZMod n) →+ M) (T : Matrix (Fin 4) (Fin 4) (ZMod n)), Function.Injective E ∧
    (∀ x, n • x = 0 → ∃ a, E a = x) ∧ (∀ a, n • E a = 0) ∧ (∀ a, φ (E a) = E (T.mulVec a)) ∧
    T.charpoly = f.map (Int.castRingHom _)
theorem hc_one (φ : Module.End ℤ M) (f : ℤ[X]) : HasTorsionCharpoly φ f 1 := by
  have : Subsingleton (ZMod 1) := inferInstanceAs (Subsingleton (Fin 1))
  refine ⟨0, 0, Function.injective_of_subsingleton _, fun x hx => ⟨0, ?_⟩, fun a => by simp, fun a => by simp,
    Subsingleton.elim _ _⟩
  simpa using hx.symm
theorem hc_mul {φ : Module.End ℤ M} {f : ℤ[X]} {n m : ℕ} (hc : n.Coprime m) (h1 : HasTorsionCharpoly φ f n) (h2 : HasTorsionCharpoly φ f m) :
    HasTorsionCharpoly φ f (n * m) := by
  obtain ⟨E₁, T₁, i₁, s₁, t₁, a₁, c₁⟩ := h1
  obtain ⟨E₂, T₂, i₂, s₂, t₂, a₂, c₂⟩ := h2
  let c := ZMod.chineseRemainder hc
  let r : ZMod (n * m) →+* ZMod n := (RingHom.fst _ _).comp (c : ZMod (n * m) →+* ZMod n × ZMod m)
  let s : ZMod (n * m) →+* ZMod m := (RingHom.snd _ _).comp (c : ZMod (n * m) →+* ZMod n × ZMod m)
  have rs : ∀ x y, r (c.symm (x, y)) = x := fun x y => by simp [r]
  have ss : ∀ x y, s (c.symm (x, y)) = y := fun x y => by simp [s]
  have ce : ∀ x y, r x = r y → s x = s y → x = y := fun x y h h' => c.injective (Prod.ext h h')
  obtain ⟨u, v, huv⟩ : ∃ u v : ℤ, u * n + v * m = 1 := (Nat.isCoprime_iff_coprime.2 hc)
  let R := AddMonoidHom.compLeft r.toAddMonoidHom (Fin 4)
  let S := AddMonoidHom.compLeft s.toAddMonoidHom (Fin 4)
  have Rv : ∀ a i, R a i = r (a i) := fun _ _ => rfl
  have Sv : ∀ a i, S a i = s (a i) := fun _ _ => rfl
  let T : Matrix (Fin 4) (Fin 4) (ZMod (n * m)) := Matrix.of fun i j => c.symm (T₁ i j, T₂ i j)
  have Tr : T.map r = T₁ := by ext i j; simp [T, rs]
  have Ts : T.map s = T₂ := by ext i j; simp [T, ss]
  have RT : ∀ a, R (T.mulVec a) = T₁.mulVec (R a) := fun a => by
    ext i; rw [Rv, RingHom.map_mulVec, Tr]; rfl
  have ST : ∀ a, S (T.mulVec a) = T₂.mulVec (S a) := fun a => by
    ext i; rw [Sv, RingHom.map_mulVec, Ts]; rfl
  have kill : ∀ t : M, n • t = 0 → m • t = 0 → t = 0 := fun t h h' => by
    have : (u * n + v * m) • t = 0 := by
      rw [add_smul, mul_smul, mul_smul, natCast_zsmul, natCast_zsmul, h, h']; simp
    simpa [huv] using this
  have d₁ : ∀ t : M, n • t = 0 → (n * m) • t = 0 := fun t h => by rw [mul_comm, mul_smul, h, smul_zero]
  have d₂ : ∀ t : M, m • t = 0 → (n * m) • t = 0 := fun t h => by rw [mul_smul, h, smul_zero]
  refine ⟨E₁.comp R + E₂.comp S, T, (injective_iff_map_eq_zero _).2 fun a h => ?_, fun x hx => ?_, fun a => ?_,
    fun a => ?_, ?_⟩
  · have h' : E₁ (R a) = -E₂ (S a) := eq_neg_of_add_eq_zero_left h
    have z₁ : E₁ (R a) = 0 := kill _ (t₁ _) (by rw [h', smul_neg, t₂, neg_zero])
    have z₂ : E₂ (S a) = 0 := by simpa [z₁] using h'.symm
    have y₁ : R a = 0 := i₁ (by rw [z₁, map_zero])
    have y₂ : S a = 0 := i₂ (by rw [z₂, map_zero])
    funext i
    refine ce _ _ ?_ ?_
    · rw [← Rv, y₁]; simp
    · rw [← Sv, y₂]; simp
  · have e₁ : n • ((v * m) • x) = 0 := by
      rw [← natCast_zsmul, smul_smul, show (n : ℤ) * (v * m) = v * ((n * m : ℕ) : ℤ) by push_cast; ring, mul_smul,
        natCast_zsmul, hx, smul_zero]
    have e₂ : m • ((u * n) • x) = 0 := by
      rw [← natCast_zsmul, smul_smul, show (m : ℤ) * (u * n) = u * ((n * m : ℕ) : ℤ) by push_cast; ring, mul_smul,
        natCast_zsmul, hx, smul_zero]
    obtain ⟨b₁, hb₁⟩ := s₁ _ e₁
    obtain ⟨b₂, hb₂⟩ := s₂ _ e₂
    refine ⟨fun i => c.symm (b₁ i, b₂ i), ?_⟩
    have q₁ : R (fun i => c.symm (b₁ i, b₂ i)) = b₁ := by ext i; rw [Rv, rs]
    have q₂ : S (fun i => c.symm (b₁ i, b₂ i)) = b₂ := by ext i; rw [Sv, ss]
    simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, q₁, q₂, hb₁, hb₂]
    rw [← add_smul, add_comm, huv, one_smul]
  · simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, smul_add]
    rw [d₁ _ (t₁ _), d₂ _ (t₂ _), add_zero]
  · simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, map_add, a₁, a₂, RT, ST]
  · ext i
    refine ce _ _ ?_ ?_
    · have : r (T.charpoly.coeff i) = (T.charpoly.map r).coeff i := by rw [coeff_map]
      rw [this, ← Matrix.charpoly_map, Tr, c₁]; simp
    · have : s (T.charpoly.coeff i) = (T.charpoly.map s).coeff i := by rw [coeff_map]
      rw [this, ← Matrix.charpoly_map, Ts, c₂]; simp
section pp
variable (l : ℕ) [Fact l.Prime]
theorem proj_zero (k : ℕ) (x : TateModule l M) : TateModule.proj l M k x = 0 ↔ ∃ y : TateModule l M, x = (l : ℤ_[l]) ^ k • y := by
  rw [TateModule.proj_eq_zero_iff, PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow,
    Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  exact ⟨fun ⟨y, _, h⟩ => ⟨y, h.symm⟩, fun ⟨y, h⟩ => ⟨y, trivial, h.symm⟩⟩
theorem hasTorsionCharpoly_prime_pow {φ : Module.End ℤ M} {f : ℤ[X]} (k : ℕ) (hc : HasTorsionCardRank l 4 M) (b : Module.Basis (Fin 4) ℤ_[l] (TateModule l M))
    (hf : (mat b φ).charpoly = f.map (Int.castRingHom _)) : HasTorsionCharpoly φ f (l ^ k) := by
  let z := PadicInt.toZModPow (p := l) k
  let Q := AddMonoidHom.compLeft z.toAddMonoidHom (Fin 4)
  have Qv : ∀ c i, Q c i = z (c i) := fun _ _ => rfl
  have hQ : Function.Surjective Q := fun a => ⟨fun i => (ZMod.ringHom_surjective z (a i)).choose,
    funext fun i => (ZMod.ringHom_surjective z (a i)).choose_spec⟩
  let Pr : (Fin 4 → ℤ_[l]) →+ M := (TateModule.proj l M k).comp b.equivFun.symm.toLinearMap.toAddMonoidHom
  have Pv : ∀ c, Pr c = TateModule.proj l M k (b.equivFun.symm c) := fun _ => rfl
  have key : ∀ c, Pr c = 0 ↔ Q c = 0 := fun c => by
    rw [Pv, proj_zero]
    constructor
    · rintro ⟨y, hy⟩
      have : c = (l : ℤ_[l]) ^ k • b.equivFun y := by rw [← map_smul, ← hy, LinearEquiv.apply_symm_apply]
      funext i
      rw [Qv, this]
      have h0 : z ((l : ℤ_[l]) ^ k) = 0 := by
        rw [← RingHom.mem_ker, PadicInt.ker_toZModPow]; exact Ideal.mem_span_singleton_self _
      simp [h0]
    · intro h
      have : ∀ i, ∃ d, c i = (l : ℤ_[l]) ^ k * d := fun i => by
        have : c i ∈ RingHom.ker z := by rw [RingHom.mem_ker, ← Qv, h]; rfl
        rw [PadicInt.ker_toZModPow] at this
        exact Ideal.mem_span_singleton'.1 this |>.imp fun d hd => by rw [← hd, mul_comm]
      choose d hd using this
      refine ⟨b.equivFun.symm d, ?_⟩
      rw [← map_smul]; congr 1; funext i; simp [hd]
  let E := Q.liftOfSurjective hQ ⟨Pr, fun c hc' => (key c).2 hc'⟩
  have Ev : ∀ c, E (Q c) = Pr c := fun c => Q.liftOfRightInverse_comp_apply _ _ _ c
  have hact : ∀ c, φ (Pr c) = Pr ((mat b φ).mulVec c) := fun c => by
    have h1 : b.equivFun.symm ((mat b φ).mulVec c) = TateModule.rep l M (Module.End ℤ M) φ (b.equivFun.symm c) := by
      apply b.equivFun.injective
      rw [LinearEquiv.apply_symm_apply]
      have := LinearMap.toMatrix_mulVec_repr b b (TateModule.rep l M (Module.End ℤ M) φ) (b.equivFun.symm c)
      have hx : ⇑(b.repr (b.equivFun.symm c)) = c := by
        rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
      rw [hx] at this
      exact this
    rw [Pv, Pv, h1]; rfl
  refine ⟨E, (mat b φ).map z, (injective_iff_map_eq_zero E).2 fun a h => ?_, fun x h => ?_, fun a => ?_, fun a => ?_, ?_⟩
  · obtain ⟨c, rfl⟩ := hQ a
    rw [Ev] at h
    exact (key c).1 h
  · obtain ⟨t, ht⟩ := (TateModule.nonempty_basis_and_forall_exists_proj_eq_of_natCard_torsionBy_eq_pow l M 4 hc).2 k x
      (by rw [natCast_zsmul]; exact h)
    refine ⟨Q (b.equivFun t), ?_⟩
    rw [Ev, Pv, LinearEquiv.symm_apply_apply]
    exact ht
  · obtain ⟨c, rfl⟩ := hQ a
    rw [Ev, Pv, ← natCast_zsmul]
    exact TateModule.torsionBy_proj k _
  · obtain ⟨c, rfl⟩ := hQ a
    rw [Ev, hact, ← Ev]
    congr 1
    funext i
    rw [Qv, RingHom.map_mulVec]
    rfl
  · rw [Matrix.charpoly_map, hf, Polynomial.map_map]
    congr 1
    exact RingHom.ext_int _ _
end pp
theorem hc_all (φ : Module.End ℤ M) (f : ℤ[X]) : ∀ n : ℕ, n ≠ 0 → (∀ l : ℕ, l.Prime → l ∣ n → ∀ [Fact l.Prime], HasTorsionCardRank l 4 M ∧
    ∃ b : Module.Basis (Fin 4) ℤ_[l] (TateModule l M), (mat b φ).charpoly = f.map (Int.castRingHom _)) → HasTorsionCharpoly φ f n := by
  intro n
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro _ h
    haveI : Fact p.Prime := ⟨hp⟩
    obtain ⟨h1, b, h2⟩ := h p hp (dvd_pow_self p hk.ne')
    exact hasTorsionCharpoly_prime_pow p k h1 b h2
  | zero => exact fun h => absurd rfl h
  | one => exact fun _ _ => hc_one φ f
  | coprime a b ha hb hab iha ihb =>
    intro _ h
    exact hc_mul hab (iha (by omega) fun l hl hd => h l hl (hd.mul_right b))
      (ihb (by omega) fun l hl hd => h l hl (hd.mul_left a))
end AbelianSurfaceModularity.IsobaricTransportTorsionCharpoly
end
end
section
open CategoryTheory Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open GoodReductionJacobian.RelativeGroupLaw
noncomputable section
namespace AbelianSurfaceModularity.EndomorphismReduction
variable {R S S' : Type} [CommRing R] [CommRing S] [CommRing S'] {X : Scheme.{0}}
  {f : X ⟶ Spec (CommRingCat.of R)}

theorem mul_cong (L : RelativeGroupLaw R f) {T : Scheme.{0}} {t t' : T ⟶ Spec (CommRingCat.of R)} (h : t = t')
    (x y : SchemeHomOver t f) (x' y' : SchemeHomOver t' f) (hx : x.1 = x'.1) (hy : y.1 = y'.1) :
    (L.mul t x y).1 = (L.mul t' x' y').1 := by
  subst h
  rw [Subtype.ext hx, Subtype.ext hy]

def mv {a : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R)} {T : Scheme.{0}}
    (b : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of R)) {τ : T ⟶ Spec (CommRingCat.of S)}
    (τ' : T ⟶ Spec (CommRingCat.of S')) (h : τ ≫ a = τ' ≫ b) (x : SchemeHomOver τ (baseChangeStr a f)) :
    SchemeHomOver τ' (baseChangeStr b f) :=
  ⟨pullback.lift (x.1 ≫ pullback.fst _ _) τ' (by
    rw [Category.assoc, pullback.condition, ← Category.assoc, x.2, h]), pullback.lift_snd _ _ _⟩

theorem mv_mul (L : RelativeGroupLaw R f) {a : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R)} {T : Scheme.{0}}
    (b : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of R)) {τ : T ⟶ Spec (CommRingCat.of S)}
    (τ' : T ⟶ Spec (CommRingCat.of S')) (h : τ ≫ a = τ' ≫ b) (x y : SchemeHomOver τ (baseChangeStr a f)) :
    mv b τ' h ((L.baseChange a).mul τ x y) = (L.baseChange b).mul τ' (mv b τ' h x) (mv b τ' h y) := by
  apply Subtype.ext
  apply pullback.hom_ext
  · simp only [mv, pullback.lift_fst]
    change (baseChangePointOfBase a _).1 ≫ _ = (baseChangePointOfBase b _).1 ≫ _
    simp only [baseChangePointOfBase_coe, pullback.lift_fst]
    exact mul_cong L h _ _ _ _ (pullback.lift_fst _ _ _).symm (pullback.lift_fst _ _ _).symm
  · rw [(mv b τ' h _).2, ((L.baseChange b).mul τ' _ _).2]

def cm (a : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R)) (b : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of R))
    (c : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (h : c ≫ a = b) :
    baseChangeScheme b f ⟶ baseChangeScheme a f :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ c) (by
    rw [pullback.condition, Category.assoc, h])

@[reassoc (attr := simp)] theorem cm_fst (a : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R))
    (b : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of R)) (c : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
    (h : c ≫ a = b) : cm (f := f) a b c h ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _
@[reassoc (attr := simp)] theorem cm_snd (a : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R))
    (b : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of R)) (c : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
    (h : c ≫ a = b) : cm (f := f) a b c h ≫ pullback.snd _ _ = pullback.snd _ _ ≫ c := pullback.lift_snd _ _ _

def bcE (a : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R)) (b : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of R))
    (c : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (h : c ≫ a = b)
    (γ : SchemeHomOver (baseChangeStr a f) (baseChangeStr a f)) :
    SchemeHomOver (baseChangeStr b f) (baseChangeStr b f) :=
  ⟨pullback.lift (cm a b c h ≫ γ.1 ≫ pullback.fst _ _) (pullback.snd _ _) (by
    simp only [Category.assoc]
    rw [pullback.condition, reassoc_of% γ.2, cm_snd_assoc, h]), pullback.lift_snd _ _ _⟩

theorem baseChangeEnd_comp_comparison (a : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R)) (b : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of R))
    (c : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (h : c ≫ a = b)
    (γ : SchemeHomOver (baseChangeStr a f) (baseChangeStr a f)) :
    (bcE a b c h γ).1 ≫ cm a b c h = cm a b c h ≫ γ.1 := by
  apply pullback.hom_ext
  · rw [Category.assoc, cm_fst, Category.assoc]
    exact pullback.lift_fst _ _ _
  · rw [Category.assoc, cm_snd, Category.assoc, γ.2, cm_snd, ← Category.assoc]
    exact congrArg (· ≫ c) (pullback.lift_snd _ _ _)

theorem isHom_baseChangeEnd (L : RelativeGroupLaw R f) (a : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R))
    (b : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of R)) (c : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
    (h : c ≫ a = b) (γ : SchemeHomOver (baseChangeStr a f) (baseChangeStr a f))
    (hγ : IsHomE (L.baseChange a) γ) : IsHomE (L.baseChange b) (bcE a b c h γ) := by
  intro T t x y
  have e : (t ≫ c) ≫ a = t ≫ b := by rw [Category.assoc, h]
  have m : ∀ u : SchemeHomOver t (baseChangeStr b f), u.1 ≫ cm a b c h = (mv a (t ≫ c) e.symm u).1 := by
    intro u
    apply pullback.hom_ext
    · rw [Category.assoc, cm_fst]
      exact (pullback.lift_fst _ _ _).symm
    · rw [Category.assoc, cm_snd, reassoc_of% u.2]
      exact (pullback.lift_snd _ _ _).symm
  have key : ∀ u : SchemeHomOver t (baseChangeStr b f),
      mv b t e (schemeHomOverComp (mv a (t ≫ c) e.symm u) γ) = schemeHomOverComp u (bcE a b c h γ) := by
    intro u
    apply Subtype.ext
    apply pullback.hom_ext
    · refine (pullback.lift_fst _ _ _).trans ?_
      change ((mv a (t ≫ c) e.symm u).1 ≫ γ.1) ≫ _ = (u.1 ≫ (bcE a b c h γ).1) ≫ _
      rw [← m u]
      simp only [Category.assoc]
      exact congrArg (u.1 ≫ ·) (pullback.lift_fst _ _ _).symm
    · rw [(mv b t e _).2, (schemeHomOverComp u (bcE a b c h γ)).2]
  rw [← key, ← key, ← key]
  have h1 := mv_mul L a (t ≫ c) e.symm x y
  rw [h1, hγ, ← mv_mul L b t e]
  

theorem abelianSchemePropertyBundle_baseChange₂ (hA : AbelianSchemePropertyBundle R f) (c : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R)) :
    AbelianSchemePropertyBundle S (pullback.snd f c) := by
  have := hA.smooth
  have := hA.proper
  obtain ⟨L⟩ := hA.hasGroupLaw
  refine ⟨inferInstance, inferInstance, fun s => ?_, ⟨L.baseChange c⟩⟩
  let u : Spec (CommRingCat.of ((Spec (CommRingCat.of S)).residueField s)) ⟶ Spec (CommRingCat.of S) :=
    (Spec (CommRingCat.of S)).fromSpecResidueField s
  have hF := hA.baseChange_of_field (u ≫ c)
  let q : pullback f (u ≫ c) ⟶ pullback f c := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ u) (by
    rw [pullback.condition, Category.assoc])
  have hu : ∀ z, (pullback.snd f c) (q z) = s := by
    intro z
    rw [← Scheme.Hom.comp_apply, pullback.lift_snd, Scheme.Hom.comp_apply]
    exact Scheme.fromSpecResidueField_apply _ _
  have hr : Set.range q = (pullback.snd f c) ⁻¹' {s} := by
    apply Set.Subset.antisymm
    · rintro _ ⟨z, rfl⟩
      exact hu z
    · intro x hx
      rw [← Scheme.Hom.range_fiberι] at hx
      obtain ⟨z, rfl⟩ := hx
      let m : pullback (pullback.snd f c) u ⟶ pullback f (u ≫ c) :=
        pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _) (by
          rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition, Category.assoc])
      have hm : m ≫ q = pullback.fst _ _ := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
        · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd, pullback.condition]
      have hz : ∀ z' : ↥(pullback (pullback.snd f c) u), q (m z') = pullback.fst (pullback.snd f c) u z' :=
        fun z' => by rw [← Scheme.Hom.comp_apply, hm]
      exact ⟨m z, hz z⟩
  rw [← hr]
  have hc : ConnectedSpace ↥(pullback f (u ≫ c)) := by
    obtain ⟨p⟩ := (inferInstance : Nonempty (Spec (CommRingCat.of ((Spec (CommRingCat.of S)).residueField s))))
    have := hF.connectedFibres p
    rw [Set.eq_univ_of_forall (s := (pullback.snd f (u ≫ c)) ⁻¹' {p})
      (fun _ => Subsingleton.elim (α := PrimeSpectrum _) _ _)] at this
    exact connectedSpace_iff_univ.mpr this
  exact isConnected_range q.continuous
end AbelianSurfaceModularity.EndomorphismReduction
end
end
section
open CategoryTheory Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open GoodReductionJacobian.RelativeGroupLaw
noncomputable section
namespace AbelianSurfaceModularity.EndomorphismReduction
variable {R S S' : Type} [CommRing R] [CommRing S] [CommRing S'] {X : Scheme.{0}}
  {f : X ⟶ Spec (CommRingCat.of R)}

theorem one_unique (L : RelativeGroupLaw R f) {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of R))
    (x : SchemeHomOver t f) (h : L.mul t x x = x) : x = L.one t := by
  have := L.inv_mul_cancel t x
  rwa [← congrArg (L.mul t (L.inv t x)) h, ← L.mul_assoc, L.inv_mul_cancel, L.one_mul] at this

theorem hom_descend (L : RelativeGroupLaw R f) (hA : AbelianSchemePropertyBundle R f) {K : Type} [Field K]
    (b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R)) (b' : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of R))
    (i : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of K)) [IsDominant i] (hi : i ≫ b = b')
    (β : SchemeHomOver (baseChangeStr b' f) (baseChangeStr b' f)) (hβ : IsHomE (L.baseChange b') β)
    (β₀ : SchemeHomOver (baseChangeStr b f) (baseChangeStr b f))
    (hc : β.1 ≫ cm b b' i hi = cm b b' i hi ≫ β₀.1) : IsHomE (L.baseChange b) β₀ := by
  have := hA.proper
  have hF := hA.baseChange_of_field b
  let e' := (L.baseChange b').one (𝟙 _)
  let e := (L.baseChange b).one (𝟙 _)
  have h0 : (L.baseChange b').mul (𝟙 _) e' e' = e' := (L.baseChange b').mul_one _ _
  have h1 : NeronModelInfra.schemeHomOverComp e' β = e' := by
    refine one_unique (L.baseChange b') _ _ ?_
    rw [← hβ, h0]
  have e2 : 𝟙 (Spec (CommRingCat.of S')) ≫ b' = i ≫ b := by rw [Category.id_comp, hi]
  have h2 : mv b i e2 e' = (L.baseChange b).one i := by
    refine one_unique _ _ _ ?_
    rw [← mv_mul, h0]
  have h3 := one_unique (L.baseChange b) i
    (GoodReductionJacobian.schemeHomOverComp i (Category.comp_id i) e) (by
      rw [← (L.baseChange b).mul_natural, (L.baseChange b).mul_one])
  have h4 : i ≫ e.1 = e'.1 ≫ cm b b' i hi := by
    have h5 : e'.1 ≫ cm b b' i hi = (mv b i e2 e').1 := by
      apply pullback.hom_ext
      · rw [Category.assoc, cm_fst]
        exact (pullback.lift_fst _ _ _).symm
      · rw [Category.assoc, cm_snd, reassoc_of% e'.2]
        exact (Category.id_comp i).trans (pullback.lift_snd _ _ _).symm
    rw [h5, h2, ← h3]
    rfl
  have h6 : e.1 ≫ β₀.1 = e.1 := by
    refine ext_of_isDominant_of_isSeparated (pullback.snd f b) ?_ i ?_
    · rw [Category.assoc]
      exact (congrArg (e.1 ≫ ·) β₀.2)
    · rw [← Category.assoc, h4, Category.assoc, ← hc, ← Category.assoc]
      exact congrArg (· ≫ cm b b' i hi) (congrArg Subtype.val h1)
  intro T t x y
  exact hF.schemeHomOverComp_mul_eq_mul_of_schemeHomOverComp_one_eq_one hF (L.baseChange b) (L.baseChange b) β₀
    (Subtype.ext h6) t x y

theorem hom_extend (L : RelativeGroupLaw R f) (hA : AbelianSchemePropertyBundle R f) {O N : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field N] [Algebra O N] [IsFractionRing O N]
    (a : Spec (CommRingCat.of O) ⟶ Spec (CommRingCat.of R)) (b : Spec (CommRingCat.of N) ⟶ Spec (CommRingCat.of R))
    (h : Spec.map (CommRingCat.ofHom (algebraMap O N)) ≫ a = b)
    (β₀ : SchemeHomOver (baseChangeStr b f) (baseChangeStr b f)) (hβ : IsHomE (L.baseChange b) β₀) :
    ∃ γ : SchemeHomOver (baseChangeStr a f) (baseChangeStr a f), IsHomE (L.baseChange a) γ ∧
      cm a b _ h ≫ γ.1 = β₀.1 ≫ cm a b _ h := by
  have hAO := abelianSchemePropertyBundle_baseChange₂ hA a
  have := hAO.smooth
  let ι := specGenericFibreInclusion O N
  have hι : ι ≫ a = b := h
  let fO := baseChangeStr a f
  let E : pullback fO ι ⟶ pullback f b := pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _) (by
    rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition, Category.assoc, hι])
  let D : pullback f b ⟶ pullback fO ι := pullback.lift (cm a b _ h) (pullback.snd _ _) (cm_snd _ _ _ _)
  have hEs : E ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
  have hDs : D ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
  have hEf : E ≫ pullback.fst _ _ = pullback.fst _ _ ≫ pullback.fst _ _ := pullback.lift_fst _ _ _
  have hDf : D ≫ pullback.fst fO ι = cm a b _ h := pullback.lift_fst _ _ _
  have hDE : D ≫ E = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, hEf, ← Category.assoc, hDf, cm_fst, Category.id_comp]
    · rw [Category.assoc, hEs, hDs, Category.id_comp]
  have hEi : ∀ {T : Scheme.{0}} (u v : T ⟶ pullback fO ι), u ≫ E = v ≫ E →
      u ≫ pullback.snd _ _ = v ≫ pullback.snd _ _ → u = v := by
    intro T u v h1 h2
    have h3 : u ≫ pullback.fst _ _ ≫ pullback.fst _ _ = v ≫ pullback.fst _ _ ≫ pullback.fst _ _ := by
      simpa only [Category.assoc, hEf] using congrArg (· ≫ pullback.fst f b) h1
    have h4 : u ≫ pullback.fst fO ι ≫ fO = v ≫ pullback.fst fO ι ≫ fO := by
      rw [pullback.condition, reassoc_of% h2]
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · simpa using h3
      · simpa using h4
    · exact h2
  let φK : SchemeHomOver (genericFibreStr N fO) (genericFibreStr N fO) := ⟨E ≫ β₀.1 ≫ D, by
    change (E ≫ β₀.1 ≫ D) ≫ pullback.snd _ _ = _
    rw [Category.assoc, Category.assoc, hDs, β₀.2, hEs]⟩
  have hφE : φK.1 ≫ E = E ≫ β₀.1 := by
    change (E ≫ β₀.1 ≫ D) ≫ E = _
    rw [Category.assoc, Category.assoc, hDE, Category.comp_id]
  let F : ∀ {T : Scheme.{0}} {s : T ⟶ Spec (CommRingCat.of N)}, SchemeHomOver s (genericFibreStr N fO) →
      SchemeHomOver s (baseChangeStr b f) := fun {T s} x =>
    mv b s (by rw [Category.assoc]; exact congrArg (s ≫ ·) hι) (baseChangePointToBase ι x)
  have hF : ∀ {T : Scheme.{0}} {s : T ⟶ Spec (CommRingCat.of N)} (x : SchemeHomOver s (genericFibreStr N fO)),
      (F x).1 = x.1 ≫ E := by
    intro T s x
    apply pullback.hom_ext
    · exact (pullback.lift_fst _ _ _).trans (by rw [Category.assoc, hEf]; rfl)
    · rw [(F x).2, Category.assoc, hEs, x.2]
  have hFm : ∀ {T : Scheme.{0}} {s : T ⟶ Spec (CommRingCat.of N)} (x y : SchemeHomOver s (genericFibreStr N fO)),
      F (((L.baseChange a).genericFibre N).mul s x y) = (L.baseChange b).mul s (F x) (F y) := by
    intro T s x y
    refine Eq.trans ?_ (mv_mul L b s _ _ _)
    exact congrArg (mv b s _) (baseChangePointToBase_ofBase ι _)
  have hFc : ∀ {T : Scheme.{0}} {s : T ⟶ Spec (CommRingCat.of N)} (x : SchemeHomOver s (genericFibreStr N fO)),
      F (schemeHomOverComp x φK) = schemeHomOverComp (F x) β₀ := by
    intro T s x
    apply Subtype.ext
    rw [hF]
    change (x.1 ≫ φK.1) ≫ E = (F x).1 ≫ β₀.1
    rw [hF, Category.assoc, hφE, Category.assoc]
  have hinj : ∀ {T : Scheme.{0}} {s : T ⟶ Spec (CommRingCat.of N)} (x y : SchemeHomOver s (genericFibreStr N fO)),
      F x = F y → x = y := by
    intro T s x y hxy
    apply Subtype.ext
    exact hEi _ _ (by rw [← hF, ← hF, hxy]) (x.2.trans y.2.symm)
  obtain ⟨γ, ⟨hres, hhom⟩, -⟩ := hAO.existsUnique_extension_hom_of_genericFibre O N (L.baseChange a) (L.baseChange a) φK
    (fun s x y => hinj _ _ (by rw [hFc, hFm, hβ, hFm, hFc, hFc]))
  refine ⟨γ, fun t x y => hhom t x y, ?_⟩
  have h5 : pullback.fst fO ι ≫ γ.1 = E ≫ β₀.1 ≫ cm a b _ h := by
    have := congrArg (fun u => u.1 ≫ pullback.fst fO ι) hres
    refine (pullback.lift_fst _ _ _).symm.trans (this.trans ?_)
    change (E ≫ β₀.1 ≫ D) ≫ _ = _
    rw [Category.assoc, Category.assoc, hDf]
  rw [← hDf, Category.assoc, h5, reassoc_of% hDE, hDf]
end AbelianSurfaceModularity.EndomorphismReduction
end
end
section
open CategoryTheory Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian MonoidalCategory Polynomial
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.TwoAffineOpenCover
noncomputable section
namespace AbelianSurfaceModularity.WeilBoundNumerics
theorem mono_whiskerLeft_of_isInvertible {X : Scheme.{0}} {U V W : X.Modules} (hU : IsInvertible U) (t : V ⟶ W) [Mono t] : Mono (U ◁ t) := by
  obtain ⟨D, -, ⟨e⟩⟩ := hU.exists_tensor_inverse_monoidalV2
  let tl : ∀ {P Q : X.Modules} (i : P ≅ Q), tensorLeft P ≅ tensorLeft Q := fun i =>
    NatIso.ofComponents (fun Z => whiskerRightIso i Z) (fun f => by simp [whisker_exchange])
  let E : X.Modules ≌ X.Modules := CategoryTheory.Equivalence.mk (tensorLeft U) (tensorLeft D)
    ((leftUnitorNatIso _).symm ≪≫ tl (β_ D U ≪≫ e).symm ≪≫ tensorLeftTensor _ _)
    ((tensorLeftTensor _ _).symm ≪≫ tl e ≪≫ leftUnitorNatIso _)
  exact (inferInstance : Mono (E.functor.map t))
variable {K : Type} [Field K] [IsAlgClosed K] {g : ℕ} (A : AV K g) (C : A.X.OrderedAffineCover)
abbrev chi (M : A.X.Modules) : ℤ := (OModulePresheaf.ofModules A.f M).eulerChar C
omit [IsAlgClosed K] in
theorem chi_eq {M N : A.X.Modules} (h : toSkeleton M = toSkeleton N) : chi A C M = chi A C N :=
  OModulePresheaf.eulerChar_ofModules_eq_of_iso _ _ _ (toSkeleton_eq_toSkeleton_iff.1 h).some _
theorem chi_pow {M : A.X.Modules} (hM : IsInvertible M) (n : ℕ) : chi A C (M.tensorPow n) = chi A C M * n ^ g := by
  have := A.sm
  obtain ⟨c, h⟩ := A.ab.exists_forall_eulerChar_tensorPow_eq_mul_pow K A.f A.L A.hc g C M hM
  have := OModulePresheaf.eulerChar_ofModules_eq_of_iso A.f _ _ M.tensorPowOneIso C
  rw [chi, chi, h, ← this, h]; simp
theorem chi_pull {M : A.X.Modules} (hM : IsInvertible M) {γ : SchemeHomOver A.f A.f} (hγ : IsHomE A.L γ) :
    chi A C ((Scheme.Modules.pullback γ.1).obj M) = A.L.endDegree γ * chi A C M := by
  have := A.sm
  have := A.L.coeff_eq_endDegree_mul_coeff_of_forall_eulerChar_tensorPow_eq K A.f A.ab g C M hM γ hγ
    (monomial g (chi A C ((Scheme.Modules.pullback γ.1).obj M))) (monomial g (chi A C M))
    (fun m => by rw [eval_monomial]; exact_mod_cast chi_pow A C (hM.pullback _) m)
    (fun m => by rw [eval_monomial]; exact_mod_cast chi_pow A C hM m)
  rw [coeff_monomial_same, coeff_monomial_same] at this
  exact_mod_cast this
theorem chi_h0 {M : A.X.Modules} (hM : IsInvertible M) (h : M.FiniteBySections A.f) :
    letI := moduleSectionsOfHom A.f M ⊤
    0 < Module.finrank K Γ(M, ⊤) ∧ (Module.finrank K Γ(M, ⊤) : ℤ) = chi A C M := by
  have := A.sm
  have := A.ab.proper
  obtain ⟨h1, h2⟩ := Polarisation.kernelPts_finite_and_geomFibreH0Finrank_pos_of_finiteBySections K A.f A.L A.hc A.ab g
    (fun s => SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_eq A.f g s
      (A.ab.connectedFibres s).nonempty) M hM h
  have h2 := h2 K (RingHom.id K)
  rw [geomFibreH0Finrank_id_eq_finrank_sections K A.f M hM] at h2
  exact ⟨h2, OModulePresheaf.finrank_sections_eq_eulerChar_of_iso_of_forall_subsingleton_HSucc A.f M M (.refl _) C
    (Polarisation.subsingleton_HSucc_of_iso_tensorPow_of_finite_kernelPts_of_finrank_pos K A.f A.L A.hc A.ab M hM h1 h2
      1 one_pos M M.tensorPowOneIso.symm C)⟩
theorem chi_pos {M : A.X.Modules} (hM : IsInvertible M) (h : M.FiniteBySections A.f) : 0 < chi A C M := by
  obtain ⟨h1, h2⟩ := chi_h0 A C hM h
  omega
theorem chi_mono {U W : A.X.Modules} (hU : IsInvertible U) (hW : IsInvertible W) (h : U.FiniteBySections A.f)
    (h' : W.FiniteBySections A.f) : chi A C U ≤ chi A C (U ⊗ W) := by
  have := A.ab.proper
  have := A.ab.isIntegral_of_field
  obtain ⟨t, u, -, ht⟩ := hW.exists_pullbackSection_ne_zero_of_finrank_pos K A.f W (chi_h0 A C hW h').1
  have := FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_unit_hom_tensor_ne_zero.InvertibleHomMono.mono_of_ne_zero
    hW t (by rintro rfl; exact ht ((congrArg _ (Functor.map_zero _ _ _)).trans comp_zero))
  have := mono_whiskerLeft_of_isInvertible hU t
  have hi := (Hom.mono_iff_injective ((ρ_ U).inv ≫ U ◁ t)).1 inferInstance ⊤
  rw [← (chi_h0 A C hU h).2,
    ← (chi_h0 A C (hU.tensor_monoidalV2 hW) (h.tensor_of_projPresentation_monoidalV2 h'.choose_spec.choose)).2]
  let := moduleSectionsOfHom A.f U ⊤
  let := moduleSectionsOfHom A.f (U ⊗ W) ⊤
  have : Module.Finite K Γ(U ⊗ W, ⊤) := (hU.tensor_monoidalV2 hW).finite_sections_of_isProper K A.f _
  exact_mod_cast LinearMap.finrank_le_finrank_of_injective (R := K) (f := ⟨⟨Hom.app ((ρ_ U).inv ≫ U ◁ t) ⊤,
    fun x y => map_add _ x y⟩, fun c x => Hom.app_smul _ _ _⟩) hi
end AbelianSurfaceModularity.WeilBoundNumerics
end
end
section
open CategoryTheory Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open GoodReductionJacobian.RelativeGroupLaw
noncomputable section
namespace AbelianSurfaceModularity
namespace AbelianVarietySpreadingOut

theorem relDim {S₀ S : Type} [CommRing S₀] [IsDomain S₀] [CommRing S] {X X₀ : Scheme.{0}}
    {f : X ⟶ Spec (CommRingCat.of S)} {f₀ : X₀ ⟶ Spec (CommRingCat.of S₀)}
    {ι : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of S₀)} {gA : X ⟶ X₀}
    (hg : IsPullback gA f f₀ ι) (hb : AbelianSchemePropertyBundle S₀ f₀) (x : X) (g : ℕ)
    (hs : SmoothOfRelativeDimension g f) : SmoothOfRelativeDimension g f₀ := by
  have := hb.smooth
  have := hb.proper
  have hq : Topology.IsQuotientMap f₀.base :=
    f₀.isClosedMap.isQuotientMap f₀.continuous fun s => (hb.connectedFibres s).nonempty
  have : PreconnectedSpace (Spec (CommRingCat.of S₀)) :=
    inferInstanceAs (PreconnectedSpace (PrimeSpectrum S₀))
  have : PreconnectedSpace X₀ := preconnectedSpace_iff_connectedComponent.2 fun a => by
    rw [← hq.preimage_connectedComponent hb.connectedFibres a,
      PreconnectedSpace.connectedComponent_eq_univ, Set.preimage_univ]
  obtain ⟨n, hn⟩ := Smooth.exists_smoothOfRelativeDimension_of_preconnectedSpace f₀
  have hst := smoothOfRelativeDimension_isStableUnderBaseChange (n := n)
  have hn' : SmoothOfRelativeDimension n f := MorphismProperty.of_isPullback hg hn
  have h1 := SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_eq f n (f.base x) ⟨x, rfl⟩
  have h2 := SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_eq f g (f.base x) ⟨x, rfl⟩
  have : n = g := by
    have := h1.symm.trans h2
    exact_mod_cast this
  exact this ▸ hn

section Law
variable {R : Type} [CommRing R] {X₁ X₂ : Scheme.{0}} {f₁ : X₁ ⟶ Spec (CommRingCat.of R)}
  {f₂ : X₂ ⟶ Spec (CommRingCat.of R)}

def Compat (L₁ : RelativeGroupLaw R f₁) (L₂ : RelativeGroupLaw R f₂) (c : X₁ ⟶ X₂) (hc : c ≫ f₂ = f₁) : Prop :=
  ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f₁),
    (L₁.mul t x y).1 ≫ c = (L₂.mul t ⟨x.1 ≫ c, by rw [Category.assoc, hc, x.2]⟩
      ⟨y.1 ≫ c, by rw [Category.assoc, hc, y.2]⟩).1

theorem mul_congr {f : X₁ ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f) {T : Scheme.{0}}
    {t t' : T ⟶ Spec (CommRingCat.of R)} (h : t = t') (x y : SchemeHomOver t f)
    (x' y' : SchemeHomOver t' f) (hx : x.1 = x'.1) (hy : y.1 = y'.1) :
    (L.mul t x y).1 = (L.mul t' x' y').1 := by
  subst h
  rw [Subtype.ext hx, Subtype.ext hy]

theorem Compat.symm {L₁ : RelativeGroupLaw R f₁} {L₂ : RelativeGroupLaw R f₂} (c : X₁ ≅ X₂)
    (hc : c.hom ≫ f₂ = f₁) (h : Compat L₁ L₂ c.hom hc) :
    Compat L₂ L₁ c.inv (by rw [← hc, Iso.inv_hom_id_assoc]) := by
  intro T t x y
  rw [← cancel_mono c.hom, Category.assoc, c.inv_hom_id, Category.comp_id, h]
  exact mul_congr L₂ rfl _ _ _ _ (by simp) (by simp)

def conj (c : X₁ ≅ X₂) (hc : c.hom ≫ f₂ = f₁) (β : SchemeHomOver f₁ f₁) : SchemeHomOver f₂ f₂ :=
  ⟨c.inv ≫ β.1 ≫ c.hom, by
    have h : c.inv ≫ f₁ = f₂ := by rw [← hc, Iso.inv_hom_id_assoc]
    rw [Category.assoc, Category.assoc, hc, β.2, h]⟩

theorem conj_hom {L₁ : RelativeGroupLaw R f₁} {L₂ : RelativeGroupLaw R f₂} (c : X₁ ≅ X₂)
    (hc : c.hom ≫ f₂ = f₁) (h : Compat L₁ L₂ c.hom hc) {β : SchemeHomOver f₁ f₁} (hβ : IsHomE L₁ β) :
    IsHomE L₂ (conj c hc β) := by
  intro T t x y
  apply Subtype.ext
  have hs := Compat.symm c hc h t x y
  have hb := congrArg Subtype.val (hβ t ⟨x.1 ≫ c.inv, by
      rw [Category.assoc, ← hc, Iso.inv_hom_id_assoc, x.2]⟩ ⟨y.1 ≫ c.inv, by
      rw [Category.assoc, ← hc, Iso.inv_hom_id_assoc, y.2]⟩)
  simp only [NeronModelInfra.schemeHomOverComp_coe] at hb
  simp only [NeronModelInfra.schemeHomOverComp_coe, conj]
  rw [← Category.assoc, hs, ← Category.assoc, hb, h]
  exact mul_congr L₂ rfl _ _ _ _ (by simp) (by simp)
end Law
end AbelianVarietySpreadingOut
end AbelianSurfaceModularity
end
end
section
open CategoryTheory Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian CharactersWithLocalConditions AutomorphyLiftingStatement
open GoodReductionJacobian.RelativeGroupLaw
noncomputable section
namespace AbelianSurfaceModularity
namespace TorsionOpenStabilizers

theorem fld (R : Subalgebra ℤ ℚ) (T : Subalgebra R Qb) (hT : T.FG) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ t ∈ T, t ∈ N := by
  obtain ⟨s, rfl⟩ := hT
  refine ⟨IntermediateField.adjoin ℚ (s : Set Qb), ?_, fun t ht => ?_⟩
  · exact IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  · induction ht using Algebra.adjoin_induction with
    | mem x hx => exact IntermediateField.subset_adjoin _ _ hx
    | algebraMap r => exact (IntermediateField.adjoin ℚ (s : Set Qb)).algebraMap_mem (r : ℚ)
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy

variable {R : Subalgebra ℤ ℚ}

abbrev specMapSubalgebraVal (T : Subalgebra R Qb) : Spec (CommRingCat.of Qb) ⟶ Spec (CommRingCat.of T) :=
  Spec.map (CommRingCat.ofHom T.val.toRingHom)

theorem jT_comp_specMap_algebraMap (T : Subalgebra R Qb) : specMapSubalgebraVal T ≫ Spec.map (CommRingCat.ofHom (algebraMap R T)) = Spec.map (CommRingCat.ofHom (algebraMap R Qb)) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2

theorem desc {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFinitePresentation f]
    (p : Spec (CommRingCat.of Qb) ⟶ X) (hp : p ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R Qb))) :
    ∃ (T : Subalgebra R Qb) (p₀ : Spec (CommRingCat.of T) ⟶ X), T.FG ∧ specMapSubalgebraVal T ≫ p₀ = p := by
  let g : pullback (𝟙 (Spec (CommRingCat.of R))) (Spec.map (CommRingCat.ofHom (algebraMap R Qb))) ⟶ pullback f (Spec.map (CommRingCat.ofHom (algebraMap R Qb))) :=
    pullback.lift (pullback.snd _ _ ≫ p) (pullback.snd _ _) (by simp [hp])
  obtain ⟨T, hT, -, g₀, -, hq⟩ :=
    exists_fg_subalgebra_hom_pullback_of_hom_pullback_of_locallyOfFinitePresentation
      (𝟙 (Spec (CommRingCat.of R))) f g (pullback.lift_snd _ _ _) ∅
  have c₁ : pullback.fst (𝟙 (Spec (CommRingCat.of R))) (Spec.map (CommRingCat.ofHom (algebraMap R Qb))) ≫ 𝟙 _ =
      (pullback.snd _ _ ≫ specMapSubalgebraVal T) ≫ Spec.map (CommRingCat.ofHom (algebraMap R T)) := by
    rw [Category.assoc, jT_comp_specMap_algebraMap]; exact pullback.condition
  have c₂ : pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R Qb))) ≫ f = (pullback.snd _ _ ≫ specMapSubalgebraVal T) ≫ Spec.map (CommRingCat.ofHom (algebraMap R T)) := by
    rw [Category.assoc, jT_comp_specMap_algebraMap]; exact pullback.condition
  have key := hq (pullback.lift _ _ c₁) (pullback.lift _ _ c₂) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  let i : Spec (CommRingCat.of Qb) ⟶ pullback (𝟙 (Spec (CommRingCat.of R))) (Spec.map (CommRingCat.ofHom (algebraMap R Qb))) :=
    pullback.lift (Spec.map (CommRingCat.ofHom (algebraMap R Qb))) (𝟙 _) (by simp)
  let i₀ : Spec (CommRingCat.of T) ⟶ pullback (𝟙 (Spec (CommRingCat.of R))) (Spec.map (CommRingCat.ofHom (algebraMap R T))) :=
    pullback.lift (Spec.map (CommRingCat.ofHom (algebraMap R T))) (𝟙 _) (by simp)
  have hi : specMapSubalgebraVal T ≫ i₀ = i ≫ pullback.lift _ _ c₁ := by
    apply pullback.hom_ext
    · simp only [i, i₀, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, jT_comp_specMap_algebraMap]
    · simp only [i, i₀, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, Category.comp_id, Category.id_comp]
  refine ⟨T, i₀ ≫ g₀ ≫ pullback.fst _ _, hT, ?_⟩
  rw [← Category.assoc, hi, Category.assoc, ← Category.assoc _ g₀, key]
  simp only [i, g, Category.assoc, pullback.lift_fst, pullback.lift_snd_assoc, Category.id_comp]

theorem pt {g : ℕ} (A : AV R g) (x : A.Pt Qb) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ s ∈ Gal N, A.act s x = x := by
  haveI := A.ab.smooth
  obtain ⟨T, p₀, hT, h⟩ := desc A.f (AlgPoints.toPoint x).1 (AlgPoints.toPoint x).2
  obtain ⟨N, hN, hTN⟩ := fld R T hT
  refine ⟨N, hN, fun s hs => AlgPoints.toPoint_injective (Subtype.ext ?_)⟩
  have hj : Spec.map (CommRingCat.ofHom (s : Qb →+* Qb)) ≫ specMapSubalgebraVal T = specMapSubalgebraVal T := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2
    exact RingHom.ext fun t => hs ⟨t.1, hTN _ t.2⟩
  change Spec.map (CommRingCat.ofHom (s : Qb →+* Qb)) ≫ (AlgPoints.toPoint x).1 = _
  rw [← h, ← Category.assoc, hj]

end TorsionOpenStabilizers
end AbelianSurfaceModularity
end
end
section
open CategoryTheory Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian MonoidalCategory Polynomial
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Polarisation GoodReductionJacobian.RelativeGroupLaw
noncomputable section
namespace AbelianSurfaceModularity
namespace WeilBoundNumerics
def F {X Y : Scheme.{0}} (φ : X ⟶ Y) : Skeleton Y.Modules →* Skeleton X.Modules :=
  Skeleton.monoidHom (Scheme.Modules.pullback φ)
theorem toSkeleton_pullback_obj {X Y : Scheme.{0}} (φ : X ⟶ Y) (M : Y.Modules) :
    toSkeleton ((Scheme.Modules.pullback φ).obj M) = F φ (toSkeleton M) :=
  (Functor.mapSkeleton_obj_toSkeleton _ _).symm
theorem s_pow {X : Scheme.{0}} (M : X.Modules) (n : ℕ) : toSkeleton (M.tensorPow n) = toSkeleton M ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tensorPow_succ, Skeleton.toSkeleton_tensorObj, ih, pow_succ]
theorem F_comp {X Y Z : Scheme.{0}} (φ : X ⟶ Y) (ψ : Y ⟶ Z) (m : Skeleton Z.Modules) : F (φ ≫ ψ) m = F φ (F ψ m) := by
  rw [← toSkeleton_fromSkeleton_obj m, ← toSkeleton_pullback_obj, ← toSkeleton_pullback_obj, ← toSkeleton_pullback_obj]
  exact toSkeleton_eq_toSkeleton_iff.2 ⟨((pullbackComp φ ψ).app _).symm⟩
theorem F_id {X : Scheme.{0}} (m : Skeleton X.Modules) : F (𝟙 X) m = m := by
  rw [← toSkeleton_fromSkeleton_obj m, ← toSkeleton_pullback_obj]
  exact toSkeleton_eq_toSkeleton_iff.2 ⟨(pullbackId X).app _⟩
variable {K : Type} [Field K] {g : ℕ} (A : AV K g)
theorem inv_val (y : SchemeHomOver A.f A.f) : (A.L.inv A.f y).1 = y.1 ≫ negMor A.f A.L := by
  let := A.L.pointGroup A.f
  have := (MonoidHom.mk' (GoodReductionJacobian.schemeHomOverComp y.1 y.2) (A.L.mul_natural _ _ y.1 y.2)).map_inv
    (idPt A.f)
  exact (congrArg (fun z => (A.L.inv A.f z).1) (Subtype.ext (Category.comp_id _).symm)).trans
    (congrArg Subtype.val this).symm
theorem neg_neg' : negMor A.f A.L ≫ negMor A.f A.L = 𝟙 _ := by
  let := A.L.pointGroup A.f
  exact (inv_val A _).symm.trans (congrArg Subtype.val (inv_inv (idPt A.f)))
theorem hom_neg {β : SchemeHomOver A.f A.f} (h : IsHomE A.L β) : β.1 ≫ negMor A.f A.L = negMor A.f A.L ≫ β.1 := by
  let := A.L.pointGroup A.f
  have := (MonoidHom.mk' (NeronModelInfra.schemeHomOverComp · β) (h A.f)).map_inv (idPt A.f)
  exact (inv_val A _).symm.trans <| (congrArg (fun z => (A.L.inv A.f z).1)
    (Subtype.ext (Category.id_comp _).symm)).trans (congrArg Subtype.val this).symm
theorem hom_mul {a b : SchemeHomOver A.f A.f} (ha : IsHomE A.L a) (hb : IsHomE A.L b) :
    IsHomE A.L (A.L.mul A.f a b) := fun t x y => by
  let := A.L.pointCommGroup A.hc t
  have n : ∀ z : SchemeHomOver t A.f, NeronModelInfra.schemeHomOverComp z (A.L.mul A.f a b) = A.L.mul t
    (NeronModelInfra.schemeHomOverComp z a) (NeronModelInfra.schemeHomOverComp z b) :=
      fun z => A.L.mul_natural _ _ z.1 z.2 a b
  rw [n, n, n, ha, hb]
  exact mul_mul_mul_comm (G := SchemeHomOver t A.f) _ _ _ _
theorem hom_npow {β : SchemeHomOver A.f A.f} (h : IsHomE A.L β) (r : ℕ) : IsHomE A.L (schemeHomOverNpow β r) := by
  induction r with
  | zero => intro T t x y; simp
  | succ r ih => intro T t x y; simp only [schemeHomOverNpow_succ, ← schemeHomOverComp_assoc]; rw [ih, h]
theorem hom_nsmul (a : ℕ) : IsHomE A.L (A.L.nsmul A.f a idPoint) := by
  induction a with
  | zero =>
    intro T t x y
    have n : ∀ z : SchemeHomOver t A.f, NeronModelInfra.schemeHomOverComp z (A.L.nsmul A.f 0 idPoint) = A.L.one t :=
      fun z => A.L.one_natural _ _ z.1 z.2
    rw [n, n, n, A.L.one_mul]
  | succ a ih => exact hom_mul A ih (hom_npow A ih 0)
theorem aeval_eq (β : SchemeHomOver A.f A.f) (r a : ℕ) : A.L.endAeval A.hc β (X ^ r + C (a : ℤ)) =
    A.L.mul A.f (A.L.nsmul A.f a idPoint) (schemeHomOverNpow β r) := by
  let := A.L.pointCommGroup A.hc A.f
  have n : ∀ a : ℕ, schemeHomOverNpow β 0 ^ a = A.L.nsmul A.f a idPoint := fun a => by
    induction a with
    | zero => rfl
    | succ a ih => rw [pow_succ, ih]; rfl
  simp only [endAeval, natDegree_X_pow_add_C, coeff_add, coeff_X_pow, coeff_C, zpow_add, Finset.prod_mul_distrib,
    pow_ite, zpow_zero, zpow_one, zpow_natCast, Finset.prod_ite_eq', Finset.mem_range,
    Nat.lt_succ_self, Nat.succ_pos, if_true, n]
  exact A.hc _ _ _
open scoped CategoryTheory.MonObj in
theorem cube {N : A.X.Modules} (hN : IsInvertible N) (x y : SchemeHomOver A.f A.f) (n) (hn : n = toSkeleton N) :
    F x.1 n * (F x.1 n * (F y.1 n * F (A.L.inv A.f y).1 n)) = F (A.L.mul A.f x y).1 n *
      (F (A.L.mul A.f x (A.L.inv A.f y)).1 n * (F (A.L.one A.f).1 n * F (A.L.one A.f).1 n)) := by
  subst hn
  let := A.L.grpObjOverMk
  have := toSkeleton_eq_toSkeleton_iff.2 (nonempty_pullback_mul_mul_tensor_iso_tensor_pullback_one_of_commRing A.f A.L
    A.hc A.ab N hN (schemeHomOverToOverHom x) (schemeHomOverToOverHom y) (schemeHomOverToOverHom y)⁻¹)
  rw [mul_inv_cancel_right, _root_.mul_inv_cancel] at this
  simp only [Skeleton.toSkeleton_tensorObj, toSkeleton_pullback_obj, ← F_comp, ← overHomToSchemeHomOver_coe,
    overHomToSchemeHomOver_mul, overHomToSchemeHomOver_inv, overHomToSchemeHomOver_one,
    overHomToSchemeHomOver_schemeHomOverToOverHom] at this
  have e : (Over.mk A.f).hom ≫ (A.L.one (𝟙 _)).1 = (A.L.one A.f).1 :=
    congrArg Subtype.val (A.L.one_natural _ _ A.f (Category.comp_id _))
  rwa [e] at this
theorem finiteBySections_tensor_pullback {U N : A.X.Modules} (hU : U.FiniteBySections A.f) (hN : N.FiniteBySections A.f)
    (φ : SchemeHomOver A.f A.f) : (U ⊗ (Scheme.Modules.pullback φ.1).obj N).FiniteBySections A.f :=
  hU.tensor_of_projPresentation_monoidalV2 (φ.2 ▸
    (hN.choose_spec.choose.exists_projPresentation_pullback_sigma_eq_toProj_eq φ.1).choose)
theorem bound [IsAlgClosed K] {N : A.X.Modules} (hN : IsInvertible N) (hf : N.FiniteBySections A.f)
    (hs : F (negMor A.f A.L) (toSkeleton N) = toSkeleton N) {y : SchemeHomOver A.f A.f} (hy : IsHomE A.L y) (a Q : ℕ)
    (hQ : F y.1 (toSkeleton N) = toSkeleton N ^ Q) :
    A.L.endDegree (A.L.mul A.f (A.L.nsmul A.f a idPoint) y) ≤ (2 * a ^ 2 + 2 * Q + 1) ^ g := by
  have := A.sm
  have := A.ab.proper
  obtain ⟨C, -⟩ := A.ab.exists_orderedAffineCover_card_eq K A.f g
  have hγ : IsHomE A.L _ := hom_mul A (hom_nsmul A a) hy
  have hc := cube A hN (A.L.nsmul A.f a idPoint) y _ rfl
  have ha : F (A.L.nsmul A.f a idPoint).1 (toSkeleton N) = toSkeleton N ^ a ^ 2 := by
    rw [← toSkeleton_pullback_obj, ← s_pow]
    exact toSkeleton_eq_toSkeleton_iff.2 (nonempty_pullback_schemeNsmul_iso_tensorPow_sq_of_isSymmetric_monoidalV2 K
      A.f A.L A.hc A.ab N hN ((locIsoOnBase_iff_nonempty_iso_of_field _ _ _).2
        (toSkeleton_eq_toSkeleton_iff.1 ((toSkeleton_pullback_obj _ _).trans hs))) a)
  rw [ha, inv_val, F_comp, hs, hQ] at hc
  generalize A.L.mul A.f (A.L.nsmul A.f a idPoint) (A.L.inv A.f y) = δ at hc
  generalize A.L.mul A.f (A.L.nsmul A.f a idPoint) y = γ at hc hγ
  by_cases hk : IsFinite (A.L.endKerStr γ)
  swap
  · simp [endDegree_of_not_isFinite _ _ hk]
  have := A.L.isFinite_of_isFinite_endKerStr K A.f γ hγ
  have := chi_mono A C (hN.pullback γ.1) (((hN.tensor_monoidalV2 (hN.pullback _)).tensor_monoidalV2
    (hN.pullback _)).tensor_monoidalV2 (hN.pullback _)) (γ.2 ▸ hf.pullback_of_isFinite γ.1 :)
    (finiteBySections_tensor_pullback A (finiteBySections_tensor_pullback A (finiteBySections_tensor_pullback A hf hf δ) hf (A.L.one A.f)) hf (A.L.one A.f))
  rw [chi_pull A C hN hγ, chi_eq A C (M := _ ⊗ _) (N := N.tensorPow (2 * a ^ 2 + 2 * Q + 1)), chi_pow A C hN,
    mul_comm] at this
  · exact_mod_cast le_of_mul_le_mul_left this (chi_pos A C hN hf)
  simp only [Skeleton.toSkeleton_tensorObj, toSkeleton_pullback_obj, s_pow, _root_.mul_assoc]
  rw [mul_left_comm, ← hc]
  simp only [two_mul, pow_add, pow_one]
  ac_rfl
end WeilBoundNumerics
open WeilBoundNumerics in
theorem weilBoundAbelianVariety_holds : T.WeilBoundAbelianVariety := by
  intro K _ _ g A β q P hq hβ hm hd hD h
  have := A.sm
  obtain ⟨C₀, -⟩ := A.ab.exists_orderedAffineCover_card_eq K A.f g
  have hf : A.M.FiniteBySections A.f := let ⟨n, p, _⟩ := A.amp; ⟨n, p, inferInstance⟩
  have h := toSkeleton_eq_toSkeleton_iff.2 h
  have h0 : P.coeff 0 = q ^ g := by
    have := chi_eq A C₀ h
    rw [chi_pull A C₀ A.inv hβ, chi_pow A C₀ A.inv, mul_comm, hD.2] at this
    exact mul_left_cancel₀ (chi_pos A C₀ A.inv hf).ne' this
  rw [toSkeleton_pullback_obj, s_pow] at h
  refine ⟨num q g hq P hm hd h0 fun k hk => ?_, h0⟩
  have t1 : 1 ≤ q ^ k := Nat.one_le_pow _ _ (by omega)
  obtain ⟨a, a1, a2, a3⟩ : ∃ a : ℕ, 2 * q ^ k ≤ a ∧ a ≤ 3 * q ^ k ∧ (a : K) ≠ 0 := by
    by_cases h : ((2 * q ^ k : ℕ) : K) = 0
    · exact ⟨2 * q ^ k + 1, by omega, by omega, by rw [Nat.cast_succ, h]; simp⟩
    · exact ⟨_, le_rfl, by omega, h⟩
  have k0 : 2 * k ≠ 0 := by omega
  refine ⟨a, a1, a2, ?_⟩
  rw [← hD.1 _ (monic_X_pow_add_C _ k0) (by simpa [coeff_X_pow, k0.symm] using a3), aeval_eq, Nat.abs_cast]
  let N := A.M ⊗ (Scheme.Modules.pullback (negMor A.f A.L)).obj A.M
  have hN : toSkeleton N = toSkeleton A.M * F (negMor A.f A.L) (toSkeleton A.M) := by
    rw [Skeleton.toSkeleton_tensorObj, toSkeleton_pullback_obj]
  have h1 : F β.1 (toSkeleton N) = toSkeleton N ^ q := by
    rw [hN, map_mul, ← F_comp, hom_neg A hβ, F_comp, h, map_pow, mul_pow]
  have h2 : ∀ r, F (schemeHomOverNpow β r).1 (toSkeleton N) = toSkeleton N ^ q ^ r := fun r => by
    induction r with
    | zero => exact (F_id _).trans (pow_one _).symm
    | succ r ih => exact (F_comp _ _ _).trans (by rw [h1, map_pow, ih, ← pow_mul, pow_succ])
  have := bound A (N := N) (A.inv.tensor_monoidalV2 (A.inv.pullback _)) (finiteBySections_tensor_pullback A hf hf (A.L.inv A.f (idPt A.f)))
    (by rw [hN, map_mul, ← F_comp, neg_neg', F_id, mul_comm]) (hom_npow A hβ (2 * k)) a _ (h2 _)
  exact_mod_cast this.trans (Nat.pow_le_pow_left (by rw [pow_mul']; nlinarith) g)
end AbelianSurfaceModularity
end
end
