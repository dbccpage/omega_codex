import Gln.ArtinConjecture.AllFieldsProofs.Analysis.ThetaAnalyticContinuation.WeakSumZetaValues
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ThetaMeasures.MeasureCoefficientBound.WeakSum
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology ArtinAllFields.Cx.Lc
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers)
open Vec.CoefficientExtension₂
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {F : Model 𝔈 K}
  {G Λ : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E}
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]
  [HasQuad K] [Algebra (NormalClosureIntegers K)[X] Λ] [IsScalarTower (Z2 p) (NormalClosureIntegers K)[X] Λ] [IsAddTorsionFree Λ]
  {B : Type} [Ring B] [Algebra (NormalClosureIntegers K)[X] B] {P : Par N} {ρ : GL (Fin N) K → B} {Z : (G → Pole p (F.Idx N) → B) →ₗ[(NormalClosureIntegers K)[X]] Λ}
set_option linter.unusedSectionVars false

open IsLocalRing
open ArtinSoluble.L.Fam.LaurentCoefficients (cf)
open scoped ArtinAllFields.EF.Op.Weak

open Classical in
theorem Z_single (i : ArtinSoluble.L.Fam.LaurentCoefficients.Idx G) (y₀ : E.𝔸 (Z2 p)) (α : Pole p (F.Idx N)) (v : B) (k : ℕ) :
    ∃ U₀ : OpenSubgroup G, ∀ U ≤ U₀, ∀ [Fintype (G ⧸ U.toSubgroup)],
      (p : Λ) ^ k ∣ Z (fun c β => if β = α then integersToAlgebraHom K B (cf (Z2 p) E i ((E.univ (Z2 p) c : E.𝔸 (Z2 p)) * y₀)) * v else 0) -
        ∑ q : G ⧸ U.toSubgroup, algebraMap (Z2 p) Λ (cf (Z2 p) E i (algebraMap _ _ (Iwasawa.of (Z2 p) q.out) * y₀)) *
          Z (PoleMeasureCoefficients.ind (F := F) (K := K) U q.out α v) := by
  obtain ⟨e₀, he₀⟩ := z2_dvd (p := p) k
  obtain ⟨U₀, hU₀⟩ := (isCts_laurentCoeff E (Z2 p) i e₀).2 y₀
  refine ⟨U₀, fun U hU _ => ?_⟩
  set a : G ⧸ U.toSubgroup → Z2 p := fun q => cf (Z2 p) E i (algebraMap _ _ (Iwasawa.of (Z2 p) q.out) * y₀) with ha
  have hs : ∑ q : G ⧸ U.toSubgroup, algebraMap (Z2 p) Λ (a q) * Z (PoleMeasureCoefficients.ind (F := F) (K := K) U q.out α v) =
      Z (∑ q : G ⧸ U.toSubgroup, fun c β => integersToAlgebraHom K B (a q) * PoleMeasureCoefficients.ind (F := F) (K := K) U q.out α v c β) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun q _ => (zetaFunctional_const_mul Z (a q) _).symm
  rw [hs, ← map_sub]
  refine Z_dvd Z fun c β => ?_
  rw [Pi.sub_apply, Pi.sub_apply, Finset.sum_apply, Finset.sum_apply]
  have key : ∀ q : G ⧸ U.toSubgroup, q.out⁻¹ * c ∈ U ↔ q = (c : G ⧸ U.toSubgroup) := fun q =>
    ((QuotientGroup.eq (s := U.toSubgroup)).symm).trans (by rw [QuotientGroup.out_eq'])
  by_cases hβ : β = α
  swap
  · simp [hβ, PoleMeasureCoefficients.ind]
  subst hβ
  have hsum : ∑ q : G ⧸ U.toSubgroup, integersToAlgebraHom K B (a q) * PoleMeasureCoefficients.ind (F := F) (K := K) U q.out β v c β =
      integersToAlgebraHom K B (a (c : G ⧸ U.toSubgroup)) * v := by
    rw [Finset.sum_eq_single (c : G ⧸ U.toSubgroup)]
    · simp only [PoleMeasureCoefficients.ind, LinearMap.coe_mk, AddHom.coe_mk, and_true]
      rw [if_pos ((key _).2 rfl)]
    · intro q _ hq
      simp only [PoleMeasureCoefficients.ind, LinearMap.coe_mk, AddHom.coe_mk, and_true]
      rw [if_neg fun h => hq ((key q).1 h), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum, if_pos rfl]
  set c' : G := (c : G ⧸ U.toSubgroup).out
  have hmem : Iwasawa.of (Z2 p) c - Iwasawa.of (Z2 p) c' ∈ Iwasawa.augIdeal (Z2 p) (U₀ : Set G) := by
    have e : Iwasawa.of (Z2 p) c - Iwasawa.of (Z2 p) c' = Iwasawa.of (Z2 p) c' * (Iwasawa.of (Z2 p) (c'⁻¹ * c) - 1) := by
      rw [mul_sub, ← map_mul, mul_inv_cancel_left, mul_one]
    rw [e]
    exact Ideal.mul_mem_left _ _ (Iwasawa.of_sub_one_mem_augIdeal (hU ((key _).2 rfl)))
  obtain ⟨b, hb⟩ := he₀ _ (hU₀ _ hmem)
  have e : cf (Z2 p) E i ((E.univ (Z2 p) c : E.𝔸 (Z2 p)) * y₀) - a (c : G ⧸ U.toSubgroup) = (p : Z2 p) ^ k * b := by
    rw [← hb, map_sub, sub_mul, map_sub, Edge.coe_univ]
  refine ⟨integersToAlgebraHom K B b * v, ?_⟩
  rw [← sub_mul, ← map_sub, e, map_mul, map_pow, map_natCast, mul_assoc]

omit [HasQuad K] [Algebra (NormalClosureIntegers K)[X] Λ] [IsScalarTower (Z2 p) (NormalClosureIntegers K)[X] Λ] [IsAddTorsionFree Λ] in
variable (F S) in
theorem tail_small (s : Bool) (i : ArtinSoluble.L.Fam.LaurentCoefficients.Idx G) (k : ℕ) (U : Set (GL (Fin N) K)) :
    ∀ᶠ β in cofinite, ∀ c : G,
      (p : Z2 p) ^ k ∣ cf (Z2 p) E i ((E.univ (Z2 p) c : E.𝔸 (Z2 p)) * EF.Op.meas F s S (Z2 p) β U) := by
  obtain ⟨e₀, he₀⟩ := z2_dvd (p := p) k
  obtain ⟨e, j, hej⟩ := laurentCoeff_mem_maximalIdeal_pow_near_zero E (Z2 p) i e₀
  obtain ⟨c', hnull⟩ := (EF.Op.isMeas F s N S (Z2 p)).null U
  have ht := ArtinAllFields.EF.Op.Weak.of_null hnull
  filter_upwards [ht (ArtinAllFields.EF.Op.Weak.hasBasis_zero.mem_of_mem (i := (e, j)) trivial)] with β hβ c
  refine he₀ _ (hej _ ?_)
  have := (ArtinAllFields.EF.Op.Weak.weakNeighbourhood (E.I (Z2 p)) (E.T (Z2 p)) e j).smul_mem (Iwasawa.of (Z2 p) c) hβ
  rwa [Algebra.smul_def, ← Edge.coe_univ] at this

omit [HasQuad K] [Algebra (NormalClosureIntegers K)[X] Λ] [IsScalarTower (Z2 p) (NormalClosureIntegers K)[X] Λ] [IsAddTorsionFree Λ] in
variable (F S) in
theorem meas_small (s : Bool) (e j : ℕ) (U : Set (GL (Fin N) K)) :
    ∀ᶠ β in cofinite, EF.Op.meas F s S Λ β U ∈ ArtinAllFields.EF.Op.Weak.weakNeighbourhood (E.I Λ) (E.T Λ) e j := by
  obtain ⟨c', hnull⟩ := (EF.Op.isMeas F s N S Λ).null U
  exact ArtinAllFields.EF.Op.Weak.of_null hnull (ArtinAllFields.EF.Op.Weak.hasBasis_zero.mem_of_mem (i := (e, j)) trivial)

end ThetaMeasures.MeasureCoefficientBound.WeakSum
