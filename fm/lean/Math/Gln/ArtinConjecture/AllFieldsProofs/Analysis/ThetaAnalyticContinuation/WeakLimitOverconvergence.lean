import Gln.ArtinConjecture.AllFields.EveryField.Analysis.LinearForm.Zeros
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Measure.Rules
import Gln.ArtinConjecture.AllFields.EveryField.Operators.LocalMeasure.WeakTopology
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ThetaMeasures.MeasureCoefficientBound.cover
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open _root_.ArtinAllFields.EF.Op (HasAdicSumModPowers)

theorem over_mul_of_weakSum {R ι : Type} [CommRing R] [IsNoetherianRing R] {I : Ideal R} {T : R} [Bdry.Regular I T]
    {u : ι → Bdry I T} {x : Bdry I T} (h : HasAdicSumModPowers u x) (l : Bdry I T) {r : ℕ} (k : ∀ i, Bdry.Over r r (l * u i)) :
    Bdry.Over r r (l * x) := by
  refine Bdry.Over.of_approx fun e => ?_
  obtain ⟨b, m, hb⟩ := Bdry.approx l e
  obtain ⟨s, a, hs⟩ := (h e m).exists
  refine ⟨∑ i ∈ s, l * u i + algebraMap R _ (b * a), ?_, ?_⟩
  · exact (Finset.sum_induction _ (Bdry.Over r r) (fun _ _ => Bdry.Over.add) Bdry.over_zero fun i _ => k i).add
      (Bdry.over_algebraMap _)
  · have key : l * x - (∑ i ∈ s, l * u i + algebraMap R _ (b * a)) = l * (x - ∑ i ∈ s, u i - algebraMap R _ (T ^ m * a)) +
        (l - algebraMap R _ b * Bdry.inv I T ^ m) * algebraMap R _ (T ^ m * a) := by
      rw [← Finset.mul_sum]
      simp only [map_mul, map_pow]
      linear_combination (algebraMap R (Bdry I T) b * algebraMap R _ a) * Bdry.pow_mul_inv_pow (I := I) (T := T) m
    rw [key]
    exact add_mem (Ideal.mul_mem_left _ _ hs) (Ideal.mul_mem_right _ _ hb)

section
variable {p : ℕ} {G Λ : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [CommRing Λ]
  [IsAddTorsionFree Λ]

theorem dvd_of_coeff [Fact p.Prime] {e : ℕ} {y : Iwasawa Λ G}
    (h : ∀ (U : OpenSubgroup G) (q : G ⧸ U.toSubgroup), (p : Λ) ^ e ∣ (Iwasawa.proj U y).coeff q) :
    (p : Iwasawa Λ G) ^ e ∣ y := by
  have fin (W : OpenSubgroup G) : Finite (G ⧸ W.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ W.isOpen
  choose w hw using h
  have cancel {a b : Λ} (k : (p : Λ) ^ e * a = (p : Λ) ^ e * b) : a = b := by
    have hp : p ^ e ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
    refine nsmul_right_injective hp ?_
    simpa only [nsmul_eq_mul, Nat.cast_pow] using k
  let x (W : OpenSubgroup G) : Iwasawa.Level Λ W := MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm (w W))
  have hx (W : OpenSubgroup G) : (p : Λ) ^ e • x W = Iwasawa.proj W y := by
    apply MonoidAlgebra.ext
    ext q
    simp [x, hw W q]
  have comp : ∀ (U V : OpenSubgroup G) (h : U ≤ V), Iwasawa.transition Λ h (x U) = x V := by
    intro U V hUV
    apply MonoidAlgebra.ext
    ext q
    apply cancel
    have e1 := congrArg (fun z => z.coeff q) (congrArg (Iwasawa.transition Λ hUV) (hx U))
    simp only [map_smul, Iwasawa.transition_proj, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul] at e1
    rw [e1, ← hx V]
    simp
  refine ⟨Iwasawa.mk x comp, Iwasawa.ext fun U => ?_⟩
  rw [map_mul, Iwasawa.proj_mk, ← hx U, map_pow, map_natCast, Algebra.smul_def, map_pow, map_natCast]

end

section
variable {p N : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N]
  {G Λ : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [CommRing Λ]
  [IsAddTorsionFree Λ] [Algebra (NormalClosureIntegers K)[X] Λ]

theorem isCoef_of_coeff {P : Par N} {φ : GL (Fin N) K → Iwasawa Λ G}
    (h : ∀ (U : OpenSubgroup G) (g : G), P.IsCoef fun x => (Iwasawa.proj U (φ x)).coeff (g : G ⧸ U.toSubgroup)) :
    P.IsCoef φ := by
  intro d e k
  refine dvd_of_coeff fun U q => ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  convert h U g d e k using 1
  simp only [Finsupp.sum, map_sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← algebraMap_smul Λ (d x) (φ x), map_smul, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, algebraMap_smul]
end

end ThetaMeasures.MeasureCoefficientBound.cover
