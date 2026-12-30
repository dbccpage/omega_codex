import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltChordComparison.CoefficientSums
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

section MD
variable {l r : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {D : PolarGapData r (IntegerSubring₃ k)} {B K' K : Type} [NormedField B] [NormedCommRing K']
  [NormedCommRing K] (C' : PolarGapLaurentChart D B K') (C : PolarGapLaurentChart D ℂ_[l] K)

theorem boundedLaurentRing_ext_coeff {S₀ K₀ : Type} [NormedCommRing S₀] [NormedCommRing K₀] (L : Lr r S₀ K₀) {x y : K₀}
    (h : ∀ j i, L.co x j i = L.co y j i) : x = y := by
  have h0 : ‖x - y‖ ≤ 0 := (L.nr _ 0 le_rfl).2 fun j i => by rw [map_sub, Pi.sub_apply, Pi.sub_apply, h, sub_self, norm_zero]
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

def HasIntegralCoefficients (x : K) : Prop := ∀ j n, C.co x j n ∈ IntegerSubring₃ k

theorem coeff_tiltSeries {x : K} (hx : HasIntegralCoefficients C x) (j : Fin (r + 1)) (n : ℤ) :
    C'.co (TiltSeries C' C x) j n = C'.ι (ToIntegerSubring (C.co x j n)) := by
  unfold TiltSeries
  have hr : ∃ y, C'.co y = fun j n => C'.ι (ToIntegerSubring (C.co x j n)) := by
    refine (C'.rg _).2 ⟨⟨1, fun j n => ?_⟩, fun j => ?_⟩
    · refine (C'.io _).trans ?_
      rw [toIntegerSubring_of_mem (hx j n)]
      exact norm_le_one_of_mem_integerSubring (hx j n)
    · have ht := ((C.rg (C.co x)).1 ⟨x, rfl⟩).2 j
      have ht2 : Tendsto (fun n => (⟨C.co x j n, hx j n⟩ : IntegerSubring₃ k)) atBot (nhds 0) := by
        rw [tendsto_subtype_rng]; exact ht
      have ht3 := ((continuous_cover_coeffMap C').tendsto 0).comp ht2
      rw [map_zero] at ht3
      refine ht3.congr fun n => ?_
      simp only [Function.comp]
      rw [toIntegerSubring_of_mem (hx j n)]
  rw [laurent_coeff_of C'.toLr _ hr]

theorem hasIntegralCoefficients_mul {x y : K} (hx : HasIntegralCoefficients C x) (hy : HasIntegralCoefficients C y) : HasIntegralCoefficients C (x * y) :=
  fun j n => (isClosed_integerSubring k).mem_of_tendsto (C.mu x y j n)
    (Eventually.of_forall fun t => Subring.sum_mem _ fun i _ => Subring.mul_mem _ (hx j i) (hy j (n - i)))

theorem tiltSeries_mul {x y : K} (hx : HasIntegralCoefficients C x) (hy : HasIntegralCoefficients C y) :
    TiltSeries C' C (x * y) = TiltSeries C' C x * TiltSeries C' C y := by
  apply boundedLaurentRing_ext_coeff C'.toLr
  intro j n
  have h1 := (hasSum_coeffMap_toIntegerSubring C' (fun i => Subring.mul_mem _ (hx j i) (hy j (n - i))) (C.mu x y j n)).2
  have h2 := C'.mu (TiltSeries C' C x) (TiltSeries C' C y) j n
  rw [coeff_tiltSeries C' C (hasIntegralCoefficients_mul C hx hy)]
  refine h1.unique ?_
  convert h2 using 2 with i
  rw [coeff_tiltSeries C' C hx, coeff_tiltSeries C' C hy, ← map_mul, toIntegerSubring_of_mem (hx j i), toIntegerSubring_of_mem (hy j (n - i)),
    toIntegerSubring_of_mem (Subring.mul_mem _ (hx j i) (hy j (n - i)))]
  rfl

theorem hasIntegralCoefficients_add {x y : K} (hx : HasIntegralCoefficients C x) (hy : HasIntegralCoefficients C y) : HasIntegralCoefficients C (x + y) :=
  fun j n => by rw [map_add, Pi.add_apply, Pi.add_apply]; exact Subring.add_mem _ (hx j n) (hy j n)

theorem hasIntegralCoefficients_sub {x y : K} (hx : HasIntegralCoefficients C x) (hy : HasIntegralCoefficients C y) : HasIntegralCoefficients C (x - y) :=
  fun j n => by rw [map_sub, Pi.sub_apply, Pi.sub_apply]; exact Subring.sub_mem _ (hx j n) (hy j n)

theorem tiltSeries_sub {x y : K} (hx : HasIntegralCoefficients C x) (hy : HasIntegralCoefficients C y) :
    TiltSeries C' C (x - y) = TiltSeries C' C x - TiltSeries C' C y := by
  apply boundedLaurentRing_ext_coeff C'.toLr
  intro j n
  rw [map_sub, Pi.sub_apply, Pi.sub_apply, coeff_tiltSeries C' C (hasIntegralCoefficients_sub C hx hy), coeff_tiltSeries C' C hx, coeff_tiltSeries C' C hy,
    ← map_sub, toIntegerSubring_of_mem (hx j n), toIntegerSubring_of_mem (hy j n), toIntegerSubring_of_mem (hasIntegralCoefficients_sub C hx hy j n)]
  congr 1
  apply Subtype.ext
  simp [map_sub]

theorem hasIntegralCoefficients_const {s : ℂ_[l]} (hs : s ∈ IntegerSubring₃ k) : HasIntegralCoefficients C (C.c s) :=
  fun j n => by rw [C.cs]; split_ifs; exact hs; exact Subring.zero_mem _

theorem tiltSeries_const {s : ℂ_[l]} (hs : s ∈ IntegerSubring₃ k) : TiltSeries C' C (C.c s) = C'.c (C'.ι ⟨s, hs⟩) := by
  apply boundedLaurentRing_ext_coeff C'.toLr
  intro j n
  rw [coeff_tiltSeries C' C (hasIntegralCoefficients_const C hs), C.cs, C'.cs]
  split_ifs
  · rw [toIntegerSubring_of_mem hs]
  · rw [toIntegerSubring_of_mem (Subring.zero_mem _)]; exact map_zero _
end MD

end PadicSections.G.LocalCurveModels
