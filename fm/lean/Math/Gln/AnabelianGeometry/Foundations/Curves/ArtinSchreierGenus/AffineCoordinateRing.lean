import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierGenus.FunctionField
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierCurve.Irreducible
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierCurve.NoRationalRoot

noncomputable section

namespace PadicSections
namespace G

open Polynomial PadicSections.B

variable {K Y : Type} [Field K] [Field Y] [Algebra K Y]

def RatFuncEmbeddingOfTranscendental (z : Y) (hz : Transcendental K z) : RatFunc K →ₐ[K] Y :=
  RatFunc.liftAlgHom (Polynomial.aeval z) (by
    intro q hq
    simp only [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero] at hq ⊢
    exact fun h0 => hq (by
      by_contra hne
      exact hz ⟨q, hne, h0⟩))

theorem ratFuncEmbeddingOfTranscendental_poly (z : Y) (hz : Transcendental K z) (g : K[X]) :
    RatFuncEmbeddingOfTranscendental z hz (algebraMap K[X] (RatFunc K) g) = aeval z g := by
  unfold RatFuncEmbeddingOfTranscendental
  rw [← div_one (algebraMap _ (RatFunc K) g), ← map_one (algebraMap K[X] (RatFunc K)),
    RatFunc.liftAlgHom_apply_div]
  simp

@[instance_reducible] def RatFuncAlgebraOfTranscendental (z : Y) (hz : Transcendental K z) : Algebra (RatFunc K) Y :=
  (RatFuncEmbeddingOfTranscendental z hz).toRingHom.toAlgebra

@[instance_reducible] def PolynomialAlgebraOfTranscendental (z : Y) (hz : Transcendental K z) : Algebra K[X] Y :=
  ((RatFuncEmbeddingOfTranscendental z hz).toRingHom.comp (algebraMap K[X] (RatFunc K))).toAlgebra

section
variable (z : Y) (hz : Transcendental K z)

theorem artinSchreierIntegralClosure_tower1 :
    letI := RatFuncAlgebraOfTranscendental z hz
    IsScalarTower K (RatFunc K) Y := by
  letI := RatFuncAlgebraOfTranscendental z hz
  exact IsScalarTower.of_algebraMap_eq fun c => ((RatFuncEmbeddingOfTranscendental z hz).commutes c).symm

theorem artinSchreierIntegralClosure_tower2 :
    letI := RatFuncAlgebraOfTranscendental z hz
    letI := PolynomialAlgebraOfTranscendental z hz
    IsScalarTower K[X] (RatFunc K) Y := by
  letI := RatFuncAlgebraOfTranscendental z hz
  letI := PolynomialAlgebraOfTranscendental z hz
  exact IsScalarTower.of_algebraMap_eq fun c => rfl

theorem artinSchreierIntegralClosure_pmap (g : K[X]) :
    letI := PolynomialAlgebraOfTranscendental z hz
    algebraMap K[X] Y g = aeval z g :=
  ratFuncEmbeddingOfTranscendental_poly z hz g

end

section
variable {p : ℕ} (f : K[X]) (z y : Y) (hz : Transcendental K z)

theorem aeval_artinSchreierPoly_root (hy : y ^ p - y = aeval z f) :
    letI := RatFuncAlgebraOfTranscendental z hz
    aeval y (X ^ p - X - C (algebraMap K[X] (RatFunc K) f)) = 0 := by
  letI := RatFuncAlgebraOfTranscendental z hz
  simp only [map_sub, map_pow, aeval_X, aeval_C]
  rw [show algebraMap (RatFunc K) Y (algebraMap K[X] (RatFunc K) f) = aeval z f from
    ratFuncEmbeddingOfTranscendental_poly z hz f, hy, sub_self]

theorem minpoly_artinSchreier_root [CharP K p] (hp : p.Prime) (hd : 0 < f.natDegree)
    (hpd : ¬ p ∣ f.natDegree) (hy : y ^ p - y = aeval z f) :
    letI := RatFuncAlgebraOfTranscendental z hz
    minpoly (RatFunc K) y = X ^ p - X - C (algebraMap K[X] (RatFunc K) f) := by
  letI := RatFuncAlgebraOfTranscendental z hz
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP (RatFunc K) p := charP_of_injective_algebraMap (algebraMap K (RatFunc K)).injective p
  have hirr := irreducible_X_pow_char_sub_X_sub_C (L := RatFunc K) p (algebraMap K[X] (RatFunc K) f)
    (fun c => pow_sub_self_ne_polynomial_of_not_dvd p hp.two_le f hd hpd c)
  exact (minpoly.eq_of_irreducible_of_monic hirr (aeval_artinSchreierPoly_root f z y hz hy)
    (monic_X_pow_sub_X_sub_C p hp.two_le _)).symm

theorem adjoin_eq_top_over_ratFunc (hgen : ∀ a : Y, a ∈ IntermediateField.adjoin K ({z, y} : Set Y)) :
    letI := RatFuncAlgebraOfTranscendental z hz
    IntermediateField.adjoin (RatFunc K) ({y} : Set Y) = ⊤ := by
  letI := RatFuncAlgebraOfTranscendental z hz
  haveI := artinSchreierIntegralClosure_tower1 z hz
  rw [eq_top_iff]
  intro a _
  have h : IntermediateField.adjoin K ({z, y} : Set Y) ≤
      (IntermediateField.adjoin (RatFunc K) ({y} : Set Y)).restrictScalars K := by
    rw [IntermediateField.adjoin_le_iff]
    intro b hb
    rcases hb with rfl | rfl
    · have : b = algebraMap (RatFunc K) Y RatFunc.X := by
        show b = RatFuncEmbeddingOfTranscendental b hz RatFunc.X
        rw [← RatFunc.algebraMap_X, ratFuncEmbeddingOfTranscendental_poly, aeval_X]
      rw [this]
      exact (IntermediateField.mem_restrictScalars K).2
        ((IntermediateField.adjoin (RatFunc K) ({y} : Set Y)).algebraMap_mem RatFunc.X)
    · exact (IntermediateField.mem_restrictScalars K).2 (IntermediateField.mem_adjoin_simple_self _ _)
  exact (IntermediateField.mem_restrictScalars K).1 (h (hgen a))

end

section
variable {p : ℕ} (f : K[X]) (z y : Y) (hz : Transcendental K z)

theorem artinSchreier_root_integrality (hy : y ^ p - y = aeval z f) (hp : 2 ≤ p) :
    letI := PolynomialAlgebraOfTranscendental z hz
    IsIntegral K[X] y := by
  letI := PolynomialAlgebraOfTranscendental z hz
  have hm : (X ^ p - X - C f : K[X][X]).Monic := by
    rw [sub_sub]
    apply Polynomial.monic_X_pow_sub
    calc degree (X + C f : K[X][X]) ≤ 1 := by compute_degree
      _ < p := by exact_mod_cast (show 1 < p by omega)
  refine ⟨X ^ p - X - C f, hm, ?_⟩
  rw [← aeval_def]
  simp only [map_sub, map_pow, aeval_X, aeval_C]
  rw [artinSchreierIntegralClosure_pmap z hz f, hy, sub_self]

theorem artinSchreierIntegralClosure_adj (x : Y) :
    letI := PolynomialAlgebraOfTranscendental z hz
    x ∈ Algebra.adjoin K[X] ({y} : Set Y) → x ∈ Algebra.adjoin K ({z, y} : Set Y) := by
  letI := PolynomialAlgebraOfTranscendental z hz
  intro hx
  induction hx using Algebra.adjoin_induction with
  | mem a ha =>
    rw [Set.mem_singleton_iff] at ha
    subst ha
    exact Algebra.subset_adjoin (by simp)
  | algebraMap g =>
    rw [artinSchreierIntegralClosure_pmap z hz g]
    exact Algebra.adjoin_mono (by simp) (Polynomial.aeval_mem_adjoin_singleton K z)
  | add a b _ _ ha hb => exact Subalgebra.add_mem _ ha hb
  | mul a b _ _ ha hb => exact Subalgebra.mul_mem _ ha hb

end

section
variable {p : ℕ} (f : K[X]) (z y : Y) (hz : Transcendental K z)

theorem derivative_X_pow_char_sub_X_sub_C [CharP K p] (a : RatFunc K) :
    derivative (X ^ p - X - C a : (RatFunc K)[X]) = -1 := by
  haveI : CharP (RatFunc K) p := charP_of_injective_algebraMap (algebraMap K (RatFunc K)).injective p
  simp [derivative_X_pow]

theorem artinSchreierIntegralClosure_disc [CharP K p] (hp : p.Prime) (hd : 0 < f.natDegree)
    (hpd : ¬ p ∣ f.natDegree) (hy : y ^ p - y = aeval z f)
    (hgen : ∀ a : Y, a ∈ IntermediateField.adjoin K ({z, y} : Set Y)) (x : Y) :
    letI := PolynomialAlgebraOfTranscendental z hz
    IsIntegral K[X] x → x ∈ Algebra.adjoin K ({z, y} : Set Y) := by
  letI := RatFuncAlgebraOfTranscendental z hz
  letI := PolynomialAlgebraOfTranscendental z hz
  haveI := artinSchreierIntegralClosure_tower2 z hz
  intro hx
  have hmin := minpoly_artinSchreier_root f z y hz hp hd hpd hy
  have hint0 : IsIntegral (RatFunc K) y := by
    refine ⟨X ^ p - X - C (algebraMap K[X] (RatFunc K) f), monic_X_pow_sub_X_sub_C p hp.two_le _, ?_⟩
    rw [← aeval_def]; exact aeval_artinSchreierPoly_root f z y hz hy
  have htop := adjoin_eq_top_over_ratFunc z y hz hgen
  let e : IntermediateField.adjoin (RatFunc K) ({y} : Set Y) ≃ₐ[RatFunc K] Y :=
    (IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv
  let pb := (IntermediateField.adjoin.powerBasis hint0).map e
  have hpg : pb.gen = y := rfl
  haveI : Module.Finite (RatFunc K) Y := pb.finite
  have hsep : IsSeparable (RatFunc K) y := by
    rw [IsSeparable, hmin, Polynomial.separable_def, derivative_X_pow_char_sub_X_sub_C]
    exact isCoprime_one_right.neg_right
  haveI : Algebra.IsSeparable (RatFunc K) (IntermediateField.adjoin (RatFunc K) ({y} : Set Y)) :=
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable _ _).2 hsep
  haveI : Algebra.IsSeparable (RatFunc K) Y := Algebra.IsSeparable.of_algHom _ _ e.symm.toAlgHom
  have hkey := Algebra.discr_mul_isIntegral_mem_adjoin (R := K[X]) (K := RatFunc K) (B := pb)
    (artinSchreier_root_integrality f z y hz hy hp.two_le) hx
  rw [Algebra.discr_powerBasis_eq_norm, hpg, hmin, derivative_X_pow_char_sub_X_sub_C,
    show (aeval y (-1 : (RatFunc K)[X])) = algebraMap (RatFunc K) Y (-1) by simp,
    Algebra.norm_algebraMap] at hkey
  apply artinSchreierIntegralClosure_adj z y hz x
  rcases neg_one_pow_eq_or (RatFunc K) (Module.finrank (RatFunc K) Y * (Module.finrank (RatFunc K) Y - 1) / 2) with h1 | h1 <;>
  rcases neg_one_pow_eq_or (RatFunc K) (Module.finrank (RatFunc K) Y) with h2 | h2 <;>
  rw [h1, h2] at hkey <;> simp at hkey <;> first | exact hkey | simpa using Subalgebra.neg_mem _ hkey


include hz in
theorem mem_adjoin_of_regular_off_infinity [CharP K p] (hp : p.Prime) (hd : 0 < f.natDegree)
    (hpd : ¬ p ∣ f.natDegree) (hy : y ^ p - y = aeval z f)
    (hgen : ∀ a : Y, a ∈ IntermediateField.adjoin K ({z, y} : Set Y)) (P : HPlace K Y)
    (hzP : z ∉ P.1) (x : Y) (hx : ∀ V : HPlace K Y, V ≠ P → x ∈ V.1) :
    x ∈ Algebra.adjoin K ({z, y} : Set Y) := by
  letI := PolynomialAlgebraOfTranscendental z hz
  by_contra hxA
  have hxI : x ∉ (integralClosure K[X] Y).toSubring := fun h =>
    hxA (artinSchreierIntegralClosure_disc f z y hz hp hd hpd hy hgen x h)
  obtain ⟨V, hle, hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hxI
  have hmem : ∀ g : K[X], aeval z g ∈ V := fun g => by
    rw [← artinSchreierIntegralClosure_pmap z hz g]
    exact hle (isIntegral_algebraMap (R := K[X]) (A := Y) (x := g))
  have hc : ∀ c : K, algebraMap K Y c ∈ V := fun c => by
    simpa using hmem (C c)
  have hzV : z ∈ V := by simpa using hmem X
  have hne : V ≠ ⊤ := by
    rintro rfl; exact hxV (ValuationSubring.mem_top x)
  let W : HPlace K Y := ⟨V, hc, hne⟩
  have hWP : W ≠ P := by
    intro h; apply hzP; rw [← h]; exact hzV
  exact hxV (hx W hWP)

end

end G
end PadicSections
