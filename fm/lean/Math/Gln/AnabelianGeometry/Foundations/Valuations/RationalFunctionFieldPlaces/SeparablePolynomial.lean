import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.SpecializedRoots

noncomputable section

namespace PadicSections
namespace G
namespace SeparableGeneratorBezout

open Polynomial HE LineArithmeticStep ConstantResidueUnique PolynomialResidueEval

variable (p : ℕ) [Fact p.Prime]

structure SeparablePolynomialData where
  F : Polynomial (Polynomial (ZMod p))
  R : Multiset (RatFuncZModClosure p)
  A : Polynomial (Polynomial (ZMod p))
  B : Polynomial (Polynomial (ZMod p))
  D : Polynomial (ZMod p)
  monic : F.Monic
  split : F.map (aX p) = (R.map fun a => X - C a).prod
  bez : A * F + B * derivative F = C D
  D0 : D ≠ 0

theorem exists_bezout_derivative_of_separable (f : Polynomial (RatFunc (ZMod p))) (hf : f.Separable)
    (F : Polynomial (Polynomial (ZMod p)))
    (hF : F.map (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p))) = f) :
    ∃ (A B : Polynomial (Polynomial (ZMod p))) (D : Polynomial (ZMod p)),
      A * F + B * derivative F = C D ∧ D ≠ 0 := by
  obtain ⟨a, b, hab⟩ := hf
  set M := nonZeroDivisors (Polynomial (ZMod p))
  obtain ⟨da, hda, ha⟩ := IsLocalization.integerNormalization_spec M a
  obtain ⟨db, hdb, hb⟩ := IsLocalization.integerNormalization_spec M b
  refine ⟨C db * IsLocalization.integerNormalization M a,
    C da * IsLocalization.integerNormalization M b, da * db, ?_,
    mul_ne_zero (nonZeroDivisors.ne_zero hda) (nonZeroDivisors.ne_zero hdb)⟩
  apply Polynomial.map_injective (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)))
    (IsFractionRing.injective _ _)
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ha, hb]
  rw [← Polynomial.derivative_map, hF, Algebra.smul_def, Algebra.smul_def,
    Polynomial.algebraMap_apply, Polynomial.algebraMap_apply, map_mul, map_mul]
  have : C ((algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p))) db) *
      (C ((algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p))) da) * a) * f +
      C ((algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p))) da) *
      (C ((algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p))) db) * b) * derivative f =
      C ((algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p))) da) *
      C ((algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p))) db) * (a * f + b * derivative f) := by
    ring
  rw [this, hab, mul_one]

instance instCharPRatFuncZMod : CharP (RatFunc (ZMod p)) p := inferInstance

theorem gen_of (b : RatFuncZModClosure p) : ∃ d : SeparablePolynomialData p, ∃ θ ∈ d.R, ∀ c : RatFuncZModGaloisGroup p, c θ = θ → c b = b := by
  classical
  set K := RatFunc (ZMod p)
  have hbi : IsIntegral K b := (Algebra.IsAlgebraic.isAlgebraic b).isIntegral
  obtain ⟨n, g, hg, hgf⟩ := Polynomial.exists_separable_of_irreducible p (minpoly.irreducible hbi)
    (Fact.out : p.Prime).ne_zero
  set s := b ^ (p ^ n) with hs
  have hsg : aeval s g = 0 := by
    rw [hs, ← Polynomial.expand_aeval, hgf, minpoly.aeval]
  have hsi : IsIntegral K s := (Algebra.IsAlgebraic.isAlgebraic s).isIntegral
  have hssep : IsSeparable K s := hg.of_dvd (minpoly.dvd K s hsg)
  have hsalg : IsAlgebraic (Polynomial (ZMod p)) s :=
    (IsFractionRing.isAlgebraic_iff (Polynomial (ZMod p)) K (RatFuncZModClosure p)).mpr hsi.isAlgebraic
  obtain ⟨y, hy0, hyi⟩ := hsalg.exists_integral_multiple
  set θ := y • s with hθ
  have hθK : θ = algebraMap K (RatFuncZModClosure p) (algebraMap (Polynomial (ZMod p)) K y) * s := by
    rw [hθ, Algebra.smul_def, IsScalarTower.algebraMap_apply (Polynomial (ZMod p)) K (RatFuncZModClosure p)]
  have hθsep : IsSeparable K θ := by
    rw [hθK]; exact Field.isSeparable_mul (isSeparable_algebraMap _) hssep
  set F := minpoly (Polynomial (ZMod p)) θ
  have hFm : F.Monic := minpoly.monic hyi
  have hFK : F.map (algebraMap (Polynomial (ZMod p)) K) = minpoly K θ :=
    (minpoly.isIntegrallyClosed_eq_field_fractions' K hyi).symm
  obtain ⟨A, B, D, hAB, hD⟩ := exists_bezout_derivative_of_separable p (minpoly K θ) hθsep F hFK
  have hFc : F.map (aX p) = (minpoly K θ).map (algebraMap K (RatFuncZModClosure p)) := by
    rw [← hFK, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  set P := F.map (aX p)
  have hPm : P.Monic := hFm.map _
  have hsplit : P = (P.roots.map fun a => X - C a).prod := by
    have := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (IsAlgClosed.card_roots_eq_natDegree (p := P))
    rw [hPm.leadingCoeff, map_one, one_mul] at this
    exact this.symm
  refine ⟨⟨F, P.roots, A, B, D, hFm, hsplit, hAB, hD⟩, θ, ?_, ?_⟩
  · show θ ∈ P.roots
    rw [Polynomial.mem_roots hPm.ne_zero, Polynomial.IsRoot.def, hFc, Polynomial.eval_map,
      ← Polynomial.aeval_def, minpoly.aeval]
  · intro c hc
    have hy' : algebraMap K (RatFuncZModClosure p) (algebraMap (Polynomial (ZMod p)) K y) ≠ 0 := by
      rw [map_ne_zero_iff _ (algebraMap K (RatFuncZModClosure p)).injective]
      exact (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial (ZMod p)) K)).mpr hy0
    have hcs : c s = s := by
      rw [hθK, map_mul, AlgEquiv.commutes] at hc
      exact mul_left_cancel₀ hy' hc
    have h2 : (c b) ^ (p ^ n) = b ^ (p ^ n) := by rw [← map_pow, ← hs, hcs]
    have hinj := (iterateFrobenius (RatFuncZModClosure p) p n).injective
    apply hinj
    rw [iterateFrobenius_def, iterateFrobenius_def, h2]

theorem gen_N (N : Subgroup (RatFuncZModGaloisGroup p)) (hN : IsOpenNormalSubgroup N) :
    ∃ (n : ℕ) (d : Fin n → SeparablePolynomialData p), ∀ c : RatFuncZModGaloisGroup p, (∀ i, ∀ ρ ∈ (d i).R, c ρ = ρ) → c ∈ N := by
  classical
  set K := RatFunc (ZMod p)
  have hmem : (N : Set (RatFuncZModGaloisGroup p)) ∈ nhds (1 : RatFuncZModGaloisGroup p) := hN.1.mem_nhds N.one_mem
  obtain ⟨E, hfin, hE⟩ := (krullTopology_mem_nhds_one_iff K (RatFuncZModClosure p) _).mp hmem
  set bs := Module.finBasis K E
  have hg := fun i => gen_of p ((bs i : E) : RatFuncZModClosure p)
  choose d θ hθ hfix using hg
  refine ⟨_, d, fun c hc => hE ?_⟩
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have hb : ∀ i, c ((bs i : E) : RatFuncZModClosure p) = ((bs i : E) : RatFuncZModClosure p) := fun i =>
    hfix i c (hc i (θ i) (hθ i))
  have hx' : (⟨x, hx⟩ : E) = ∑ i, (bs.repr ⟨x, hx⟩ i) • bs i := (bs.sum_repr _).symm
  have hxx : x = ∑ i, (bs.repr ⟨x, hx⟩ i) • ((bs i : E) : RatFuncZModClosure p) := by
    have := congrArg (fun z : E => (z : RatFuncZModClosure p)) hx'
    simp only [AddSubmonoidClass.coe_finsetSum, IntermediateField.coe_smul] at this
    exact this
  rw [hxx, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, hb i]

end SeparableGeneratorBezout
end G
end PadicSections
