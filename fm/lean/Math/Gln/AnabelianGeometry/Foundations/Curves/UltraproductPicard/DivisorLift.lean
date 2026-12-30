import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultralimit.BoundedDegreeField
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductPicard.DivisorLemmas

noncomputable section

namespace PadicSections
namespace G
namespace LimitDivisorLift

open B UltralimitFunctionField

section gen

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem one_ne (V : HPlace K F) :
    (Submodule.Quotient.mk (⟨1, V.1.one_mem⟩ : V.ring) : V.ring ⧸ (V.max).comap V.ring.subtype) ≠ 0 := by
  intro h
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h
  have h' : V.1.valuation 1 < 1 := h
  simp at h'

theorem resid (V : HPlace K F) (hV : V.deg = 1) (a : F) (ha : a ∈ V.1) :
    ∃ c : K, V.1.valuation (algebraMap K F c - a) < 1 := by
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ (one_ne V)).1 hV
    (Submodule.Quotient.mk (⟨a, ha⟩ : V.ring))
  refine ⟨c, ?_⟩
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, Submodule.mem_comap] at hc
  have h' : V.1.valuation (c • (1 : F) - a) < 1 := hc
  rwa [Algebra.smul_def, mul_one] at h'

theorem deg_one_of (V : HPlace K F)
    (h : ∀ a ∈ V.1, ∃ c : K, V.1.valuation (algebraMap K F c - a) < 1) : V.deg = 1 := by
  unfold HPlace.deg
  rw [finrank_eq_one_iff_of_nonzero' _ (one_ne V)]
  intro w
  obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  obtain ⟨c, hc⟩ := h a ha
  refine ⟨c, ?_⟩
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, Submodule.mem_comap]
  show V.1.valuation (c • (1 : F) - a) < 1
  rwa [Algebra.smul_def, mul_one]

end gen

variable {U : Ultrafilter ℕ} {k L : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)]

theorem mk_eq_iff (a b : ∀ i, L i) : mk U a = mk U b ↔ ∀ᶠ i in (U : Filter ℕ), a i = b i := by
  rw [Ideal.Quotient.eq]
  show (∀ᶠ i in (U : Filter ℕ), (a - b) i = 0) ↔ _
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun i => ?_)
  simp [sub_eq_zero]

theorem mk_eq_zero (a : ∀ i, L i) : mk U a = 0 ↔ ∀ᶠ i in (U : Filter ℕ), a i = 0 := by
  rw [show (0 : UP U L) = mk U (0 : ∀ i, L i) from (map_zero _).symm, mk_eq_iff]
  rfl

theorem mk_inv (a : ∀ i, L i) (h : ∀ᶠ i in (U : Filter ℕ), a i ≠ 0) :
    mk U (fun i => (a i)⁻¹) = (mk U a)⁻¹ := by
  have h1 : mk U a * mk U (fun i => (a i)⁻¹) = 1 := by
    rw [← map_mul, show (1 : UP U L) = mk U (1 : ∀ i, L i) from (map_one _).symm, mk_eq_iff]
    filter_upwards [h] with i hi
    exact mul_inv_cancel₀ hi
  exact (eq_inv_of_mul_eq_one_right h1)

variable {S : IntermediateField (UP U k) (UP U L)}
  {pl : (∀ i, HPlace (k i) (L i)) → HPlace (UP U k) S}

theorem divAt_neg {r : ℕ} (P : Fin r → ∀ i, HPlace (k i) (L i)) (n : Fin r → ℤ) (i : ℕ) :
    divAt P (-n) i = -divAt P n i := by
  simp [divAt, Finsupp.single_neg, Finset.sum_neg_distrib]

theorem divLim_neg {r : ℕ} (P : Fin r → ∀ i, HPlace (k i) (L i)) (n : Fin r → ℤ) :
    divLim pl P (-n) = -divLim pl P n := by
  simp [divLim, Finsupp.single_neg, Finset.sum_neg_distrib]

def ch (hs : Function.Surjective pl) (V : HPlace (UP U k) S) : ∀ i, HPlace (k i) (L i) :=
  Classical.choose (hs V)

theorem limit_place_apply_section (hs : Function.Surjective pl) (V : HPlace (UP U k) S) : pl (ch hs V) = V :=
  Classical.choose_spec (hs V)

def liftDivisor (hs : Function.Surjective pl) (D : HDiv (UP U k) S) (i : ℕ) : HDiv (k i) (L i) :=
  Finsupp.mapDomain (fun V => ch hs V i) D

theorem liftDivisor_add (hs : Function.Surjective pl) (D E : HDiv (UP U k) S) (i : ℕ) :
    liftDivisor hs (D + E) i = liftDivisor hs D i + liftDivisor hs E i := Finsupp.mapDomain_add

theorem exists_divLim_eq_and_divAt_eq_liftDivisor (hs : Function.Surjective pl) (D : HDiv (UP U k) S) :
    ∃ (r : ℕ) (P : Fin r → ∀ i, HPlace (k i) (L i)) (n : Fin r → ℤ),
      divLim pl P n = D ∧ ∀ i, divAt P n i = liftDivisor hs D i := by
  induction D using Finsupp.induction with
  | zero =>
    refine ⟨0, Fin.elim0, Fin.elim0, ?_, fun i => ?_⟩
    · simp [divLim]
    · simp [divAt, liftDivisor]
  | single_add a b f _ _ ih =>
    obtain ⟨r, P, n, h1, h2⟩ := ih
    refine ⟨r + 1, Fin.cons (ch hs a) P, Fin.cons b n, ?_, fun i => ?_⟩
    · rw [divLim, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_zero, limit_place_apply_section hs a]
      simp only [Fin.cons_succ]
      rw [← h1]
      rfl
    · rw [divAt, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_zero, liftDivisor_add]
      simp only [Fin.cons_succ]
      rw [← h2 i]
      simp [liftDivisor, divAt]

theorem eventually_liftDivisor_divLim_eq_divAt (hs : Function.Surjective pl) (h3 : A3 S pl) {r : ℕ}
    (P : Fin r → ∀ i, HPlace (k i) (L i)) (n : Fin r → ℤ) :
    ∀ᶠ i in (U : Filter ℕ), liftDivisor hs (divLim pl P n) i = divAt P n i := by
  have h : ∀ᶠ i in (U : Filter ℕ), ∀ j, ch hs (pl (P j)) i = P j i := by
    rw [Filter.eventually_all]
    intro j
    exact (h3.2.2 _ _).1 (limit_place_apply_section hs _)
  filter_upwards [h] with i hi
  simp only [liftDivisor, divLim, divAt, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single, hi]

end LimitDivisorLift
end G
end PadicSections
