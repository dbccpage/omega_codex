import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.FrobeniusDensity.ConstantExtension

noncomputable section

namespace PadicSections.G.CoefficientPowerBound

open HE PadicSections.G.FiniteConstantSubfields Polynomial IntermediateField

variable {ka K : Type} [Field ka] [Fintype ka] [Field K] [Algebra ka K]

theorem coeff_pow_eq (p : ℕ) (hp : p.Prime) [ExpChar K p] (n : ℕ) (x : Cl K)
    (hx : x ^ (p ^ n) = x) (i : ℕ) :
    ((minpoly K x).coeff i) ^ (p ^ n) = (minpoly K x).coeff i := by
  have hint : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  have hQm : ((minpoly K x).map (iterateFrobenius K p n)).Monic := (minpoly.monic hint).map _
  have hQ : aeval x ((minpoly K x).map (iterateFrobenius K p n)) = 0 := by
    have h1 := congrArg (aeval x) (map_iterateFrobenius_expand (p := p) (f := minpoly K x) (n := n))
    rw [map_expand, expand_aeval, hx, map_pow, minpoly.aeval, zero_pow (pow_ne_zero n hp.ne_zero)] at h1
    exact h1
  have hdvd := minpoly.dvd K x hQ
  have hdeg : ((minpoly K x).map (iterateFrobenius K p n)).natDegree ≤ (minpoly K x).natDegree := by
    rw [natDegree_map]
  have hQP := eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hQm hdvd hdeg
  have := congrArg (fun R => R.coeff i) hQP
  simp only [coeff_map, iterateFrobenius_def] at this
  exact this

theorem bound (p : ℕ) (hp : p.Prime) [CharP K p]
    (hfun : ∀ a : K, IsAlgebraic ka a → a ∈ Set.range (algebraMap ka K))
    (E : IntermediateField K (Cl K)) [FiniteDimensional K E] {x : Cl K}
    (hx : x ∈ kSet (K := K) p) (hxE : x ∈ E) :
    x ∈ km ka K (Module.finrank K E).factorial := by
  haveI : ExpChar K p := ExpChar.prime hp
  obtain ⟨n, hn, hxn⟩ := hx
  have hint : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  have hcoef : ∀ i, (minpoly K x).coeff i ∈ Set.range (algebraMap ka K) := by
    intro i
    apply hfun
    refine ⟨X ^ p ^ n - X, FiniteField.X_pow_card_pow_sub_X_ne_zero ka (by omega) hp.one_lt, ?_⟩
    simp [coeff_pow_eq p hp n x hxn i]
  obtain ⟨P0, hmap, hdeg, hmon⟩ := lifts_and_natDegree_eq_and_monic
    ((lifts_iff_coeff_lifts _).mpr hcoef) (minpoly.monic hint)
  have haev : aeval x P0 = 0 := by
    rw [← aeval_map_algebraMap K x P0, hmap, minpoly.aeval]
  have hintk : IsIntegral ka x := ⟨P0, hmon, by simpa [aeval_def] using haev⟩
  have h1 : (minpoly ka x).natDegree ≤ P0.natDegree :=
    natDegree_le_of_dvd (minpoly.dvd ka x haev) hmon.ne_zero
  have h2 : (minpoly K x).natDegree ≤ Module.finrank K E := by
    have h3 := IntermediateField.minpoly_eq (⟨x, hxE⟩ : E)
    rw [show ((⟨x, hxE⟩ : E) : Cl K) = x from rfl] at h3
    rw [← h3]
    exact minpoly.natDegree_le _
  have hfr : Module.finrank ka ka⟮x⟯ = (minpoly ka x).natDegree :=
    IntermediateField.adjoin.finrank hintk
  haveI : FiniteDimensional ka ka⟮x⟯ := IntermediateField.adjoin.finiteDimensional hintk
  haveI : Finite ka⟮x⟯ := Module.finite_of_finite ka
  letI : Fintype ka⟮x⟯ := Fintype.ofFinite _
  have hcard : Fintype.card ka⟮x⟯ = Fintype.card ka ^ (minpoly ka x).natDegree := by
    rw [Module.card_eq_pow_finrank (K := ka), hfr]
  have hxr : x ^ (Fintype.card ka ^ (minpoly ka x).natDegree) = x := by
    have h4 := FiniteField.pow_card (IntermediateField.AdjoinSimple.gen ka x)
    rw [hcard] at h4
    have h5 := congrArg (fun z : ka⟮x⟯ => (z : Cl K)) h4
    simpa using h5
  have hpos := minpoly.natDegree_pos hintk
  obtain ⟨j, hj⟩ := Nat.dvd_factorial hpos (show (minpoly ka x).natDegree ≤ Module.finrank K E by omega)
  rw [mem_constantExtension_iff, hj, pow_mul]
  exact pow_pow_self hxr j

end PadicSections.G.CoefficientPowerBound
