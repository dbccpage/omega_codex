import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierPlaces.Polynomial
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierPlaces.EvaluationKernel

noncomputable section

namespace PadicSections
namespace G

open Polynomial

section
variable {k Y : Type} [Field k] [Field Y] [Algebra k Y]

theorem valuationSubring_ne_top_of_valuation_lt_one (V : ValuationSubring Y) (u : Y) (hu0 : u ≠ 0)
    (hu : V.valuation u < 1) : V ≠ ⊤ := by
  rintro rfl
  have h1 : (⊤ : ValuationSubring Y).valuation u⁻¹ ≤ 1 :=
    ((⊤ : ValuationSubring Y).valuation_le_one_iff _).2 trivial
  have : (⊤ : ValuationSubring Y).valuation (u * u⁻¹) < 1 := by
    rw [map_mul]; exact mul_lt_one_of_lt_of_le hu h1
  rw [mul_inv_cancel₀ hu0, map_one] at this
  exact lt_irrefl _ this

theorem exists_place_at_artinSchreier_affine_point (p : ℕ) (hp : 2 ≤ p) (f : k[X]) (z y : Y) (hz : Transcendental k z)
    (hrel : y ^ p - y = aeval z f)
    (hind : ∀ R : k[X][X], R.natDegree < p → BivariateAeval z y R = 0 → R = 0)
    (a b : k) (hab : b ^ p - b = f.eval a) :
    ∃ V : B.HPlace k Y, V.1.valuation (z - algebraMap k Y a) < 1 ∧
      V.1.valuation (y - algebraMap k Y b) < 1 := by
  set ev := BivariateAeval (k := k) z y with hev
  set A : Subring Y := ev.range
  have hu : z - algebraMap k Y a ∈ A := ⟨C X - C (C a), by
    simp [hev, bivariateAeval_C_X, bivariateAeval_CC]⟩
  have hw : y - algebraMap k Y b ∈ A := ⟨X - C (C b), by
    simp [hev, bivariateAeval_X, bivariateAeval_CC]⟩
  set I : Ideal A := Ideal.span {⟨_, hu⟩, ⟨_, hw⟩}
  have hI : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : A) ∈ I := htop ▸ Submodule.mem_top
    obtain ⟨α, β, hαβ⟩ := Ideal.mem_span_pair.mp h1
    obtain ⟨α', hα'⟩ := α.2
    obtain ⟨β', hβ'⟩ := β.2
    have hval : ev (α' * (C X - C (C a)) + β' * (X - C (C b)) - 1) = 0 := by
      have := congrArg Subtype.val hαβ
      simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_one] at this
      simp only [map_sub, map_add, map_mul, map_one, hev, bivariateAeval_C_X,
        bivariateAeval_X, bivariateAeval_CC]
      rw [← hev, hα', hβ', this, sub_self]
    have := evalAtPoint_eq_zero_of_aeval_eq_zero p hp f z y hrel hind a b hab _ hval
    simp [BivariateEvalAtPoint] at this
  obtain ⟨V, hVA, hVI⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  have hun : z - algebraMap k Y a ∈ V.nonunits := hVI ⟨⟨_, hu⟩, Ideal.subset_span (by simp), rfl⟩
  have hwn : y - algebraMap k Y b ∈ V.nonunits := hVI ⟨⟨_, hw⟩, Ideal.subset_span (by simp), rfl⟩
  rw [ValuationSubring.mem_nonunits_iff] at hun hwn
  have hu0 : z - algebraMap k Y a ≠ 0 := by
    intro h
    apply hz
    exact ⟨X - C a, X_sub_C_ne_zero a, by simp [sub_eq_zero.mp h]⟩
  refine ⟨⟨V, fun c => hVA ⟨C (C c), bivariateAeval_CC z y c⟩, valuationSubring_ne_top_of_valuation_lt_one V _ hu0 hun⟩,
    hun, hwn⟩

end

end G
end PadicSections
