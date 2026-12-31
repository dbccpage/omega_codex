import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityTame.InertiaOrderDivisibility
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityTame.Values
import Gln.AnabelianGeometry.Foundations.Curves.InertiaFixedRoots.DivisibleOfFixed
import Gln.AnabelianGeometry.Foundations.Curves.InertiaFixedRoots.PlaceBelow

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open HE

theorem dvd_of_forall_prime_pow_factorization_dvd {n : ℕ} (hn : n ≠ 0) {m : ℤ}
    (h : ∀ l : ℕ, l.Prime → ((l ^ n.factorization l : ℕ) : ℤ) ∣ m) : (n : ℤ) ∣ m := by
  rw [Int.natCast_dvd]
  by_cases hm : m.natAbs = 0
  · rw [hm]; exact dvd_zero _
  refine (Nat.factorization_prime_le_iff_dvd hn hm).1 fun l hl => ?_
  have := Int.natCast_dvd.1 (h l hl)
  exact (hl.pow_dvd_iff_le_factorization hm).1 this

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem below_eq_of_comap_constantExtension_eq {p : ℕ} (x : B.HPlace ka K) (V : ValuationSubring (constantExtensionSubfield p K))
    (hV : constantExtensionPlaceOver x V) (w : ValuationSubring (Cl K))
    (hw : w.comap (algebraMap (constantExtensionSubfield p K) (Cl K)) = V) : below w = x.1 := by
  ext a
  change algebraMap K (Cl K) a ∈ w ↔ a ∈ x.1
  rw [← hV a, ← hw]
  rfl

theorem dvd_order_radicand {p : ℕ} (hp : p.Prime) [Finite ka] [CharP ka p] (hK : B.IsFunField ka K)
    (M : Finset (B.HPlace ka K)) (et : GK K →* (Cl K)ˣ)
    (hin : ∀ w : ValuationSubring (Cl K), w ≠ ⊤ → (∀ x ∈ M, below w ≠ x.1) →
      ∀ i, InertAt i w → et i = 1)
    {n : ℕ} (hn0 : 0 < n) (hpn : ¬ p ∣ n) (y : Cl K)
    (hyg : ∀ g ∈ GeometricGroupOfSubfield (constantExtensionSubfield p K), g y = (et g : Cl K) * y)
    (h : constantExtensionSubfield p K) (hh0 : h ≠ 0) (hyh : y ^ n = (h : Cl K)) (x : B.HPlace ka K) (hxM : x ∉ M)
    (V : letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K); B.HPlace (ClosureConstantField (K := K) p) (constantExtensionSubfield p K))
    (hV : constantExtensionPlaceOver x V.1) {t : constantExtensionSubfield p K}
    (ht : letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K); B.IsUnif V t) (m : ℤ)
    (hm : V.1.valuation h = V.1.valuation t ^ m) : (n : ℤ) ∣ m := by
  letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (Cl K) p := charP_of_injective_algebraMap (algebraMap K (Cl K)).injective p
  have : Algebra.IsAlgebraic (constantExtensionSubfield p K) (Cl K) := isAlgebraic_closure_over_subfield (constantExtensionSubfield p K) (fun a => constantExtensionSubfield_K a)
  obtain ⟨-, hF⟩ := isFunField_constantExtension₂ hp hK
  refine dvd_of_forall_prime_pow_factorization_dvd hn0.ne' fun l hl => ?_
  set c := n.factorization l
  have hd : l ^ c ∣ n := Nat.ordProj_dvd n l
  have hl0 := natCast_pow_ne_zero_closureConstantField (K := K) p hpn hd
  set β := y ^ (n / l ^ c)
  have hβ : β ^ (l ^ c) = algebraMap (constantExtensionSubfield p K) (Cl K) h := by
    rw [← pow_mul, Nat.div_mul_cancel hd, hyh]; rfl
  refine prime_pow_dvd_order_of_inertia_fixes_root₂ p hp (constantExtensionSubfield p K) (constantExtensionSubfield_k p K) (fun a => constantExtensionSubfield_K a) hF V ht hl hl0 h hh0 m
    hm β hβ ?_
  intro w hw hwV g hg hi
  have hb := below_eq_of_comap_constantExtension_eq x V.1 hV w hwV
  have hoff : ∀ v ∈ M, below w ≠ v.1 := by
    intro v hv hbv
    apply hxM
    have : v = x := Subtype.ext (hbv.symm.trans hb)
    rw [← this]; exact hv
  have he := hin w hw hoff g hi
  simp only [β, map_pow, hyg g hg, he, Units.val_one, one_mul]

end FunctionFieldLFunctionRoots
end G
end PadicSections
