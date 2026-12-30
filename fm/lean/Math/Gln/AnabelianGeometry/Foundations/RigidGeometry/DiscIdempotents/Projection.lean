import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscIdempotents.Basic
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory

section P
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} (S : Sv P r)

def RationalDiscIdempotent (j : Fin (r + 1)) : RationalSeriesSubring₂ S :=
  ⟨DiscIdempotent S.C.toLr j, fun j' n => by
    show S.C.co (DiscIdempotent S.C.toLr j) j' n ∈ CoeffFieldSubring k
    rw [coeff_discIdempotent]
    by_cases h : j' = j
    · subst h; by_cases h' : n = 0
      · subst h'; simpa using (CoeffFieldSubring k).one_mem
      · simpa [h'] using (CoeffFieldSubring k).zero_mem
    · simpa [h] using (CoeffFieldSubring k).zero_mem⟩

theorem coe_rationalDiscIdempotent (j : Fin (r + 1)) : (RationalDiscIdempotent S j).1 = DiscIdempotent S.C.toLr j := rfl

theorem rationalDiscIdempotent_mul_self (j : Fin (r + 1)) : RationalDiscIdempotent S j * RationalDiscIdempotent S j = RationalDiscIdempotent S j :=
  Subtype.ext (discIdempotent_mul_self S.C.toLr j)

theorem projIdempotent_mul_eq_zero_iff (j : Fin (r + 1)) (x : RationalSeriesSubring₂ S) : RationalDiscIdempotent S j * x = 0 ↔ ∀ n, S.C.co x.1 j n = 0 := by
  rw [← discIdempotent_mul_eq_zero_iff S.C.toLr j x.1]
  constructor
  · intro h
    have h2 : (RationalDiscIdempotent S j * x).1 = 0 := by rw [h]; rfl
    exact h2
  · intro h; exact Subtype.ext h

variable {S}
variable {j : Fin (r + 1)} {Ph : Type} [Field Ph] {π : RationalSeriesSubring₂ S →+* Ph} (hπ : ∀ x, π x = 0 ↔ ∀ n, S.C.co x.1 j n = 0)
include hπ

theorem proj_eq_zero_iff_rationalDiscIdempotent_mul (x : RationalSeriesSubring₂ S) : π x = 0 ↔ RationalDiscIdempotent S j * x = 0 := by
  rw [hπ, projIdempotent_mul_eq_zero_iff]

theorem proj_rationalDiscIdempotent : π (RationalDiscIdempotent S j) = 1 := by
  have h : π (RationalDiscIdempotent S j - 1) = 0 := by
    rw [hπ]; intro n
    have h1 : (RationalDiscIdempotent S j - 1).1 = DiscIdempotent S.C.toLr j - 1 := rfl
    rw [h1, map_sub, coeff_discIdempotent, Pi.sub_apply, Pi.sub_apply, co_one_apply_eq_ite S.C.toLr]
    by_cases h' : n = 0
    · subst h'; simp
    · simp [h']
  rwa [map_sub, map_one, sub_eq_zero] at h

theorem proj_eq_iff_rationalDiscIdempotent_mul_eq (x y : RationalSeriesSubring₂ S) : π x = π y ↔ RationalDiscIdempotent S j * x = RationalDiscIdempotent S j * y := by
  rw [← sub_eq_zero, ← map_sub, proj_eq_zero_iff_rationalDiscIdempotent_mul hπ, mul_sub, sub_eq_zero]

end P
end PadicSections.G.LocalCurveModels.Q
