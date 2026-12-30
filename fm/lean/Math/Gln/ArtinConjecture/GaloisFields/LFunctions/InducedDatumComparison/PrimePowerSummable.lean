import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergPairing.PowerSums
import Gln.ArtinConjecture.GaloisFields.LFunctions.InductionAdjunction.ProjectionFormula
import Gln.Functoriality.SmallRank.LFunctions.DirichletSeriesPositivity.Places
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TowerRankinSelbergBounds
open ArtinGalois.Pair ArtinGaloisProofs.e_adj

section places
variable {F : Type} [Field F] [NumberField F]

theorem pow_inj {P Q : RamanujanSelberg.Pl F} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : P.asIdeal ^ a = Q.asIdeal ^ b) : P = Q ∧ a = b := by
  have hQP : Q.asIdeal ≤ P.asIdeal := by
    have : Q.asIdeal ^ b ≤ P.asIdeal := h ▸ Ideal.pow_le_self ha.ne'
    exact P.isPrime.le_of_pow_le this
  have hPQ : P = Q := by
    have hm := Q.isMaximal
    exact HeightOneSpectrum.ext (hm.eq_of_le P.isPrime.ne_top hQP).symm
  subst hPQ
  refine ⟨rfl, ?_⟩
  have hs := Ideal.pow_right_strictAnti P.asIdeal P.ne_bot P.isPrime.ne_top
  exact hs.injective h

theorem summable_residueCard_rpow_neg_mul_succ {s : ℝ} (hs : 1 < s) :
    Summable fun p : RamanujanSelberg.Pl F × ℕ => RamanujanSelberg.q p.1 ^ (-(s * (p.2 + 1))) := by
  have h := DirichletSeriesPositivity.ideal_summable F hs
  have hi : Function.Injective fun p : RamanujanSelberg.Pl F × ℕ => p.1.asIdeal ^ (p.2 + 1) := by
    rintro ⟨P, a⟩ ⟨Q, b⟩ e
    obtain ⟨h1, h2⟩ := pow_inj (Nat.succ_pos a) (Nat.succ_pos b) e
    simp only [Prod.mk.injEq]; exact ⟨h1, by omega⟩
  refine (h.comp_injective hi).congr fun p => ?_
  simp only [Function.comp_apply, map_pow, Nat.cast_pow, RamanujanSelberg.q]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 1; push_cast; ring

end places
end ArtinGaloisProofs.TowerRankinSelbergBounds
