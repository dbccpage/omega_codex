import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaKummerVanishing.KummerKernel

noncomputable section

namespace PadicSections
namespace G

open HE

theorem exists_level_pow_dvd_card_sub_one_div {K : Type} [Field K] (p l : ℕ) (D : Datum K) (hp : p.Prime) (hl : l.Prime)
    (hpl : p ≠ l) [CharP D.Om p] (hO : OmAx l D) (b' : ℕ) (hb : 1 ≤ b') (a : ℕ) :
    ∃ b'', b' ≤ b'' ∧ l ^ a ∣ (Qb l D b'' - 1) / (Qb l D b' - 1) := by
  have : Fact l.Prime := ⟨hl⟩
  set w := padicValNat l (Qb l D b' - 1)
  refine ⟨b' + w + a, by omega, ?_⟩
  have hY := prime_pow_dvd_Qb_sub_one p l D hp hl hpl hO b' hb
  have hX := prime_pow_dvd_Qb_sub_one p l D hp hl hpl hO (b' + w + a) (by omega)
  have hYX := Qb_sub_one_dvd_of_le p l D hp hl hpl b' (b' + w + a) hb (by omega)
  obtain ⟨q, hq⟩ := hYX
  rw [hq, Nat.mul_div_cancel_left _ hY.1]
  have hsplit : l ^ w * ((Qb l D b' - 1) / l ^ w) = Qb l D b' - 1 := Nat.mul_div_cancel' pow_padicValNat_dvd
  have hr : Nat.Coprime ((Qb l D b' - 1) / l ^ w) l := by
    have := Nat.coprime_ordCompl hl (by omega : Qb l D b' - 1 ≠ 0)
    rw [Nat.factorization_def _ hl] at this
    exact this.symm
  have h1 : l ^ (w + a) ∣ Qb l D (b' + w + a) - 1 :=
    (pow_dvd_pow l (by omega)).trans hX.2
  rw [hq, ← hsplit, pow_add, mul_assoc] at h1
  have h2 := (Nat.mul_dvd_mul_iff_left (pow_pos hl.pos w)).1 h1
  exact (Nat.Coprime.pow_left a hr.symm).dvd_of_dvd_mul_left h2

end G
end PadicSections

end
