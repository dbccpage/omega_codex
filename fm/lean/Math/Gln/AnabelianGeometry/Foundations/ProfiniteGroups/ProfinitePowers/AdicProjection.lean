import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProfiniteIntegers.ProfinitePowers

noncomputable section

namespace PadicSections
namespace G
namespace ProfiniteLAdicProjector

def pN (l n : ℕ) : ℕ := (ordCompl[l] n) ^ Nat.totient (ordProj[l] n)

theorem pN_modEq_one_ordProj (l : ℕ) (hl : l.Prime) (n : ℕ) (hn : n ≠ 0) : pN l n ≡ 1 [MOD ordProj[l] n] := by
  unfold pN
  apply Nat.ModEq.pow_totient
  exact (Nat.coprime_ordCompl hl hn).pow_left _ |>.symm

theorem ordCompl_dvd_pN (l n : ℕ) (hl : l.Prime) : ordCompl[l] n ∣ pN l n := by
  unfold pN
  apply dvd_pow_self
  have : 0 < ordProj[l] n := pow_pos hl.pos _
  exact (Nat.totient_pos.mpr this).ne'

theorem pN_modEq_of_dvd (l : ℕ) (hl : l.Prime) (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) (h : m ∣ n) :
    pN l n ≡ pN l m [MOD m] := by
  have hcop : Nat.Coprime (ordProj[l] m) (ordCompl[l] m) :=
    ((Nat.coprime_ordCompl hl hm).pow_left _)
  have e : ordProj[l] m * ordCompl[l] m = m := Nat.ordProj_mul_ordCompl_eq_self m l
  suffices hs : pN l n ≡ pN l m [MOD ordProj[l] m * ordCompl[l] m] by rwa [e] at hs
  apply (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
  constructor
  · have h1 := (pN_modEq_one_ordProj l hl n hn).of_dvd (Nat.ordProj_dvd_ordProj_of_dvd hn h l)
    exact h1.trans (pN_modEq_one_ordProj l hl m hm).symm
  · have h2 : ordCompl[l] m ∣ pN l n :=
      (Nat.ordCompl_dvd_ordCompl_of_dvd h l).trans (ordCompl_dvd_pN l n hl)
    exact ((Nat.modEq_zero_iff_dvd.mpr h2).trans (Nat.modEq_zero_iff_dvd.mpr (ordCompl_dvd_pN l m hl)).symm)

def proj (l : ℕ) (hl : l.Prime) : ProfiniteInteger :=
  ⟨fun n => ((pN l n : ℕ) : ZMod n), fun m n h => by
    rw [map_natCast]
    rw [ZMod.natCast_eq_natCast_iff]
    exact pN_modEq_of_dvd l hl m n m.ne_zero n.ne_zero h⟩

theorem proj_val (l : ℕ) (hl : l.Prime) (n : ℕ+) : (proj l hl).1 n = ((pN l n : ℕ) : ZMod n) := rfl

end ProfiniteLAdicProjector
end G
end PadicSections
