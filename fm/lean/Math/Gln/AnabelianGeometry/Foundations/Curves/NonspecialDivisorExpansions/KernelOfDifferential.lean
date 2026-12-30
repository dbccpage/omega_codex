import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.JetsAtPlace.PBasisCoordinates

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem smul_kaehlerD_pow (t : F) (s : ℕ) :
    t • KaehlerDifferential.D k F (t ^ s) = ((s : F) * t ^ s) • KaehlerDifferential.D k F t := by
  cases s with
  | zero => simp
  | succ n =>
    rw [Derivation.leibniz_pow, Nat.add_sub_cancel, ← Nat.cast_smul_eq_nsmul F, smul_smul,
      smul_smul]
    congr 1; push_cast; ring

theorem kaehlerD_pow_char (p : ℕ) [CharP F p] (u : F) : KaehlerDifferential.D k F (u ^ p) = 0 := by
  rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul F, CharP.cast_eq_zero, zero_smul]

theorem kaehlerPow_ker [IsAlgClosed k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]
    (hF : IsFunField k F) {t : F} (ht : dd (k := k) t ≠ 0) {f : F} (hf : dd (k := k) f = 0) :
    ∃ u : F, f = u ^ p := by
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  obtain ⟨u, hu, -⟩ := existsUniquePBasisCoords_holds k F p hF t ht f
  simp only [dd] at ht hf
  have hsum : t • KaehlerDifferential.D k F f =
      (∑ s : Fin p, ((s : ℕ) * u s) ^ p * t ^ (s : ℕ)) • KaehlerDifferential.D k F t := by
    rw [hu, map_sum, Finset.smul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Derivation.leibniz, kaehlerD_pow_char p (u s), smul_zero, add_zero, smul_comm,
      smul_kaehlerD_pow, smul_smul, mul_pow]
    congr 1
    have : ((s : ℕ) : F) ^ p = (s : ℕ) := by
      rw [← frobenius_def, map_natCast]
    rw [this]; ring
  rw [hf, smul_zero] at hsum
  have h0 := (smul_eq_zero.1 hsum.symm).resolve_right ht
  obtain ⟨w, -, hw⟩ := existsUniquePBasisCoords_holds k F p hF t (by simpa [dd] using ht) 0
  have e1 := hw (fun s => ((s : ℕ) : F) * u s) (by unfold IsPBasisExpansion; exact h0.symm)
  have e2 := hw 0 (by
    unfold IsPBasisExpansion
    simp [zero_pow hp.out.ne_zero])
  have hz : ∀ s : Fin p, (s : ℕ) ≠ 0 → u s = 0 := by
    intro s hs
    have := congrFun (e1.trans e2.symm) s
    simp only [Pi.zero_apply] at this
    refine (mul_eq_zero.1 this).resolve_left ?_
    intro hc
    rw [CharP.cast_eq_zero_iff F p] at hc
    exact hs (Nat.eq_zero_of_dvd_of_lt hc s.2)
  refine ⟨u ⟨0, hp.out.pos⟩, ?_⟩
  rw [hu, Finset.sum_eq_single ⟨0, hp.out.pos⟩]
  · simp
  · intro s _ hs
    rw [hz s (fun h => hs (Fin.ext h)), zero_pow hp.out.ne_zero, zero_mul]
  · simp

end G
end PadicSections
