import Gln.AnabelianGeometry.Foundations.PadicGroups.Logarithm.LatticeConjugation

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace PadicLogBracket

open PadicDivisibilityPowers

variable {p : ℕ} [hp : Fact p.Prime] {AA : Type} [Ring AA] [Algebra ℤ_[p] AA]

theorem pDiv_commutator_sub_one_sub_smul_bracket {i j c d : ℕ} (hji : j ≤ i) {G Gi H Hi X Y : AA}
    (hG1 : G * Gi = 1) (hG2 : Gi * G = 1) (hH1 : H * Hi = 1) (hH2 : Hi * H = 1)
    (hA : IsDivisibleByPrimePow p (i + c) (G - 1 - ((p : ℤ_[p]) ^ i) • X))
    (hB : IsDivisibleByPrimePow p (j + d) (H - 1 - ((p : ℤ_[p]) ^ j) • Y)) :
    IsDivisibleByPrimePow p (i + j + min j (min c d))
      (G * H * Gi * Hi - 1 - ((p : ℤ_[p]) ^ (i + j)) • (X * Y - Y * X)) := by
  have ha : IsDivisibleByPrimePow p i (G - 1) := PadicLogLattice.gm1 hA
  have hb : IsDivisibleByPrimePow p j (H - 1) := PadicLogLattice.gm1 hB
  have ha' : IsDivisibleByPrimePow p j (G - 1) := pDiv_of_le hji ha
  have e1 : G * H * Gi * Hi - 1 = (G * H - H * G) * (Gi * Hi) := by
    have : H * G * Gi * Hi = 1 := by rw [mul_assoc H G Gi, hG1, mul_one, hH1]
    rw [sub_mul, ← this]; simp only [mul_assoc]
  have e2 : Gi * Hi - 1 = -(Gi * Hi) * (H * G - 1) := by
    have : Gi * Hi * (H * G) = 1 := by
      rw [mul_assoc Gi, ← mul_assoc Hi, hH2, one_mul, hG2]
    rw [neg_mul, mul_sub, this, mul_one, neg_sub]
  have e3 : H * G - 1 = (H - 1) * (G - 1) + (H - 1) + (G - 1) := by noncomm_ring
  have e4 : G * H - H * G - ((p : ℤ_[p]) ^ (i + j)) • (X * Y - Y * X) =
      ((p : ℤ_[p]) ^ i • X) * (H - 1 - (p : ℤ_[p]) ^ j • Y) -
        (H - 1 - (p : ℤ_[p]) ^ j • Y) * ((p : ℤ_[p]) ^ i • X) +
        (G - 1 - (p : ℤ_[p]) ^ i • X) * (H - 1) - (H - 1) * (G - 1 - (p : ℤ_[p]) ^ i • X) := by
    simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add, smul_sub,
      mul_one, one_mul]
    rw [add_comm j i]
    abel
  generalize hS : ((p : ℤ_[p]) ^ (i + j)) • (X * Y - Y * X) = S at e4 ⊢
  have e : G * H * Gi * Hi - 1 - S = (G * H - H * G - S) * (Gi * Hi) + S * (Gi * Hi - 1) := by
    rw [e1]; noncomm_ring
  have hSd : IsDivisibleByPrimePow p (i + j) S := by rw [← hS]; exact pDiv_pow_smul_self _ _
  rw [e, e4, e2, e3]
  refine pDiv_add (pDiv_mul_right (pDiv_sub (pDiv_add (pDiv_sub ?_ ?_) ?_) ?_) _) ?_
  · exact pDiv_of_le (by omega) (pDiv_mul (pDiv_pow_smul_self i X) hB)
  · exact pDiv_of_le (by omega) (pDiv_mul hB (pDiv_pow_smul_self i X))
  · exact pDiv_of_le (by omega) (pDiv_mul hA hb)
  · exact pDiv_of_le (by omega) (pDiv_mul hb hA)
  · have hin : IsDivisibleByPrimePow p j ((H - 1) * (G - 1) + (H - 1) + (G - 1)) :=
      pDiv_add (pDiv_add (pDiv_of_le (by omega) (pDiv_mul hb ha')) hb) ha'
    exact pDiv_of_le (by omega) (pDiv_mul hSd (pDiv_mul_left _ hin))

theorem commutator_mem_padicLog_lattice {Ga : Subgroup AAˣ} {X Y : AA} (hX : X ∈ LL p Ga) (hY : Y ∈ LL p Ga) :
    X * Y - Y * X ∈ LL p Ga := by
  obtain ⟨g, c, hg, hc, hgX⟩ := hX
  obtain ⟨h, d, hh, hd, hhY⟩ := hY
  refine ⟨fun n => g (n - n / 2) * h (n / 2) * (g (n - n / 2))⁻¹ * (h (n / 2))⁻¹,
    fun n => min (n / 2) (min (c (n - n / 2)) (d (n / 2))), fun n => ?_, ?_, fun n => ?_⟩
  · exact Ga.mul_mem (Ga.mul_mem (Ga.mul_mem (hg _) (hh _)) (Ga.inv_mem (hg _))) (Ga.inv_mem (hh _))
  · have t1 : Filter.Tendsto (fun n : ℕ => n / 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.2 (fun b => ⟨2 * b, fun n hn => by omega⟩)
    have t2 : Filter.Tendsto (fun n : ℕ => n - n / 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.2 (fun b => ⟨2 * b, fun n hn => by omega⟩)
    exact PadicLogLattice.tmin t1 (PadicLogLattice.tmin (hc.comp t2) (hd.comp t1))
  · have := pDiv_commutator_sub_one_sub_smul_bracket (p := p) (i := n - n / 2) (j := n / 2) (by omega)
      (Units.mul_inv (g (n - n / 2))) (Units.inv_mul (g (n - n / 2)))
      (Units.mul_inv (h (n / 2))) (Units.inv_mul (h (n / 2))) (hgX _) (hhY _)
    rw [show n - n / 2 + n / 2 = n by omega] at this
    simp only [Units.val_mul]
    exact this

end PadicLogBracket
end Hzk
end G
end PadicSections
