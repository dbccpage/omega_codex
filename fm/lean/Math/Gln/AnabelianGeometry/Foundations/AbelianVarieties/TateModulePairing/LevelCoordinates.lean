import Mathlib

noncomputable section

open Classical

namespace PadicSections
namespace G
namespace TorsionCoordinateMap

variable {G : Type} [AddCommGroup G] {l : ℕ} [Fact l.Prime] {d : ℕ}

theorem smul_mod {g : G} {J : ℕ} (hg : l ^ J • g = 0) (c : ℕ) : c • g = (c % l ^ J) • g := by
  conv_lhs => rw [← Nat.mod_add_div c (l ^ J)]
  rw [add_nsmul, mul_smul, smul_comm (l ^ J) (c / l ^ J) g, hg, smul_zero, add_zero]

theorem smul_congr {g : G} {J : ℕ} (hg : l ^ J • g = 0) {a b : ℕ} (x : ℤ_[l])
    (ha : x - a ∈ (Ideal.span {(l : ℤ_[l]) ^ J})) (hb : x - b ∈ (Ideal.span {(l : ℤ_[l]) ^ J})) :
    a • g = b • g := by
  have h := PadicInt.zmod_congr_of_sub_mem_span J x a b ha hb
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rw [smul_mod hg a, smul_mod hg b, h]

variable (X : Fin d → ℕ → G)

def psi (J : ℕ) (w : Fin d → ℤ_[l]) : G := ∑ i, (w i).appr J • X i J

theorem psi_add (hXt : ∀ i j, l ^ j • X i j = 0) (J : ℕ) (w w' : Fin d → ℤ_[l]) :
    psi X J (w + w') = psi X J w + psi X J w' := by
  unfold psi
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← add_nsmul]
  apply smul_congr (hXt i J) (w i + w' i)
  · exact PadicInt.appr_spec J _
  · have h1 := PadicInt.appr_spec J (w i)
    have h2 := PadicInt.appr_spec J (w' i)
    have : w i + w' i - (((w i).appr J + (w' i).appr J : ℕ) : ℤ_[l]) =
        (w i - ((w i).appr J : ℤ_[l])) + (w' i - ((w' i).appr J : ℤ_[l])) := by push_cast; ring
    rw [this]
    exact Ideal.add_mem _ h1 h2

theorem psi_succ (hXs : ∀ i j, l • X i (j + 1) = X i j) (hXt : ∀ i j, l ^ j • X i j = 0) (J : ℕ)
    (w : Fin d → ℤ_[l]) : psi X (J + 1) (fun i => (l : ℤ_[l]) * w i) = psi X J w := by
  unfold psi
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hXs i J, ← mul_nsmul]
  apply smul_congr (hXt i (J + 1)) ((l : ℤ_[l]) * w i)
  · exact PadicInt.appr_spec (J + 1) _
  · have h1 := PadicInt.appr_spec J (w i)
    rw [Ideal.mem_span_singleton] at h1 ⊢
    obtain ⟨c, hc⟩ := h1
    refine ⟨c, ?_⟩
    have : (l : ℤ_[l]) * w i - ((l * (w i).appr J : ℕ) : ℤ_[l]) =
        (l : ℤ_[l]) * (w i - ((w i).appr J : ℤ_[l])) := by push_cast; ring
    rw [this, hc]
    ring

theorem psi_zero (hX0 : ∀ i, X i 0 = 0) (w : Fin d → ℤ_[l]) : psi X 0 w = 0 := by
  unfold psi
  simp [hX0]

theorem psi_tors (hXt : ∀ i j, l ^ j • X i j = 0) (J : ℕ) (w : Fin d → ℤ_[l]) :
    l ^ J • psi X J w = 0 := by
  unfold psi
  rw [Finset.smul_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [smul_comm, hXt i J, smul_zero]

end TorsionCoordinateMap
end G
end PadicSections
