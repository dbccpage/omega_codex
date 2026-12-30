import Gln.AnabelianGeometry.Foundations.PadicGroups.ClosedSubgroups.ConvergentSubsequence

namespace PadicSections
namespace G
namespace Hzk
namespace ResidueFiltrationStabilizes

open PadicDivisibilityBasic PadicDivisibilityCompleteness

variable {p : ℕ} [hp : Fact p.Prime] {AA : Type} [Ring AA] [Algebra ℤ_[p] AA]
  [Module.Free ℤ_[p] AA] [Module.Finite ℤ_[p] AA]

open PadicLogExistence

noncomputable def psi (Y : AA) : Module.Free.ChooseBasisIndex ℤ_[p] AA → ZMod p :=
  fun i => PadicInt.toZMod ((Module.Free.chooseBasis ℤ_[p] AA).equivFun Y i)

theorem psi_iff (Y W : AA) : psi (p := p) Y = psi W ↔ IsDivisibleByPrimePow p 1 (Y - W) := by
  rw [iff_coord, funext_iff]
  refine forall_congr' (fun i => ?_)
  rw [psi, psi, map_sub, Pi.sub_apply, pow_one, ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker,
    PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]

def LevelResidueSet (Ga : Subgroup AAˣ) (m : ℕ) : Set (Module.Free.ChooseBasisIndex ℤ_[p] AA → ZMod p) :=
  {v | ∃ g ∈ Ga, ∃ Z : AA, (g : AA) = 1 + ((p : ℤ_[p]) ^ m) • Z ∧ psi Z = v}

theorem pth {m : ℕ} (hm : 2 ≤ m) (Z : AA) : ∃ e : AA,
    (1 + ((p : ℤ_[p]) ^ m) • Z) ^ p = 1 + ((p : ℤ_[p]) ^ (m + 1)) • (Z + (p : ℤ_[p]) • e) := by
  have hb := binom (smul_self (p := p) m Z) p
  rw [← Nat.cast_smul_eq_nsmul ℤ_[p]] at hb
  obtain ⟨e, he⟩ := mono (show m + 2 ≤ 2 * m by omega) hb
  refine ⟨e, ?_⟩
  rw [smul_add, smul_smul, ← pow_succ, show m + 1 + 1 = m + 2 by omega, ← he, pow_succ', mul_smul]
  abel

theorem SS_mono_of_two_le (Ga : Subgroup AAˣ) {m : ℕ} (hm : 2 ≤ m) : LevelResidueSet (p := p) Ga m ⊆ LevelResidueSet Ga (m + 1) := by
  rintro v ⟨g, hg, Z, hZ, rfl⟩
  obtain ⟨e, he⟩ := pth (p := p) hm Z
  refine ⟨g ^ p, Ga.pow_mem hg _, Z + (p : ℤ_[p]) • e, ?_, ?_⟩
  · rw [Units.val_pow_eq_pow_val, hZ, he]
  · rw [psi_iff, add_sub_cancel_left]
    have := smul_self (p := p) 1 e
    rwa [pow_one] at this

theorem stab (Ga : Subgroup AAˣ) : ∃ m₀, 2 ≤ m₀ ∧ ∀ m, m₀ ≤ m → LevelResidueSet (p := p) Ga m = LevelResidueSet Ga m₀ := by
  let a : ℕ →o Set (Module.Free.ChooseBasisIndex ℤ_[p] AA → ZMod p) :=
    ⟨fun n => LevelResidueSet Ga (n + 2), monotone_nat_of_le_succ (fun n => SS_mono_of_two_le Ga (by omega))⟩
  obtain ⟨n, hn⟩ := (wellFoundedGT_iff_monotone_chain_condition.1 inferInstance) a
  refine ⟨n + 2, by omega, fun m hm => ?_⟩
  have := hn (m - 2) (by omega)
  simp only [a, OrderHom.coe_mk, show m - 2 + 2 = m by omega] at this
  exact this.symm

theorem root_step (Ga : Subgroup AAˣ) {m₀ : ℕ} (h2 : 2 ≤ m₀)
    (hst : ∀ m, m₀ ≤ m → LevelResidueSet (p := p) Ga m = LevelResidueSet Ga m₀) {m : ℕ} (hm : m₀ ≤ m)
    (h : AAˣ) (hh : h ∈ Ga) (h1 : IsDivisibleByPrimePow p (m + 1) ((h : AA) - 1)) :
    ∃ g ∈ Ga, IsDivisibleByPrimePow p m ((g : AA) - 1) ∧ IsDivisibleByPrimePow p (m + 2) ((g : AA) ^ p - h) := by
  obtain ⟨W, hW⟩ := h1
  have hv : psi (p := p) W ∈ LevelResidueSet Ga (m + 1) := ⟨h, hh, W, by rw [← hW]; abel, rfl⟩
  rw [hst (m + 1) (by omega), ← hst m hm] at hv
  obtain ⟨g, hg, Z, hZ, hZW⟩ := hv
  refine ⟨g, hg, ⟨Z, by rw [hZ]; abel⟩, ?_⟩
  obtain ⟨e, he⟩ := pth (p := p) (show 2 ≤ m by omega) Z
  have hZW' := (psi_iff Z W).1 hZW
  have e1 : (g : AA) ^ p - h = ((p : ℤ_[p]) ^ (m + 1)) • ((Z - W) + (p : ℤ_[p]) • e) := by
    rw [hZ, he, smul_add, smul_add, smul_sub]
    rw [show (h : AA) = 1 + ((p : ℤ_[p]) ^ (m + 1)) • W by rw [← hW]; abel]
    abel
  rw [e1, show m + 2 = (m + 1) + 1 by omega]
  apply PadicDivisibilityBasic.smul_pow
  refine add hZW' ?_
  have := smul_self (p := p) 1 e
  rwa [pow_one] at this

end ResidueFiltrationStabilizes
end Hzk
end G
end PadicSections
