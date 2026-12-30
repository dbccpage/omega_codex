import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PoleOrders.RegularAwayFromPlace

noncomputable section

universe u

namespace PadicSections
namespace V

open B Classical

variable {L FL : Type u} [Field L] [Field FL] [Algebra L FL] (C : SinglePoleData L FL)

namespace SinglePoleData

def HasPoleOrderAwayRegular (f : FL) (k : ℕ) : Prop :=
  f ∈ RegularAwayFromPlace C.P ∧ f ≠ 0 ∧ C.P.1.valuation f = C.P.1.valuation C.t ^ (-(k : ℤ))

def d (i : Fin (C.m + 1)) : ℕ := Nat.find (C.classes i)

theorem d_spec (i : Fin (C.m + 1)) : C.d i % (C.m + 1) = i ∧ ∃ f, C.HasPoleOrderAwayRegular f (C.d i) := by
  obtain ⟨h1, f, hf, h0, hv⟩ := Nat.find_spec (C.classes i)
  exact ⟨h1, f, hf, h0, hv⟩

theorem d_min {i : Fin (C.m + 1)} {f : FL} {k : ℕ} (hf : C.HasPoleOrderAwayRegular f k) (hk : k % (C.m + 1) = i) :
    C.d i ≤ k :=
  Nat.find_min' (C.classes i) ⟨hk, f, hf.1, hf.2.1, hf.2.2⟩

theorem hasPoleOrderAwayRegular_one : C.HasPoleOrderAwayRegular 1 0 := ⟨C.one_mem, one_ne_zero, by simp⟩

theorem d_zero : C.d 0 = 0 := Nat.le_zero.1 (C.d_min C.hasPoleOrderAwayRegular_one (by simp))

def om (i : Fin (C.m + 1)) : FL := if (i : ℕ) = 0 then 1 else Classical.choose (C.d_spec i).2

theorem omega_zero_eq_one : C.om 0 = 1 := by simp [om]

theorem hasPoleOrderAwayRegular_om (i : Fin (C.m + 1)) : C.HasPoleOrderAwayRegular (C.om i) (C.d i) := by
  unfold om
  split_ifs with h
  · have hi : i = 0 := Fin.ext h
    subst hi; rw [C.d_zero]; exact C.hasPoleOrderAwayRegular_one
  · exact Classical.choose_spec (C.d_spec i).2

theorem hasPoleOrderAwayRegular_x : C.HasPoleOrderAwayRegular C.x (C.m + 1) := by
  refine ⟨C.xA, fun h => ?_, C.vx⟩
  have := C.vx
  rw [h, map_zero] at this
  exact zpow_ne_zero _ C.t0 this.symm

def e (a : ℕ × Fin (C.m + 1)) : FL := C.x ^ a.1 * C.om a.2

theorem hasPoleOrderAwayRegular_mul {f g : FL} {k l : ℕ} (hf : C.HasPoleOrderAwayRegular f k) (hg : C.HasPoleOrderAwayRegular g l) : C.HasPoleOrderAwayRegular (f * g) (k + l) := by
  refine ⟨C.mul_mem hf.1 hg.1, mul_ne_zero hf.2.1 hg.2.1, ?_⟩
  rw [map_mul, hf.2.2, hg.2.2, ← zpow_add₀ C.t0]
  congr 1; push_cast; ring

theorem hasPoleOrderAwayRegular_pow {f : FL} {k : ℕ} (hf : C.HasPoleOrderAwayRegular f k) (a : ℕ) : C.HasPoleOrderAwayRegular (f ^ a) (a * k) := by
  induction a with
  | zero => simpa using C.hasPoleOrderAwayRegular_one
  | succ a ih =>
    have := C.hasPoleOrderAwayRegular_mul ih hf
    rw [pow_succ]; convert this using 1; ring

theorem hasPoleOrderAwayRegular_monomial (a : ℕ × Fin (C.m + 1)) : C.HasPoleOrderAwayRegular (C.e a) (a.1 * (C.m + 1) + C.d a.2) :=
  C.hasPoleOrderAwayRegular_mul (C.hasPoleOrderAwayRegular_pow C.hasPoleOrderAwayRegular_x a.1) (C.hasPoleOrderAwayRegular_om a.2)

theorem hasPoleOrderAwayRegular_unique {f : FL} {k l : ℕ} (hk : C.HasPoleOrderAwayRegular f k) (hl : C.HasPoleOrderAwayRegular f l) : k = l := by
  have := zpow_inj_of_ne_zero_of_lt_one₂ C.t0 C.t1 (hk.2.2.symm.trans hl.2.2)
  omega

theorem e_inj {a b : ℕ × Fin (C.m + 1)}
    (h : a.1 * (C.m + 1) + C.d a.2 = b.1 * (C.m + 1) + C.d b.2) : a = b := by
  have h2 : a.2 = b.2 := by
    apply Fin.ext
    rw [← (C.d_spec a.2).1, ← (C.d_spec b.2).1]
    have := congrArg (· % (C.m + 1)) h
    simpa [Nat.mul_add_mod, Nat.add_comm, Nat.add_mul_mod_self_right] using this
  have h1 : a.1 = b.1 := by
    rw [h2] at h
    exact Nat.eq_of_mul_eq_mul_right (show 0 < C.m + 1 by omega) (by omega)
  exact Prod.ext h1 h2

end SinglePoleData

end V
end PadicSections

namespace PadicSections
namespace V

open B Classical

variable {L FL : Type u} [Field L] [Field FL] [Algebra L FL] (C : SinglePoleData L FL)

namespace SinglePoleData

def W : Submodule L FL := Submodule.span L (Set.range C.e)

theorem le_of_lt_pow {h : FL} {k : ℕ}
    (hh : C.P.1.valuation h < C.P.1.valuation C.t ^ (-((k + 1 : ℕ) : ℤ))) :
    C.P.1.valuation h ≤ C.P.1.valuation C.t ^ (-(k : ℤ)) := by
  by_cases h0 : h = 0
  · rw [h0, map_zero]; exact zero_le
  obtain ⟨l, hl⟩ := C.disc h h0
  rw [hl] at hh ⊢
  rw [zpow_le_zpow_iff_of_ne_zero_of_lt_one₂ C.t0 C.t1]
  by_contra hc
  exact absurd hh (not_lt.2 ((zpow_le_zpow_iff_of_ne_zero_of_lt_one₂ C.t0 C.t1).2 (by push_cast; omega)))

theorem e_zero : C.e (0, 0) = 1 := by simp [e, C.omega_zero_eq_one]

theorem descent (k : ℕ) : ∀ f ∈ RegularAwayFromPlace C.P,
    C.P.1.valuation f ≤ C.P.1.valuation C.t ^ (-(k : ℤ)) → f ∈ C.W := by
  induction k with
  | zero =>
    intro f hf hle
    obtain ⟨c, rfl⟩ := C.const_of_le hf (by simpa using hle)
    have : algebraMap L FL c = c • C.e (0, 0) := by rw [C.e_zero, Algebra.algebraMap_eq_smul_one]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  | succ k ih =>
    intro f hf hle
    by_cases hlt : C.P.1.valuation f ≤ C.P.1.valuation C.t ^ (-(k : ℤ))
    · exact ih f hf hlt
    have hf0 : f ≠ 0 := by
      rintro rfl; rw [map_zero] at hlt; exact hlt zero_le
    obtain ⟨j, hj⟩ := C.disc f hf0
    rw [hj] at hle hlt
    rw [zpow_le_zpow_iff_of_ne_zero_of_lt_one₂ C.t0 C.t1] at hle hlt
    have hjk : j = -((k + 1 : ℕ) : ℤ) := by push_cast at hle ⊢; omega
    have hfp : C.HasPoleOrderAwayRegular f (k + 1) := ⟨hf, hf0, by rw [hj, hjk]⟩
    set i : Fin (C.m + 1) := ⟨(k + 1) % (C.m + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ with hi
    have hdi : C.d i ≤ k + 1 := C.d_min hfp rfl
    have hmod : C.d i % (C.m + 1) = (k + 1) % (C.m + 1) := (C.d_spec i).1
    have hdvd : (C.m + 1) ∣ (k + 1 - C.d i) :=
      (Nat.modEq_iff_dvd' hdi).1 hmod
    set a := (k + 1 - C.d i) / (C.m + 1) with ha
    have hak : a * (C.m + 1) + C.d i = k + 1 := by
      rw [ha, Nat.div_mul_cancel hdvd]; omega
    have hg := C.hasPoleOrderAwayRegular_monomial (a, i)
    simp only at hg
    rw [hak] at hg
    set g := C.e (a, i) with hgdef
    have hgW : g ∈ C.W := Submodule.subset_span ⟨_, rfl⟩
    have hvg : C.P.1.valuation g ≠ 0 := by
      rw [hg.2.2]; exact zpow_ne_zero _ C.t0
    have hq : C.P.1.valuation (f / g) = 1 := by
      rw [map_div₀, hfp.2.2, hg.2.2, div_self (zpow_ne_zero _ C.t0)]
    obtain ⟨c, hc⟩ := C.res (f / g) ((C.P.1.valuation_le_one_iff _).1 hq.le)
    have hfe : f - c • g = g * (f / g - algebraMap L FL c) := by
      rw [Algebra.smul_def, mul_sub, mul_div_cancel₀ _ hg.2.1]; ring
    have hlt2 : C.P.1.valuation (f - c • g) < C.P.1.valuation C.t ^ (-((k + 1 : ℕ) : ℤ)) := by
      rw [hfe, map_mul, ← hg.2.2]
      exact mul_lt_of_lt_one_right (zero_lt_iff.2 hvg) hc
    have hh := ih (f - c • g) (C.sub_mem hf (C.smul_mem hg.1 c)) (C.le_of_lt_pow hlt2)
    have : f = (f - c • g) + c • g := by ring
    rw [this]
    exact C.W.add_mem hh (C.W.smul_mem c hgW)

theorem A0_le {f : FL} (hf : f ∈ RegularAwayFromPlace C.P) : f ∈ C.W := by
  by_cases h0 : f = 0
  · rw [h0]; exact C.W.zero_mem
  obtain ⟨k, hk⟩ := C.nonneg hf h0
  exact C.descent k f hf hk.le

end SinglePoleData

end V
end PadicSections
