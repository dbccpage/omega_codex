import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.AutomorphismFiltration.Statements
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.Lemmas

noncomputable section

namespace PadicSections
namespace G
namespace AutFiltrationInduction

open NrLE GenusZeroNumberField

theorem character_eq_one_of_mem_other_index {l : ℕ} [Fact l.Prime] {D : Type} [Group D] [TopologicalSpace D]
    [IsTopologicalGroup D] {I : Type} [DecidableEq I] {x : I → D}
    {ch : I → D →* Multiplicative ℤ_[l]} (hAb2 : IsDualCharacterFamily₂ l x ch) {i m : I} (hm : m ≠ i) {z : D}
    (hz : z ∈ ZpowersClosure x m) : ch i z = 1 := by
  have hle : Subgroup.zpowers (x m) ≤ (ch i).ker := by
    rw [Subgroup.zpowers_le, MonoidHom.mem_ker, hAb2.2.1 i m, if_neg (Ne.symm hm)]
  have hcl : IsClosed (((ch i).ker : Subgroup D) : Set D) := by
    have e : (((ch i).ker : Subgroup D) : Set D) = ch i ⁻¹' {1} := by
      ext w; simp
    rw [e]
    exact isClosed_singleton.preimage (hAb2.1 i)
  exact Subgroup.topologicalClosure_minimal _ hle hcl hz

theorem character_conjugator_unique {l : ℕ} [Fact l.Prime] {D : Type} [Group D] [TopologicalSpace D]
    [IsTopologicalGroup D] {I : Type} [DecidableEq I] {x : I → D}
    {ch : I → D →* Multiplicative ℤ_[l]} (hCe : Ce x) (hAb2 : IsDualCharacterFamily₂ l x ch) {de : D ≃ₜ* D}
    {f f' : I → D} (hf : ∀ i, de (x i) = f i * x i * (f i)⁻¹)
    (hf' : ∀ i, de (x i) = f' i * x i * (f' i)⁻¹) {i m : I} (hm : m ≠ i) :
    ch i (f m) = ch i (f' m) := by
  have hc := inv_mul_mem_centralizer_of_conj_eq ((hf m).symm.trans (hf' m))
  have hz := character_eq_one_of_mem_other_index hAb2 hm (hCe m hc)
  have e : f' m = f m * ((f m)⁻¹ * f' m) := by group
  rw [e, map_mul, hz, mul_one]

theorem padicInt_eq_zero_of_norm_le_zpow {l : ℕ} [Fact l.Prime] (u : ℤ_[l]) (h : ∀ N : ℕ, ‖u‖ ≤ (l : ℝ) ^ (-(N : ℤ))) :
    u = 0 := by
  have hl : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have ht : Filter.Tendsto (fun N : ℕ => ((l : ℝ)⁻¹) ^ N) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hl)
  have : ‖u‖ ≤ 0 := ge_of_tendsto' ht (fun N => by
    rw [inv_pow, ← zpow_natCast, ← zpow_neg]; exact h N)
  exact norm_le_zero_iff.mp this

theorem padicInt_natCast_sub_one_eq_intCast {l : ℕ} [Fact l.Prime] (Q : ℕ) :
    ((Q : ℤ_[l]) - 1) = (((Q : ℤ) - 1 : ℤ) : ℤ_[l]) := by push_cast; rfl

theorem pow_dvd_sub_one_of_norm_lt {l : ℕ} [Fact l.Prime] {Q N : ℕ}
    (h : ‖(Q : ℤ_[l]) - 1‖ < (l : ℝ) ^ (-(N : ℤ) + 1)) : (l : ℤ) ^ N ∣ (Q : ℤ) - 1 := by
  rw [PadicInt.norm_lt_pow_iff_norm_le_pow_sub_one, show -(N : ℤ) + 1 - 1 = -(N : ℤ) by ring,
    padicInt_natCast_sub_one_eq_intCast] at h
  exact_mod_cast PadicInt.norm_int_le_pow_iff_dvd.mp h

theorem norm_one_sub_le_of_pow_dvd {l : ℕ} [Fact l.Prime] {Q N : ℕ} (h : (l : ℤ) ^ N ∣ (Q : ℤ) - 1) :
    ‖1 - (Q : ℤ_[l])‖ ≤ (l : ℝ) ^ (-(N : ℤ)) := by
  rw [norm_sub_rev, padicInt_natCast_sub_one_eq_intCast]
  exact PadicInt.norm_int_le_pow_iff_dvd.mpr (by exact_mod_cast h)

end AutFiltrationInduction
end G
end PadicSections
