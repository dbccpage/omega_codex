import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.Imprimitivity.OrbitVanishing
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.Imprimitivity.DirectSumAdditivity

namespace PadicSections
namespace G

open Module

variable {k : Type} [Field k] {M : Type} [AddCommGroup M] [Module k M]

theorem weightedEigenvalueCount_sup_eq_sum_fixed [FiniteDimensional k M] [IsAlgClosed k] (N : ℕ) (hN : (N : k) ≠ 0)
    (t : k → ℂ)
    (htm : ∀ x y : k, x ^ N = 1 → y ^ N = 1 → t (x * y) = t x * t y)
    (hti : ∀ x y : k, x ^ N = 1 → y ^ N = 1 → t x = t y → x = y)
    {G ι : Type} [Group G] [DecidableEq ι] [MulAction G ι] (g : G) (hgN : g ^ N = 1)
    (Y : ι → Submodule k M) (hind : iSupIndep Y) (htop : iSup Y = ⊤) (f : Module.End k M)
    (hf : ∀ i, ∀ v ∈ Y i, f v ∈ Y (g • i)) :
    ∀ S : Finset ι, (∀ i ∈ S, g • i ∈ S) →
      WeightedEigenvalueCount N t (S.sup Y) f =
        ∑ i ∈ S.filter (fun i => g • i = i), WeightedEigenvalueCount N t (Y i) f := by
  classical
  have hN0 : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; simp at hN)
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
  intro hS
  rcases S.eq_empty_or_nonempty with hSe | ⟨i0, hi0⟩
  · subst hSe
    simp [weightedEigenvalueCount_bot]
  set l := Function.minimalPeriod (g • ·) i0 with hldef
  have hlN : l ∣ N := MulAction.pow_smul_eq_iff_minimalPeriod_dvd.mp (by rw [hgN, one_smul])
  have hl0 : 0 < l := by
    rcases Nat.eq_zero_or_pos l with h | h
    · rw [h, zero_dvd_iff] at hlN; omega
    · exact h
  have hpl : g ^ l • i0 = i0 := MulAction.pow_smul_eq_iff_minimalPeriod_dvd.mpr dvd_rfl
  set O := (Finset.range l).image (fun j => g ^ j • i0) with hO
  have hpowS : ∀ j : ℕ, g ^ j • i0 ∈ S := by
    intro j
    induction j with
    | zero => simpa using hi0
    | succ j ihj => rw [pow_succ', mul_smul]; exact hS _ ihj
  have hOS : O ⊆ S := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact hpowS j
  have hmemO : ∀ j, j < l → g ^ j • i0 ∈ O := fun j hj =>
    Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
  have hOst : ∀ i ∈ O, g • i ∈ O := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    rw [Finset.mem_range] at hj
    rw [← mul_smul, ← pow_succ']
    rcases Nat.lt_or_ge (j + 1) l with h | h
    · exact hmemO _ h
    · have : j + 1 = l := by omega
      rw [this, hpl]
      simpa using hmemO 0 hl0
  have hpre : ∀ i, g • i ∈ O → i ∈ O := by
    intro i hi
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hi
    rw [Finset.mem_range] at hj
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0
      have : g • i = g • (g ^ (l - 1) • i0) := by
        rw [← hji, ← mul_smul, ← pow_succ', Nat.sub_add_cancel hl0, hpl, pow_zero, one_smul]
      rw [smul_left_cancel_iff] at this
      rw [this]
      exact hmemO _ (by omega)
    · have : g • i = g • (g ^ (j - 1) • i0) := by
        rw [← hji, ← mul_smul, ← pow_succ', Nat.sub_add_cancel hpos]
      rw [smul_left_cancel_iff] at this
      rw [this]
      exact hmemO _ (by omega)
  have hSO : ∀ i ∈ S \ O, g • i ∈ S \ O := by
    intro i hi
    rw [Finset.mem_sdiff] at hi ⊢
    exact ⟨hS i hi.1, fun h => hi.2 (hpre i h)⟩
  have hi0O : i0 ∈ O := by simpa using hmemO 0 hl0
  have hlt : S \ O ⊂ S := Finset.sdiff_ssubset hOS ⟨i0, hi0O⟩
  have hsplit : S = O ∪ (S \ O) := (Finset.union_sdiff_of_subset hOS).symm
  have hind' := hind.supIndep' S
  have hdisj : Disjoint (O.sup Y) ((S \ O).sup Y) :=
    hind'.disjoint_sup_sup hOS Finset.sdiff_subset Finset.disjoint_sdiff
  rw [hsplit, Finset.sup_union, weightedEigenvalueCount_sup_of_disjoint N t f _ _ (apply_mem_finsetSup_of_smul_stable g Y f hf O hOst)
    (apply_mem_finsetSup_of_smul_stable g Y f hf _ hSO) hdisj, Finset.filter_union,
    Finset.sum_union (Finset.disjoint_filter_filter Finset.disjoint_sdiff), ih _ hlt hSO]
  congr 1
  rcases Nat.lt_or_ge 1 l with h1 | h1
  · rw [weightedEigenvalueCount_orbit_sup_eq_zero N hN t htm hti g hgN Y hind htop f hf i0 h1]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    exfalso
    rw [Finset.mem_filter] at hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi.1
    have h2 : g ^ j • (g • i0) = g ^ j • i0 := by
      rw [← mul_smul, ← pow_succ, pow_succ', mul_smul]
      exact hi.2
    rw [smul_left_cancel_iff] at h2
    have h3 : l ∣ 1 := MulAction.pow_smul_eq_iff_minimalPeriod_dvd.mp (by rw [pow_one]; exact h2)
    have := Nat.le_of_dvd one_pos h3
    omega
  · have hl1 : l = 1 := by omega
    have hfix : g • i0 = i0 := by simpa [hl1] using hpl
    have hOs : O = {i0} := by
      rw [hO, hl1]
      simp
    rw [hOs, Finset.sup_singleton, Finset.filter_singleton, if_pos hfix, Finset.sum_singleton]

theorem weightedEigenvalueCount_top_eq_sum_fixed [FiniteDimensional k M] [IsAlgClosed k] (N : ℕ) (hN : (N : k) ≠ 0)
    (t : k → ℂ)
    (htm : ∀ x y : k, x ^ N = 1 → y ^ N = 1 → t (x * y) = t x * t y)
    (hti : ∀ x y : k, x ^ N = 1 → y ^ N = 1 → t x = t y → x = y)
    {G ι : Type} [Group G] [Fintype ι] [DecidableEq ι] [MulAction G ι] (g : G) (hgN : g ^ N = 1)
    (Y : ι → Submodule k M) (hind : iSupIndep Y) (htop : iSup Y = ⊤) (f : Module.End k M)
    (hf : ∀ i, ∀ v ∈ Y i, f v ∈ Y (g • i)) :
    WeightedEigenvalueCount N t ⊤ f =
      ∑ i ∈ Finset.univ.filter (fun i => g • i = i), WeightedEigenvalueCount N t (Y i) f := by
  have h := weightedEigenvalueCount_sup_eq_sum_fixed N hN t htm hti g hgN Y hind htop f hf Finset.univ
    (fun i _ => Finset.mem_univ _)
  rwa [Finset.sup_univ_eq_iSup, htop] at h

end G
end PadicSections
