import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionCosetCover.IteratedDifferences

noncomputable section

open Classical

namespace PadicSections.G.Mv

section Chain2

variable {G : Type} [AddCommGroup G]

theorem key_smul_sub_mem_of_iterate_sub_mem {l : ℕ} {R S : AddSubgroup G} {h : G →+ G} (hh : IsTrivialOnSquareTorsion l R S h) {y : G}
    (hy : y ∈ R) (htor : ∀ y ∈ R, ∃ j : ℕ, l ^ j • y = 0) (ha : h y - y ∉ S)
    (hD : AddMonoidHomIterate h l y - y ∈ S) : l • (h y - y) ∈ S := by
  have hBR : (∑ i ∈ Finset.range l, (AddMonoidHomIterate h i y - y)) ∈ R :=
    R.sum_mem fun i _ => iterate_sub_mem₂ hh hy i
  have hBlv : ∀ e, l ^ e • (h y - y) ∈ S →
      l ^ e • (∑ i ∈ Finset.range l, (AddMonoidHomIterate h i y - y)) ∈ S := by
    intro e he
    rw [Finset.smul_sum]
    exact S.sum_mem fun i _ => pow_smul_iterate_sub_mem hh y e he i
  have hid := iterate_sub_eq_nsmul_add_sum h y l
  have haR : h y - y ∈ R := R.sub_mem (hh.1 y hy) hy
  have hex : ∃ e, l ^ e • (h y - y) ∈ S := by
    obtain ⟨j, hj⟩ := htor _ haR
    exact ⟨j, by rw [hj]; exact S.zero_mem⟩
  by_contra hla
  have hmin := Nat.find_spec hex
  have he0 : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0, pow_zero, one_smul] at hmin
    exact ha hmin
  have he1 : Nat.find hex ≠ 1 := by
    intro h1
    rw [h1, pow_one] at hmin
    exact hla hmin
  obtain ⟨e', he'⟩ : ∃ e', Nat.find hex = e' + 2 := ⟨Nat.find hex - 2, by omega⟩
  have hδ : h (l ^ e' • (∑ i ∈ Finset.range l, (AddMonoidHomIterate h i y - y))) -
      l ^ e' • (∑ i ∈ Finset.range l, (AddMonoidHomIterate h i y - y)) ∈ S := by
    refine hh.2.2 _ (R.nsmul_mem hBR _) ?_
    rw [smul_smul, ← pow_add, add_comm, ← he']
    exact hBlv _ hmin
  have hlt : e' + 1 < Nat.find hex := by omega
  apply Nat.find_min hex hlt
  have e2 : l ^ (e' + 1) • (h y - y) = l ^ e' • (AddMonoidHomIterate h l y - y) -
      (h (l ^ e' • (∑ i ∈ Finset.range l, (AddMonoidHomIterate h i y - y))) -
        l ^ e' • (∑ i ∈ Finset.range l, (AddMonoidHomIterate h i y - y))) := by
    rw [hid, map_nsmul]
    simp only [smul_add, smul_sub, pow_succ, mul_smul]
    abel
  rw [e2]
  exact S.sub_mem (S.nsmul_mem hD _) hδ

theorem pow_smul_iterate_sub_mem₂ {l : ℕ} {R S : AddSubgroup G} {h : G →+ G} (hh : IsTrivialOnSquareTorsion l R S h) {y : G}
    (hy : y ∈ R) (e : ℕ) (ha : l ^ (e + 1) • (h y - y) ∈ S) : l ^ e • (AddMonoidHomIterate h l y - y) ∈ S := by
  have hBR : (∑ i ∈ Finset.range l, (AddMonoidHomIterate h i y - y)) ∈ R :=
    R.sum_mem fun i _ => iterate_sub_mem₂ hh hy i
  have hB : l ^ (e + 1) • (∑ i ∈ Finset.range l, (AddMonoidHomIterate h i y - y)) ∈ S := by
    rw [Finset.smul_sum]
    exact S.sum_mem fun i _ => pow_smul_iterate_sub_mem hh y _ ha i
  have e3 : l ^ e • (AddMonoidHomIterate h l y - y) = l ^ e • (l • (h y - y)) +
      (h (l ^ e • (∑ i ∈ Finset.range l, (AddMonoidHomIterate h i y - y))) -
        l ^ e • (∑ i ∈ Finset.range l, (AddMonoidHomIterate h i y - y))) := by
    rw [iterate_sub_eq_nsmul_add_sum, map_nsmul]
    simp only [smul_add, smul_sub]
  rw [e3]
  refine S.add_mem ?_ (hh.2.2 _ (R.nsmul_mem hBR _) ?_)
  · rw [smul_smul, ← pow_succ]
    exact ha
  · rw [smul_smul, ← pow_add, show 2 + e = 1 + (e + 1) by omega, pow_add, pow_one, mul_smul]
    exact S.nsmul_mem hB l

theorem torsionCosetCover_sixth_lemma : BoF := by
  intro G _ l hl R S hSR htor f hfR hfS hf2 y hyR hy
  have hH : IsTrivialOnSquareTorsion l R S f := ⟨hfR, hfS, hf2⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ → G, ∀ j, d j = AddMonoidHomIterate f (l ^ j) y - y := ⟨_, fun _ => rfl⟩
  have hd_succ : ∀ j, AddMonoidHomIterate (AddMonoidHomIterate f (l ^ j)) l y - y = d (j + 1) := by
    intro j
    rw [hd, pow_succ, addMonoidHomIterate_mul]
  have hd0 : d 0 = f y - y := by
    rw [hd, pow_zero]
    rfl
  obtain ⟨e₀, he₀⟩ := htor _ (R.sub_mem (hfR y hyR) hyR)
  have hlv : ∀ j, j ≤ e₀ → l ^ (e₀ - j) • d j ∈ S := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [hd0, Nat.sub_zero, he₀]
      exact S.zero_mem
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 : e₀ - j = (e₀ - (j + 1)) + 1 := by omega
      rw [h2, hd] at h1
      rw [← hd_succ]
      exact pow_smul_iterate_sub_mem₂ (isTrivialOnSquareTorsion_iterate hH (l ^ j)) hyR _ h1
  have hex : ∃ j, d j ∈ S := ⟨e₀, by
    have := hlv e₀ le_rfl
    rwa [Nat.sub_self, pow_zero, one_smul] at this⟩
  have hJ0 : Nat.find hex ≠ 0 := by
    intro h0
    have := Nat.find_spec hex
    rw [h0, hd0] at this
    exact hy this
  obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hdj : d j ∉ S := Nat.find_min hex (by omega)
  have hdj1 : d (j + 1) ∈ S := by
    rw [← hj]
    exact Nat.find_spec hex
  rw [hd] at hdj
  refine ⟨l ^ j, ?_, ?_⟩
  · rw [← addMonoidHomIterate_coe]
    exact key_smul_sub_mem_of_iterate_sub_mem (isTrivialOnSquareTorsion_iterate hH (l ^ j)) hyR htor hdj (by rw [hd_succ]; exact hdj1)
  · rw [← addMonoidHomIterate_coe]
    exact hdj

end Chain2

end PadicSections.G.Mv
