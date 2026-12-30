import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.AcyclicModules.NormsAugmentation

set_option autoImplicit false

namespace ArtinAllFieldsLemmas.NakayamaRimLemma

open Finsupp
open scoped Classical

variable {F : Type} [Group F] [Fintype F]

def Good {A : Type} [AddCommGroup A] (ρ : Representation ℤ F A) (H : Subgroup F) : Prop :=
  ∀ a, SubgroupNormMap ρ H a = 0 → a ∈ Aug ρ H

noncomputable def PowerSumMap {A : Type} [AddCommGroup A] (ρ : Representation ℤ F A) (t : F) (p : ℕ) :
    A →ₗ[ℤ] A :=
  ∑ j ∈ Finset.range p, ρ (t ^ j)

variable {A M0 M1 : Type} [AddCommGroup A] [AddCommGroup M0] [AddCommGroup M1]

theorem rep_geomSum_sub (ρ : Representation ℤ F A) (t : F) (p : ℕ) (x : A) :
    ρ t (PowerSumMap ρ t p x) - PowerSumMap ρ t p x = ρ (t ^ p) x - x := by
  have h := Finset.sum_range_sub (fun j => ρ (t ^ j) x) p
  simp only [pow_zero, map_one, Module.End.one_apply] at h
  rw [← h, Finset.sum_sub_distrib]
  simp [PowerSumMap, pow_succ', map_mul]

theorem geomSum_rep (ρ : Representation ℤ F A) (t : F) (p : ℕ) (x : A) :
    PowerSumMap ρ t p (ρ t x) = ρ t (PowerSumMap ρ t p x) := by
  simp only [PowerSumMap, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Module.End.mul_apply, ← map_mul, ← pow_succ, pow_succ', map_mul, Module.End.mul_apply]

theorem subgroupNorm_geomSum (ρ : Representation ℤ F A) {Q : Subgroup F} {t : F}
    (ht : ∀ q, q ∈ Q ↔ t * q * t⁻¹ ∈ Q) (p : ℕ) (x : A) :
    SubgroupNormMap ρ Q (PowerSumMap ρ t p x) = PowerSumMap ρ t p (SubgroupNormMap ρ Q x) := by
  have h : ∀ (j : ℕ) (y : A), SubgroupNormMap ρ Q (ρ (t ^ j) y) = ρ (t ^ j) (SubgroupNormMap ρ Q y) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro y
      rw [pow_succ', map_mul, Module.End.mul_apply, Module.End.mul_apply, ← rep_subgroupNorm_of_normalises ρ ht, ih]
  simp [PowerSumMap, map_sum, h, -map_pow]

theorem map_geomSum {ρA : Representation ℤ F A} {ρB : Representation ℤ F M0} (e : A →ₗ[ℤ] M0)
    (he : ∀ g x, e (ρA g x) = ρB g (e x)) (t : F) (p : ℕ) (x : A) :
    e (PowerSumMap ρA t p x) = PowerSumMap ρB t p (e x) := by
  simp [PowerSumMap, he, -map_pow]

theorem step {H Q : Subgroup F} {t : F} {p : ℕ} (hQH : Q ≤ H) (htH : t ∈ H) (htp : t ^ p ∈ Q)
    (ht : ∀ q, q ∈ Q ↔ t * q * t⁻¹ ∈ Q) (hdec : ∀ g ∈ H, ∃ q ∈ Q, ∃ j : ℕ, g = q * t ^ j)
    (hsum : ∀ (M : Type) [AddCommGroup M] (ρ : Representation ℤ F M) (x : M),
      SubgroupNormMap ρ H x = SubgroupNormMap ρ Q (PowerSumMap ρ t p x))
    {ρA : Representation ℤ F A} {ρ0 : Representation ℤ F M0} {ρ1 : Representation ℤ F M1}
    (e : M0 →ₗ[ℤ] A) (he : ∀ g x, e (ρ0 g x) = ρA g (e x)) (hes : ∀ a, ∃ y, e y = a)
    (e1 : M1 →ₗ[ℤ] M0) (he1 : ∀ g x, e1 (ρ1 g x) = ρ0 g (e1 x))
    (hrange : ∀ x, e x = 0 → ∃ y, e1 y = x) (hee : ∀ y, e (e1 y) = 0)
    (σ0 : M0 →ₗ[ℤ] M0) (hσ0 : Tr ρ0 H σ0) (σ1 : M1 →ₗ[ℤ] M1) (hσ1 : Tr ρ1 H σ1)
    (l0 : ∀ x, SubgroupNormMap ρ0 Q x = 0 → e x = 0 → ∃ y, SubgroupNormMap ρ1 Q y = 0 ∧ e1 y = x)
    (l1 : ∀ (L : Submodule ℤ M1) (x : M1), SubgroupNormMap ρ1 H x = 0 → e1 x = 0 →
      (∀ g ∈ H, ∀ z, e1 z = 0 → ρ1 g z - z ∈ L) → x ∈ L)
    (ih : Good ρA Q) : Good ρA H := by
  intro a ha
  obtain ⟨y0, hy0⟩ := hes a
  have hSa : PowerSumMap ρA t p a ∈ Submodule.map e (LinearMap.ker (SubgroupNormMap ρ0 Q)) := by
    refine (Submodule.span_le.2 ?_) (ih _ (by rw [← hsum A ρA]; exact ha))
    rintro _ ⟨g, hg, x, rfl⟩
    obtain ⟨y, rfl⟩ := hes x
    exact ⟨ρ0 g y - y, by simp [nm_smul ρ0 hg], by simp [he]⟩
  obtain ⟨q0, hq0, hq0e⟩ := hSa
  have hq0' : SubgroupNormMap ρ0 Q q0 = 0 := hq0
  obtain ⟨y1, hy1⟩ := hrange (PowerSumMap ρ0 t p y0 - q0) (by
    rw [map_sub, map_geomSum e he, hy0, hq0e, sub_self])
  have hv : SubgroupNormMap ρ0 Q (ρ0 t (e1 y1) - e1 y1) = 0 := by
    have h3 : ρ0 t (PowerSumMap ρ0 t p y0 - q0) - (PowerSumMap ρ0 t p y0 - q0)
        = (ρ0 (t ^ p) y0 - y0) - (ρ0 t q0 - q0) := by
      rw [← rep_geomSum_sub, map_sub]
      abel
    rw [hy1, h3, map_sub, map_sub, map_sub, nm_smul ρ0 htp, ← rep_subgroupNorm_of_normalises ρ0 ht q0, hq0',
      map_zero]
    simp
  obtain ⟨q1, hq1, hq1e⟩ := l0 _ hv (by rw [map_sub, he, hee, map_zero, sub_zero])
  have hk : ρ1 t y1 - y1 - q1 ∈
      Submodule.map (ρ1 t - LinearMap.id) (LinearMap.ker e1) ⊔ LinearMap.ker (SubgroupNormMap ρ1 Q) := by
    refine l1 _ _ ?_ (by rw [map_sub, map_sub, he1, hq1e, sub_self]) ?_
    · rw [map_sub, map_sub, nm_smul ρ1 htH, sub_self, zero_sub, hsum M1 ρ1, subgroupNorm_geomSum ρ1 ht, hq1,
        map_zero, neg_zero]
    · intro g hg z hz
      obtain ⟨q, hq, j, rfl⟩ := hdec g hg
      have h1 : ρ1 (q * t ^ j) z - z =
          (ρ1 t (PowerSumMap ρ1 t j z) - PowerSumMap ρ1 t j z) + (ρ1 q (ρ1 (t ^ j) z) - ρ1 (t ^ j) z) := by
        rw [rep_geomSum_sub, map_mul, Module.End.mul_apply]
        abel
      rw [h1]
      refine Submodule.add_mem_sup ⟨PowerSumMap ρ1 t j z, ?_, by simp⟩ ?_
      · simp [map_geomSum e1 he1, hz]
      · simp [nm_smul ρ1 hq]
  obtain ⟨_, ⟨z, hz, rfl⟩, r, hr, hzr⟩ := Submodule.mem_sup.1 hk
  have hz' : e1 z = 0 := hz
  have hr' : SubgroupNormMap ρ1 Q r = 0 := hr
  have hw : SubgroupNormMap ρ1 Q (ρ1 t (y1 - z) - (y1 - z)) = 0 := by
    have h2 : ρ1 t (y1 - z) - (y1 - z) = r + q1 := by
      simp only [LinearMap.sub_apply, LinearMap.id_apply] at hzr
      have h4 : q1 = ρ1 t y1 - y1 - (ρ1 t z - z + r) := by
        rw [hzr]
        abel
      rw [map_sub, h4]
      abel
    rw [h2, map_add, hr', hq1, add_zero]
  have hwt : ρ1 t (SubgroupNormMap ρ1 Q (y1 - z)) = SubgroupNormMap ρ1 Q (y1 - z) := by
    rw [rep_subgroupNorm_of_normalises ρ1 ht, ← sub_eq_zero, ← map_sub, hw]
  have hfix : ∀ g ∈ H, ρ1 g (SubgroupNormMap ρ1 Q (y1 - z)) = SubgroupNormMap ρ1 Q (y1 - z) := by
    intro g hg
    obtain ⟨q, hq, j, rfl⟩ := hdec g hg
    have hj : ρ1 (t ^ j) (SubgroupNormMap ρ1 Q (y1 - z)) = SubgroupNormMap ρ1 Q (y1 - z) := by
      induction j with
      | zero => simp
      | succ j ihj =>
        rw [pow_succ, map_mul, Module.End.mul_apply, hwt]
        exact ihj (Subgroup.mul_mem _ (hQH hq) (H.pow_mem htH j))
    rw [map_mul, Module.End.mul_apply, hj, rep_subgroupNorm_of_mem ρ1 hq]
  have hN : SubgroupNormMap ρ0 H (y0 - e1 (σ1 (SubgroupNormMap ρ1 Q (y1 - z)))) = 0 := by
    rw [map_sub, ← map_subgroupNorm e1 he1, subgroupNorm_eq_of_fixed hσ1 hfix, map_subgroupNorm e1 he1, map_sub, hz', sub_zero,
      hy1, map_sub, hq0', sub_zero, hsum M0 ρ0, sub_self]
  have hmem : e (y0 - e1 (σ1 (SubgroupNormMap ρ1 Q (y1 - z)))) ∈ Aug ρA H := by
    have hle : Aug ρ0 H ≤ Submodule.comap e (Aug ρA H) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨g, hg, x, rfl⟩
      simpa [he] using sub_mem_aug ρA hg (e x)
    exact hle (mem_augmentation_of_subgroupNorm_eq_zero hσ0 hN)
  simpa [hy0, hee] using hmem

end ArtinAllFieldsLemmas.NakayamaRimLemma
