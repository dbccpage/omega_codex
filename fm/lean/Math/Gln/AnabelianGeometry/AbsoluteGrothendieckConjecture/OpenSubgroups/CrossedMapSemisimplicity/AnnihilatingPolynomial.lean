import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.CrossedMapSemisimplicity.CrossedMaps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.CrossedMapSemisimplicity.FreeSystemGenerates

namespace AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.CrossedMapSemisimplicity
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section

variable (p : ℕ) [Fact p.Prime]

section Group
variable {F : Type} [Group F] [TopologicalSpace F]

theorem trivial_mod_subgroup_mulAut_pow (T : MulAut F) (N : Subgroup F) (h : Triv (T : F → F) N) :
    ∀ k : ℕ, Triv ((T ^ k : MulAut F) : F → F) N := by
  intro k
  induction k with
  | zero => intro x; simp [N.one_mem]
  | succ k ih =>
    intro x
    rw [pow_succ, MulAut.mul_apply]
    have := N.mul_mem (h x) (ih (T x))
    convert this using 1
    group

theorem continuous_mulAut_pow₅ (φ : MulAut F) (h : Continuous (φ : F → F)) :
    ∀ k : ℕ, Continuous ((φ ^ k : MulAut F) : F → F) := by
  intro k
  induction k with
  | zero =>
    have : ((φ ^ 0 : MulAut F) : F → F) = id := by ext x; simp
    rw [this]; exact continuous_id
  | succ k ih =>
    have : ((φ ^ (k + 1) : MulAut F) : F → F) = (φ ^ k : MulAut F) ∘ φ := by
      ext x; simp [pow_succ, MulAut.mul_apply]
    rw [this]; exact ih.comp h

theorem mulAut_pow_apply_of_apply_eq_pow (φ : MulAut F) (g : F) (m : ℕ) (h : φ g = g ^ m) :
    ∀ k : ℕ, (φ ^ k : MulAut F) g = g ^ (m ^ k) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, MulAut.mul_apply, h, map_pow, ih, ← pow_mul, pow_succ]

variable (V N : Subgroup F) [hN : N.Normal]

theorem funLeft_mem_cosetCrossedMaps (Ph : MulAut F) (hPh : Continuous (Ph : F → F)) (hNV : N ≤ V)
    (htr : Triv (Ph : F → F) N) {c : F → F → ℤ_[p]} (hc : c ∈ cosetCrossedMaps p V) :
    LinearMap.funLeft ℤ_[p] (F → ℤ_[p]) (Ph : F → F) c ∈ cosetCrossedMaps p V := by
  obtain ⟨h1, h2, h3⟩ := hc
  refine ⟨fun g h t => ?_, fun g t t' ht => h2 _ t t' ht, fun t => (h3 t).comp hPh⟩
  simp only [LinearMap.funLeft_apply, map_mul]
  rw [h1]
  congr 1
  apply h2
  have h' := hN.conj_mem _ (hN.conj_mem _ (htr g) g) t⁻¹
  apply hNV
  convert h' using 1
  group

theorem aeval_funLeft_quadratic_apply_eq_zero (hNV : N ≤ V) (Ph : MulAut F)
    (hstab : ∀ c ∈ cosetCrossedMaps p V, LinearMap.funLeft ℤ_[p] (F → ℤ_[p]) (Ph : F → F) c ∈ cosetCrossedMaps p V)
    {x : F} {e U s : ℕ} (hz : x ^ e ∈ N) (hU : U = 1 + e * s) (hx : Ph x = x ^ U)
    {c : F → F → ℤ_[p]} (hc : c ∈ cosetCrossedMaps p V) (t : F) :
    aeval (LinearMap.funLeft ℤ_[p] (F → ℤ_[p]) (Ph : F → F))
      ((X - C 1) * (X - C (U : ℤ_[p])) : ℤ_[p][X]) c x t = 0 := by
  have hTc := hstab c hc
  have hA := crossedMap_pow_one_add_mul p N hNV hc (s := s) hz t
  have hB := crossedMap_pow_one_add_mul p N hNV hTc (s := s) hz t
  have hz' : Ph (x ^ e) = (x ^ e) ^ U := by rw [map_pow, hx, ← pow_mul, ← pow_mul, mul_comm]
  have hC := crossedMap_pow_of_mem p N hNV hc hz U t
  rw [← hU] at hA hB
  simp only [LinearMap.funLeft_apply] at hB
  rw [hz', hC, hx] at hB
  simp only [map_mul, map_sub, aeval_X, aeval_C, map_one, Module.End.mul_apply,
    LinearMap.sub_apply, Module.algebraMap_end_apply, LinearMap.funLeft_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Module.End.one_apply]
  rw [hx]
  linear_combination hB - (U : ℤ_[p]) * hA

theorem aeval_funLeft_X_sub_one_apply_of_fixed (Ph : MulAut F) {x : F} (hx : Ph x = x) (c : F → F → ℤ_[p]) (t : F) :
    aeval (LinearMap.funLeft ℤ_[p] (F → ℤ_[p]) (Ph : F → F)) (X - C 1 : ℤ_[p][X]) c x t = 0 := by
  simp only [map_sub, aeval_X, aeval_C, map_one, LinearMap.sub_apply, LinearMap.funLeft_apply,
    Pi.sub_apply, Module.End.one_apply]
  rw [hx]; ring

end Group

theorem isExp_natCast_eq_pow {E : ℤ_[p] → ℤ_[p]} (hE : IsExp p E) (hE1 : E 1 = 1 + (p : ℤ_[p]) ^ 2) :
    ∀ n : ℕ, E (n : ℤ_[p]) = E 1 ^ n := by
  have hne : E 1 ≠ 0 := by
    rw [hE1]
    have : ((1 + p ^ 2 : ℕ) : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    exact_mod_cast this
  have h0 : E 0 = 1 := by
    apply mul_left_cancel₀ hne
    rw [mul_one, ← hE.2.1, add_zero]
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih => push_cast; rw [hE.2.1, ih, pow_succ]

theorem exists_one_add_sq_pow_pow_eq_one_add_mul (m j n : ℕ) (h : n ≤ j + 1) : ∃ s : ℕ, ((1 + p ^ 2) ^ m) ^ (p ^ j) = 1 + p ^ n * s := by
  have hpos : 1 ≤ ((1 + p ^ 2) ^ m) ^ (p ^ j) := Nat.one_le_pow _ _ (by positivity)
  have h1 : (p : ℤ) ∣ ((((1 + p ^ 2) ^ m : ℕ) : ℤ)) - 1 := by
    have := sub_dvd_pow_sub_pow (((1 + p ^ 2 : ℕ)) : ℤ) 1 m
    rw [one_pow] at this
    refine dvd_trans ?_ (by push_cast at this ⊢; exact this)
    exact ⟨p, by push_cast; ring⟩
  have h2 := dvd_sub_pow_of_dvd_sub h1 j
  rw [one_pow] at h2
  have h3 : ((p ^ n : ℕ) : ℤ) ∣ (((((1 + p ^ 2) ^ m) ^ (p ^ j) - 1 : ℕ)) : ℤ) := by
    rw [Nat.cast_sub hpos]
    push_cast at h2 ⊢
    exact dvd_trans (pow_dvd_pow _ h) h2
  obtain ⟨s, hs⟩ := Int.natCast_dvd_natCast.mp h3
  exact ⟨s, by omega⟩

end
end AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.CrossedMapSemisimplicity
