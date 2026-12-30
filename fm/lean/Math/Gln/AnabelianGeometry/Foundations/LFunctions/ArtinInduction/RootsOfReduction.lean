import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.ArtinInduction.ReductionStatement
import Gln.AnabelianGeometry.Foundations.LFunctions.ArtinInduction.MultisetRoots

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem ite_dvd_eq_ps_multisetNthRoots_sub {F : Type} [Field F] [IsAlgClosed F] [CharZero F] {r : ℕ} (hr : 0 < r)
    (Bp Bm : Multiset F) (T : ℕ → F) (hT : ∀ m, 1 ≤ m → T m = ps Bm m - ps Bp m) (m : ℕ)
    (hm : 1 ≤ m) :
    (if r ∣ m then (r : F) * T (m / r) else 0) = ps (multisetNthRoots r Bm) m - ps (multisetNthRoots r Bp) m := by
  rw [multisetNthRoots_ps hr, multisetNthRoots_ps hr]
  split_ifs with hd
  · have h1 : 1 ≤ m / r := by
      obtain ⟨k, rfl⟩ := hd
      rw [Nat.mul_div_cancel_left k hr]
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; simp at hm
      · exact h
    rw [hT _ h1]; ring
  · ring

theorem prod_multisetNthRoots_div_sq {F : Type} [Field F] [IsAlgClosed F] [CharZero F] {r : ℕ} (hr : 0 < r)
    (Bp Bm : Multiset F) (e e' : F) (hm : Bm.prod ≠ 0)
    (hP : Bp.prod = e' * Bm.prod ∨ Bp.prod = -(e' * Bm.prod)) :
    ((multisetNthRoots r Bp).prod / ((multisetNthRoots r Bm).prod * e)) ^ 2 = (e' / e) ^ 2 := by
  have hsq : Bp.prod ^ 2 = e' ^ 2 * Bm.prod ^ 2 := by
    rcases hP with h | h <;> rw [h] <;> ring
  have hm2 : Bm.prod ^ 2 ≠ 0 := pow_ne_zero 2 hm
  rw [div_pow, mul_pow, multisetNthRoots_prod_sq hr, multisetNthRoots_prod_sq hr, hsq, div_pow,
    mul_comm (Bm.prod ^ 2) (e ^ 2), mul_div_mul_right _ _ hm2]

theorem pow_mul_eq_one_or_eq_of_pow_eq_rootOfUnity {F : Type} [Field F] {r K : ℕ} (_hr : 0 < r) (ze q b : F)
    (hze : ze ^ K = 1) (hb : b ^ r = ze ∨ b ^ r = q ^ r * ze) :
    b ^ (K * r) = 1 ∨ b ^ (K * r) = q ^ (K * r) := by
  rw [mul_comm K r, pow_mul]
  rcases hb with h | h
  · left; rw [h, hze]
  · right; rw [h, mul_pow, hze, mul_one, ← pow_mul]

theorem artinInducedLFunctionRoots_of (hHKr : HeckeLFunctionRoots) (hRed : ArtinReductionToFixedField) : ArtinInducedLFunctionRoots := by
  intro l p _ hp hlp ka K _ _ _ _ _ g K0 om ψ pi hEnv N _ hNo hNi _ hlN C hC η M x0 ch hx0 hx0d hH hT
  obtain ⟨ka', K', _, _, _, _, _, g', K0', om', ψ', pi', hEnv', M', ch', i, a, hH', hcard, hInd,
    hInd2, hcC, ⟨k, hk0, hk⟩, hord, x1, D1, hx1, hD1⟩ :=
    hRed l p hp hlp ka K g K0 om ψ pi hEnv N hNo hNi hlN C hC η M x0 ch hx0 hx0d hH hT
  obtain ⟨Bp', Bm', hT', hN', hc', hP', hM'⟩ := hHKr l p hp hlp ka' K' g' K0' om' ψ' pi' hEnv' M' ch' hH'
  have hr : 0 < l ^ i := pow_pos (Fact.out : l.Prime).pos i
  have hq : (Nat.card ka' : PadicAlgCl l) = (Nat.card ka : PadicAlgCl l) ^ (l ^ i) := by
    rw [hcard]; push_cast; rfl
  have hm0 : Bm'.prod ≠ 0 := Multiset.prod_ne_zero fun h0 => by
    have := hN' 0 (Multiset.mem_add.mpr (Or.inr h0)); simp at this
  refine ⟨multisetNthRoots (l ^ i) Bp', multisetNthRoots (l ^ i) Bm', ?_, ?_, ?_, ?_, ?_⟩
  · intro m hm
    refine ⟨?_, ?_⟩
    · rw [hInd m hm]
      exact ite_dvd_eq_ps_multisetNthRoots_sub hr Bp' Bm' _ (fun m hm => (hT' m hm).1) m hm
    · rw [hInd2 m hm, ite_dvd_eq_ps_multisetNthRoots_sub hr _ _ _ (fun m hm => (hT' m hm).2) m hm, hq,
        multisetNthRoots_map_div hr, multisetNthRoots_map_div hr]
  · intro b hb
    rcases Multiset.mem_add.mp hb with h | h
    · exact multisetNthRoots_norm hr (fun b hb => hN' b (Multiset.mem_add.mpr (Or.inl hb))) h
    · exact multisetNthRoots_norm hr (fun b hb => hN' b (Multiset.mem_add.mpr (Or.inr hb))) h
  · rw [multisetNthRoots_card hr, multisetNthRoots_card hr, ← hcC, ← hc']
    push_cast; ring
  · refine ⟨2 * k, by omega, ?_⟩
    have h2 := prod_multisetNthRoots_div_sq hr Bp' Bm' (epC g K0 om ψ pi M ch ^ C.index)
      (epC g' K0' om' ψ' pi' M' ch') hm0 hP'
    rw [pow_mul, h2, ← pow_mul, mul_comm 2 k, pow_mul, hk, one_pow]
  · refine ⟨a + i, fun b hb => ?_⟩
    rcases hM' with h0 | ⟨ze, hze, hch⟩
    · rw [h0] at hb; simp [multisetNthRoots] at hb
    · obtain ⟨b', hb', hbr⟩ := multisetNthRoots_mem hr hb
      rw [hze] at hb'
      have hze1 : ze ^ (orderOf ch * l ^ a) = 1 := by
        have h1 := hch x1 D1 hx1
        rw [hD1, zpow_one] at h1
        rw [← h1, ← Units.val_pow_eq_pow_val, hord x1, Units.val_one]
      have hb2 : b ^ (l ^ i) = ze ∨ b ^ (l ^ i) = (Nat.card ka : PadicAlgCl l) ^ (l ^ i) * ze := by
        rw [hbr]
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hb'
        rcases hb' with h | h
        · left; exact h
        · right; rw [h, hq]
      have he : orderOf ch * l ^ (a + i) = orderOf ch * l ^ a * l ^ i := by rw [pow_add]; ring
      rw [he]
      exact pow_mul_eq_one_or_eq_of_pow_eq_rootOfUnity hr ze _ b hze1 hb2

end FunctionFieldLFunctionRoots
end G
end PadicSections
