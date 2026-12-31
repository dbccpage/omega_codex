import Gln.AnabelianGeometry.Foundations.Valuations.PsiAtPlaces.FrobeniusDecomposition

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open WithZero

section
variable {K : Type} [Field K] {q : ℕ}

theorem valuation_pow_mul_uniformizer_pow_ne (w : Valuation K ℤᵐ⁰) {t : K} (ht : w t = exp (-1)) {i j : ℕ} (hi : i < q)
    (hj : j < q) (hij : i ≠ j) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    w (a ^ q * t ^ i) ≠ w (b ^ q * t ^ j) := by
  intro h
  have ea : w a = exp (log (w a)) := (exp_log ((Valuation.ne_zero_iff w).2 ha)).symm
  have eb : w b = exp (log (w b)) := (exp_log ((Valuation.ne_zero_iff w).2 hb)).symm
  rw [map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, ht, ea, eb, ← exp_nsmul, ← exp_nsmul,
    ← exp_nsmul, ← exp_nsmul, ← exp_add, ← exp_add, exp_inj] at h
  simp only [nsmul_eq_mul] at h
  have hd : (i : ℤ) - j = q * (log (w a) - log (w b)) := by linarith
  rcases lt_trichotomy (log (w a) - log (w b)) 0 with hc | hc | hc
  · have : (q : ℤ) * (log (w a) - log (w b)) ≤ -q := by nlinarith
    have : (i : ℤ) < q := by exact_mod_cast hi
    omega
  · rw [hc, mul_zero] at hd; omega
  · have : (q : ℤ) ≤ (q : ℤ) * (log (w a) - log (w b)) := by nlinarith
    have : (j : ℤ) < q := by exact_mod_cast hj
    omega

theorem valuation_term_le_valuation_sum_pow_mul_pow (w : Valuation K ℤᵐ⁰) {t : K} (ht : w t = exp (-1)) (d : Fin q → K)
    (j : Fin q) : w (d j ^ q * t ^ (j : ℕ)) ≤ w (∑ i, d i ^ q * t ^ (i : ℕ)) := by
  classical
  have hq : 0 < q := j.pos
  set T : Fin q → K := fun i => d i ^ q * t ^ (i : ℕ) with hT
  show w (T j) ≤ w (∑ i, T i)
  obtain ⟨j0, -, hj0⟩ := Finset.exists_max_image Finset.univ (fun i => w (T i)) ⟨j, Finset.mem_univ _⟩
  by_cases h0 : w (T j0) = 0
  · have : w (T j) = 0 := le_antisymm (h0 ▸ hj0 j (Finset.mem_univ _)) zero_le
    rw [this]; exact zero_le
  · have hdj : d j0 ≠ 0 := by
      intro h; apply h0; simp [T, h, zero_pow hq.ne']
    have hlt : ∀ i ∈ Finset.univ.erase j0, w (T i) < w (T j0) := by
      intro i hi
      have hne := Finset.ne_of_mem_erase hi
      refine lt_of_le_of_ne (hj0 i (Finset.mem_univ _)) ?_
      intro heq
      by_cases hdi : d i = 0
      · apply h0; rw [← heq]; simp [T, hdi, zero_pow hq.ne']
      · exact valuation_pow_mul_uniformizer_pow_ne w ht i.2 j0.2 (fun h => hne (Fin.ext h)) hdi hdj heq
    have hsum : ∑ i, T i = T j0 + ∑ i ∈ Finset.univ.erase j0, T i :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
    have hrest := Valuation.map_sum_lt w h0 hlt
    have : w (∑ i, T i) = w (T j0) := by
      rw [hsum]; exact Valuation.map_add_eq_of_lt_left w hrest
    rw [this]; exact hj0 j (Finset.mem_univ _)

variable (hfr : ∀ a b : K, (a + b) ^ q = a ^ q + b ^ q)

def PowFrobeniusHom (hq : 0 < q) : K →+* K where
  toFun a := a ^ q
  map_one' := one_pow q
  map_mul' a b := mul_pow a b q
  map_zero' := zero_pow hq.ne'
  map_add' := hfr

theorem linearIndependent_powFrobeniusHom_fieldRange (hq : 0 < q) (v : Fin q → K)
    (hv : ∀ d : Fin q → K, ∑ i, d i ^ q * v i = 0 → ∀ i, d i = 0) :
    LinearIndependent (PowFrobeniusHom hfr hq).fieldRange v := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hc : ∀ i, ∃ c : K, c ^ q = (g i : K) := fun i => RingHom.mem_fieldRange.1 (g i).2
  choose c hc using hc
  have h0 : ∑ i, c i ^ q * v i = 0 := by
    rw [← hg]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Subfield.smul_def, smul_eq_mul, hc]
  have := hv c h0 i
  apply Subtype.ext
  rw [← hc, this, ZeroMemClass.coe_zero, zero_pow hq.ne']

theorem sum_pow_mul_mem_span_fieldRange (hq : 0 < q) (v : Fin q → K) (c : Fin q → K) :
    ∑ i, c i ^ q * v i ∈ Submodule.span (PowFrobeniusHom hfr hq).fieldRange (Set.range v) := by
  refine Submodule.sum_mem _ fun i _ => ?_
  have : c i ^ q * v i = (⟨c i ^ q, RingHom.mem_fieldRange_self (PowFrobeniusHom hfr hq) (c i)⟩ :
      (PowFrobeniusHom hfr hq).fieldRange) • v i := by rw [Subfield.smul_def, smul_eq_mul]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

include hfr in
theorem exists_eq_sum_pow_mul_uniformizer_pow {y : K} (hD : IsPowerBasisOverPowers q y) (hq : 0 < q) (w : Valuation K ℤᵐ⁰) {t : K}
    (ht : w t = exp (-1)) (x : K) : ∃ d : Fin q → K, x = ∑ j, d j ^ q * t ^ (j : ℕ) := by
  classical
  set L := (PowFrobeniusHom hfr hq).fieldRange
  have hliy := linearIndependent_powFrobeniusHom_fieldRange hfr hq (fun i : Fin q => y ^ (i : ℕ)) (fun d hd => hD.2 d hd)
  have hspy : ⊤ ≤ Submodule.span L (Set.range (fun i : Fin q => y ^ (i : ℕ))) := by
    intro x _
    obtain ⟨c, rfl⟩ := hD.1 x
    exact sum_pow_mul_mem_span_fieldRange hfr hq _ c
  let B := Module.Basis.mk hliy hspy
  have : FiniteDimensional L K := Module.Finite.of_basis B
  have hfin : Module.finrank L K = q := by rw [Module.finrank_eq_card_basis B, Fintype.card_fin]
  have htne : t ≠ 0 := by intro h; rw [h, map_zero] at ht; exact exp_ne_zero ht.symm
  have hlit := linearIndependent_powFrobeniusHom_fieldRange hfr hq (fun j : Fin q => t ^ (j : ℕ)) (by
    intro d hd j
    have h1 := valuation_term_le_valuation_sum_pow_mul_pow w ht d j
    rw [hd, map_zero] at h1
    have h2 : d j ^ q * t ^ (j : ℕ) = 0 := (Valuation.zero_iff w).1 (le_antisymm h1 zero_le)
    rcases mul_eq_zero.1 h2 with h | h
    · exact pow_eq_zero_iff hq.ne' |>.1 h
    · exact absurd (pow_eq_zero_iff' |>.1 h).1 htne)
  have htop := hlit.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hfin])
  have hx : x ∈ Submodule.span L (Set.range (fun j : Fin q => t ^ (j : ℕ))) := by
    rw [htop]; exact Submodule.mem_top
  obtain ⟨g, hg⟩ := Submodule.mem_span_range_iff_exists_fun L |>.1 hx
  have hc : ∀ i, ∃ c : K, c ^ q = (g i : K) := fun i => RingHom.mem_fieldRange.1 (g i).2
  choose c hc using hc
  refine ⟨c, ?_⟩
  rw [← hg]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [Subfield.smul_def, smul_eq_mul, hc]

end

end Hzk
end G
end PadicSections
