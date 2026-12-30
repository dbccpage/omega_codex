import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PoleOrders.Statements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B Polynomial

theorem exists_max_valuation_sum_eq_of_injOn {L Γ ι : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation L Γ) {q : Γ} (hq0 : q ≠ 0) (hq1 : q < 1) (T : Finset ι) (hT : T.Nonempty)
    (f : ι → L) (e : ι → ℤ) (he : Set.InjOn e T) (hv : ∀ x ∈ T, v (f x) = q ^ (-(e x))) :
    ∃ x0 ∈ T, (∀ x ∈ T, e x ≤ e x0) ∧ v (∑ x ∈ T, f x) = q ^ (-(e x0)) := by
  classical
  obtain ⟨x0, hx0, hmax⟩ := T.exists_max_image e hT
  refine ⟨x0, hx0, hmax, ?_⟩
  rw [← hv x0 hx0]
  refine v.map_sum_eq_of_lt hx0 ?_
  intro x hx
  rw [Finset.mem_sdiff, Finset.mem_singleton] at hx
  rw [hv x hx.1, hv x0 hx0]
  have hlt : e x < e x0 := lt_of_le_of_ne (hmax x hx.1) (fun h => hx.2 (he hx.1 hx0 h))
  exact (zpow_lt_zpow_iff_right_of_lt_one₀ (zero_lt_iff.2 hq0) hq1).2 (by omega)

theorem uniformizer_valuation_ne_zero {k L : Type} [Field k] [Field L] [Algebra k L] {c : HPlace k L} {u : L}
    (hu : IsUnif c u) : c.1.valuation u ≠ 0 := by
  intro h0
  obtain ⟨x, hx⟩ : ∃ x : L, x ∉ c.1 := by
    by_contra hh
    push Not at hh
    exact c.2.2 (eq_top_iff.2 fun x _ => hh x)
  have hx0 : x ≠ 0 := fun h => hx (h ▸ c.1.zero_mem)
  have h1 : 1 < c.1.valuation x := by
    rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact hx
  have h2 : c.1.valuation x⁻¹ < 1 := by
    rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h1
  have h3 := hu.2 _ h2
  rw [h0, le_zero_iff, Valuation.zero_iff, inv_eq_zero] at h3
  exact hx0 h3

theorem eq_and_eq_of_mul_add_eq_of_injective_zmod {m : ℕ} {n : Fin m → ℤ} (hinj : Function.Injective (fun i => (n i : ZMod m)))
    (hm : 1 ≤ m) (s s' : ℤ) (i i' : Fin m) (h : (m : ℤ) * s + n i = m * s' + n i') :
    i = i' ∧ s = s' := by
  have hi : i = i' := hinj (by
    have := congrArg (fun z : ℤ => (z : ZMod m)) h
    simpa [ZMod.natCast_self] using this)
  subst hi
  refine ⟨rfl, ?_⟩
  have h' : (m : ℤ) * s = m * s' := by linarith
  exact mul_left_cancel₀ (by exact_mod_cast (by omega : m ≠ 0)) h'

theorem valuation_const_mul_zpow_mul {k L : Type} [Field k] [Field L] [Algebra k L] {c : HPlace k L} {u t y : L}
    {m : ℕ} {n : ℤ} (hu : IsUnif c u) (ht : HasPoleOrderAt c t m) (hy : HasPoleOrderAt c y n) {a : k} (ha : a ≠ 0)
    (s : ℤ) :
    c.1.valuation (algebraMap k L a * t ^ s * y) = c.1.valuation u ^ (-((m : ℤ) * s + n)) := by
  rw [map_mul, map_mul, map_zpow₀, PadicSections.V.CPDeg1_vconst c ha, ht u hu, hy u hu, one_mul,
    ← zpow_mul, ← zpow_add₀ (uniformizer_valuation_ne_zero hu)]
  congr 1; ring


theorem valuation_sum_aeval_mul {k L : Type} [Field k] [Field L] [Algebra k L] {c : HPlace k L} {u t : L}
    {m : ℕ} {y : Fin m → L} {n : Fin m → ℤ} (hu : IsUnif c u) (ht : HasPoleOrderAt c t m)
    (hy : ∀ i, HasPoleOrderAt c (y i) (n i)) (hinj : Function.Injective (fun i => (n i : ZMod m)))
    (hm : 1 ≤ m) (p : Fin m → Polynomial k) (N : ℤ)
    (h1 : ∀ i, p i ≠ 0 → (m : ℤ) * (p i).natDegree + n i ≤ N)
    (h2 : ∃ i, p i ≠ 0 ∧ (m : ℤ) * (p i).natDegree + n i = N) :
    c.1.valuation (∑ i, Polynomial.aeval t (p i) * y i) = c.1.valuation u ^ (-N) := by
  classical
  set D := ∑ i, (p i).natDegree + 1 with hDdef
  have hD : ∀ i, (p i).natDegree < D := fun i =>
    Nat.lt_succ_of_le (Finset.single_le_sum (f := fun j => (p j).natDegree) (fun j _ => Nat.zero_le _) (Finset.mem_univ i))
  set T := (Finset.univ ×ˢ Finset.range D).filter (fun x : Fin m × ℕ => (p x.1).coeff x.2 ≠ 0)
    with hT
  let f : Fin m × ℕ → L := fun x => algebraMap k L ((p x.1).coeff x.2) * t ^ ((x.2 : ℤ)) * y x.1
  have hsum : ∑ i, Polynomial.aeval t (p i) * y i = ∑ x ∈ T, f x := by
    have hne : ∀ x ∈ (Finset.univ ×ˢ Finset.range D : Finset (Fin m × ℕ)), f x ≠ 0 →
        (p x.1).coeff x.2 ≠ 0 := by
      intro x _ hx h0
      exact hx (by simp [f, h0])
    rw [hT, Finset.sum_filter_of_ne hne, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.aeval_eq_sum_range' (hD i), Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [f, Algebra.smul_def, zpow_natCast]
  obtain ⟨i0, hi0, hN⟩ := h2
  have hmem : (i0, (p i0).natDegree) ∈ T := by
    rw [hT, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨Finset.mem_univ _, Finset.mem_range.2 (hD i0)⟩, by
      simpa using (Polynomial.leadingCoeff_ne_zero.2 hi0)⟩
  obtain ⟨x0, hx0, hmax, hv⟩ := exists_max_valuation_sum_eq_of_injOn c.1.valuation (uniformizer_valuation_ne_zero hu) hu.1 T ⟨_, hmem⟩ f
    (fun x => (m : ℤ) * (x.2 : ℤ) + n x.1)
    (fun x _ x' _ h => by
      obtain ⟨h1, h2⟩ := eq_and_eq_of_mul_add_eq_of_injective_zmod hinj hm _ _ _ _ h
      exact Prod.ext h1 (by exact_mod_cast h2))
    (fun x hx => valuation_const_mul_zpow_mul hu ht (hy x.1) (Finset.mem_filter.1 hx).2 _)
  rw [hsum, hv]
  congr 1
  have hx0' := (Finset.mem_filter.1 hx0).2
  have hp0 : p x0.1 ≠ 0 := fun h => hx0' (by simp [h])
  have hle : x0.2 ≤ (p x0.1).natDegree := Polynomial.le_natDegree_of_ne_zero hx0'
  have e1 := h1 _ hp0
  have e2 := hmax _ hmem
  simp only at e2
  have : (m : ℤ) * x0.2 ≤ m * (p x0.1).natDegree := by
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (by positivity)
  omega

theorem valuation_aeval_eq_zpow_natDegree {k L : Type} [Field k] [Field L] [Algebra k L] {c : HPlace k L} {u t : L}
    {m : ℕ} (hu : IsUnif c u) (ht : HasPoleOrderAt c t m) (hm : 1 ≤ m) {p : Polynomial k} (hp : p ≠ 0) :
    c.1.valuation (Polynomial.aeval t p) = c.1.valuation u ^ (-((m : ℤ) * p.natDegree)) := by
  classical
  have hy1 : HasPoleOrderAt c (1 : L) 0 := fun w _ => by simp
  let f : ℕ → L := fun e => algebraMap k L (p.coeff e) * t ^ ((e : ℤ)) * 1
  have hsum : Polynomial.aeval t p = ∑ e ∈ p.support, f e := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp [f, zpow_natCast]
  have hmem : p.natDegree ∈ p.support := Polynomial.natDegree_mem_support_of_nonzero hp
  obtain ⟨x0, hx0, hmax, hv⟩ := exists_max_valuation_sum_eq_of_injOn c.1.valuation (uniformizer_valuation_ne_zero hu) hu.1 p.support
    ⟨_, hmem⟩ f (fun e => (m : ℤ) * (e : ℤ) + 0)
    (fun x _ x' _ h => by
      have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      have : (x : ℤ) = x' := mul_left_cancel₀ hm0 (by simpa using h)
      exact_mod_cast this)
    (fun e he => valuation_const_mul_zpow_mul hu ht hy1 (Polynomial.mem_support_iff.1 he) _)
  rw [hsum, hv]
  congr 1
  have hle : x0 ≤ p.natDegree := Polynomial.le_natDegree_of_mem_supp _ hx0
  have e2 := hmax _ hmem
  simp only [add_zero] at e2 ⊢
  have : (m : ℤ) * x0 ≤ m * p.natDegree :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (by positivity)
  omega

end G
end PadicSections
