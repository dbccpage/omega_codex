import Gln.AnabelianGeometry.Foundations.LFunctions.FrobeniusSums.FrobeniusClasses
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.LocalTerm₂
open HE HR CosetSums LocalFrobenius ComapCoprimePartFixed FrobeniusClasses₂
variable {l p : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] {N : Subgroup (GK K)} [hN : N.Normal] {n : ℕ} {s : ClosureValuationSubring K}
  {y : GK K → PadicAlgClosure₃ l} {Z : ValuationSubringSet K}
variable (p N n Z y) in
def ps (s : ClosureValuationSubring K) : PadicAlgClosure₃ l := ∑ᶠ (_ : IsPlaceOff Z s ∧ dg p N s ∣ n), dg p N s * y ((fr p N s)⁻¹ ^ (n / dg p N s))
variable (h1 : E1) (hB : IsFunctionFieldCharPrimeToEll l p ka K) (ho : IsOpenGaloisSubgroup₂ N) (hn : 1 ≤ n) (hz : InertiaOff₂ Z ⊆ N) (y1 : ∀ g, ∀ h ∈ InertiaOff₂ Z, y (g * h) = y g) (y2 : ∀ g a, y (a * g * a⁻¹) = y g)
include h1 hB ho hn y1
omit hN in
theorem pos (hs : IsPlaceOff Z s) {g} (hg : g ∈ N) (f : Fr p g s n) : ps p N n y Z s = dg p N s * y g⁻¹ := by
  obtain ⟨a, b⟩ := ((h1 l p ka K hB N ho).2 s hs.1).2.2.2.2.1 g hg n f
  rw [ps, finsum_eq_if, if_pos ⟨hs, a⟩, ← y1 g⁻¹ _ ⟨s, hs, b⟩, inv_mul_cancel_left, inv_pow]
omit hN y1 in
theorem pw (hs : s ≠ ⊤) (h : dg p N s ∣ n) : fr p N s ^ (n / dg p N s) ∈ N ∧ Fr p (fr p N s ^ (n / dg p N s)) s n := by
  obtain ⟨f1, f2, -⟩ := (h1 l p ka K hB N ho).2 s hs
  have a2 := FunctionFieldLFunctionRoots₂.isFrobenius_pow f2 _ (Nat.div_pos (Nat.le_of_dvd hn h) f2.1)
  rw [Nat.mul_div_cancel' h] at a2
  exact ⟨N.pow_mem f1 _, a2⟩
include y2
theorem inv (a : GK K) : ps p N n y Z (act a s) = ps p N n y Z s := by
  by_cases h : IsPlaceOff Z s ∧ dg p N s ∣ n
  · obtain ⟨b, c⟩ := pw h1 hB ho hn h.1.1 h.2
    rw [pos h1 hB ho hn y1 h.1 b c, pos h1 hB ho hn y1 (of_act a h.1) (hN.conj_mem _ b a) (fr_conj p a c), frobeniusDegree_act_of_normal, conj_inv, y2]
  · rw [ps, ps, finsum_eq_if, finsum_eq_if, if_neg h, if_neg]
    rw [frobeniusDegree_act_of_normal]
    exact fun k => h ⟨by simpa [act_inv] using of_act a⁻¹ k.1, k.2⟩
include hz
theorem main : sn p N Z y n = sn p ⊤ Z (fun g => if g ∈ N then N.index * y g else 0) n := by
  have hH : IsOpenGaloisSubgroup₂ (⊤ : Subgroup (GK K)) := isOpen_univ
  have E : LocalFrobeniusFacts p K := fun H h => (h1 l p ka K hB H h).2
  have f := fa ⊤ (fun o : PlaceOrbitQuotient N => ps p N n y Z o.out) ((fn h1 hB ho le_rfl hn).subset fun o h => by
    by_contra k
    exact h (by beta_reduce; rw [ps, finsum_eq_if, if_neg fun c => k ⟨c.1.1, c.2⟩]))
  refine f.trans (finsum_congr fun o => ?_)
  generalize o.out = s
  have e : ∀ o' : PlaceOrbitQuotient N, (∃ g ∈ (⊤ : Subgroup (GK K)), act g s = o'.out) → ps p N n y Z o'.out = ps p N n y Z s ∧ ee N o'.out * dg p N o'.out = ee N s * dg p N s := by
    rintro o' ⟨g, hg, e⟩
    rw [← e, inv h1 hB ho hn y1 y2, ramificationIdx_act_of_normal, frobeniusDegree_act_of_normal]
    exact ⟨rfl, rfl⟩
  rw [finsum_congr fun o' => finsum_congr fun h => (e o' h).1]
  by_cases hs : IsPlaceOff Z s
  swap
  · simp [ps, hs]
  obtain ⟨T, t1, t2⟩ := fib E hH ho le_top hs.1
  have e0 : ee ⊤ s = 1 := by simp [ee]
  rw [Finset.sum_congr rfl fun o' h => (e o' ((t1 o').1 h)).2, Finset.sum_const, ramificationIdx_eq_of_isPlaceOff E hH le_top (fun _ h => hz h.2) hs, e0, smul_eq_mul,
    one_mul, one_mul, Subgroup.relIndex_top_right] at t2
  simp only [← t1]
  rw [finsum_mem_finset_eq_sum, Finset.sum_const, finsum_eq_if, nsmul_eq_mul]
  by_cases h : dg p N s ∣ n
  · obtain ⟨b, c⟩ := pw h1 hB ho hn hs.1 h
    obtain ⟨a, i⟩ := (E ⊤ hH s hs.1).2.2.2.2.1 _ trivial n c
    have m := (N.mul_mem_cancel_left b).1 (hz ⟨s, hs, i⟩)
    rw [if_pos ⟨hs, a⟩, inv_pow, if_pos m, pos h1 hB ho hn y1 hs (inv_mem_iff.1 m) (pw h1 hB hH hn hs.1 a).2, ← mul_assoc, ← mul_assoc,
      ← Nat.cast_mul, t2, Nat.cast_mul, mul_comm (N.index : PadicAlgClosure₃ l)]
  · rw [ps, finsum_eq_if, if_neg fun k => h k.2, mul_zero]
    split_ifs with a m
    · rw [inv_pow, inv_mem_iff] at m
      exact (h ((E N ho s hs.1).2.2.2.2.1 _ m n (pw h1 hB hH hn hs.1 a.2).2).1).elim
    · simp
    · rfl
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.LocalTerm₂
