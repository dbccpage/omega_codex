import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

variable {K : Type} [Field K]

theorem closure_valuation_lt_one_iff_inv_notMem (w : ValuationSubring (HE.Cl K)) {t : HE.Cl K} (ht : t ≠ 0) :
    w.valuation t < 1 ↔ t⁻¹ ∉ w := by
  rw [← w.valuation_le_one_iff, map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 ht), not_le]

theorem valuation_galois_lt_of_stabilizes (w : ValuationSubring (HE.Cl K)) (g : HE.GK K) (hg : ∀ a, g a ∈ w ↔ a ∈ w)
    {x y : HE.Cl K} (h : w.valuation x < w.valuation y) :
    w.valuation (g x) < w.valuation (g y) := by
  have hy : y ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact (not_lt.2 zero_le) h
  have hgy : g y ≠ 0 := (map_ne_zero g).2 hy
  have h1 : w.valuation (x / y) < 1 := by
    rw [map_div₀, div_lt_one₀ ((Valuation.pos_iff _).2 hy)]; exact h
  have h2 : w.valuation (g x / g y) < 1 := by
    by_cases hx : x = 0
    · simp [hx]
    have hxy : x / y ≠ 0 := div_ne_zero hx hy
    rw [closure_valuation_lt_one_iff_inv_notMem w hxy] at h1
    rw [← map_div₀ g x y, closure_valuation_lt_one_iff_inv_notMem w ((map_ne_zero g).2 hxy), ← map_inv₀, hg]
    exact h1
  rwa [map_div₀, div_lt_one₀ ((Valuation.pos_iff _).2 hgy)] at h2

theorem exists_galois_pow_apply_eq_self₃ (g : HE.GK K) (y : HE.Cl K) : ∃ N, 1 ≤ N ∧ (g ^ N) y = y := by
  have hint : IsIntegral K y := Algebra.IsIntegral.isIntegral y
  have hP : minpoly K y ≠ 0 := minpoly.ne_zero hint
  have hmem : ∀ k : ℕ, (g ^ k) y ∈ (minpoly K y).rootSet (HE.Cl K) := by
    intro k
    rw [Polynomial.mem_rootSet]
    refine ⟨hP, ?_⟩
    have := Polynomial.aeval_algHom_apply (g ^ k : HE.GK K).toAlgHom y (minpoly K y)
    simp only [minpoly.aeval, map_zero] at this
    exact this
  have := (Polynomial.rootSet_finite (minpoly K y) (HE.Cl K)).to_subtype
  obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun k : ℕ => (⟨(g ^ k) y, hmem k⟩ : (minpoly K y).rootSet (HE.Cl K)))
  have he' : (g ^ i) y = (g ^ j) y := congrArg Subtype.val he
  have key : ∀ a b : ℕ, a < b → (g ^ a) y = (g ^ b) y → ∃ N, 1 ≤ N ∧ (g ^ N) y = y := by
    intro a b hab h
    refine ⟨b - a, by omega, ?_⟩
    apply (g ^ a).injective
    rw [← AlgEquiv.mul_apply, ← pow_add, Nat.add_sub_cancel' hab.le, h]
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h he'
  · exact key j i h he'.symm

theorem valuation_galois_eq_of_stabilizes (w : ValuationSubring (HE.Cl K)) (g : HE.GK K) (hg : ∀ a, g a ∈ w ↔ a ∈ w)
    (u : HE.Cl K) : w.valuation (g u) = w.valuation u := by
  obtain ⟨N, hN, hNu⟩ := exists_galois_pow_apply_eq_self₃ g u
  have step : ∀ k : ℕ, (g ^ (k + 1)) u = g ((g ^ k) u) := fun k => by
    rw [pow_succ', AlgEquiv.mul_apply]
  rcases lt_trichotomy (w.valuation (g u)) (w.valuation u) with h | h | h
  · exfalso
    have hs : StrictAnti fun k : ℕ => w.valuation ((g ^ k) u) := by
      apply strictAnti_nat_of_succ_lt
      intro k
      induction k with
      | zero => simpa [step] using h
      | succ k ih =>
        rw [step (k+1)]; have := valuation_galois_lt_of_stabilizes w g hg ih; rwa [← step k] at this
    have := hs (show 0 < N by omega)
    simp [hNu] at this
  · exact h
  · exfalso
    have hs : StrictMono fun k : ℕ => w.valuation ((g ^ k) u) := by
      apply strictMono_nat_of_lt_succ
      intro k
      induction k with
      | zero => simpa [step] using h
      | succ k ih =>
        rw [step (k+1)]; have := valuation_galois_lt_of_stabilizes w g hg ih; rwa [← step k] at this
    have := hs (show 0 < N by omega)
    simp [hNu] at this

theorem wild_condition_pow (w : ValuationSubring (HE.Cl K)) (h : HE.GK K) (E : Set (HE.Cl K))
    (hE : ∀ y ∈ E, h y ∈ E)
    (hW : ∀ y ∈ E, y ≠ 0 → w.valuation (h y - y) < w.valuation y) (k : ℕ) :
    ∀ y ∈ E, y ≠ 0 → w.valuation ((h ^ k) y - y) < w.valuation y := by
  have hEk : ∀ k : ℕ, ∀ y ∈ E, (h ^ k) y ∈ E := by
    intro k; induction k with
    | zero => intro y hy; simpa using hy
    | succ k ih => intro y hy; rw [pow_succ', AlgEquiv.mul_apply]; exact hE _ (ih y hy)
  induction k with
  | zero =>
    intro y _ hy
    simp only [pow_zero, AlgEquiv.one_apply, sub_self, map_zero]
    exact (Valuation.pos_iff _).2 hy
  | succ k ih =>
    intro y hyE hy
    have hk := ih y hyE hy
    have hne : (h ^ k) y ≠ 0 := (map_ne_zero _).2 hy
    have hv : w.valuation ((h ^ k) y) = w.valuation y := Valuation.map_eq_of_sub_lt _ hk
    have e : (h ^ (k+1)) y - y = (h ((h ^ k) y) - (h ^ k) y) + ((h ^ k) y - y) := by
      rw [pow_succ', AlgEquiv.mul_apply]; ring
    rw [e]
    refine Valuation.map_add_lt _ ?_ hk
    rw [← hv]; exact hW _ (hEk k y hyE) hne

theorem apply_eq_self_of_pow_apply_eq_self (w : ValuationSubring (HE.Cl K)) (h : HE.GK K) (E : Set (HE.Cl K))
    (hE : ∀ y ∈ E, h y ∈ E) (hsub : ∀ y ∈ E, ∀ y' ∈ E, y - y' ∈ E)
    (hmul : ∀ (c : ℕ), ∀ y ∈ E, (c : HE.Cl K) * y ∈ E)
    (hsum : ∀ (s : Finset ℕ) (f : ℕ → HE.Cl K), (∀ k ∈ s, f k ∈ E) → ∑ k ∈ s, f k ∈ E)
    (hW : ∀ y ∈ E, y ≠ 0 → w.valuation (h y - y) < w.valuation y)
    (r : ℕ) (hr : w.valuation (r : HE.Cl K) = 1) (hr0 : (r : HE.Cl K) ≠ 0)
    (s : HE.Cl K) (hsE : s ∈ E) (hs : (h ^ r) s = s) : h s = s := by
  have hEk : ∀ k : ℕ, ∀ y ∈ E, (h ^ k) y ∈ E := by
    intro k; induction k with
    | zero => intro y hy; simpa using hy
    | succ k ih => intro y hy; rw [pow_succ', AlgEquiv.mul_apply]; exact hE _ (ih y hy)
  obtain ⟨t, ht⟩ : ∃ t, ∑ k ∈ Finset.range r, (h ^ k) s = t := ⟨_, rfl⟩
  have htE : t ∈ E := ht ▸ hsum _ _ (fun k _ => hEk k s hsE)
  have htf : h t = t := by
    rw [← ht, map_sum]
    have : ∀ k, h ((h ^ k) s) = (h ^ (k+1)) s := fun k => by rw [pow_succ', AlgEquiv.mul_apply]
    simp_rw [this]
    have e1 := Finset.sum_range_succ (fun k => (h ^ k) s) r
    have e2 := Finset.sum_range_succ' (fun k => (h ^ k) s) r
    simp only [pow_zero, AlgEquiv.one_apply, hs] at e1 e2
    linear_combination e1 - e2
  have htk : ∀ k : ℕ, (h ^ k) t = t := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', AlgEquiv.mul_apply, ih, htf]
  obtain ⟨z, hz⟩ : ∃ z, (r : HE.Cl K) * s - t = z := ⟨_, rfl⟩
  have hzE : z ∈ E := hz ▸ hsub _ (hmul r s hsE) _ htE
  have hzk : ∀ k : ℕ, (h ^ k) z = (r : HE.Cl K) * (h ^ k) s - t := fun k => by
    rw [← hz, map_sub, map_mul, map_natCast, htk]
  have hsumz : ∑ k ∈ Finset.range r, (h ^ k) z = 0 := by
    simp_rw [hzk]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ht, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    ring
  by_cases hz0 : z = 0
  · have e : (r : HE.Cl K) * s = t := sub_eq_zero.1 (hz.trans hz0)
    have : (r : HE.Cl K) * h s = (r : HE.Cl K) * s := by
      calc (r : HE.Cl K) * h s = h ((r : HE.Cl K) * s) := by rw [map_mul, map_natCast]
        _ = (r : HE.Cl K) * s := by rw [e, htf]
    exact mul_left_cancel₀ hr0 this
  · exfalso
    have e : ∑ k ∈ Finset.range r, (h ^ k) z =
        (r : HE.Cl K) * z + ∑ k ∈ Finset.range r, ((h ^ k) z - z) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have hlt : w.valuation (∑ k ∈ Finset.range r, ((h ^ k) z - z)) <
        w.valuation ((r : HE.Cl K) * z) := by
      rw [map_mul, hr, one_mul]
      exact Valuation.map_sum_lt _ ((Valuation.ne_zero_iff _).2 hz0)
        (fun k _ => wild_condition_pow w h E hE hW k z hzE hz0)
    have h2 := Valuation.map_add_eq_of_lt_left _ hlt
    rw [← e, hsumz, map_zero, map_mul, hr, one_mul] at h2
    exact hz0 ((Valuation.zero_iff _).1 h2.symm)

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
