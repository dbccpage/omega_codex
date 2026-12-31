import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.IntermediateStatements

namespace AbsoluteGrothendieck.UltrametricPolydiscs

open MvPowerSeries

noncomputable section

variable {R : Type} [CommRing R] {σ τ : Type}

theorem le_order_add_of_le {f h : MvPowerSeries σ R} {n : ℕ∞} (hf : n ≤ f.order) (hh : n ≤ h.order) :
    n ≤ (f + h).order :=
  le_trans (le_min hf hh) min_order_le_add

theorem le_order_sub_of_le {f h : MvPowerSeries σ R} {n : ℕ∞} (hf : n ≤ f.order) (hh : n ≤ h.order) :
    n ≤ (f - h).order := by
  rw [sub_eq_add_neg]
  exact le_order_add_of_le hf (by rwa [order_neg])

theorem add_le_order_mul_of_le {f h : MvPowerSeries σ R} {m n : ℕ∞} (hf : m ≤ f.order) (hh : n ≤ h.order) :
    m + n ≤ (f * h).order :=
  le_trans (add_le_add hf hh) le_order_mul

theorem co_cast_le {a b c : ℕ} (h : c ≤ a + b) : (c : ℕ∞) ≤ (a : ℕ∞) + (b : ℕ∞) := by
  exact_mod_cast h

theorem one_le_order_of_constantCoeff_eq_zero₂ {f : MvPowerSeries σ R} (h : constantCoeff f = 0) : ((1 : ℕ) : ℕ∞) ≤ f.order := by
  rw [Nat.cast_one]
  exact one_le_order_iff_constCoeff_eq_zero.mpr h

theorem succ_le_order_pow_sub_pow {a b : MvPowerSeries σ R} (ha : constantCoeff a = 0)
    (hb : constantCoeff b = 0) (hab : ((2 : ℕ) : ℕ∞) ≤ (a - b).order) (n : ℕ) :
    ((n + 1 : ℕ) : ℕ∞) ≤ (a ^ n - b ^ n).order := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : a ^ (n + 1) - b ^ (n + 1) = a * (a ^ n - b ^ n) + (a - b) * b ^ n := by ring
    have hbn : ((n : ℕ) : ℕ∞) ≤ (b ^ n).order := le_order_pow_of_constantCoeff_eq_zero n hb
    rw [e]
    apply le_order_add_of_le
    · exact le_trans (co_cast_le (by omega)) (add_le_order_mul_of_le (one_le_order_of_constantCoeff_eq_zero₂ ha) ih)
    · exact le_trans (co_cast_le (by omega)) (add_le_order_mul_of_le hab hbn)

theorem co_prod_single (c : σ → MvPowerSeries τ R) (s : σ) (n : ℕ) :
    (Finsupp.single s n).prod (fun x e => c x ^ e) = c s ^ n :=
  Finsupp.prod_single_index (pow_zero _)

theorem degree_le_order_prod_pow (a : σ → MvPowerSeries τ R) (h0 : ∀ s, constantCoeff (a s) = 0)
    (I : σ →₀ ℕ) : ((I.degree : ℕ) : ℕ∞) ≤ (I.prod fun s e => a s ^ e).order := by
  classical
  refine Finsupp.induction I ?_ ?_
  · simp
  · intro s n I _ _ ih
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      co_prod_single, map_add, Finsupp.degree_single, Nat.cast_add]
    exact add_le_order_mul_of_le (le_order_pow_of_constantCoeff_eq_zero n (h0 s)) ih

theorem degree_succ_le_order_prod_sub_prod (a b : σ → MvPowerSeries τ R) (ha : ∀ s, constantCoeff (a s) = 0)
    (hb : ∀ s, constantCoeff (b s) = 0) (h2 : ∀ s, ((2 : ℕ) : ℕ∞) ≤ (a s - b s).order)
    (I : σ →₀ ℕ) : ((I.degree + 1 : ℕ) : ℕ∞) ≤
      ((I.prod fun s e => a s ^ e) - I.prod fun s e => b s ^ e).order := by
  classical
  refine Finsupp.induction I ?_ ?_
  · simp
  · intro s n I _ _ ih
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      co_prod_single, co_prod_single, map_add, Finsupp.degree_single]
    have e : a s ^ n * (I.prod fun s e => a s ^ e) - b s ^ n * (I.prod fun s e => b s ^ e) =
        (a s ^ n - b s ^ n) * (I.prod fun s e => a s ^ e) +
          b s ^ n * ((I.prod fun s e => a s ^ e) - I.prod fun s e => b s ^ e) := by ring
    rw [e]
    apply le_order_add_of_le
    · exact le_trans (co_cast_le (by omega))
        (add_le_order_mul_of_le (succ_le_order_pow_sub_pow (ha s) (hb s) (h2 s) n) (degree_le_order_prod_pow a ha I))
    · exact le_trans (co_cast_le (by omega))
        (add_le_order_mul_of_le (le_order_pow_of_constantCoeff_eq_zero n (hb s)) ih)

end

end AbsoluteGrothendieck.UltrametricPolydiscs
