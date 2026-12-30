import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.Coordinates.SubstitutionOrder

namespace AbsoluteGrothendieck.UltrametricPolydiscs

open MvPowerSeries

noncomputable section

variable {R : Type} [CommRing R] {σ : Type} [Fintype σ]

theorem le_order_subst_of_le_order {Z : σ → MvPowerSeries σ R} (h0 : ∀ k, constantCoeff (Z k) = 0)
    {n : ℕ∞} {f : MvPowerSeries σ R} (hf : n ≤ f.order) : n ≤ (subst Z f).order := by
  have hs : HasSubst Z := hasSubst_of_constantCoeff_zero h0
  calc n ≤ f.order := hf
    _ = 1 * f.order := (one_mul _).symm
    _ ≤ (⨅ i, (Z i).order) * f.order := by
        gcongr
        exact le_iInf fun i => one_le_order_iff_constCoeff_eq_zero.mpr (h0 i)
    _ ≤ _ := le_order_subst hs f

variable {Z : σ → MvPowerSeries σ R} (h0 : ∀ k, constantCoeff (Z k) = 0)
    (h2 : ∀ k, ((2 : ℕ) : ℕ∞) ≤ (Z k - X k).order)
include h0 h2

theorem coeff_prod_pow_eq_coeff_prod_X_pow {I J : σ →₀ ℕ} (hIJ : J.degree ≤ I.degree) :
    coeff J (I.prod fun s e => Z s ^ e) = coeff J (I.prod fun s e => (X s : MvPowerSeries σ R) ^ e) := by
  have h := degree_succ_le_order_prod_sub_prod Z X h0 (fun s => constantCoeff_X s) h2 I
  have hc := coeff_of_lt_order (d := J) (lt_of_lt_of_le
    (by exact_mod_cast Nat.lt_succ_of_le hIJ) h)
  rwa [map_sub, sub_eq_zero] at hc

theorem succ_le_order_subst_sub {d : ℕ} {f : MvPowerSeries σ R} (hf : ((d : ℕ) : ℕ∞) ≤ f.order) :
    ((d + 1 : ℕ) : ℕ∞) ≤ (subst Z f - f).order := by
  classical
  have hs : HasSubst Z := hasSubst_of_constantCoeff_zero h0
  refine le_order (fun J hJ => ?_)
  have hJ' : J.degree ≤ d := by
    have : ((J.degree : ℕ) : ℕ∞) < ((d + 1 : ℕ) : ℕ∞) := hJ
    exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
  rw [map_sub, coeff_subst hs, sub_eq_zero, finsum_eq_single _ J]
  · rw [coeff_prod_pow_eq_coeff_prod_X_pow h0 h2 le_rfl, ← monomial_one_eq, coeff_monomial, if_pos rfl, smul_eq_mul,
      mul_one]
  · intro I hI
    by_cases hd : I.degree < d
    · rw [coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast hd) hf), zero_smul]
    · rw [coeff_prod_pow_eq_coeff_prod_X_pow h0 h2 (by omega), ← monomial_one_eq, coeff_monomial, if_neg (Ne.symm hI),
        smul_zero]

omit h0 h2 in
def substInverseIterate (Z : σ → MvPowerSeries σ R) : ℕ → σ → MvPowerSeries σ R
  | 0 => X
  | n + 1 => fun i => substInverseIterate Z n i - (subst Z (substInverseIterate Z n i) - X i)

theorem le_order_subst_substInverseIterate_sub_X (n : ℕ) (i : σ) : ((n + 2 : ℕ) : ℕ∞) ≤ (subst Z (substInverseIterate Z n i) - X i).order := by
  have hs : HasSubst Z := hasSubst_of_constantCoeff_zero h0
  induction n with
  | zero =>
    show _ ≤ (subst Z (X i) - X i).order
    rw [subst_X hs]
    exact h2 i
  | succ n ih =>
    have e : subst Z (substInverseIterate Z (n + 1) i) - X i =
        -(subst Z (subst Z (substInverseIterate Z n i) - X i) - (subst Z (substInverseIterate Z n i) - X i)) := by
      show subst Z (substInverseIterate Z n i - (subst Z (substInverseIterate Z n i) - X i)) - X i = _
      rw [subst_sub hs]
      ring
    rw [e, order_neg]
    exact succ_le_order_subst_sub h0 h2 ih

theorem le_order_substInverseIterate_sub (i : σ) (n m : ℕ) (hnm : n ≤ m) :
    ((n + 2 : ℕ) : ℕ∞) ≤ (substInverseIterate Z m i - substInverseIterate Z n i).order := by
  induction m, hnm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have e : substInverseIterate Z (m + 1) i - substInverseIterate Z n i =
        -(subst Z (substInverseIterate Z m i) - X i) + (substInverseIterate Z m i - substInverseIterate Z n i) := by
      show substInverseIterate Z m i - (subst Z (substInverseIterate Z m i) - X i) - substInverseIterate Z n i = _
      ring
    rw [e]
    refine le_order_add_of_le ?_ ih
    rw [order_neg]
    exact le_trans (by exact_mod_cast (by omega : n + 2 ≤ m + 2)) (le_order_subst_substInverseIterate_sub_X h0 h2 m i)

omit h0 h2 in
def co_lim (Z : σ → MvPowerSeries σ R) (i : σ) : MvPowerSeries σ R :=
  fun J => coeff J (substInverseIterate Z J.degree i)

omit h0 h2 in
theorem co_lim_coeff (i : σ) (J : σ →₀ ℕ) : coeff J (co_lim Z i) = coeff J (substInverseIterate Z J.degree i) :=
  rfl

theorem co_lim_close (i : σ) (n : ℕ) : ((n + 1 : ℕ) : ℕ∞) ≤ (co_lim Z i - substInverseIterate Z n i).order := by
  refine le_order (fun J hJ => ?_)
  have hJ' : J.degree ≤ n := by
    have : ((J.degree : ℕ) : ℕ∞) < ((n + 1 : ℕ) : ℕ∞) := hJ
    exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
  have h := coeff_of_lt_order (d := J) (lt_of_lt_of_le
    (by exact_mod_cast (by omega : J.degree < J.degree + 2)) (le_order_substInverseIterate_sub h0 h2 i _ _ hJ'))
  rw [map_sub] at h ⊢
  rw [co_lim_coeff]
  rw [← neg_eq_zero, neg_sub]
  exact h

theorem exists_subst_eq_X : ∃ W : σ → MvPowerSeries σ R, (∀ i, constantCoeff (W i) = 0) ∧
    ∀ i, subst Z (W i) = X i := by
  refine ⟨co_lim Z, fun i => ?_, fun i => ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, co_lim_coeff, map_zero]
    exact constantCoeff_X i
  · have hs : HasSubst Z := hasSubst_of_constantCoeff_zero h0
    have key : ∀ n : ℕ, ((n + 1 : ℕ) : ℕ∞) ≤ (subst Z (co_lim Z i) - X i).order := by
      intro n
      have e : subst Z (co_lim Z i) - X i =
          subst Z (co_lim Z i - substInverseIterate Z n i) + (subst Z (substInverseIterate Z n i) - X i) := by
        rw [subst_sub hs]; ring
      rw [e]
      exact le_order_add_of_le (le_order_subst_of_le_order h0 (co_lim_close h0 h2 i n))
        (le_trans (by exact_mod_cast (by omega : n + 1 ≤ n + 2)) (le_order_subst_substInverseIterate_sub_X h0 h2 n i))
    refine sub_eq_zero.mp (ext fun J => ?_)
    rw [map_zero]
    exact coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self _) (key J.degree))

end

end AbsoluteGrothendieck.UltrametricPolydiscs
