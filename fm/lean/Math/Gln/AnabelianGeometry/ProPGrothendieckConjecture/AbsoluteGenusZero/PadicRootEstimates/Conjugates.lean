import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.PadicRootEstimates.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.DivisibleElements.GaloisIsometry

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open scoped Classical
open Polynomial
variable {p : ℕ} [Fact p.Prime]

theorem norm_map_sub_lt_one_of_fixes_rootsOfUnity {L : IntermediateField ℚ_[p] (PadicAlgCl p)}
    (σ : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (h : ∀ y, IsOfFinOrder y → σ y = y)
    (x : PadicAlgCl p) (hx : ‖x‖ ≤ 1) : ‖σ x - x‖ < 1 := by
  have key : ∀ y : PadicAlgCl p, ‖y‖ < 1 → ‖σ y - y‖ < 1 := fun y hy =>
    padicAlgCl_norm_sub_le_max.trans_lt (max_lt (by rwa [norm_algEquiv_apply_padicAlgCl]) hy)
  rcases hx.lt_or_eq with hx | hx
  · exact key x hx
  obtain ⟨N, ω, hN, hω, hd⟩ := exists_teichmuller_rootOfUnity_near hx
  have hN0 : N ≠ 0 := by rintro rfl; simp at hN
  have := key _ hd
  rw [map_sub, h ω (isOfFinOrder_iff_pow_eq_one.2 ⟨N, Nat.pos_of_ne_zero hN0, hω⟩)] at this
  rwa [sub_sub_sub_cancel_right] at this

theorem norm_mul_sub_one_lt_one {a b : PadicAlgCl p} (ha : ‖a - 1‖ < 1) (hb : ‖b - 1‖ < 1) : ‖a * b - 1‖ < 1 := by
  rw [show a * b - 1 = a * (b - 1) + (a - 1) by ring]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ha)
  rwa [norm_mul, norm_eq_one_of_norm_sub_one_lt_one₆ ha, one_mul]

theorem norm_pow_sub_one_lt_one {a : PadicAlgCl p} (ha : ‖a - 1‖ < 1) (n : ℕ) : ‖a ^ n - 1‖ < 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact norm_mul_sub_one_lt_one ih ha

theorem norm_div_sub_one_lt_one {a b : PadicAlgCl p} (h : ‖a - b‖ < ‖b‖) : ‖a / b - 1‖ < 1 := by
  have hb : 0 < ‖b‖ := (norm_nonneg _).trans_lt h
  rw [div_sub_one (norm_pos_iff.1 hb), norm_div, div_lt_one hb]; exact h

theorem rootOfUnity_eq_one_of_norm_sub_one_lt {θ : PadicAlgCl p} {N : ℕ} (hN : ¬ p ∣ N) (h : θ ^ N = 1) (h1 : ‖θ - 1‖ < 1) :
    θ = 1 := by
  by_contra hne
  have hs : ∑ i ∈ Finset.range N, θ ^ i = 0 := by
    have := geom_sum_mul θ N
    rw [h, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hne)
  have : ∀ n : ℕ, ‖∑ i ∈ Finset.range n, θ ^ i - n‖ < 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ, add_sub_add_comm]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ih (norm_pow_sub_one_lt_one h1 n))
  have := this N
  rw [hs, zero_sub, norm_neg, padicAlgCl_norm_natCast_eq_one hN] at this
  exact lt_irrefl _ this

theorem exists_algEquiv_map_root_of_prime {M : Type} [Field M] [Algebra M (PadicAlgCl p)]
    [Algebra.IsAlgebraic M (PadicAlgCl p)] {N : ℕ} (hN : N ≠ 0) {w z : PadicAlgCl p}
    (hw : w ^ N = p) (hz : z ^ N = p)
    (h : ∀ (y : M) (d : ℕ), ‖algebraMap M (PadicAlgCl p) y‖ = ‖w‖ ^ d → N ∣ d) :
    ∃ τ : PadicAlgCl p ≃ₐ[M] PadicAlgCl p, τ w = z := by
  have : IsAlgClosure M (PadicAlgCl p) := ⟨inferInstance, inferInstance⟩
  have hi : IsIntegral M w := Algebra.IsIntegral.isIntegral w
  have hd : minpoly M w ∣ X ^ N - C (p : M) := minpoly.dvd _ _ (by simp [hw])
  have hm := minpoly.monic hi
  have hm2 : (X ^ N - C (p : M)).Monic := monic_X_pow_sub_C _ hN
  have hdeg : N ∣ (minpoly M w).natDegree := by
    refine h ((minpoly M w).coeff 0) _ ?_
    set g := (minpoly M w).map (algebraMap M (PadicAlgCl p)) with hg
    have hs : g.Splits := IsAlgClosed.splits g
    have e := congrArg (eval 0) (hs.eq_prod_roots_of_monic (hm.map _))
    rw [← coeff_map, ← hg, coeff_zero_eq_eval_zero, e, eval_multiset_prod, Multiset.map_map,
      ← hm.natDegree_map (algebraMap M (PadicAlgCl p)), ← hg, hs.natDegree_eq_card_roots]
    have hr : ∀ r ∈ g.roots, ‖r‖ = ‖w‖ := by
      intro r hr
      have h1 : aeval r (minpoly M w) = 0 := by
        have := isRoot_of_mem_roots hr
        rwa [IsRoot, hg, eval_map_algebraMap] at this
      have h2 := aeval_eq_zero_of_dvd_aeval_eq_zero hd h1
      simp only [map_sub, map_pow, aeval_X, map_natCast, sub_eq_zero] at h2
      refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hN).1 ?_
      rw [← norm_pow, ← norm_pow, h2, hw]
    generalize g.roots = s at hr
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, norm_mul,
        ih fun r h => hr r (Multiset.mem_cons_of_mem h), Multiset.card_cons, pow_succ']
      simp [hr a (Multiset.mem_cons_self a s)]
  have he : X ^ N - C (p : M) = minpoly M w :=
    eq_of_monic_of_dvd_of_natDegree_le hm hm2 hd (by
      rw [natDegree_X_pow_sub_C]; exact Nat.le_of_dvd (minpoly.natDegree_pos hi) hdeg)
  exact minpoly.exists_algEquiv_of_root' hi.isAlgebraic (by rw [← he]; simp [hz])

theorem tameInertiaSeparatesConjugates_of_valueGroup : RadicalFieldValueGroup → TameInertiaSeparatesConjugates := by
  intro vg p _ L _ A N hζ hA hN
  have hp : p.Prime := Fact.out
  have hpN : ¬ p ∣ N := (Nat.Prime.coprime_iff_not_dvd hp).1 (Nat.Coprime.coprime_mul_right_right hN).symm
  have hN0 : N ≠ 0 := by rintro rfl; simp at hpN
  have : NeZero N := ⟨hN0⟩
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) N
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (p : PadicAlgCl p) (Nat.pos_of_ne_zero hN0)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hnp : ‖w‖ ^ N = (p : ℝ)⁻¹ := by
    have h := PadicAlgCl.norm_extends p (p : ℚ_[p])
    rw [map_natCast] at h
    rw [← norm_pow, hw, h, Padic.norm_p]
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [zero_pow hN0] at hw
    exact hp.ne_zero (by exact_mod_cast hw.symm)
  let M := IntermediateField.adjoin L (A ∪ {y : PadicAlgCl p | IsOfFinOrder y})
  have : Algebra.IsAlgebraic L (PadicAlgCl p) := Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) L
  have : Algebra.IsAlgebraic M (PadicAlgCl p) := Algebra.IsAlgebraic.tower_top (K := L) M
  have hM : ∀ (y : M) (d : ℕ), ‖algebraMap M (PadicAlgCl p) y‖ = ‖w‖ ^ d → N ∣ d := by
    intro y d hy
    change ‖(y : PadicAlgCl p)‖ = _ at hy
    obtain ⟨m, n, e⟩ := vg p L A hζ hA y y.2 (by
      rw [← norm_ne_zero_iff, hy]; exact pow_ne_zero _ (norm_ne_zero_iff.2 hw0))
    have e2 := congrArg (· ^ N) e
    rw [hy, ← pow_mul, ← pow_mul, ← mul_assoc, mul_comm _ N, pow_mul, hnp, inv_pow, ← zpow_natCast,
      ← zpow_neg, ← zpow_natCast, ← zpow_mul] at e2
    have e3 := zpow_right_injective₀ (zero_lt_one.trans hp1) hp1.ne' e2
    have e4 : N ∣ d * (p ^ m * Module.finrank ℚ_[p] L) :=
      Int.natCast_dvd_natCast.1 (dvd_neg.1 (e3 ▸ Dvd.intro_left _ rfl))
    refine Nat.Coprime.dvd_of_dvd_mul_right ?_ e4
    exact Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (Nat.Coprime.coprime_mul_right_right hN))
      (Nat.Coprime.coprime_mul_left_right hN)
  choose τ hτ using fun i : Fin N => exists_algEquiv_map_root_of_prime (M := M) (z := ξ ^ (i : ℕ) * w) hN0 hw
    (by rw [mul_pow, ← pow_mul, mul_comm _ N, pow_mul, hξ.pow_eq_one, one_pow, one_mul, hw]) hM
  obtain ⟨σ, hfix, hσ⟩ : ∃ σ : Fin N → (PadicAlgCl p ≃ₐ[L] PadicAlgCl p),
      (∀ i, ∀ a ∈ A ∪ {y : PadicAlgCl p | IsOfFinOrder y}, σ i a = a) ∧
        ∀ i, σ i w = ξ ^ (i : ℕ) * w :=
    ⟨fun i => (τ i).restrictScalars L,
      fun i a ha => (τ i).commutes ⟨a, IntermediateField.subset_adjoin _ _ ha⟩, hτ⟩
  have hin := fun i => norm_map_sub_lt_one_of_fixes_rootsOfUnity (σ i) fun y hy => hfix i y (Or.inr hy)
  refine ⟨σ, fun i => ⟨hfix i, hin i⟩, fun x a q ha hx i j hij => ?_⟩
  refine le_antisymm (by simpa [norm_algEquiv_apply_padicAlgCl] using padicAlgCl_norm_sub_le_max (x := σ i x) (y := σ j x)) ?_
  by_contra hlt
  push Not at hlt
  have hx0 : x ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt hlt)
  have hv : ‖x ^ q / w ^ a‖ = 1 := by
    rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 (pow_ne_zero _ hw0)), norm_pow, norm_pow]
    refine (pow_left_inj₀ (by positivity) (by positivity) hN0).1 ?_
    rw [← pow_mul, mul_comm, hx, ← pow_mul, mul_comm, pow_mul, hnp]
  have h1 := norm_pow_sub_one_lt_one (norm_div_sub_one_lt_one (a := σ i x) (b := σ j x) (by rwa [norm_algEquiv_apply_padicAlgCl])) q
  have h2 := norm_div_sub_one_lt_one (a := σ j (x ^ q / w ^ a)) (b := x ^ q / w ^ a) (by rw [hv]; exact hin j _ hv.le)
  have h3 := norm_div_sub_one_lt_one (b := σ i (x ^ q / w ^ a)) (a := x ^ q / w ^ a) (by
    rw [norm_algEquiv_apply_padicAlgCl, hv, norm_sub_rev]; exact hin i _ hv.le)
  have h4 := norm_mul_sub_one_lt_one (norm_mul_sub_one_lt_one h1 h2) h3
  have hξ0 : ξ ≠ 0 := hξ.ne_zero hN0
  have hi0 : σ i x ≠ 0 := by simpa using hx0
  have hj0 : σ j x ≠ 0 := by simpa using hx0
  have hξa := hξ.pow_of_coprime a ha
  have e : (σ i x / σ j x) ^ q * (σ j (x ^ q / w ^ a) / (x ^ q / w ^ a)) *
      (x ^ q / w ^ a / σ i (x ^ q / w ^ a)) = (ξ ^ a) ^ (i : ℕ) / (ξ ^ a) ^ (j : ℕ) := by
    simp only [map_div₀, map_pow, hσ, div_pow, mul_pow, ← pow_mul, mul_comm a]
    field_simp
  rw [e] at h4
  have h5 := rootOfUnity_eq_one_of_norm_sub_one_lt hpN (by
    rw [div_pow, ← pow_mul, ← pow_mul (ξ ^ a), mul_comm _ N, mul_comm _ N, pow_mul, pow_mul (ξ ^ a),
      hξa.pow_eq_one]; simp) h4
  rw [div_eq_one_iff_eq (by positivity)] at h5
  exact hij (Fin.ext (hξa.pow_inj i.2 j.2 h5))

end ProPGrothendieck.AbsoluteGenusZero
