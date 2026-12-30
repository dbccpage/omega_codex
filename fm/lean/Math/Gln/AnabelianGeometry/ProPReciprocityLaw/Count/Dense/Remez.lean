import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Dense.Analytic
import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Dense.Tangent

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Count.Dense
open Filter MvPolynomial

variable {l r : ℕ} {K Γ V : Type} [NormedField K] [Group Γ]

def entries (X : V → Mat r K) (w : V × Fin r × Fin r) : K := X w.1 w.2.1 w.2.2

def HasDegrees (Q : MvPolynomial (V × Fin r × Fin r) K) (D : V → ℕ) : Prop :=
  ∀ μ ∈ Q.support, ∀ v, ∑ x, μ (v, x) = D v

variable [Fintype V]

def differential (Q : MvPolynomial (V × Fin r × Fin r) K) (g : V → Mat r K) :
    (V → Mat r K) →ₗ[K] K where
  toFun Y := ∑ w, entries (g * Y) w * eval (entries g) (pderiv w Q)
  map_add' _ _ := by simp [entries, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [entries, Finset.mul_sum, mul_assoc]

lemma differential_apply (Q : MvPolynomial (V × Fin r × Fin r) K) (g Y : V → Mat r K) :
    differential Q g Y = ∑ w, entries (g * Y) w * eval (entries g) (pderiv w Q) := rfl

lemma HasDegrees.differential_single [DecidableEq V] {Q : MvPolynomial (V × Fin r × Fin r) K} {D : V → ℕ}
    (h : HasDegrees Q D) (g : V → Mat r K) (v : V) :
    differential Q g (Pi.single v 1) = D v * eval (entries g) Q := by
  have : Q.IsWeightedHomogeneous (fun w => if w.1 = v then 1 else 0) (D v) := fun μ hμ => by
    rw [← h μ (mem_support_iff.2 hμ) v, Finsupp.weight_eq_sum, Fintype.sum_prod_type]
    simp
  rw [← nsmul_eq_mul, ← map_nsmul, ← this.sum_weight_X_mul_pderiv, map_sum, differential_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases e : w.1 = v <;> simp [entries, e]

variable [Fact l.Prime] [Algebra ℤ_[l] K] [NormSMulClass ℤ_[l] K]

lemma hasSlope_eval {W : Type} [Fintype W] {f : ℕ → W → K} {a : W → K}
    (h : ∀ w, HasSlope l (f · w) (a w)) (Q : MvPolynomial W K) :
    HasSlope l (fun n => eval (f n) Q) (∑ w, a w * eval (f 0) (pderiv w Q)) := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C c => simpa using hasSlope_const c
  | add P Q hP hQ => simpa [mul_add, Finset.sum_add_distrib] using hP.add hQ
  | mul_X Q w hQ =>
    convert hQ.mul (h w) using 1
    · simp
    · simp only [pderiv_mul, map_add, map_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul, eval_X,
        mul_assoc, add_right_inj]
      rw [Fintype.sum_eq_single w fun w' e => by simp [pderiv_X_of_ne e.symm]]
      simp [mul_comm]

variable [IsUltrametricDist K] {ρ : V → Γ →* Mat r K} (hl : l ≠ 2) (hρ : ∀ v, IsCongruence l (ρ v))
include hl hρ

lemma eventually_norm_differential_le (N : ℕ) : ∀ᶠ C in atTop, ∀ Q D, HasDegrees Q D → (∀ v, D v ≤ N) →
    ∀ x γ, ∃ n : ℕ, ‖differential Q (ρ · x) fun v => log l (ρ v γ)‖ ≤
      C * ‖eval (entries (ρ · (x * γ ^ n))) Q‖ := by
  let f (μ : V × Fin r × Fin r → Fin (N + 1)) : Γ → K := ∏ w, (fun x => entries (ρ · x) w) ^ (μ w).val
  filter_upwards [eventually_norm_slope_le hl (Set.finite_range f) (Set.range_subset_iff.2 fun μ =>
    prod_mem fun w _ => pow_mem ((hρ w.1).mem_analytic _ _) _)] with C hC Q D hQ hD x γ
  refine hC (fun x => eval (entries (ρ · x)) Q) ?_ x γ _ ?_
  · simp only [eval_eq', ← Finset.sum_fn]
    refine sum_mem fun μ hμ => ?_
    have (w : V × Fin r × Fin r) : μ w < N + 1 := Nat.lt_succ_of_le <| (Finset.single_le_sum (f := fun x => μ (w.1, x))
      (by simp) (Finset.mem_univ w.2)).trans ((hQ μ hμ _).trans_le (hD _))
    convert Submodule.smul_mem _ (Q.coeff μ)
      (Submodule.subset_span (R := K) (Set.mem_range_self (f := f) fun w => ⟨μ w, this w⟩)) using 1
    ext y
    simp [f]
  · simpa only [pow_zero, mul_one, differential_apply] using
      hasSlope_eval (l := l) (f := fun n => entries (ρ · (x * γ ^ n)))
        (a := entries ((ρ · x) * fun v => log l (ρ v γ))) (fun w => by
          simpa [entries] using (hasSlopes_const (ρ w.1 x)).mul ((hρ w.1).hasSlopes γ) w.2.1 w.2.2) Q

variable [DecidableEq V] {G : ℕ → Subgroup Γ} {F : Filter ℕ} {s : ℕ → ℝ} {hs : Tendsto s F atTop}

lemma exists_norm_pderiv_le (h : tangent l ρ G hs = ⊤) : ∃ Θ : ℕ, ∀ N m : ℕ, 0 < m → ∀ᶠ j in F,
    ∀ H : Subgroup Γ, (∀ γ ∈ G j, γ ^ m ∈ H) → ∀ Q D, HasDegrees Q D → (∀ v, D v ≤ N) → ∀ w, ∀ x ∈ H,
      ∃ y ∈ H, ‖eval (entries (ρ · x)) (pderiv w Q)‖ ≤ s j ^ Θ * ‖eval (entries (ρ · y)) Q‖ := by
  obtain ⟨Θ, hΘ⟩ := exists_uniform (J := .univ) fun _ _ _ => h.ge Submodule.mem_top
  refine ⟨Θ + 2, fun N m hm => ?_⟩
  filter_upwards [hΘ, hs.eventually (eventually_all.2 fun v => (hρ v).eventually_norm_le),
    hs.eventually (eventually_norm_differential_le hl hρ N), hs.eventually_ge_atTop 1,
    hs.eventually_ge_atTop m] with j hspan hbound hmarkov h1 hms H hH Q D hQ hD ⟨v, a, b⟩ x hx
  have h0 : 0 ≤ s j := by positivity
  obtain ⟨Z, hZ, hle⟩ := hspan (Pi.single v (ρ v x⁻¹ * .single a b 1)) (by simp) (fun v' _ a' b' => by
    by_cases e : v' = v
    · by_cases e' : b' = b <;> simp [e, e', h0, hbound]
    · simpa [e]) (differential Q (ρ · x))
  rw [differential_apply, ← Pi.single_mul_right, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul,
    Fintype.sum_eq_single (v, a, b) (by
      rintro ⟨v', a', b'⟩ hne
      by_cases e : v' = v
      · simp only [entries, e, Pi.single_eq_same, Matrix.single_apply]
        grind
      · simp [entries, e])] at hle
  simp only [entries, Pi.single_eq_same, Matrix.single_apply_same, one_mul] at hle
  suffices ∃ y ∈ H, ‖differential Q (ρ · x) Z‖ ≤ s j ^ 2 * ‖eval (entries (ρ · y)) Q‖ from
    this.imp fun y hy => ⟨hy.1, by grw [hle, hy.2, pow_add, mul_assoc]⟩
  obtain ⟨γ, hγ, rfl⟩ | ⟨v', rfl⟩ := hZ
  · obtain ⟨n, hn⟩ := hmarkov Q D hQ hD x (γ ^ m)
    have : (fun v => log l (ρ v (γ ^ m))) = (m : K) • fun v => log l (ρ v γ) :=
      funext fun v => by rw [map_pow, (hρ v).log_pow, Pi.smul_apply]
    rw [this, map_smul, norm_smul] at hn
    refine ⟨_, mul_mem hx (pow_mem (hH γ hγ) n), ?_⟩
    grw [sq, mul_assoc, ← hn, ← hms, ← mul_assoc, ← one_le_mul_norm_natCast l hm, one_mul]
  · refine ⟨x, hx, ?_⟩
    grw [hQ.differential_single, norm_mul, IsUltrametricDist.norm_natCast_le_one, ← one_le_pow₀ h1]

theorem exists_norm_coeff_le (h : tangent l ρ G hs = ⊤) : ∃ Θ : ℕ, ∀ N m : ℕ, 0 < m → ∀ᶠ j in F,
    ∀ H : Subgroup Γ, (∀ γ ∈ G j, γ ^ m ∈ H) → ∀ Q D, HasDegrees Q D → (∀ v, D v ≤ N) → ∀ μ,
      ∃ y ∈ H, ‖Q.coeff μ‖ ≤ s j ^ (Θ * (N + 1)) * ‖eval (entries (ρ · y)) Q‖ := by
  obtain ⟨Θ, hΘ⟩ := exists_norm_pderiv_le hl hρ h
  refine ⟨(Θ + 1) * Fintype.card V, fun N m hm => ?_⟩
  filter_upwards [hΘ N m hm, hs.eventually_ge_atTop 1, hs.eventually_ge_atTop N] with j hj h1 hN H hH
  have key (μ : V × Fin r × Fin r →₀ ℕ) : ∀ Q, HasDegrees Q (fun v => ∑ x, μ (v, x)) →
      (∀ v, ∑ x, μ (v, x) ≤ N) →
      ∃ y ∈ H, ‖Q.coeff μ‖ ≤ s j ^ ((Θ + 1) * μ.degree) * ‖eval (entries (ρ · y)) Q‖ := by
    obtain ⟨t, rfl⟩ := Multiset.toFinsupp.surjective μ
    induction t using Multiset.induction_on with
    | empty =>
      intro Q hQ _
      obtain ⟨c, rfl⟩ : ∃ c, Q = C c := ⟨_, totalDegree_eq_zero_iff_eq_C.1 <|
        (totalDegree_eq_zero_iff _ Q).2 fun μ hμ w =>
          Finset.sum_eq_zero_iff.1 ((hQ μ hμ w.1).trans (by simp)) w.2 (Finset.mem_univ _)⟩
      exact ⟨1, one_mem _, by simp⟩
    | cons w t ih =>
      rw [← Multiset.singleton_add, add_comm, map_add, Multiset.toFinsupp_singleton]
      generalize t.toFinsupp = ν at ih
      intro Q hQ hD
      obtain ⟨x, hx, hle⟩ := ih (pderiv w Q) (fun μ hμ v => by
        rw [mem_support_iff, coeff_pderiv] at hμ
        simpa [Finset.sum_add_distrib] using hQ _ (mem_support_iff.2 (left_ne_zero_of_mul hμ)) v)
        fun v => le_trans (by simp [Finset.sum_add_distrib]) (hD v)
      obtain ⟨y, hy, hle'⟩ := hj H hH Q _ hQ hD w x hx
      have hw : ν w + 1 ≤ N := by
        simpa using (Finset.single_le_sum (by simp) (Finset.mem_univ w.2)).trans (hD w.1)
      refine ⟨y, hy, ?_⟩
      calc _ ≤ s j * ‖(pderiv w Q).coeff ν‖ := by
            grw [coeff_pderiv, norm_mul, ← hN, ← hw, mul_left_comm, ← Nat.cast_add_one,
              ← one_le_mul_norm_natCast l (Nat.add_one_pos (ν w)), mul_one]
        _ ≤ _ := by
            grw [hle, hle', map_add, Finsupp.degree_single]
            exact le_of_eq (by ring)
  intro Q D hQ hD μ
  by_cases hμ : μ ∈ Q.support
  · obtain rfl := funext (hQ μ hμ)
    refine (key μ Q hQ hD).imp fun y hy => ⟨hy.1, hy.2.trans ?_⟩
    have : μ.degree ≤ Fintype.card V * (N + 1) := by
      rw [Finsupp.degree_eq_sum, Fintype.sum_prod_type]
      exact Finset.sum_le_card_nsmul _ _ _ fun v _ => (hD v).trans N.le_succ
    rw [mul_assoc]
    gcongr
  · exact ⟨1, one_mem _, by rw [notMem_support_iff.1 hμ, norm_zero]; positivity⟩

end MainClauses.AnabelianReciprocity.ProP.Count.Dense
