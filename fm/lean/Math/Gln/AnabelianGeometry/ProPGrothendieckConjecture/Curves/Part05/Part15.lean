import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part05
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part13

noncomputable section
namespace ProPGrothendieck.CurveTowers.G
open Polynomial ProPGrothendieck.CurveTowers.F
section
variable {F : Type} [Field F]
theorem isIntegral_of_forall_valuationSubring_mem {R : Type} [CommRing R] [Algebra R F] {z : F} (h : ∀ W : ValuationSubring F, (∀ r, algebraMap R F r ∈ W) → z ∈ W) : IsIntegral R z := by
  by_contra hn
  have hnot : z ∉ (integralClosure R F).toSubring := hn
  obtain ⟨W, hRW, hW⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hnot
  exact hW (h W fun r => hRW (isIntegral_algebraMap (R := R) (x := r)))

theorem mem_valuationSubring_of_isIntegral₆ {R : Type} [CommRing R] [Algebra R F] {z : F} (h : IsIntegral R z) (W : ValuationSubring F) (hW : ∀ r, algebraMap R F r ∈ W) : z ∈ W :=
  AbsoluteGrothendieck.ResiduesAndForms.C.Res.places_mem_of_isIntegral W (algebraMap R F) hW h

theorem d1_sc (R S : Subring F) (M : Submonoid F) (hM : ∀ m ∈ M, m ∈ R) (h : ∀ s ∈ S, ∃ m ∈ M, m * s ∈ R) {a : F} (ha : IsIntegral S a) :
    ∃ m ∈ M, IsIntegral R (m * a) := by
  classical
  obtain ⟨q, hq, e⟩ := ha
  choose m hm using fun i => h (q.coeff i) (q.coeff i).2
  set μ := ∏ i ∈ Finset.range q.natDegree, m i with hμ
  have μM : μ ∈ M := prod_mem fun i _ => (hm i).1
  set Q := (q.map S.subtype).scaleRoots μ with hQ
  have mq : (q.map S.subtype).Monic := hq.map _
  have mQ : Q.Monic := (monic_scaleRoots_iff _).2 mq
  have hc : (Q.coeffs : Set F) ⊆ R := by
    intro c hc
    obtain ⟨n, hn, rfl⟩ := mem_coeffs_iff.mp hc
    rcases lt_or_eq_of_le (le_natDegree_of_mem_supp n hn) with l | l
    · rw [hQ, natDegree_scaleRoots, hq.natDegree_map] at l
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt l
      rw [hQ, coeff_scaleRoots, hq.natDegree_map, coeff_map, show q.natDegree - n = d + 1 by omega, pow_succ]
      have := Finset.mul_prod_erase _ m (Finset.mem_range.2 l)
      rw [← hμ] at this
      have e2 : S.subtype (q.coeff n) * (μ ^ d * μ) = μ ^ d * (∏ i ∈ (Finset.range q.natDegree).erase n, m i) * (m n * q.coeff n) := by
        nth_rewrite 2 [← this]; simp only [Subring.subtype_apply]; ring
      rw [e2]
      exact R.mul_mem (hM _ (M.mul_mem (M.pow_mem μM _) (prod_mem fun i _ => (hm i).1))) (hm n).2
    · rw [l, mQ.coeff_natDegree]; exact R.one_mem
  refine ⟨μ, μM, Q.toSubring R hc, (monic_toSubring _ _ _).2 mQ, ?_⟩
  have e1 : eval₂ (RingHom.id F) a (q.map S.subtype) = 0 := by rw [eval₂_map]; exact e
  have e3 := scaleRoots_eval₂_eq_zero (s := μ) _ e1
  rw [show algebraMap R F = (RingHom.id F).comp R.subtype from rfl, ← eval₂_map, map_toSubring]
  exact e3

variable {v : AbsoluteValue F ℝ} (hv : IsNonarchimedean v)
def normValuationSubring : ValuationSubring F where
  toSubring := st_O hv
  mem_or_inv_mem' a := by
    by_cases h : v a ≤ 1
    · exact Or.inl h
    · refine Or.inr (show v a⁻¹ ≤ 1 from ?_)
      rw [map_inv₀]; exact inv_le_one_of_one_le₀ (not_le.1 h).le
theorem mem_normValuationSubring_iff {a : F} : a ∈ normValuationSubring hv ↔ v a ≤ 1 := Iff.rfl
include hv
theorem d1_eq {a b : F} (h : v (a - b) < v a) : v b = v a := by
  refine le_antisymm ?_ (not_lt.1 fun l => ?_)
  · have := s0_sub hv a (a - b)
    rw [sub_sub_cancel, max_eq_left h.le] at this; exact this
  · have := st_lt hv h l
    rw [sub_add_cancel] at this; exact this.false
omit hv in
theorem div_lt_one_of_val_lt {a b : F} (h : v a < v b) : v (a / b) < 1 := by
  rw [map_div₀]; exact (div_lt_one ((v.nonneg a).trans_lt h)).2 h
omit hv in
theorem d1_pt (W : ValuationSubring F) (h : ∀ a, v a < 1 → a ∈ W) {u : F} (hu : v u ≤ 1) (hW : u ∉ W) : ∀ a ∈ W, v a ≤ 1 := fun a ha => not_lt.1 fun l => hW <| by
  have a0 : a ≠ 0 := by rintro rfl; rw [map_zero] at l; exact absurd l (by norm_num)
  rw [← mul_div_cancel₀ u a0]
  exact mul_mem ha (h _ (div_lt_one_of_val_lt (hu.trans_lt l)))
variable {K : Type} [NormedField K] [Algebra K F] (hc : ∀ c : K, v (algebraMap K F c) = ‖c‖)
include hc
omit hv in
theorem d1_smul (c : K) (a : F) : v (c • a) = ‖c‖ * v a := by rw [Algebra.smul_def, map_mul, hc]
theorem norm_finset_sum_le_of_forall_le {I : Type} (s : Finset I) (f : I → K) {r : ℝ} (r0 : 0 ≤ r) (h : ∀ i ∈ s, ‖f i‖ ≤ r) : ‖∑ i ∈ s, f i‖ ≤ r := by
  rw [← hc, map_sum]; exact st_sum hv _ _ r0 fun i hi => (hc _).trans_le (h i hi)
theorem exists_val_aeval_le_norm_coeff {x : F} (h1 : v x ≤ 1) (q : K[X]) : ∃ j, v (aeval x q) ≤ ‖q.coeff j‖ := by
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image (Finset.range (q.natDegree + 1)) (fun j => ‖q.coeff j‖) ⟨0, by simp⟩
  refine ⟨j, ?_⟩
  rw [aeval_eq_sum_range]
  refine st_sum hv _ _ (norm_nonneg _) fun i hi => ?_
  rw [d1_smul hc]
  exact (mul_le_of_le_one_right (norm_nonneg _) (st_p1 h1 _)).trans (hj i hi)
omit hv hc in
theorem d1_ind [IsAlgClosed K] (P : K[X] → Prop) (h0 : ∀ c, P (C c)) (h1 : ∀ γ q, P q → P ((X - C γ) * q)) (q : K[X]) : P q := by
  induction hn : q.natDegree generalizing q with
  | zero => rw [eq_C_of_natDegree_eq_zero hn]; exact h0 _
  | succ n ih =>
    obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_root q (degree_ne_of_natDegree_ne (n := 0) (by omega))
    have e := mul_divByMonic_eq_iff_isRoot.2 hγ
    rw [← e]; refine h1 _ _ (ih _ ?_)
    rw [natDegree_divByMonic _ (monic_X_sub_C γ), hn, natDegree_X_sub_C]; rfl
theorem norm_coeff_le_aeval [IsAlgClosed K] {x : F} (h1 : v x ≤ 1) (h2 : ∀ c : K, 1 ≤ v (x - algebraMap K F c)) (q : K[X]) : ∀ j, ‖q.coeff j‖ ≤ v (aeval x q) := by
  refine d1_ind (fun q => ∀ j, ‖q.coeff j‖ ≤ v (aeval x q)) (fun c j => ?_) (fun γ q ih j => ?_) q
  · rw [aeval_C, hc, coeff_C]; split_ifs <;> simp
  · have h3 : ‖γ‖ ≤ v (x - algebraMap K F γ) := by
      have := s0_sub hv x (x - algebraMap K F γ)
      rwa [sub_sub_cancel, hc, max_eq_right (h1.trans (h2 γ))] at this
    rw [map_mul, map_sub, aeval_X, aeval_C, map_mul, sub_mul, coeff_sub, coeff_C_mul, ← hc, map_sub]
    refine (s0_sub hv _ _).trans (max_le ?_ ?_)
    · rw [hc]
      refine le_trans ?_ (le_mul_of_one_le_left (v.nonneg _) (h2 γ))
      cases j with
      | zero => simp
      | succ j => rw [coeff_X_mul]; exact ih j
    · rw [hc, norm_mul]; exact mul_le_mul h3 (ih j) (norm_nonneg _) (v.nonneg _)
def d1R : Subring F where
  carrier := {a | ∃ c : K, ‖c‖ ≤ 1 ∧ v (a - algebraMap K F c) < 1}
  zero_mem' := ⟨0, by simp, by simp⟩
  one_mem' := ⟨1, by simp, by simp⟩
  add_mem' := by
    rintro a b ⟨c, h1, h2⟩ ⟨d, h3, h4⟩
    refine ⟨c + d, ?_, ?_⟩
    · rw [← hc, map_add]; exact st_le hv ((hc c).trans_le h1) ((hc d).trans_le h3)
    · rw [map_add, add_sub_add_comm]; exact st_lt hv h2 h4
  neg_mem' := by
    rintro a ⟨c, h1, h2⟩
    exact ⟨-c, by rwa [norm_neg], by rwa [map_neg, ← neg_sub', v.map_neg]⟩
  mul_mem' := by
    rintro a b ⟨c, h1, h2⟩ ⟨d, h3, h4⟩
    refine ⟨c * d, by rw [norm_mul]; exact mul_le_one₀ h1 (norm_nonneg _) h3, ?_⟩
    have hb : v b ≤ 1 := by have := st_le hv h4.le ((hc d).trans_le h3); rwa [sub_add_cancel] at this
    rw [show a * b - algebraMap K F (c * d) = b * (a - algebraMap K F c) + algebraMap K F c * (b - algebraMap K F d) by rw [map_mul]; ring]
    exact st_lt hv ((st_mul hb le_rfl).trans_lt h2) ((st_mul ((hc c).trans_le h1) le_rfl).trans_lt h4)
theorem d1_const [IsAlgClosed K] {u : F} (h1 : v u ≤ 1) (h : ∀ W : ValuationSubring F, (∀ a, v a < 1 → a ∈ W) → (∀ c : K, ‖c‖ ≤ 1 → algebraMap K F c ∈ W) → u ∈ W) :
    ∃ c : K, v (u - algebraMap K F c) < 1 := by
  by_contra! h2
  have hi : IsIntegral (d1R hv hc) u := isIntegral_of_forall_valuationSubring_mem fun W hW => h W (fun a ha => hW ⟨a, 0, by simp, by simpa using ha⟩) fun c l => hW ⟨_, c, l, by simp⟩
  obtain ⟨q, hq, e⟩ := hi
  choose c hc1 hc2 using fun i => (q.coeff i).2
  set Q : K[X] := ∑ i ∈ Finset.range (q.natDegree + 1), monomial i (c i) with hQ
  have e1 : Q.coeff q.natDegree = c q.natDegree := by simp [hQ, coeff_monomial]
  have e2 := norm_coeff_le_aeval hv hc h1 h2 Q q.natDegree
  have e3 := hc2 q.natDegree
  rw [hq.coeff_natDegree, OneMemClass.coe_one, ← v.map_one] at e3
  rw [e1, ← hc, d1_eq hv e3, v.map_one] at e2
  refine absurd e2 (not_le.2 ?_)
  rw [eval₂_eq_sum_range] at e
  rw [← v.map_neg, ← zero_sub, ← e, hQ, map_sum]
  refine abv_sum_sub_sum_lt_one hv _ _ _ fun i _ => ?_
  rw [aeval_monomial, ← sub_mul, mul_comm]
  exact (st_mul (st_p1 h1 _) le_rfl).trans_lt (hc2 i)
omit hv hc in
theorem d1_det {A : Type} {r : ℝ} (r0 : 0 ≤ r) (n : ℕ) (φ : A → Fin n → K) (h : ∀ (d : Fin n → K) i, ∃ a, r * ‖d i‖ ≤ ‖∑ j, d j * φ a j‖) :
    ∃ a : Fin n → A, r ^ n ≤ ‖(Matrix.of fun j => φ (a j)).det‖ := by
  induction n with
  | zero => exact ⟨Fin.elim0, by simp⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih (fun a j => φ a j.succ) fun d i => by
      obtain ⟨a, ha⟩ := h (Fin.cons 0 d) i.succ
      exact ⟨a, by simpa [Fin.sum_univ_succ] using ha⟩
    obtain ⟨b, hb⟩ := h (fun j => (-1) ^ (j : ℕ) * (Matrix.of fun i l => φ (a i) (j.succAbove l)).det) 0
    refine ⟨Fin.cons b a, ?_⟩
    rw [Matrix.det_succ_row_zero]
    refine le_trans ?_ (hb.trans_eq (congrArg _ (Finset.sum_congr rfl fun j _ => ?_)))
    · rw [pow_succ']; refine mul_le_mul_of_nonneg_left ?_ r0
      simpa using ha
    · rw [mul_right_comm]; rfl
theorem norm_det_le_prod_of_norm_entry_le {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (β : Fin n → ℝ) (h0 : ∀ i, 0 ≤ β i) (h : ∀ i j, ‖M i j‖ ≤ β i) : ‖M.det‖ ≤ ∏ i, β i := by
  rw [Matrix.det_apply']
  refine norm_finset_sum_le_of_forall_le hv hc _ _ (Finset.prod_nonneg fun i _ => h0 i) fun σ _ => ?_
  rw [norm_mul, norm_prod, ← Equiv.prod_comp σ β]
  have : ‖((Equiv.Perm.sign σ : ℤ) : K)‖ = 1 := by rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]
  rw [this, one_mul]
  exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => h _ _
theorem d1_lin {A : Type} {ρ ε : ℝ} (r0 : 0 < ρ) (e0 : 0 ≤ ε) (e1 : ε < 1) (n : ℕ) (φ : A → Fin (n + 1) → K) (h1 : ∀ a i, ‖φ a i‖ ≤ ρ)
    (h2 : ∀ r < ρ, ∀ (d : Fin (n + 1) → K) i, ∃ a, r * ‖d i‖ ≤ ‖∑ j, d j * φ a j‖)
    (h3 : ∀ a : Fin (n + 1) → A, ∃ (c : Fin (n + 1) → K) (j : _), ‖c j‖ = 1 ∧ ∀ i, ‖∑ l, c l * φ (a l) i‖ ≤ ρ * ε) : False := by
  have k : ∀ r, 0 ≤ r → r < ρ → r ^ (n + 1) ≤ ρ ^ (n + 1) * ε := fun r l1 l2 => by
    obtain ⟨a, ha⟩ := d1_det l1 _ φ (h2 r l2)
    obtain ⟨c, j, hj, hs⟩ := h3 a
    have e := Matrix.det_updateRow_sum (Matrix.of fun j => φ (a j)) j c
    have := norm_det_le_prod_of_norm_entry_le hv hc ((Matrix.of fun j => φ (a j)).updateRow j (∑ k, c k • (Matrix.of fun j => φ (a j)) k)) (Function.update (fun _ => ρ) j (ρ * ε))
      (fun i => by by_cases h : i = j <;> simp [Function.update, h] <;> positivity) fun i l => by
        by_cases h : i = j
        · subst h; simpa [Finset.sum_apply] using hs l
        · simpa [Matrix.updateRow_ne h, h] using h1 _ _
    rw [e, norm_smul, hj, one_mul, Finset.prod_update_of_mem (Finset.mem_univ _), Finset.prod_const, Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem (Finset.mem_univ _)] at this
    refine ha.trans (this.trans_eq ?_)
    simp [pow_succ]; ring
  have : ρ ^ (n + 1) ≤ ρ ^ (n + 1) * ε := by
    have t : Filter.Tendsto (fun r : ℝ => r ^ (n + 1)) (nhdsWithin ρ (Set.Iio ρ)) (nhds (ρ ^ (n + 1))) := ((continuous_pow _).tendsto ρ).mono_left nhdsWithin_le_nhds
    exact le_of_tendsto t (Filter.mem_of_superset (Ioo_mem_nhdsLT r0) fun r hr => k r hr.1.le hr.2)
  have p := pow_pos r0 (n + 1)
  nlinarith
end
end ProPGrothendieck.CurveTowers.G
