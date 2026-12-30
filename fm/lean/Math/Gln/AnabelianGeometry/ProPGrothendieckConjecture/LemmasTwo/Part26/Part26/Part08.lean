import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part27
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.Z
section
variable {M : Type} [Field M] {v : AbsoluteValue M ℝ} (hv : IsNonarchimedean v)
section
include hv
theorem th_sum {ι : Type} (s : Finset ι) (f : ι → M) {r : ℝ} (r0 : 0 < r) (h : ∀ i ∈ s, v (f i) < r) : v (∑ i ∈ s, f i) < r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using r0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hv _ _).trans_lt (max_lt (h _ (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))
theorem nonarch_sum_le_of_forall_le {ι : Type} (s : Finset ι) (f : ι → M) {r : ℝ} (r0 : 0 ≤ r) (h : ∀ i ∈ s, v (f i) ≤ r) : v (∑ i ∈ s, f i) ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using r0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hv _ _).trans (max_le (h _ (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))
theorem th_sub {a b : M} {r : ℝ} (x : v a < r) (y : v b < r) : v (a - b) < r := by
  rw [sub_eq_add_neg]; exact (hv _ _).trans_lt (max_lt x (by rwa [v.map_neg]))
theorem th_eq {a b : M} (h : v (a - b) < v b) : v a = v b := by
  rw [← sub_add_cancel a b]; exact CompatibilityTheory.IsNonarchimedean.add_eq_right_of_lt hv h
theorem th_cop {p n : ℕ} (hp : p.Prime) (vp : v (p : M) < 1) (h : ¬ p ∣ n) : v (n : M) = 1 := by
  refine le_antisymm (CompatibilityTheory.IsNonarchimedean.apply_natCast_le_one hv) (not_lt.1 fun lt => ?_)
  obtain ⟨a, b, e⟩ : IsCoprime (n : ℤ) p := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 h).symm
  have e' : (a : M) * n + b * p = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → M) e
  have := hv ((a : M) * n) (b * p)
  rw [e', map_one, map_mul, map_mul] at this
  exact this.not_gt (max_lt (mul_lt_one_of_nonneg_of_lt_one_right (CompatibilityTheory.IsNonarchimedean.apply_intCast_le_one hv) (v.nonneg _) lt)
    (mul_lt_one_of_nonneg_of_lt_one_right (CompatibilityTheory.IsNonarchimedean.apply_intCast_le_one hv) (v.nonneg _) vp))
end
def thW : ValuationSubring M where
  carrier := {a | v a ≤ 1}
  mul_mem' := fun {a b} x y => (map_mul v a b).le.trans (mul_le_one₀ x (v.nonneg _) y)
  one_mem' := (map_one v).le
  add_mem' := fun {a b} x y => (hv a b).trans (max_le x y)
  zero_mem' := (map_zero v).le.trans zero_le_one
  neg_mem' := fun {a} x => (v.map_neg a).le.trans x
  mem_or_inv_mem' := fun a => (le_total (v a) 1).imp id fun h => (map_inv₀ v a).le.trans (inv_le_one_of_one_le₀ h)
theorem abv_lt_of_valuation_lt {a b : M} (h : (thW hv).valuation a < (thW hv).valuation b) : v a < v b := by
  by_contra q
  rw [not_lt] at q
  rcases eq_or_ne a 0 with rfl | a0
  · rw [map_zero] at q
    rw [v.eq_zero.1 (le_antisymm q (v.nonneg _))] at h
    exact lt_irrefl _ h
  · have m : b / a ∈ thW hv := show v (b / a) ≤ 1 by rw [map_div₀]; exact div_le_one_of_le₀ q (v.nonneg _)
    rw [← ValuationSubring.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 a0))] at m
    exact m.not_gt h
def thm : Ideal (thW hv) where
  carrier := {a | v a.1 < 1}
  add_mem' := fun {a b} x y => (hv a.1 b.1).trans_lt (max_lt x y)
  zero_mem' := (map_zero v).le.trans_lt zero_lt_one
  smul_mem' := fun c a x => by
    show v (c.1 * a.1) < 1
    rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right c.2 (v.nonneg _) x
instance thp : (thm hv).IsPrime := ⟨(Ideal.ne_top_iff_one _).2 fun h => (show v 1 < 1 from h).ne (map_one v), fun {a b} h => by
  by_contra q
  rw [not_or] at q
  have x : v a.1 = 1 := le_antisymm a.2 (not_lt.1 q.1)
  have y : v b.1 = 1 := le_antisymm b.2 (not_lt.1 q.2)
  exact (show v (a.1 * b.1) < 1 from h).ne (by rw [map_mul, x, y, one_mul])⟩
def thr (x : M) : thW hv ⧸ thm hv := if h : v x ≤ 1 then Ideal.Quotient.mk _ ⟨x, h⟩ else 0
theorem abv_residue_eq_quotient_mk {x : M} (h : v x ≤ 1) : thr hv x = Ideal.Quotient.mk _ ⟨x, h⟩ := dif_pos h
theorem th_rmul {x y : M} (a : v x ≤ 1) (b : v y ≤ 1) : thr hv (x * y) = thr hv x * thr hv y := by
  rw [abv_residue_eq_quotient_mk hv a, abv_residue_eq_quotient_mk hv b, abv_residue_eq_quotient_mk hv (show v (x * y) ≤ 1 from (thW hv).mul_mem _ _ a b), ← map_mul]; rfl
theorem abv_residue_add {x y : M} (a : v x ≤ 1) (b : v y ≤ 1) : thr hv (x + y) = thr hv x + thr hv y := by
  rw [abv_residue_eq_quotient_mk hv a, abv_residue_eq_quotient_mk hv b, abv_residue_eq_quotient_mk hv (show v (x + y) ≤ 1 from (thW hv).add_mem _ _ a b), ← map_add]; rfl
theorem abv_residue_eq_iff_sub_lt_one {x y : M} (a : v x ≤ 1) (b : v y ≤ 1) : thr hv x = thr hv y ↔ v (x - y) < 1 := by
  rw [abv_residue_eq_quotient_mk hv a, abv_residue_eq_quotient_mk hv b, Ideal.Quotient.eq]; rfl
theorem abv_residue_one : thr hv 1 = 1 := (abv_residue_eq_quotient_mk hv (map_one v).le).trans (map_one _)
theorem abv_residue_zero : thr hv 0 = 0 := (abv_residue_eq_quotient_mk hv ((map_zero v).le.trans zero_le_one)).trans (map_zero _)
theorem abv_residue_eq_zero_iff_lt_one {x : M} (a : v x ≤ 1) : thr hv x = 0 ↔ v x < 1 := by
  rw [← abv_residue_zero hv, abv_residue_eq_iff_sub_lt_one hv a ((map_zero v).le.trans zero_le_one), sub_zero]
theorem th_rpow {x : M} (a : v x ≤ 1) (n : ℕ) : thr hv (x ^ n) = thr hv x ^ n := n.rec (by rw [pow_zero, pow_zero, abv_residue_one]) fun n h => by
  rw [pow_succ, pow_succ, th_rmul hv (by rw [map_pow]; exact pow_le_one₀ (v.nonneg _) a) a, h]
theorem thr_sum {ι : Type} (s : Finset ι) (f : ι → M) (h : ∀ i ∈ s, v (f i) ≤ 1) : thr hv (∑ i ∈ s, f i) = ∑ i ∈ s, thr hv (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using abv_residue_zero hv
  | insert a s ha ih =>
    have k := fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, abv_residue_add hv (h _ (Finset.mem_insert_self _ _)) (nonarch_sum_le_of_forall_le hv _ _ zero_le_one k), ih k]
end
section
variable {K M : Type} [Field K] [Field M] [Algebra K M] {v : AbsoluteValue M ℝ} (hv : IsNonarchimedean v)
variable (K v) in
def thD : Subgroup (M ≃ₐ[K] M) where
  carrier := {τ | ∀ a, v (τ a) = v a}
  mul_mem' := fun {σ τ} x y a => (x _).trans (y a)
  one_mem' := fun _ => rfl
  inv_mem' := fun {τ} x a => by
    show v (τ.symm a) = v a
    rw [← x (τ.symm a), τ.apply_symm_apply]
variable (K) in
def thI : Subgroup (thD K v) where
  carrier := {τ | ∀ a, v a ≤ 1 → v (τ.1 a - a) < 1}
  mul_mem' := fun {σ τ} x y a h => by
    show v (σ.1 (τ.1 a) - a) < 1
    rw [← sub_add_sub_cancel _ (τ.1 a) a]
    exact (hv _ _).trans_lt (max_lt (x _ ((τ.2 a).trans_le h)) (y a h))
  one_mem' := fun a _ => by
    show v (a - a) < 1
    rw [sub_self, map_zero]; exact zero_lt_one
  inv_mem' := fun {τ} x a h => by
    show v (τ.1.symm a - a) < 1
    rw [← τ.2, map_sub, τ.1.apply_symm_apply, v.map_sub]
    exact x a h
section
include hv
theorem th_avg (H : Subgroup (thD K v)) [Fintype (thD K v ⧸ H)] (y : M) {r : ℝ} (h : ∀ η ∈ H, v (η.1 y - y) < r) (σ : thD K v) :
    v (σ.1 (∑ q : thD K v ⧸ H, q.out.1 y) - ∑ q : thD K v ⧸ H, q.out.1 y) < r := by
  have r0 : 0 < r := by
    have := h 1 H.one_mem
    rwa [show (1 : thD K v).1 y - y = 0 from sub_self y, map_zero] at this
  rw [map_sum, ← Equiv.sum_comp (MulAction.toPerm σ : Equiv.Perm (thD K v ⧸ H)) (fun q => q.out.1 y), ← Finset.sum_sub_distrib]
  refine th_sum hv _ _ r0 fun q _ => ?_
  have m : ((σ • q).out)⁻¹ * (σ * q.out) ∈ H := QuotientGroup.eq.1 (by
    rw [QuotientGroup.out_eq']
    conv_lhs => rw [← QuotientGroup.out_eq' q]
    rfl)
  have e : σ.1 (q.out.1 y) = (σ • q).out.1 ((((σ • q).out)⁻¹ * (σ * q.out)).1 y) :=
    (congrArg (fun τ : thD K v => τ.1 y) (mul_inv_cancel_left (σ • q).out (σ * q.out))).symm
  rw [MulAction.toPerm_apply, e, ← map_sub, (σ • q).out.2]
  exact h _ m
theorem abv_apply_mul_sub_mul_lt {σ : thD K v} {x y : M} (a : v (σ.1 x - x) < v x) (b : v (σ.1 y - y) < v y) : v (σ.1 (x * y) - x * y) < v (x * y) := by
  rw [map_mul, show σ.1 x * σ.1 y - x * y = σ.1 x * (σ.1 y - y) + y * (σ.1 x - x) by ring, map_mul v x]
  have x0 : 0 < v x := (v.nonneg _).trans_lt a
  have y0 : 0 < v y := (v.nonneg _).trans_lt b
  refine (hv _ _).trans_lt (max_lt ?_ ?_)
  · rw [map_mul, σ.2]; exact mul_lt_mul_of_pos_left b x0
  · rw [map_mul, mul_comm]; exact mul_lt_mul_of_pos_right a y0
end
def residueQuotientHom (τ : thD K v) : thW hv →* thW hv ⧸ thm hv where
  toFun w := thr hv (τ.1 w.1)
  map_one' := by
    show thr hv (τ.1 1) = 1
    rw [map_one, abv_residue_one]
  map_mul' a b := by
    show thr hv (τ.1 (a.1 * b.1)) = _
    rw [map_mul, th_rmul hv ((τ.2 _).trans_le a.2) ((τ.2 _).trans_le b.2)]
theorem hilbert90_exists_abv_eq_decomposition_near_fixed [Finite (M ≃ₐ[K] M)] {π : M} (π0 : π ≠ 0) (h : ∀ η ∈ thI K hv, v (η.1 π - π) < v π) :
    ∃ a, v a = v π ∧ ∀ σ : thD K v, v (σ.1 a - a) < v a := by
  classical
  have := Fintype.ofFinite (thD K v ⧸ thI K hv)
  have p0 := v.pos π0
  have u : ∀ τ : thD K v, v (τ.1 π / π) = 1 := fun τ => by rw [map_div₀, τ.2, div_self p0.ne']
  obtain ⟨w, w1, e⟩ : ∃ w, v w ≤ 1 ∧ v (∑ q : thD K v ⧸ thI K hv, q.out.1 (π * w)) = v π := by
    by_contra H'
    have H : ∀ w, v w ≤ 1 → v (∑ q : thD K v ⧸ thI K hv, q.out.1 (π * w)) ≠ v π := fun w w1 e => H' ⟨w, w1, e⟩
    have li := (linearIndependent_monoidHom (thW hv) (thW hv ⧸ thm hv)).comp (fun q : thD K v ⧸ thI K hv => residueQuotientHom hv q.out) (fun q q' e => by
      rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', QuotientGroup.eq]
      intro a a1
      have k := (abv_residue_eq_iff_sub_lt_one hv ((q.out.2 a).trans_le a1) ((q'.out.2 a).trans_le a1)).1 (DFunLike.congr_fun e ⟨a, a1⟩)
      rw [← q.out.2, map_sub, v.map_sub]
      rwa [show q.out.1 ((q.out⁻¹ * q'.out).1 a) = q'.out.1 a from congrArg (fun τ : thD K v => τ.1 a) (mul_inv_cancel_left q.out q'.out)])
    have z := Fintype.linearIndependent_iff.1 li (fun q => thr hv (q.out.1 π / π)) (funext fun w => by
      have b : ∀ q : thD K v ⧸ thI K hv, v (q.out.1 (π * w.1)) ≤ v π := fun q => by
        rw [q.out.2, map_mul]; exact mul_le_of_le_one_right p0.le w.2
      have t : ∀ q : thD K v ⧸ thI K hv, thr hv (q.out.1 π / π) * residueQuotientHom hv q.out w = thr hv (q.out.1 (π * w.1) / π) := fun q => by
        rw [show residueQuotientHom hv q.out w = thr hv (q.out.1 w.1) from rfl, ← th_rmul hv (u _).le ((q.out.2 _).trans_le w.2), map_mul, div_mul_eq_mul_div]
      have s := nonarch_sum_le_of_forall_le hv Finset.univ (fun q : thD K v ⧸ thI K hv => q.out.1 (π * w.1)) p0.le fun q _ => b q
      simp only [Finset.sum_apply, Pi.smul_apply, Function.comp, smul_eq_mul, Pi.zero_apply]
      rw [Finset.sum_congr rfl fun q _ => t q, ← thr_sum hv _ _ (fun q _ => by rw [map_div₀]; exact div_le_one_of_le₀ (b q) p0.le), ← Finset.sum_div,
        abv_residue_eq_zero_iff_lt_one hv (by rw [map_div₀]; exact div_le_one_of_le₀ s p0.le), map_div₀, div_lt_one p0]
      exact lt_of_le_of_ne s (H w.1 w.2)) (QuotientGroup.mk 1)
    exact (u _).not_lt ((abv_residue_eq_zero_iff_lt_one hv (u _).le).1 z)
  refine ⟨_, e, fun σ => e.symm ▸ th_avg hv _ _ (fun η m => ?_) σ⟩
  rw [map_mul, show η.1 π * η.1 w - π * w = η.1 π * (η.1 w - w) + w * (η.1 π - π) by ring]
  refine (hv _ _).trans_lt (max_lt ?_ ?_)
  · rw [map_mul, η.2]; exact mul_lt_of_lt_one_right p0 (m w w1)
  · rw [map_mul]; exact (mul_le_of_le_one_left (v.nonneg _) w1).trans_lt (h η m)
include hv in
theorem sylow_exists_fixed_value_eq_pow_prime_pow [Finite (M ≃ₐ[K] M)] {p : ℕ} [hp : Fact p.Prime] (vp : v (p : M) < 1) {a : M} (h : ∀ σ : thD K v, v (σ.1 a - a) < v a) :
    ∃ (s : ℕ) (z : M), (∀ σ : thD K v, σ.1 z = z) ∧ v z = v a ^ p ^ s := by
  classical
  let S : Sylow p (thD K v) := default
  have := Fintype.ofFinite (S : Subgroup (thD K v))
  have := Fintype.ofFinite (thD K v ⧸ (S : Subgroup (thD K v)))
  obtain ⟨s, hs⟩ := IsPGroup.iff_card.1 S.2
  obtain ⟨b, hb'⟩ : ∃ b, b = ∏ ρ : (S : Subgroup (thD K v)), ρ.1.1 a := ⟨_, rfl⟩
  have vb : v b = v a ^ p ^ s := by rw [hb', map_prod, Finset.prod_congr rfl fun ρ _ => ρ.1.2 a, Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hs]
  have a0 : 0 < v a := (v.nonneg _).trans_lt (h 1)
  have b0 : 0 < v b := vb ▸ pow_pos a0 _
  have hb : ∀ σ : thD K v, v (σ.1 b - b) < v b := fun σ => hb' ▸ Finset.prod_induction _ (fun x => v (σ.1 x - x) < v x) (fun x y => abv_apply_mul_sub_mul_lt hv)
    (by rw [map_one, sub_self, map_zero, map_one]; exact zero_lt_one) fun ρ _ => by
      rw [ρ.1.2, ← sub_sub_sub_cancel_right _ _ a]
      exact th_sub hv (h (σ * ρ.1)) (h _)
  have fb : ∀ η ∈ (S : Subgroup (thD K v)), η.1 b = b := fun η m => by
    rw [hb', map_prod]; exact Equiv.prod_comp (Equiv.mulLeft (⟨η, m⟩ : (S : Subgroup (thD K v)))) (fun ρ => ρ.1.1 a)
  refine ⟨s, ∑ q : thD K v ⧸ (S : Subgroup (thD K v)), q.out.1 b, fun σ => ?_, ?_⟩
  · by_contra q
    have r0 := v.pos (sub_ne_zero.2 q)
    exact lt_irrefl _ (th_avg hv (S : Subgroup (thD K v)) b (fun η m => by rw [fb η m, sub_self, map_zero]; exact r0) σ)
  · have n1 : v ((Fintype.card (thD K v ⧸ (S : Subgroup (thD K v))) : ℕ) : M) = 1 := th_cop hv hp.1 vp (by
      rw [← Nat.card_eq_fintype_card]; exact S.not_dvd_index)
    rw [← vb, ← one_mul (v b), ← n1, ← map_mul]
    refine th_eq hv ?_
    rw [map_mul, n1, one_mul, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const, ← Finset.sum_sub_distrib]
    exact th_sum hv _ _ b0 fun q _ => hb _
end
end ProPGrothendieck.MotivicMarkedExtensions.T1.Z
