import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.SeriesCocycles.PowerSeriesIdentity

noncomputable section
namespace ProPGrothendieck.CurveTowers.C
open Filter PowerSeries ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.CurveTowers.O ProPGrothendieck.CurveTowers.F
variable {p : ℕ} [Fact p.Prime] {f S G : ℂ_[p]⟦X⟧} {ρ σ R M : ℝ}
theorem bounded_series_comp_hasSum (hf : Bd ρ M f) (hS : Bd R σ S) (l : σ < ρ) (R0 : 0 ≤ R) (hG : ∀ m, HasSum (fun n => coeff n f * coeff m (S ^ n)) (coeff m G)) :
    Bd R M G ∧ ∀ t, ‖t‖ < R → HasSum (fun n => coeff n f * sv S t ^ n) (sv G t) := by
  have s0 := nonneg_of_series_bounded hS
  have r0 := s0.trans_lt l
  have M0 := nonneg_of_series_bounded hf
  have q := (div_lt_one r0).2 l
  have b (n) : Bd R (M * (σ / ρ) ^ n) (coeff n f • S ^ n) := series_bounded_mono (series_bounded_smul _ (series_bounded_pow R0 hS n)) R0 le_rfl (mp_term hf s0 l n)
  refine ⟨fun m => ?_, fun t o => ?_⟩
  · rcases (pow_nonneg R0 m).eq_or_lt with e | e
    · rwa [← e, mul_zero]
    exact (le_div_iff₀ e).1 (norm_le_of_hasSum_of_forall_le (hG m) fun n => (le_div_iff₀ e).2 ((b n m).trans (mul_le_of_le_one_right M0 (pow_le_one₀ (by positivity) q.le))))
  have R1 := (norm_nonneg t).trans_lt o
  have su : Summable fun k : ℕ × ℕ => coeff k.2 (coeff k.1 f • S ^ k.1) * t ^ k.2 := .of_norm_bounded
    (((summable_geometric_of_lt_one (by positivity) q).mul_left M).mul_of_nonneg (summable_geometric_of_lt_one (by positivity) ((div_lt_one R1).2 o)) (fun _ => by positivity) fun _ => by positivity)
    fun k => by rw [norm_mul, norm_pow]; exact mp_term (b k.1) (norm_nonneg t) o k.2
  have a1 := su.hasSum.prod_fiberwise fun n => (mp_summable (b n) o).hasSum
  have a2 := ((Equiv.prodComm ℕ ℕ).hasSum_iff.2 su.hasSum).prod_fiberwise fun m => (hG m).mul_right (t ^ m)
  rw [show sv G t = _ from a2.tsum_eq]
  convert a1 using 2 with n
  exact ((mp_smul _ _ t).trans (by rw [seriesValue_pow le_rfl (overconvergent_of_bound hS o)])).symm
theorem bounded_series_taylor_recentre (hf : Bd ρ M f) {h : ℂ_[p]} (l : ‖h‖ < ρ) (l' : R < ρ) (R0 : 0 ≤ R) {y : ℕ → ℂ_[p]} (hy : ∀ k, HasSum (fun n => coeff n ((PowerSeries.derivative (R := _))^[k] f) * h ^ n) (y k)) :
    Bd R M (mk fun k => y k / k.factorial) ∧ ∀ t, ‖t‖ < R → HasSum (fun n => coeff n f * (t + h) ^ n) (sv (mk fun k => y k / k.factorial) t) := by
  have := bounded_series_comp_hasSum (S := X + C h) (G := PowerSeries.mk fun k => y k / (k.factorial : ℂ_[p])) hf (σ := max ‖h‖ R) (fun k => by
    rcases k with _ | _ | k <;> simp [coeff_X, R0]) (max_lt l l') R0 fun m => by
    have e (n) : coeff m ((X + C h) ^ n) = h ^ (n - m) * n.choose m := by
      rw [← Polynomial.coeff_X_add_C_pow, ← Polynomial.coeff_coe]; simp
    rw [← hasSum_nat_add_iff' m, Finset.sum_eq_zero fun n o => by simp [e, Nat.choose_eq_zero_of_lt (Finset.mem_range.1 o)], sub_zero, coeff_mk]
    refine (congrArg (HasSum · _) (funext fun n => ?_)).mp ((hy m).div_const (m.factorial : ℂ_[p]))
    have := (Nat.cast_ne_zero (R := ℂ_[p])).2 m.factorial_ne_zero
    rw [e, coeff_iterate_derivative, Nat.ascFactorial_eq_factorial_mul_choose, Nat.add_sub_cancel]
    push_cast
    field_simp
  exact ⟨this.1, fun t o => by simpa only [seriesValue_add le_rfl (overconvergent_X (norm_nonneg t)) (overconvergent_C h), mp_X, mp_C] using this.2 t o⟩
theorem series_family_eq_zero_of_X_pow_dvd_derivative {I : Type} (E : I → ℂ_[p]⟦X⟧) (h0 : ∀ i, coeff 0 (E i) = 0) (h : ∀ n, (∀ i, X ^ n ∣ E i) → ∀ i, X ^ n ∣ PowerSeries.derivative (R := _) (E i)) (i : I) : E i = 0 := by
  have : ∀ n i, X ^ n ∣ E i := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      refine fun i => X_pow_dvd_iff.2 fun m l => ?_
      rcases m with _ | m
      · exact h0 i
      simpa [coeff_derivative, Nat.cast_add_one_ne_zero] using X_pow_dvd_iff.1 (h n ih i) m (by omega)
  exact PowerSeries.ext fun n => X_pow_dvd_iff.1 (this (n + 1) i) n n.lt_succ_self
section
variable {F : Type} (e : F → F) (z : F → ℂ_[p])
def ssT (a : F) : ℂ_[p]⟦X⟧ := mk fun n => z (e^[n] a) / n.factorial
theorem coeff_zero_taylorSeries (a : F) : coeff 0 (ssT e z a) = z a := by simp [ssT]
theorem derivative_taylorSeries₂ (a : F) : PowerSeries.derivative (R := _) (ssT e z a) = ssT e z (e a) := PowerSeries.ext fun n => by
  have := (Nat.cast_ne_zero (R := ℂ_[p])).2 n.factorial_ne_zero
  have := Nat.cast_add_one_ne_zero (R := ℂ_[p]) n
  simp only [ssT, coeff_derivative, coeff_mk, Nat.factorial_succ, Function.iterate_succ_apply]
  push_cast
  field_simp
theorem iterate_derivative_ssT (k : ℕ) (a : F) : (PowerSeries.derivative (R := _))^[k] (ssT e z a) = ssT e z (e^[k] a) := (Function.Semiconj.iterate_right (f := ssT e z) (fun a => (derivative_taylorSeries₂ e z a).symm) k a).symm
variable [Field F] {k : Type} [Field k] [Algebra k F] (D : Derivation k F F) {A : Subring F} {u s : F} {z} (hu : ∀ a ∈ A, D a / D u ∈ A) (hz : ∀ a ∈ A, ∀ b ∈ A, z (a + b) = z a + z b ∧ z (a * b) = z a * z b)
include hu hz
theorem taylorSeries_add₂ {a b : F} (m : a ∈ A) (m' : b ∈ A) : ssT (D · / D u) z (a + b) = ssT (D · / D u) z a + ssT (D · / D u) z b := sub_eq_zero.1 (series_family_eq_zero_of_X_pow_dvd_derivative (I := A × A)
  (fun i => ssT _ z (i.1 + i.2) - (ssT _ z i.1 + ssT _ z i.2)) (fun i => by simp only [map_sub, map_add, coeff_zero_taylorSeries, (hz _ i.1.2 _ i.2.2).1, sub_self]) (fun n h i => by
    simpa only [map_sub, map_add, derivative_taylorSeries₂, add_div] using h (⟨_, hu _ i.1.2⟩, ⟨_, hu _ i.2.2⟩)) (⟨a, m⟩, ⟨b, m'⟩))
theorem taylorSeries_mul₃ {a b : F} (m : a ∈ A) (m' : b ∈ A) : ssT (D · / D u) z (a * b) = ssT (D · / D u) z a * ssT (D · / D u) z b := sub_eq_zero.1 (series_family_eq_zero_of_X_pow_dvd_derivative (I := A × A)
  (fun i => ssT _ z (i.1 * i.2) - (ssT _ z i.1 * ssT _ z i.2)) (fun i => by rw [map_sub, coeff_mul]; simp [coeff_zero_taylorSeries, (hz _ i.1.2 _ i.2.2).2]) (fun n h i => by
    convert (h (i.1, ⟨_, hu _ i.2.2⟩)).add (h (i.2, ⟨_, hu _ i.1.2⟩)) using 1
    simp only [map_sub, Derivation.leibniz, derivative_taylorSeries₂, add_div, smul_eq_mul, mul_div_assoc]
    rw [taylorSeries_add₂ D hu hz (mul_mem i.1.2 (hu _ i.2.2)) (mul_mem i.2.2 (hu _ i.1.2))]
    ring) (⟨a, m⟩, ⟨b, m'⟩))
theorem hasSum_coeff_ssT_chain_rule (hs : ∀ a ∈ A, D a / D s ∈ A) (ms : s ∈ A) (s0 : D s ≠ 0) {a : F} (m : a ∈ A) (j : ℕ) :
    HasSum (fun n => coeff n (ssT (D · / D s) z a) * coeff j ((ssT (D · / D u) z s - C (z s)) ^ n)) (coeff j (ssT (D · / D u) z a)) := by
  generalize hS : ssT (D · / D u) z s - C (z s) = S
  have c : constantCoeff S = 0 := by rw [← hS, ← coeff_zero_eq_constantCoeff_apply, map_sub, coeff_zero_taylorSeries]; simp
  have h := HasSubst.of_constantCoeff_zero' c
  have := sub_eq_zero.1 (series_family_eq_zero_of_X_pow_dvd_derivative (I := A) (fun i => ssT (D · / D u) z i - (ssT (D · / D s) z i).subst S) (fun i => by
    rw [map_sub, coeff_subst' h, finsum_eq_single _ 0 fun n o => by simp [c, o], coeff_zero_taylorSeries, coeff_zero_taylorSeries]; simp) (fun n k i => by
    convert (k ⟨_, hs _ i.2⟩).mul_right (PowerSeries.derivative (R := _) S) using 1
    rw [map_sub, derivative_subst h, derivative_taylorSeries₂, derivative_taylorSeries₂, sub_mul, ← hS, map_sub, derivative_taylorSeries₂, derivative_C, sub_zero, ← taylorSeries_mul₃ D hu hz (hs _ i.2) (hu _ ms), div_mul_div_cancel₀ s0]) ⟨a, m⟩)
  rw [this, coeff_subst' h, ← tsum_eq_finsum (L := .unconditional _) (coeff_subst_finite' h _ j)]
  exact (summable_of_hasFiniteSupport (coeff_subst_finite' h _ j)).hasSum
end
theorem norm_pow_prime_sub_pow_prime_le_max {x y : ℂ_[p]} (a : ‖x‖ ≤ 1) (b : ‖y‖ ≤ 1) : ‖x ^ p - y ^ p‖ ≤ max (‖x - y‖ ^ p) (‖(p : ℂ_[p])‖ * ‖x - y‖) := by
  have na : IsNonarchimedean (NormedField.toAbsoluteValue ℂ_[p]) := IsUltrametricDist.norm_add_le_max
  obtain ⟨w, k⟩ := exists_add_pow_prime_eq (Fact.out : p.Prime) (⟨y, b⟩ : integralElementsSubring₂ na) (⟨x, a⟩ - ⟨y, b⟩)
  replace k : (y + (x - y)) ^ p = y ^ p + (x - y) ^ p + p * y * (x - y) * w := congrArg Subtype.val k
  rw [add_sub_cancel] at k
  rw [show x ^ p - y ^ p = (x - y) ^ p + p * (x - y) * (y * w) by rw [k]; ring]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (norm_pow _ _).le ?_)
  rw [norm_mul, norm_mul]
  exact mul_le_of_le_one_right (by positivity) ((integralElementsSubring₂ na).mul_mem b w.2)
theorem norm_pow_pow_sub_pow_pow_le_norm_p_pow {x y : ℂ_[p]} (a : ‖x‖ ≤ 1) (b : ‖y‖ ≤ 1) {k : ℕ} (h : ‖x - y‖ ^ p ^ k ≤ ‖(p : ℂ_[p])‖) (j : ℕ) : ‖x ^ p ^ (k + j) - y ^ p ^ (k + j)‖ ≤ ‖(p : ℂ_[p])‖ ^ (j + 1) := by
  have pp : p.Prime := Fact.out
  have p1 := (padicComplex_norm_prime_lt_one₆ (p := p)).le
  have n1 : ∀ {x : ℂ_[p]} n, ‖x‖ ≤ 1 → ‖x ^ n‖ ≤ 1 := fun n o => (norm_pow _ _).trans_le (pow_le_one₀ (norm_nonneg _) o)
  have st (i) := norm_pow_prime_sub_pow_prime_le_max (n1 (p ^ i) a) (n1 (p ^ i) b)
  simp only [← pow_mul, ← pow_succ] at st
  induction j with
  | zero =>
    refine le_trans (b := max (‖x - y‖ ^ p ^ k) ‖(p : ℂ_[p])‖) ?_ (by simpa using h)
    clear h
    induction k with
    | zero => simp
    | succ k i =>
      refine (st k).trans (max_le ?_ (le_max_of_le_right (mul_le_of_le_one_right (norm_nonneg _) ((padicComplex_norm_sub_le_max₄ _ _).trans (max_le (n1 _ a) (n1 _ b))))))
      refine (le_max_iff.1 i).elim (fun o => le_max_of_le_left ?_) fun o => le_max_of_le_right ((pow_le_of_le_one (norm_nonneg _) (o.trans p1) pp.ne_zero).trans o)
      rw [pow_succ, pow_mul]; gcongr; exact o
  | succ j i =>
    refine (st (k + j)).trans (max_le ?_ (by rw [pow_succ' _ (j + 1)]; gcongr))
    refine (pow_le_pow_left₀ (norm_nonneg _) i p).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_of_le_one (norm_nonneg _) p1 (by nlinarith [pp.two_le])
theorem mem_of_fixed_inf_of_free_action_via_galois {Q F : Type} [Group Q] [Field F] (α : Q →* RingAut F) (H P : Subgroup Q) [P.FiniteIndex] (A B : Subring F) (S : Subsemiring F) (hA : ∀ d, ∀ a ∈ A, α d a ∈ A)
    (hB : ∀ a ∈ B, a ∈ A ∧ a ∈ S ∧ (∀ d, α d a ∈ B) ∧ ∀ d ∈ P, α d a = a) (hS : ∀ a ∈ A, (∀ d ∈ H, α d a = a) → a ∈ S)
    (sp : ∀ d ∉ P, Ideal.span {b : B | ∃ y ∈ B, b.1 = y - α d y} = ⊤) (a : F) (m : a ∈ A ∧ ∀ d ∈ H, d ∈ P → α d a = a) : a ∈ S := by
  classical
  let Γ := H ⧸ P.subgroupOf H
  have : Fintype Γ := Fintype.ofFinite _
  let E (e : Γ → F) := ∀ a, (a ∈ A ∧ ∀ d ∈ H, d ∈ P → α d a = a) → ∑ γ, e γ * α γ.out a ∈ S
  let U : Subsemiring (Γ → F) :=
    { carrier := {f | ∀ e, E e → E (f * e)}
      one_mem' := fun e h => by rwa [one_mul]
      zero_mem' := fun e h a _ => by simp
      mul_mem' := fun a b e h => mul_assoc _ _ e ▸ a _ (b _ h)
      add_mem' := fun a b e h c m => by simpa [add_mul, Finset.sum_add_distrib] using add_mem (a e h c m) (b e h c m) }
  have c1 : ∀ y ∈ B, (fun _ => y) ∈ U := fun y o e h a m => by simpa [mul_assoc, ← Finset.mul_sum] using mul_mem (hB y o).2.1 (h a m)
  have c2 : ∀ y ∈ B, (fun γ => α γ.out y) ∈ U := fun y o e h a m => by
    simpa [mul_assoc, mul_left_comm] using h (y * a) ⟨mul_mem (hB y o).1 m.1, fun d u w => by rw [map_mul, m.2 d u w, (hB y o).2.2.2 d w]⟩
  have o1 : ∀ γ : Γ, γ.out.1 ∈ P ↔ γ = (1 : H) := fun γ => by
    rw [eq_comm, ← QuotientGroup.out_eq' γ, QuotientGroup.eq, QuotientGroup.out_eq']; simp [Subgroup.mem_subgroupOf]
  have : ∀ γ : Γ, γ ≠ (1 : H) → ∃ f ∈ U, f (1 : H) = (1 : B) ∧ f γ = 0 := fun γ n => by
    refine Submodule.span_induction (p := fun b _ => ∃ f ∈ U, f (1 : H) = b.1 ∧ f γ = 0) ?_ ⟨0, zero_mem _, rfl, rfl⟩ ?_ ?_ ((sp _ (mt (o1 γ).1 n)).ge trivial)
    · rintro b ⟨y, o, e⟩
      exact ⟨_, add_mem (c2 y o) (c1 _ (neg_mem ((hB y o).2.2.1 γ.out))), by simp [e, (hB y o).2.2.2 _ ((o1 _).2 rfl), sub_eq_add_neg], by simp⟩
    · rintro b c - - ⟨f, f1, f2, f3⟩ ⟨g, g1, g2, g3⟩
      exact ⟨_, add_mem f1 g1, by simp [f2, g2], by simp [f3, g3]⟩
    · rintro c b - ⟨f, f1, f2, f3⟩
      exact ⟨_, mul_mem (c1 c c.2) f1, by simp [f2], by simp [f3]⟩
  choose! f f1 f2 f3 using this
  have := prod_mem (t := Finset.univ.erase ((1 : H) : Γ)) (fun γ o => f1 γ (Finset.ne_of_mem_erase o)) 1 (fun a m => hS _ (sum_mem fun γ _ => mul_mem (one_mem _) (hA _ _ m.1)) fun d o => by
    rw [map_sum]
    refine Fintype.sum_equiv (MulAction.toPerm (⟨d, o⟩ : H)) _ _ fun γ => ?_
    obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul (P.subgroupOf H) (⟨d, o⟩ * γ.out)
    rw [MulAction.toPerm_apply, ← QuotientGroup.out_eq' γ, MulAction.Quotient.smul_mk, smul_eq_mul, e, QuotientGroup.out_eq']
    simp [m.2 _ k.1.2 k.2]) a m
  rwa [Finset.sum_eq_single ((1 : H) : Γ) (fun γ _ n => by rw [mul_one, Finset.prod_apply, Finset.prod_eq_zero (f := (f · γ)) (Finset.mem_erase.2 ⟨n, Finset.mem_univ _⟩) (f3 γ n), zero_mul]) (by simp), mul_one,
    Finset.prod_apply, Finset.prod_eq_one fun γ o => f2 γ (Finset.ne_of_mem_erase o), one_mul, m.2 _ (Subtype.prop _) ((o1 _).2 rfl)] at this
end ProPGrothendieck.CurveTowers.C
