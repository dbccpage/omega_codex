import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.KernelDefs
noncomputable section
open Matrix MeasureTheory Filter Topology Set
namespace ArtinSoluble.L.Op.Th
open Z.K (herm)
variable {V J I ι : Type} [Fintype J] [DecidableEq J] [Fintype I] [Fintype ι] [Countable V] {z : V → J → ℂ} {ϕ : V → ℂ}
  {F G : (I → ℝ) → (J → ℂ) → ℂ} {H : I → Matrix J J ℂ}

def Pol (F : (I → ℝ) → (J → ℂ) → ℂ) : Prop :=
  ∃ P : MvPolynomial I (MvPolynomial (J ⊕ J) ℂ), ∀ t z, F t z = P.eval₂ (MvPolynomial.eval (Sum.elim z (star z))) (t ·)

def vec (H : I → Matrix J J ℂ) (t : I → ℝ) (z : J → ℂ) : J → ℂ := (∑ i, (t i : ℂ) • H i) *ᵥ star z

namespace Pol
theorem c (a : ℂ) : Pol (I := I) (J := J) fun _ _ => a := ⟨.C (.C a), by simp⟩
theorem t (i : I) : Pol (J := J) fun t _ => t i := ⟨.X i, by simp⟩
theorem x (j : J) : Pol (I := I) fun _ z => z j := ⟨.C (.X (.inl j)), by simp⟩
theorem bar (j : J) : Pol (I := I) fun _ z => star z j := ⟨.C (.X (.inr j)), by simp⟩
theorem add : Pol F → Pol G → Pol fun t z => F t z + G t z := fun ⟨P, a⟩ ⟨Q, b⟩ => ⟨P + Q, by simp [a, b]⟩
theorem mul : Pol F → Pol G → Pol fun t z => F t z * G t z := fun ⟨P, a⟩ ⟨Q, b⟩ => ⟨P * Q, by simp [a, b]⟩
theorem eval {F : (I → ℝ) → (J → ℂ) → ι → ℂ} (h : ∀ i, Pol (F · · i)) (P : MvPolynomial ι ℂ) : Pol fun t z => P.eval (F t z) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using c a
  | add _ _ a b => simpa using a.add b
  | mul_X _ i a => simpa using a.mul (h i)
theorem sum {F : (I → ℝ) → (J → ℂ) → ι → ℂ} (h : ∀ i, Pol (F · · i)) : Pol fun t z => ∑ i, F t z i := by simpa using eval h (∑ i, .X i)
theorem prod {F : (I → ℝ) → (J → ℂ) → ι → ℂ} (h : ∀ i, Pol (F · · i)) : Pol fun t z => ∏ i, F t z i := by simpa using eval h (∏ i, .X i)
theorem row (M : Matrix J J ℂ) (j) : Pol (I := I) fun _ z => (M *ᵥ star z) j := sum fun i => (c _).mul (bar i)
theorem det (M : J → Matrix J J ℂ) : Pol (I := I) fun _ z => (of fun i => M i *ᵥ star z).det := by
  simp only [det_apply', of_apply]; exact sum fun _ => (c _).mul (prod fun _ => row _ _)
theorem u (H : I → Matrix J J ℂ) (j) : Pol (vec H · · j) := by
  simp only [vec, sum_mulVec, smul_mulVec, Finset.sum_apply]; exact sum fun i => (t i).mul (row _ _)

@[elab_as_elim] theorem ind {p : ((I → ℝ) → (J → ℂ) → ℂ) → Prop} (h : Pol F)
    (mon : ∀ (a : I → ℕ) (R : MvPolynomial (J ⊕ J) ℂ), p fun t z => R.eval (Sum.elim z (star z)) * ∏ i, (t i : ℂ) ^ a i)
    (add : ∀ F G, p F → p G → p fun t z => F t z + G t z) : p F := by
  obtain ⟨P, h⟩ := h
  rw [funext₂ h]; clear h
  induction P using MvPolynomial.induction_on' with
  | monomial a R => simpa using mon a R
  | add _ _ a b => simpa using add _ _ a b
end Pol

variable (z ϕ H F) in
def term (t : I → ℝ) (l : V) : ℂ := ϕ l * F t (z l) * Complex.exp (-(z l ⬝ᵥ vec H t (z l)))

theorem term_add (t l) : term z ϕ (fun t z => F t z + G t z) H t l = term z ϕ F H t l + term z ϕ G H t l := by unfold term; ring
theorem term_mul (c : (I → ℝ) → ℂ) (t l) : term z ϕ (fun t z => F t z * c t) H t l = term z ϕ F H t l * c t := by unfold term; ring

theorem Pol.continuous (h : Pol F) (l) : Continuous fun t => term z ϕ F H t l := by
  have : Continuous fun t => F t (z l) := h.ind (fun a R => by fun_prop) fun _ _ => .add
  unfold term vec; fun_prop

variable (z ϕ H) in
def Decays : Prop := ∀ R : MvPolynomial (J ⊕ J) ℂ, ∃ C : ℝ, ∃ ε > 0, ∀ t : I → ℝ, (∀ i, 0 < t i) →
  ∃ x, HasSum (term z ϕ (fun _ z => R.eval (Sum.elim z (star z))) H t) x ∧ ‖x‖ ≤ C * Real.exp (-ε * ∑ i, t i)

variable (I) in
abbrev orth : Measure (I → ℝ) := .pi fun _ => volume.restrict (Ioi 0)
theorem orth_eq : volume.restrict {t : I → ℝ | ∀ i, 0 < t i} = orth I := by
  rw [orth, ← Measure.restrict_pi_pi]; congr 1; ext; simp
theorem measurableSet_orth : MeasurableSet {t : I → ℝ | ∀ i, 0 < t i} := by measurability
theorem ae_orth : ∀ᵐ t ∂orth I, ∀ i, 0 < t i := by rw [← orth_eq]; exact ae_restrict_mem measurableSet_orth

theorem Decays.summable (h : Decays z ϕ H) (hF : Pol F) {t} (ht : ∀ i, 0 < t i) : Summable fun l => term z ϕ F H t l := by
  refine hF.ind (fun a R => ?_) fun _ _ a b => by simpa only [term_add] using a.add b
  obtain ⟨C, ε, -, h⟩ := h R
  obtain ⟨x, h, -⟩ := h t ht
  simp only [term_mul]; exact h.summable.mul_right _

theorem pow_le_exp {ε : ℝ} (h : 0 < ε) (n : ℕ) : ∃ C, ∀ x > (0 : ℝ), ‖x‖ ^ n * Real.exp (-ε * x) ≤ C * Real.exp (-(ε / 2) * x) :=
  ⟨n.factorial / (ε / 2) ^ n, fun x hx => by
    rw [show -(ε / 2) * x = ε / 2 * x + -ε * x by ring, Real.exp_add, Real.norm_of_nonneg hx.le]
    grw [← Real.pow_div_factorial_le_exp (ε / 2 * x) (by positivity) n]
    rw [mul_pow]; exact le_of_eq (by field_simp)⟩

theorem Decays.integrable (h : Decays z ϕ H) (hF : Pol F) : Integrable (fun t => ∑' l, term z ϕ F H t l) (orth I) := by
  suffices ∃ b, Integrable b (orth I) ∧ ∀ t, (∀ i, 0 < t i) → ∃ x, HasSum (fun l => term z ϕ F H t l) x ∧ ‖x‖ ≤ b t by
    obtain ⟨b, b1, b2⟩ := this
    exact b1.mono' (aestronglyMeasurable_of_tendsto_ae atTop (fun s => (continuous_finsetSum s fun l _ => hF.continuous (z := z) (ϕ := ϕ) (H := H) l).aestronglyMeasurable)
      (ae_orth.mono fun t ht => (h.summable hF ht).hasSum)) (ae_orth.mono fun t ht => (b2 t ht).elim fun x h => h.1.tsum_eq ▸ h.2)
  refine hF.ind (fun a R => ?_) fun F G ⟨a, a1, a2⟩ ⟨b, b1, b2⟩ => ⟨_, a1.add b1, fun t ht => ?_⟩
  · obtain ⟨C, ε, e0, h⟩ := h R
    choose D hD using pow_le_exp e0
    refine ⟨_, (Integrable.fintype_prod fun i => (exp_neg_integrableOn_Ioi 0 (half_pos e0)).const_mul (D (a i))).const_mul |C|, fun t ht => ?_⟩
    obtain ⟨x, h1, h2⟩ := h t ht
    simp only [term_mul]
    refine ⟨_, h1.mul_right _, (norm_mul_le_of_le h2 le_rfl).trans ?_⟩
    rw [mul_assoc, Finset.mul_sum, Real.exp_sum, norm_prod, ← Finset.prod_mul_distrib]
    gcongr ?_ * ∏ i, ?_ with i
    exacts [le_abs_self C, by rw [mul_comm, norm_pow, Complex.norm_real]; exact hD _ _ (ht i)]
  · obtain ⟨x, x1, x2⟩ := a2 t ht; obtain ⟨y, y1, y2⟩ := b2 t ht
    simp only [term_add]; exact ⟨_, x1.add y1, norm_add_le_of_le x2 y2⟩

theorem hasDerivAt_eval (P : MvPolynomial J ℂ) (u v : J → ℂ) (x : ℂ) :
    HasDerivAt (fun x : ℂ => P.eval (x • v + u)) (∑ j, v j * (P.pderiv j).eval (x • v + u)) x := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const x a
  | add _ _ a b => simpa [mul_add, Finset.sum_add_distrib] using a.fun_add b
  | mul_X P i a =>
    simp only [map_mul, MvPolynomial.eval_X]
    refine (a.fun_mul ((hasDerivAt_mul_const (v i)).add_const (u i))).congr_deriv ?_
    simp only [MvPolynomial.pderiv_mul, map_add, map_mul, fun j => mul_add (v j), Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
    simp [Pi.single_apply, mul_comm]

def der (H : I → Matrix J J ℂ) (P : MvPolynomial J ℂ) (j : J) (t : I → ℝ) (z : J → ℂ) : ℂ := (P.pderiv j).eval (vec H t z) + -1 * z j * P.eval (vec H t z)

theorem pol_der (H : I → Matrix J J ℂ) (P i) : Pol fun t z => ∑ j, (H i *ᵥ star z) j * der H P j t z :=
  .sum fun j => (Pol.row _ j).mul ((Pol.eval (Pol.u H) _).add (((Pol.c _).mul (.x j)).mul (.eval (Pol.u H) _)))

theorem stokes {g : ℕ} {H : Fin (g + 1) → Matrix J J ℂ} (i) (h : Decays z ϕ H) (h' : Decays z ϕ fun j => H (Fin.succAbove i j))
    (gap : ∃ ε > 0, ∀ l, ϕ l ≠ 0 → ε ≤ (herm (H i) (z l) (z l)).re) (P : MvPolynomial J ℂ) {R : (J → ℂ) → ℂ} (hR : Pol (I := Fin (g + 1)) fun _ => R) :
    ∫ t, ∑' l, term z ϕ (fun t z => (∑ j, (H i *ᵥ star z) j * der H P j t z) * R z) H t l ∂orth _ =
      -∫ t, ∑' l, term z ϕ (fun t z => P.eval (vec (fun j => H (i.succAbove j)) t z) * R z) (fun j => H (i.succAbove j)) t l ∂orth _ := by
  have hF := (pol_der H P i).mul hR
  generalize eF : (fun t z => (∑ j, (H i *ᵥ star z) j * der H P j t z) * R z) = F at *
  have mp := (measurePreserving_piFinSuccAbove (fun _ => volume.restrict (Ioi (0 : ℝ))) i).symm
  rw [← mp.integral_comp', ← integral_neg]
  refine (integral_prod_symm _ (mp.integrable_comp_of_integrable (h.integrable hF))).trans (integral_congr_ae (ae_orth.mono fun t ht => ?_))
  change ∫ x in Ioi 0, ∑' l, term z ϕ F H (i.insertNth x t) l = -_
  have ev : ∀ x z, vec H (i.insertNth x t) z = (x : ℂ) • (H i *ᵥ star z) + vec (fun j => H (i.succAbove j)) t z := fun x z => by
    simp only [vec, Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, add_mulVec, smul_mulVec]
  obtain ⟨ε, e0, gap⟩ := gap
  obtain ⟨b, b1, b2⟩ : ∃ b, Summable b ∧ ∀ l, ∀ x > 0, ‖term z ϕ F H (i.insertNth x t) l‖ ≤ b l * Real.exp (-(ε / 2) * x) := by
    refine hF.ind (fun a R => ?_) fun F G ⟨a, a1, a2⟩ ⟨b, b1, b2⟩ => ⟨_, a1.add b1, fun l x hx => by
      rw [term_add, add_mul]; exact norm_add_le_of_le (a2 l x hx) (b2 l x hx)⟩
    obtain ⟨_, _, -, s⟩ := h' R
    obtain ⟨_, s, -⟩ := s t ht
    obtain ⟨C, hC⟩ := pow_le_exp e0 (a i)
    refine ⟨_, (s.summable.mul_right (∏ j, (t j : ℂ) ^ a (i.succAbove j))).norm.mul_right C, fun l x hx => ?_⟩
    by_cases n : ϕ l = 0
    · simp [term, n]
    have : ‖(x : ℂ) ^ a i * Complex.exp (-(x * herm (H i) (z l) (z l)))‖ ≤ _ := le_trans (by
      rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_exp, Complex.neg_re, Complex.re_ofReal_mul]; gcongr; nlinarith [gap l n]) (hC x hx)
    rw [mul_assoc]; refine le_trans (le_of_eq (congrArg norm ?_)) (norm_mul_le_of_le le_rfl this)
    simp only [term, ev, Fin.prod_univ_succAbove _ i, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, dotProduct_add, dotProduct_smul, neg_add,
      Complex.exp_add, herm, smul_eq_mul]
    ring
  have ie := fun l => (exp_neg_integrableOn_Ioi 0 (half_pos e0)).const_mul (b l)
  have int : ∀ l, IntegrableOn (fun x => term z ϕ F H (i.insertNth x t) l) (Ioi 0) := fun l =>
    (ie l).mono' ((hF.continuous l).comp (by fun_prop)).aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi (b2 l))
  rw [← integral_tsum_of_summable_integral_norm int ((b1.mul_right _).of_nonneg_of_le (fun l => by positivity) fun l =>
    (setIntegral_mono_on (int l).norm (ie l) measurableSet_Ioi (b2 l)).trans (integral_const_mul _ _).le), ← tsum_neg]
  refine tsum_congr fun l => ?_
  by_cases n : ϕ l = 0
  · simp [term, n]
  have int := int l
  have pos := e0.trans_le (gap l n)
  simp only [term, ← eF, der, ev, herm, dotProduct_add, dotProduct_smul, smul_eq_mul] at int pos ⊢
  generalize H i *ᵥ star (z l) = v, vec _ t (z l) = u at int pos
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (f := fun x : ℝ => ϕ l * R (z l) * (P.eval ((x : ℂ) • v + u) * Complex.exp (-(x * z l ⬝ᵥ v + z l ⬝ᵥ u))))
    (fun x _ => ?_) int (Tendsto.const_mul _ (show Tendsto _ _ (𝓝 0) from ?_))]
  · simp; ring
  swap
  · have := (((hasDerivAt_eval P u v x).fun_mul ((hasDerivAt_mul_const (z l ⬝ᵥ v)).add_const (z l ⬝ᵥ u)).fun_neg.cexp).const_mul (ϕ l * R (z l))).comp_ofReal
    refine this.congr_deriv ?_
    simp only [fun j => mul_add (v j), Finset.sum_add_distrib, neg_mul, one_mul, mul_neg, Finset.sum_neg_distrib, ← mul_assoc, ← Finset.sum_mul]
    rw [show ∑ j, v j * z l j = z l ⬝ᵥ v from dotProduct_comm _ _]; ring
  · suffices ∀ (P : MvPolynomial J ℂ) (m : ℕ), Tendsto (fun x : ℝ => (x : ℂ) ^ m * (P.eval ((x : ℂ) • v + u) * Complex.exp (-(x * z l ⬝ᵥ v + z l ⬝ᵥ u)))) atTop (𝓝 0) by
      simpa only [pow_zero, one_mul] using this P 0
    intro P m
    induction P using MvPolynomial.induction_on generalizing m with
    | C a =>
      have : Tendsto (fun x : ℝ => (x : ℂ) ^ m * Complex.exp (-(x * z l ⬝ᵥ v))) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.2 (by
        simpa [Complex.norm_exp, mul_comm] using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero m _ pos).norm)
      convert this.mul_const (a * Complex.exp (-(z l ⬝ᵥ u))) using 2 <;> simp [Complex.exp_add]; ring
    | add _ _ a b => convert (a m).add (b m) using 2 <;> simp; ring
    | mul_X _ j a => convert ((a (m + 1)).mul_const (v j)).add ((a m).mul_const (u j)) using 2 <;> simp; ring

theorem cramer {g : ℕ} (o : J ≃ Fin g) (v : Fin (g + 1) → J → ℂ) (j) : ∑ i : Fin (g + 1), (-1) ^ (i : ℕ) * v i j * (of fun j => v (i.succAbove (o j))).det = 0 := by
  rw [← det_zero_of_column_eq (M := of fun i => Fin.cons (v i j) (v i ∘ o.symm)) (Fin.succ_ne_zero (o j)) (by simp), det_succ_column_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← det_submatrix_equiv_self o]; congr 2; ext; simp

theorem tsum_pi (f : J → V → ℂ) : ∑' l : J → V, ∏ i, f i (l i) = ∏ i, ∑' l, f i l := by
  let _ : MeasurableSpace V := ⊤
  have e : ∀ {X : Type} [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X] (f : X → ℂ), ∑' x, f x = ∫ x, f x ∂.count := fun f => by
    by_cases h : Summable f
    · simp [integral_countable (integrable_count_iff.2 h.norm)]
    · rw [tsum_eq_zero_of_not_summable h, integral_undef (f := f) (μ := .count) fun k => h (integrable_count_iff.1 k).of_norm]
  simp only [e, ← integral_fintype_prod_eq_prod]
  congr 1; exact Measure.ext_of_singleton (by simp)

end ArtinSoluble.L.Op.Th
