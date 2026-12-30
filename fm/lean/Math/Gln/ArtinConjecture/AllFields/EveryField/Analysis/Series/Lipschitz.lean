import Gln.ArtinConjecture.AllFields.EveryField.Analysis.CriticalModule.Series
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical Polynomial Matrix
namespace ArtinAllFields.EF.An.RatioSeries
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology CritCl
variable {p N : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {s : Bool} {𝒱 : Weight N} {S : Finset (Emb p K)}
  {x : GL (Fin N) K} {h : ℕ}

def cong (a b : AffinoidPoint K N) (h : ℕ) : Subring (AffinoidPoint K N → ℂ_[p]) where
  carrier := {φ | ‖φ a‖ ≤ 1 ∧ ‖φ b - φ a‖ ≤ (p : ℝ)⁻¹ ^ (h + 1)}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' h k := ⟨norm_add_le_of_le₉ h.1 k.1, by simpa only [Pi.add_apply, add_sub_add_comm] using norm_add_le_of_le₉ h.2 k.2⟩
  neg_mem' h := ⟨(norm_neg _).trans_le h.1, by simpa only [Pi.neg_apply, neg_sub_neg] using norm_sub_le_symm h.2⟩
  mul_mem' {φ ψ} h k := ⟨nmul h.1 k.1, norm_sub_le_trans₂ (b := φ b * ψ a) (by rw [Pi.mul_apply, ← mul_sub]; exact WeightCharacter.mul_le (norm_le_of_norm_sub_le h.1 (norm_sub_le_symm (h.2.trans (inv_prime_pow_le_one₂ p _)))) k.2)
    (by rw [Pi.mul_apply, ← sub_mul]; exact nmul h.2 k.1)⟩

theorem const_cong {a b : AffinoidPoint K N} {c : ℂ_[p]} (l : ‖c‖ ≤ 1) : (fun _ => c) ∈ cong a b h := ⟨l, by simp⟩

theorem entry_cong (hx : x ∈ lev K N h) (ω : AffinoidPoint K N) (σ i j) : (fun a => a.y σ i j / ω.y σ 0 0) ∈ cong ω (ω.mul x) h := by
  refine ⟨div_le ω σ i j, ?_⟩
  beta_reduce
  rw [← sub_div, ← Matrix.sub_apply, ω.mul_y (lev_mon hx), Pi.mul_apply, ← sub_one_mul, Matrix.mul_apply, Finset.sum_div]
  exact norm_sum_le_of_forall_le₇ (by positivity) fun k _ => by rw [mul_div_assoc]; exact nmul (mats_near hx σ i k) (div_le ω σ k j)

theorem cc_cong (hx : x ∈ lev K N h) (ω : AffinoidPoint K N) (σ i) : cc σ i ∈ cong ω (ω.mul x) h := by
  have y0 := (y_spec ω σ).1
  have l := (entry_cong hx ω σ 0 0).2
  simp only [div_self y0] at l
  have : (fun a => 1 / (a.y σ 0 0 / ω.y σ 0 0)) ∈ cong ω (ω.mul x) h :=
    ⟨by simp [y0], by simp only [div_self y0, div_one]; exact div_near (inv_prime_pow_succ_lt_one p h) (by simp) l⟩
  convert Subring.mul_mem _ (entry_cong hx ω σ i 0) this using 1
  ext a
  rw [Pi.mul_apply, mul_one_div, div_div_div_cancel_right₀ y0, cc]

variable [HasQuad K] (hp : 2 < p)
include hp

theorem gen_cong (hx : x ∈ lev K N h) (ω : AffinoidPoint K N) (u) : (fun a => gen s 𝒱 u 0 a.w a.y) ∈ cong ω (ω.mul x) h := by
  have y0 (σ) := (y_spec ω σ).1
  simp only [gen_zero_eq_weightPow_mul]
  refine Subring.mul_mem _ (x := fun a : AffinoidPoint K N => pw a.w (∏ σ ∈ cmType K !s, a.y σ 0 0)) ⟨(norm_weightPow_prod_eq_one hp ω.le ω _).le, ?_⟩ (tensorHighestVector_mem_subring 𝒱 _ (y := AffinoidPoint.y) (fun σ i j => ?_) u)
  · have l := (Subring.prod_mem _ (t := cmType K !s) fun σ _ => entry_cong hx ω σ 0 0).2
    simp only [Finset.prod_apply, div_self (y0 _), Finset.prod_const_one, Finset.prod_div_distrib] at l
    have e := weightPow_mul hp ω.le (isPw_div_of_isPw ((ω.mul x).isPw_prod_entry_zero_zero !s) (ω.isPw_prod_entry_zero_zero !s)) (ω.isPw_prod_entry_zero_zero !s)
    rw [div_mul_cancel₀ _ (Finset.prod_ne_zero_iff.2 fun σ _ => y0 σ)] at e
    beta_reduce
    rw [AffinoidPoint.mul_w, e, ← sub_one_mul]
    exact nmul ((norm_weightPow_sub_one_le hp ω.le (l.trans ((inv_prime_pow_anti p (Nat.le_add_left 1 h)).trans_eq (pow_one _)))).trans l) (norm_weightPow_prod_eq_one hp ω.le ω _).le
  · simpa only [Pi.mul_def, div_mul_cancel₀ _ (y0 σ)] using Subring.mul_mem _ (entry_cong hx ω σ i j) (const_cong (y_le ω σ 0 0))

variable (K s 𝒱) in
theorem lipschitz : ∃ c : ℕ, ∀ e, ∀ x ∈ lev K N (e + c), ∀ (f : Crit K s 𝒱) (ω : AffinoidPoint K N), ‖f (ω.mul x) - f ω‖ ≤ (p : ℝ)⁻¹ ^ e := by
  obtain ⟨k, H⟩ := taylor K s 𝒱 hp
  refine ⟨k + k, fun e x hx f ω => ?_⟩
  obtain ⟨g, hg, le, l⟩ := approx f (inv_prime_pow_pos₂ p e)
  obtain ⟨Q, b, eq⟩ := H _ g hg ω fun ω _ => le ω
  refine norm_sub_le_trans₂ (l _) (norm_sub_le_trans₂ ?_ (norm_sub_le_symm (l ω)))
  have X (i : SeriesCoordinateIndex N (cmType K !s)) : (fun a => (rat _ a.y i - rat _ ω.y i) / (p : ℂ_[p]) ^ k) ∈ cong ω (ω.mul x) (e + k) := by
    refine ⟨by simp, ?_⟩
    simp only [sub_self, zero_div, sub_zero]
    rw [norm_div, norm_prime_pow_padicComplex₂, div_le_iff₀ (inv_prime_pow_pos₂ p k), ← pow_add]
    exact (cc_cong hx ω i.1.1 i.1.2).2.trans (inv_prime_pow_anti p (by omega))
  have := (Subring.sum_mem _ (t := .univ) fun u _ => Subring.mul_mem _ (Subring.sum_mem _ (t := (Q u).support) fun m _ =>
    Subring.mul_mem _ (const_cong (b u m)) (Subring.prod_mem _ (t := m.support) fun i _ => Subring.pow_mem _ (X i) (m i)))
    (gen_cong (s := s) (𝒱 := 𝒱) (x := x) hp ((basis_lev (K := K) (N := N)).2 (show e + k ≤ e + (k + k) by omega) hx) ω u)).2
  simp only [Finset.sum_apply, Finset.prod_apply, Pi.mul_apply, Pi.pow_apply, ← MvPolynomial.eval_eq] at this
  rw [← eq ω rfl, ← eq _ (ω.mul_w x), ← mul_sub, norm_mul, norm_prime_pow_padicComplex₂] at this
  exact le_of_mul_le_mul_left (this.trans (by rw [← pow_add]; exact inv_prime_pow_anti p (by omega))) (inv_prime_pow_pos₂ p k)
end ArtinAllFields.EF.An.RatioSeries
