import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.KroneckerSeries.Regularisation

noncomputable section
open Filter Topology MeasureTheory Function
open scoped ComplexConjugate Nat
namespace ArtinSoluble.L.Op.Kron
variable {k : Type} [Field k] {σ : k →+* ℂ} {ϕ : k → ℂ} {z a b : ℂ} {f g : ℂ → ℂ}

def term (w : ℂ) (j r : ℕ) (z x : ℂ) : ℂ := r ! * (w + conj x) ^ j * (z + x)⁻¹ ^ (r + 1)

theorem term_sym (w j r z) : term w j r ∈ sym (𝓝 z) :=
  (sym _).mul_mem ((sym _).mul_mem (Sym.const r !).mem ((sym _).pow_mem (((Sym.const w).mono zero_le_one).add .bar).mem j)) ((sym _).pow_mem (Sym.inv (bd_id z)).mem (r + 1))

theorem term_deriv (w j r) {x} (h : z + x ≠ 0) : HasDerivAt (term w j r · x) (-1 * term w j (r + 1) z x) z :=
  (((((hasDerivAt_id' z).add_const x).inv h).pow (r + 1)).const_mul _).congr_deriv (by
    simp only [term, Nat.factorial_succ, Pi.inv_apply, Nat.add_sub_cancel, Nat.cast_mul]; generalize z + x = y; ring)

def heatKernelTerm (r j : ℕ) (t : ℝ) (x : ℂ) : ℂ := conj x ^ (r + (j + 1)) * (t ^ r * (-(t * (x * conj x))).exp)

theorem integrableOn_heat_and_integral_eq_term (r j x) : IntegrableOn (heatKernelTerm r j · x) (.Ioi 0) ∧ ∫ t in .Ioi 0, heatKernelTerm r j t x = term 0 j r 0 x := by
  by_cases h : x = 0
  · simp [heatKernelTerm, term, h]
  have h' : conj x ≠ 0 := by simpa
  refine (and_iff_right_of_imp fun e => Integrable.of_integral_ne_zero (ne_of_eq_of_ne e (by simp [term, h, Nat.factorial_ne_zero]))).2 ?_
  have := Complex.integral_cpow_mul_exp_neg_mul_Ioi (a := r + 1) (by simp; positivity) (Complex.normSq_pos.2 h)
  rw [add_sub_cancel_right, Complex.Gamma_nat_eq_factorial, ← Nat.cast_succ, ← Complex.mul_conj] at this
  simp only [Complex.cpow_natCast, Nat.succ_eq_add_one, mul_comm (x * conj x)] at this
  simp only [heatKernelTerm, integral_const_mul, this, term, zero_add, div_pow, inv_pow, mul_pow]
  field_simp; ring

def Off (σ : k →+* ℂ) (ϕ : k → ℂ) (z : ℂ) : Prop := ∀ l, ϕ l ≠ 0 → z + σ l ≠ 0

theorem off_irr (h : z ∉ Set.range σ) (x) : Off σ ϕ (z + σ x) := fun l _ e => h ⟨-x - l, by rw [map_sub, map_neg]; linear_combination -e⟩

def HasLogDerivAt (f : ℂ → ℂ) (a z : ℂ) : Prop := HasDerivAt f (f z * a) z

theorem HasLogDerivAt.mul (h : HasLogDerivAt f a z) (h' : HasLogDerivAt g b z) : HasLogDerivAt (fun w => f w * g w) (a + b) z := (HasDerivAt.mul h h').congr_deriv (by ring)

theorem HasLogDerivAt.zpow (h : HasLogDerivAt f a z) (h0 : f z ≠ 0) (n : ℤ) : HasLogDerivAt (fun w => f w ^ n) (n * a) z :=
  ((hasDerivAt_zpow n _ (.inl h0)).comp z h).congr_deriv (by rw [zpow_sub_one₀ h0]; field_simp)

theorem HasLogDerivAt.prod {J : Type} (s : Finset J) {f : J → ℂ → ℂ} {a : J → ℂ} (h : ∀ j ∈ s, HasLogDerivAt (f j) (a j) z) :
    HasLogDerivAt (fun w => ∏ j ∈ s, f j w) (∑ j ∈ s, a j) z := by
  induction s using Finset.cons_induction with
  | empty => simpa [HasLogDerivAt] using hasDerivAt_const z (1 : ℂ)
  | cons j s _ ih => simp only [Finset.prod_cons, Finset.sum_cons, Finset.forall_mem_cons] at h ⊢; exact h.1.mul (ih h.2)

namespace Mean
variable (D : Mean σ ϕ)

def ser (w : ℂ) (j r : ℕ) (z : ℂ) : ℂ := D.reg (term w j r z)

theorem has_ser (w j r z) : D.Has (term w j r z) (D.ser w j r z) := (D.has_sym (term_sym w j r z)).self_of_nhds

theorem ser_zero (w r) : D.ser w 0 r = D.ser 0 0 r := rfl

theorem ser_per {x} (h : Periodic ϕ x) (w j r z) : D.ser (w + conj (σ x)) j r (z + σ x) = D.ser w j r z :=
  .trans (congrArg D.reg (funext fun y => by simp [term, add_assoc])) ((D.has_ser w j r z).shift h).eq

theorem ser_add (v w j r z) : D.ser (v + w) j r z = ∑ i ∈ .range (j + 1), j.choose i * v ^ i * D.ser w (j - i) r z := by
  refine .trans (congrArg D.reg (funext fun y => ?_)) (D.has_sum _ fun i => (D.has_ser ..).smul _).eq
  rw [term, add_assoc, add_pow, Finset.mul_sum, Finset.sum_mul, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul, term]; ring

include D in
theorem off_gen (z) : ∀ᶠ w in 𝓝[≠] z, Off σ ϕ w := by
  obtain ⟨R, h⟩ := bd_id z
  filter_upwards [nhdsWithin_le_nhds h, nhdsNE_le_cofinite z ((D.finite R).image fun l => -σ l).compl_mem_cofinite] with w a b l h e
  obtain rfl := eq_neg_of_add_eq_zero_left e
  exact b ⟨l, ⟨h, by simpa using a⟩, rfl⟩

include D in
theorem off_nhds (h : Off σ ϕ z) : ∀ᶠ w in 𝓝 z, Off σ ϕ w := nhdsNE_sup_pure z ▸ eventually_sup.2 ⟨D.off_gen z, h⟩

theorem ser_spec (w j r z) : MeromorphicAt (D.ser w j r) z ∧ (Off σ ϕ z → HasDerivAt (D.ser w j r) (-1 * D.ser w j (r + 1) z) z) := by
  obtain ⟨S, g, h0, an, e, e'⟩ := D.split (term_sym w j r) (fun z => (sym _).smul_mem (term_sym w j (r + 1) z) (-1))
    (fun z x h => term_deriv w j r fun e => by simp [eq_neg_of_add_eq_zero_left e] at h) z
  rw [show D.ser w j r = _ from funext e, ((D.has_ser w j (r + 1) z).smul (-1)).eq.symm.trans e']
  exact ⟨an.meromorphicAt.add (.fun_sum fun l _ => by unfold term; fun_prop),
    fun h => an.differentiableAt.hasDerivAt.add (.fun_sum fun l hl => (term_deriv w j r (h l (h0 l hl))).const_mul _)⟩

theorem analyticAt_kroneckerSeries (h : Off σ ϕ z) (w j r) : AnalyticAt ℂ (D.ser w j r) z :=
  Complex.analyticAt_iff_eventually_differentiableAt.2 ((D.off_nhds h).mono fun _ h => ((D.ser_spec ..).2 h).differentiableAt)

theorem ser_iter (h : Off σ ϕ z) (w j r) : iteratedDeriv r (D.ser w j 0) z = (-1) ^ r * D.ser w j r z := by
  induction r generalizing z with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ, pow_succ, mul_assoc]
    exact ((((D.ser_spec w j r z).2 h).const_mul _).congr_of_eventuallyEq ((D.off_nhds h).mono fun _ => ih)).deriv

theorem theta_integral_eq_regularised_sum [Countable k] (r j) : (∀ t > 0, Summable fun l => ϕ l * heatKernelTerm r j t (σ l)) ∧
    IntegrableOn (fun t => ∑' l, ϕ l * heatKernelTerm r j t (σ l)) (.Ioi 0) ∧ ∫ t in .Ioi 0, ∑' l, ϕ l * heatKernelTerm r j t (σ l) = D.ser 0 j r 0 := by
  have dec : ∀ t > 0, ∃ C R, Dec C R (heatKernelTerm r j t) := fun t ht => by
    obtain ⟨m, h⟩ := (sym (pure ())).pow_mem Sym.bar.mem (r + (j + 1))
    have := Complex.ofReal_ne_zero.2 ht.ne'
    exact Ord.dec (f := fun _ => heatKernelTerm r j t) ((h.mul ((Sym.const (t ^ r / t ^ (m + 3).toNat)).mul
      (.gauss (t := fun _ => t) (.of_forall fun _ => ht.le) (m + 3).toNat))).congr (n := -3) (g := fun _ => heatKernelTerm r j t) (by omega)
      (.of_forall fun q => by simp only [heatKernelTerm, Pi.pow_apply]; field_simp)).ord
  have g := fun n => (Sym.gauss (F := 𝓟 (.Ioi (0 : ℝ))) (t := fun t => t) (eventually_principal.2 fun _ h => le_of_lt h) n).mem
  obtain ⟨a, b⟩ := D.integral (f := heatKernelTerm r j) (Set.mem_of_eq_of_mem (by ext t x; simp [heatKernelTerm]; ring)
    ((sym _).mul_mem ((sym _).pow_mem Sym.bar.mem (r + (j + 1))) ((sym _).add_mem (g r) (g (r + 2))))) fun x => (integrableOn_heat_and_integral_eq_term r j x).1
  have e : Set.EqOn (fun t => D.reg (heatKernelTerm r j t)) (fun t => ∑' l, ϕ l * heatKernelTerm r j t (σ l)) (.Ioi 0) := fun t ht =>
    let ⟨_, _, h⟩ := dec t ht; (D.has_of_dec (N := 0) h).eq
  simp only [integrableOn_heat_and_integral_eq_term, setIntegral_congr_fun measurableSet_Ioi e] at b
  exact ⟨fun t ht => let ⟨_, _, h⟩ := dec t ht; D.summable h, a.congr_fun e measurableSet_Ioi, b.eq.symm⟩

theorem theta_integral_translate_eq_ser [Countable k] (r j x) : ∫ t in .Ioi 0, ∑' l, ϕ (l - x) * heatKernelTerm r j t (σ l) = D.ser (conj (σ x)) j r (σ x) := by
  obtain ⟨C, b⟩ := (dec_shift (C := 1) (R := 0) (f := (· ^ (-3 : ℤ))) (fun _ _ => (one_mul _).ge) (σ x)).bound
  obtain ⟨R, -, b⟩ := hasBasis_cobounded_norm.eventually_iff.1 b
  let D' : Mean σ fun l => ϕ (l - x) := ⟨D.I, D.u, fun l => by simp only [sub_right_comm _ _ x, D.kill],
    fun R => ((D.finite (R + ‖σ x‖)).image (· + x)).subset fun l h =>
      ⟨l - x, ⟨h.1, by rw [map_sub]; exact norm_sub_le_of_le h.2 le_rfl⟩, sub_add_cancel ..⟩,
    (Equiv.addRight x).summable_iff.1 ((D.summable_real (R := R) (fun _ => norm_nonneg _) fun l h => b (x := σ l) h.le).congr (by simp))⟩
  refine (D'.theta_integral_eq_regularised_sum r j).2.2.trans (Has.eq (Eventually.mono (D'.has_ser 0 j r 0) fun N h => ?_)).symm
  obtain ⟨J, _, c, v, e⟩ := T_pow (σ ∘ D.u) N
  refine ((Equiv.addLeft x).hasSum_iff.2 h).congr_fun fun l => congrArg₂ _ (by simp) (.trans ?_ (e ..).symm)
  simp [e, term, add_assoc]

def Θ (z : ℂ) : ℂ := (D.reg fun x => (1 + z / x).log).exp

theorem Θ_ne (z) : D.Θ z ≠ 0 := Complex.exp_ne_zero _
theorem Θ_zero : D.Θ 0 = 1 := by simp [Θ, show D.reg (fun _ => 0) = 0 from D.has_zero.eq]

variable (int : ∀ l, ∃ n : ℤ, ϕ l = n) (h0 : ϕ 0 = 0)
include int h0

theorem Θ_spec (z) : MeromorphicAt D.Θ z ∧ (Off σ ϕ z → HasLogDerivAt D.Θ (D.ser 0 0 0 z) z) := by
  choose n hn using int
  have lin : ∀ {z x : ℂ}, x ≠ 0 → 1 + z / x ≠ 0 → HasLogDerivAt (1 + · / x) (term 0 0 0 z x) z := fun {z x} a b => by
    rw [one_add_div a, add_comm] at b
    have := left_ne_zero_of_mul b
    exact (((hasDerivAt_id' z).div_const x).const_add 1).congr_deriv (by simp [term]; field_simp; ring)
  obtain ⟨S, g, hS, an, e, e'⟩ := D.split (fun z => (Sym.log (bd_id z)).mem) (term_sym 0 0 0) (fun z x h => by
    have a := (norm_nonneg z).trans_lt h
    have b := Complex.mem_slitPlane_of_norm_lt_one (z := z / x) (by rwa [norm_div, div_lt_one a])
    exact (HasDerivAt.clog (lin (norm_pos_iff.1 a) (Complex.slitPlane_ne_zero b)) b).congr_deriv
      (mul_div_cancel_left₀ _ (Complex.slitPlane_ne_zero b))) z
  have l0 : ∀ l ∈ S, σ l ≠ 0 := fun l h => (map_ne_zero σ).2 fun e => hS l h (e ▸ h0)
  have ne : ∀ {w}, Off σ ϕ w → ∀ l ∈ S, 1 + w / σ l ≠ 0 := fun h l m => by
    rw [one_add_div (l0 l m), add_comm]; exact div_ne_zero (h l (hS l m)) (l0 l m)
  have eq : ∀ w, Off σ ϕ w → D.Θ w = (g w).exp * ∏ l ∈ S, (1 + w / σ l) ^ n l := fun w h => by
    rw [Θ, e, Complex.exp_add, Complex.exp_sum]
    exact congrArg _ (Finset.prod_congr rfl fun l m => by rw [hn, Complex.exp_int_mul, Complex.exp_log (ne h l m)])
  refine ⟨.congr ?_ (EventuallyEq.symm ((D.off_gen z).mono eq)), fun h => HasDerivAt.congr_of_eventuallyEq ?_ ((D.off_nhds h).mono eq)⟩
  · exact an.cexp.meromorphicAt.mul (.fun_prod fun l _ => by fun_prop)
  · simp only [eq z h, ser, e', hn]
    exact HasLogDerivAt.mul (f := fun w => (g w).exp) an.differentiableAt.hasDerivAt.cexp (HasLogDerivAt.prod S fun l m => (lin (l0 l m) (ne h l m)).zpow (ne h l m) (n l))

theorem Θ_const [Countable k] {J : Type} [Fintype J] (u : J → k) (n : J → ℤ) (h : ∀ z, ∑ j, n j * D.ser 0 0 0 (z + σ (u j)) = 0) :
    ∃ c, ∀ z, (∀ j, Off σ ϕ (z + σ (u j))) → ∏ j, D.Θ (z + σ (u j)) ^ n j = c := by
  let V := {z | ∀ j, Off σ ϕ (z + σ (u j))}
  have o : IsOpen V := isOpen_iff_eventually.2 fun z h => eventually_all.2 fun j => (tendsto_id.add_const _).eventually (D.off_nhds (h j))
  have c : Vᶜ.Countable := (Set.countable_range σ).mono (Set.compl_subset_comm.1 fun z h j => off_irr h _)
  have d : ∀ z ∈ V, HasDerivAt (fun z => ∏ j, D.Θ (z + σ (u j)) ^ n j) 0 z := fun z m =>
    HasDerivAt.congr_deriv (HasLogDerivAt.prod .univ fun j _ => HasLogDerivAt.zpow (f := fun z => D.Θ (z + σ (u j)))
      (HasDerivAt.comp_add_const _ _ ((D.Θ_spec int h0 _).2 (m j))) (D.Θ_ne _) (n j)) (by rw [h, mul_zero])
  exact o.exists_is_const_of_deriv_eq_zero (compl_compl V ▸ (c.isConnected_compl_of_one_lt_rank (by simp)).2)
    (fun z m => (d z m).differentiableAt.differentiableWithinAt) fun z m => (d z m).deriv

theorem Θ_per [Countable k] {x} (per : Periodic ϕ x) (hz : Off σ ϕ z) : D.Θ (z + Fintype.card D.I * σ x) = D.Θ z := by
  have off : ∀ {z}, Off σ ϕ z → Off σ ϕ (z + σ x) := fun h l e => by simpa [add_assoc, add_comm (σ l)] using h (l + x) (per l ▸ e)
  obtain ⟨c, hc⟩ := D.Θ_const int h0 ![x, 0] ![1, -1] fun z => by simp [← D.ser_per per 0 0 0 z, D.ser_zero (conj _)]
  replace hc : ∀ {z}, Off σ ϕ z → D.Θ (z + σ x) = c * D.Θ z := fun {z} h => by
    rw [← hc z (by simp [h, off h])]; simp [D.Θ_ne]
  obtain ⟨d, hd⟩ := D.Θ_const int h0 D.u 1 fun z => by
    refine (D.has_sum _ fun i => (D.has_ser ..).smul _).eq.symm.trans (.trans (congrArg _ ?_) (D.has_ser 0 0 0 z).mean.eq)
    ext; simp [term, add_assoc]
  obtain ⟨y, hy⟩ := ((Set.countable_range σ).dense_compl ℝ).nonempty
  have e := (hd (y + σ x) fun i => add_right_comm y _ (σ x) ▸ off (off_irr hy _)).trans (hd y fun i => off_irr hy _).symm
  simp only [Pi.one_apply, zpow_one, add_right_comm y (σ x), hc (off_irr hy _), Finset.prod_mul_distrib] at e
  rw [mul_eq_right₀ (Finset.prod_ne_zero_iff.2 fun _ _ => D.Θ_ne _), Finset.prod_const, Finset.card_univ] at e
  rw [← one_mul (D.Θ z), ← e]
  generalize Fintype.card D.I = N
  induction N generalizing z with
  | zero => simp
  | succ N ih => rw [pow_succ, mul_assoc, ← hc hz, ← ih (off hz)]; congr 1; push_cast; ring

end Mean
end ArtinSoluble.L.Op.Kron
