import Mathlib

noncomputable section
open Filter Topology Asymptotics Bornology
open scoped ComplexConjugate
namespace ArtinSoluble.L.Op.Kron
variable {P I : Type} {F : Filter P} {f g : P → ℂ → ℂ} {m n : ℤ} [Fintype I]

def Bd (F : Filter P) (z : P → ℂ) : Prop := ∃ C, ∀ᶠ a in F, ‖z a‖ ≤ C

theorem bd_const (c : ℂ) : Bd F fun _ => c := ⟨_, .of_forall fun _ => le_rfl⟩
theorem bd_id (z : ℂ) : Bd (𝓝 z) fun z => z := ⟨_, (continuous_norm.tendsto z).eventually_le_const (lt_add_one _)⟩

inductive Sym (F : Filter P) : ℤ → (P → ℂ → ℂ) → Prop
  | zero (m : ℤ) : Sym F m fun _ _ => 0
  | const (c : ℂ) : Sym F 0 fun _ _ => c
  | id : Sym F 1 fun _ x => x
  | bar : Sym F 1 fun _ x => conj x
  | inv {z : _} : Bd F z → Sym F (-1) fun a x => (z a + x)⁻¹
  | log {z : _} : Bd F z → Sym F 0 fun a x => (1 + z a / x).log
  | gauss {t : P → ℝ} (h : ∀ᶠ a in F, 0 ≤ t a) (n : ℕ) : Sym F (-(2 * n : ℕ)) fun a x => t a ^ n * (-(t a * (x * conj x))).exp
  | add {m f g : _} : Sym F m f → Sym F m g → Sym F m fun a x => f a x + g a x
  | mul {m n f g : _} : Sym F m f → Sym F n g → Sym F (m + n) fun a x => f a x * g a x
  | congr {m n f : _} {g : P → ℂ → ℂ} : Sym F m f → m ≤ n → (∀ᶠ q in F ×ˢ cobounded ℂ, f q.1 q.2 = g q.1 q.2) → Sym F n g

theorem Sym.mono (h : Sym F m f) (le : m ≤ n) : Sym F n f := h.congr le (by simp)

abbrev Ord (F : Filter P) (m : ℤ) (f : P → ℂ → ℂ) : Prop := (fun q : P × ℂ => f q.1 q.2) =O[F ×ˢ cobounded ℂ] fun q => q.2 ^ m

theorem far (R : ℝ) : ∀ᶠ x in cobounded ℂ, R < ‖x‖ := tendsto_norm_cobounded_atTop.eventually_gt_atTop R

theorem small {S : ℂ → Prop} (h : ∀ᶠ y in 𝓝 1, S y) (r : ℝ) : ∀ᶠ x in cobounded ℂ, x ≠ 0 ∧ ∀ v, ‖v‖ ≤ r → S (1 + v / x) := by
  obtain ⟨ε, e0, h⟩ := Metric.eventually_nhds_iff.1 h
  filter_upwards [far 0, far (r / ε)] with x a b
  exact ⟨norm_pos_iff.1 a, fun v hv => h (by simpa [div_lt_iff₀' a] using hv.trans_lt ((div_lt_iff₀ e0).1 b))⟩

theorem zpow_near (m : ℤ) (r : ℝ) : ∀ᶠ x in cobounded ℂ, ∀ v, ‖v‖ ≤ r → ‖(x + v) ^ m‖ ≤ 2 * ‖x ^ m‖ := by
  filter_upwards [small ((continuousAt_zpow₀ (1 : ℂ) m (.inl one_ne_zero)).norm.tendsto.eventually_le_const (u := 2) (by simp)) r] with x ⟨a, b⟩ v hv
  rw [← div_le_iff₀ (norm_pos_iff.2 (zpow_ne_zero m a)), ← norm_div, ← div_zpow, ← one_add_div a]; exact b v hv

theorem near {S : P × ℂ → Prop} (h : ∀ᶠ q in F ×ˢ cobounded ℂ, S q) (r : ℝ) : ∀ᶠ q in F ×ˢ cobounded ℂ, ∀ v, ‖v‖ ≤ r → S (q.1, q.2 + v) := by
  obtain ⟨A, a, B, b, h⟩ := eventually_prod_iff.1 h
  obtain ⟨R, -, b⟩ := hasBasis_cobounded_norm.eventually_iff.1 b
  exact (a.prod_mk (far (R + r))).mono fun q e v hv => h e.1 (b (show R ≤ _ by linarith [e.2, norm_le_add_norm_add q.2 v]))

theorem Sym.ord (h : Sym F m f) : Ord F m f := by
  induction h with
  | zero => exact isBigO_zero ..
  | const c => exact .of_bound ‖c‖ (by simp)
  | id | bar => exact .of_bound 1 (by simp)
  | inv h => exact .of_bound 2 ((h.choose_spec.prod_mk (zpow_near (-1) h.choose)).mono fun q e => by simpa [add_comm] using e.2 _ e.1)
  | log h =>
    exact .of_bound 1 ((h.choose_spec.prod_mk (small ((continuousAt_clog Complex.one_mem_slitPlane).norm.tendsto.eventually_le_const
      (u := 1) (by simp)) h.choose)).mono fun q e => by simpa using e.2.2 _ e.1)
  | @gauss t h n =>
    refine .of_bound n.factorial ((h.prod_mk (far 0)).mono fun q ⟨a, b⟩ => ?_)
    have := Real.pow_div_factorial_le_exp (t q.1 * ‖q.2‖ ^ 2) (by positivity) n
    simp only [Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.exp_neg, zpow_neg, zpow_natCast, norm_mul, norm_inv,
      Complex.norm_exp_ofReal, Complex.norm_real, norm_pow, Real.norm_of_nonneg a]
    rwa [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), pow_mul, ← mul_pow, ← div_le_iff₀' (by positivity)]
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact (a.mul b).trans_eventuallyEq (((far 0).prod_inr F).mono fun q h => (zpow_add₀ (norm_pos_iff.1 h) ..).symm)
  | congr _ le e a =>
    exact (a.congr' e .rfl).trans (.of_bound' (((far 1).prod_inr F).mono fun q h => by simpa using zpow_le_zpow_right₀ h.le le))

abbrev Der (F : Filter P) (u : ℂ) (f g : P → ℂ → ℂ) : Prop :=
  ∀ᶠ q in F ×ˢ cobounded ℂ, HasDerivAt (fun s : ℝ => f q.1 (q.2 + s • u)) (g q.1 q.2) 0

theorem Sym.der (h : Sym F m f) (u : ℂ) : ∃ g, Sym F (m - 1) g ∧ Der F u f g := by
  have l : ∀ x : ℂ, HasDerivAt (fun s : ℝ => x + s • u) u 0 := fun x =>
    (((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add x).congr_deriv (one_smul ..)
  have hol : ∀ {φ : ℂ → ℂ} {d x}, HasDerivAt φ d x → HasDerivAt (fun s : ℝ => φ (x + s • u)) (d * u) 0 := fun {φ d x} h =>
    h.comp_of_eq 0 (l x) (by simp)
  have ok : ∀ {z}, Bd F z → ∀ᶠ q in F ×ˢ cobounded ℂ, q.2 ≠ 0 ∧ 1 + z q.1 / q.2 ∈ Complex.slitPlane ∧ z q.1 + q.2 ≠ 0 := fun ⟨C, h⟩ =>
    (h.prod_mk (small (Complex.isOpen_slitPlane.eventually_mem Complex.one_mem_slitPlane) C)).mono fun q ⟨a, b, c⟩ =>
      ⟨b, c _ a, fun e => Complex.slitPlane_ne_zero (c _ a) (by rw [one_add_div b, add_comm, e, zero_div])⟩
  induction h with
  | zero | const => exact ⟨_, .zero _, .of_forall fun _ => hasDerivAt_const ..⟩
  | id => exact ⟨_, .const u, .of_forall fun _ => l _⟩
  | bar => exact ⟨_, .const (conj u), .of_forall fun q => (l q.2).star⟩
  | inv h =>
    exact ⟨_, ((const (-u)).mul (inv h)).mul (inv h), (ok h).mono fun q e =>
      (hol (((hasDerivAt_id' _).const_add _).inv e.2.2)).congr_deriv (by field_simp)⟩
  | @log z h =>
    exact ⟨_, ((const u).mul (inv h)).add ((const (-u)).mul (inv (bd_const 0))), (ok h).mono fun q ⟨a, b, c⟩ =>
      (hol ((((hasDerivAt_const _ (z q.1)).fun_div (hasDerivAt_id' _) a).const_add 1).clog b)).congr_deriv (by
        simp only [one_add_div a, add_comm q.2, zero_add]; field_simp; ring)⟩
  | @gauss t h n =>
    exact ⟨_, ((gauss h (n + 1)).mul (((const (-u)).mul bar).add ((const (-conj u)).mul id))).mono (by omega), .of_forall fun q =>
      ((((l q.2).mul (l q.2).star).const_mul (t q.1 : ℂ)).neg.cexp.const_mul ((t q.1 : ℂ) ^ n)).congr_deriv (by simp; ring)⟩
  | add _ _ a b =>
    obtain ⟨⟨_, a, a'⟩, _, b, b'⟩ := And.intro a b
    exact ⟨_, a.add b, (a'.and b').mono fun _ e => e.1.add e.2⟩
  | mul hf hg a b =>
    obtain ⟨⟨_, a, a'⟩, _, b, b'⟩ := And.intro a b
    exact ⟨_, ((a.mul hg).mono (by omega)).add ((hf.mul b).mono (by omega)), (a'.and b').mono fun _ e => (e.1.mul e.2).congr_deriv (by simp)⟩
  | congr _ le e a =>
    obtain ⟨_, a, a'⟩ := a
    have : ∀ᶠ s : ℝ in 𝓝 0, ‖s • u‖ ≤ 1 := (Continuous.tendsto (f := fun s : ℝ => ‖s • u‖) (by fun_prop) 0).eventually_le_const (by simp)
    exact ⟨_, a.mono (by omega), (a'.and (near e 1)).mono fun q e => e.1.congr_of_eventuallyEq (this.mono fun s h => (e.2 _ h).symm)⟩

theorem ord_diff {u} (h : Der F u f g) (o : Ord F m g) : Ord F m fun a x => f a x - f a (x + u) := by
  obtain ⟨C, C0, o⟩ := o.exists_nonneg
  refine .of_bound (C * 2) ?_
  filter_upwards [near (h.and o.bound) ‖u‖, (zpow_near m ‖u‖).prod_inr F] with q a b
  have le : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖s • u‖ ≤ ‖u‖ := fun s h => (norm_smul_of_nonneg h.1 u).trans_le (mul_le_of_le_one_left (norm_nonneg _) h.2)
  simpa [norm_sub_rev, mul_assoc] using norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun s => f q.1 (q.2 + s • u))
    (f' := fun s => g q.1 (q.2 + s • u)) (fun s hs => HasDerivAt.hasDerivWithinAt (by
      have := (a _ (le s hs)).1
      rw [← sub_self s] at this
      simpa [sub_mul] using this.comp_sub_const s s))
    fun s hs => (a _ (le s ⟨hs.1, hs.2.le⟩)).2.trans (mul_le_mul_of_nonneg_left (b _ (le s ⟨hs.1, hs.2.le⟩)) C0)

def T (u : I → ℂ) : Module.End ℂ (ℂ → ℂ) := (Fintype.card I : ℂ)⁻¹ • ∑ i, (1 - LinearMap.funLeft ℂ ℂ (· + u i))

theorem T_succ (u : I → ℂ) (N : ℕ) (f x) : (T u ^ (N + 1)) f x = (Fintype.card I : ℂ)⁻¹ * ∑ i, ((T u ^ N) f x - (T u ^ N) f (x + u i)) := by
  rw [pow_succ', Module.End.mul_apply]
  generalize (T u ^ N) f = g
  simp [T]

theorem T_pow (u : I → ℂ) (N : ℕ) : ∃ (J : Type) (_ : Fintype J) (c v : J → ℂ), ∀ f x, (T u ^ N) f x = ∑ j, c j * f (x + v j) := by
  induction N with
  | zero => exact ⟨Unit, inferInstance, 1, 0, by simp⟩
  | succ N ih =>
    obtain ⟨J, _, c, v, h⟩ := ih
    refine ⟨I × Bool × J, inferInstance, fun j => (Fintype.card I : ℂ)⁻¹ * cond j.2.1 (c j.2.2) (-c j.2.2),
      fun j => cond j.2.1 0 (u j.1) + v j.2.2, fun f x => ?_⟩
    simp [T_succ, h, Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum, add_assoc, sub_eq_add_neg]
    simp only [Finset.mul_sum, mul_add, mul_neg]

theorem Sym.lower (u : I → ℂ) (N : ℕ) (h : Sym F (m + N) f) : Ord F m fun a => (T u ^ N) (f a) := by
  induction N generalizing f with
  | zero => simpa using h.ord
  | succ N ih =>
    simp only [Ord, T_succ]
    refine (IsBigO.fun_sum fun i _ => ?_).const_mul_left _
    obtain ⟨g, hg, d⟩ := h.der (u i)
    obtain ⟨J, _, c, v, e⟩ := T_pow u N
    refine ord_diff (f := fun a => (T u ^ N) (f a)) ?_ (ih (hg.mono (by omega)))
    filter_upwards [eventually_all.2 fun j => near d ‖v j‖] with q h
    simp only [e, add_right_comm q.2 _ (v _)]
    exact .fun_sum fun j _ => (h j _ le_rfl).const_mul _

def sym (F : Filter P) : Subalgebra ℂ (P → ℂ → ℂ) where
  carrier := {f | ∃ m, Sym F m f}
  mul_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.mul b⟩
  add_mem' := fun ⟨m, a⟩ ⟨n, b⟩ => ⟨max m n, (a.mono le_sup_left).add (b.mono le_sup_right)⟩
  algebraMap_mem' c := ⟨0, .const c⟩

theorem Sym.mem (h : Sym F m f) : f ∈ sym F := ⟨m, h⟩

def Dec (C R : ℝ) (f : ℂ → ℂ) : Prop := ∀ x, R < ‖x‖ → ‖f x‖ ≤ C * ‖x ^ (-3 : ℤ)‖

theorem Ord.dec (h : Ord F (-3) f) : ∃ C R, ∀ᶠ a in F, Dec C R (f a) := by
  obtain ⟨C, h⟩ := h.bound
  obtain ⟨A, a, B, b, h⟩ := eventually_prod_iff.1 h
  obtain ⟨R, -, b⟩ := hasBasis_cobounded_norm.eventually_iff.1 b
  exact ⟨C, R, a.mono fun _ a _ hx => h a (b hx.le)⟩

theorem sym_dec (h : f ∈ sym F) (u : I → ℂ) : ∀ᶠ N : ℕ in atTop, ∃ C R, ∀ᶠ a in F, Dec C R ((T u ^ N) (f a)) :=
  let ⟨m, h⟩ := h; (eventually_ge_atTop (m + 3).toNat).mono fun N _ => Ord.dec ((h.mono (by omega)).lower u N)

end ArtinSoluble.L.Op.Kron
