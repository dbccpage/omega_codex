import Gln.AnabelianGeometry.TeichmullerForms.Theta.Tower.Moments
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FibreDivision

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Tower
open Filter Half Set Submodule Transfer
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {F I : Type} [Field F] [Algebra Qbar F] {A : PeriodMap p F} {l : ℕ} {f : I → F}

variable (A) in
structure Generates (l : ℕ) (f : I → F) : Prop where
  mem : ∀ i, f i ∈ forms A l
  le : ∀ᶠ j in atTop, forms A (l + j) ≤ span Qbar (range f) * span Qbar (range A.θ) ^ j

theorem Generates.le_half (h : Generates A l f) : ∀ᶠ m in atTop,
    forms A (l + 8 * m) ≤ span Qbar (range fun x : I × _ => f x.1 * tensorPower m (half A.θ) x.2) := by
  filter_upwards [(tendsto_id.const_mul_atTop' (by norm_num : 0 < 8)).eventually h.le] with m hm
  rwa [← span_mul_span_pow, span_half_θ, ← pow_mul]

theorem eventually_weight {P : ℕ → Prop} (h : ∀ᶠ j in atTop, P j) {w : ℕ → ℕ} (hw : ∀ m, m ≤ w m) :
    ∀ᶠ m in atTop, P (w m) := (tendsto_atTop_mono hw tendsto_id).eventually h

theorem eventually_forms_add (hD : A.Division) :
    ∀ᶠ j in atTop, ∀ e, forms A (j + e) = forms A j * span Qbar A.t ^ e := by
  filter_upwards [eventually_forall_ge_atTop.2 (hD 1)] with j hj e
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, ← ih, ← add_assoc, add_comm, mul_comm]
    exact hj _ (by omega) A.t (A.subset_range.trans (range_subset_iff.2 (θ_mem_forms A)))
      fun z s hz => ⟨s, hz.1, by simp [A.isLinearSystem.ne_zero hz.1]⟩

theorem eventually_eq_zero_of_fibre (hD : A.Division) (hF : A.FibreDivision) : ∀ᶠ j in atTop,
    ∀ (C : F →ₗ[Qbar] Qbar) (ϑ : _ → Qbar) y₀, (∀ g ∈ forms A j, ∀ y, C (g * half A.θ y) = ϑ y * C (g * half A.θ y₀)) →
      ∀ g ∈ forms A (j + 8), (∀ (z : Point F) s (κ : Qbar), z.InChart A.t s → κ ≠ 0 →
        half (thetaNull A z s) = κ • ϑ → z (g / s ^ (j + 8)) = 0) → C g = 0 := by
  filter_upwards [hD 8, eventually_weight hF (w := (· + 7)) (by simp), eventually_forms_add hD]
    with j hD hF h7 C ϑ y₀ hC g hg h0
  have hΘ := (areBounded_half A).mem
  by_cases! h : ∃ (z : Point F) (s : F), z.InChart A.t s ∧
    ∀ y, half (thetaNull A z s) y = ϑ y * half (thetaNull A z s) y₀
  swap
  · rw [forms, add_comm, hD (range fun y => half A.θ y - ϑ y • half A.θ y₀)
      (range_subset_iff.2 fun y => sub_mem (hΘ y) (smul_mem _ _ (hΘ y₀))) fun z s hz =>
        let ⟨y, hy⟩ := h z s hz
        ⟨_, ⟨y, rfl⟩, ((hasValue_half hz y).sub ((hasValue_half hz y₀).smul _)).2.trans_ne (sub_ne_zero.2 hy)⟩,
      ← span_eq (sections _ _), span_mul_span] at hg
    refine (span_le (p := C.ker)).2 ?_ hg
    rintro _ ⟨_, ⟨y, rfl⟩, g, hg, rfl⟩
    simp [mul_comm _ g, mul_sub, hC g hg y]
  obtain ⟨z, s, hz, hκ⟩ := h
  generalize half (thetaNull A z s) y₀ = κ at hκ
  have hs := A.isLinearSystem.ne_zero hz.1
  have ht : span Qbar A.t ≤ span Qbar (range A.θ) := span_mono A.subset_range
  have key (P) (hP : P ∈ span Qbar (range A.θ) ^ 8) :
      ∃ a, HasValue z s 8 P (a * κ) ∧ ∀ g ∈ forms A j, C (g * P) = a * C (g * half A.θ y₀) := by
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 ((span_half_θ A).ge hP)
    refine ⟨∑ y ∈ c.support, c y * ϑ y, ?_, fun g hg => ?_⟩ <;> simp only [Finset.sum_mul, mul_assoc]
    · exact .sum fun y _ => hκ y ▸ (hasValue_half hz y).smul _
    · simp [← hC g hg, Finsupp.sum, Finset.mul_sum]
  have hκ0 : κ ≠ 0 := by
    obtain ⟨a, h, -⟩ := key _ (pow_mem_pow _ (ht (subset_span hz.1)) 8)
    exact right_ne_zero_of_mul_eq_one (h.2.symm.trans (HasValue.self hs).2)
  have := hF z s hz g hg fun z' hz' e => h0 z' s κ hz' hκ0 <| by
    rw [show thetaNull A z' s = thetaNull A z s from funext e]
    exact funext fun y => (hκ y).trans (mul_comm _ _)
  rw [← forms, h7, ← span_eq (forms A j), ← span_eq (_ ^ 7), span_mul_span, span_mul_span] at this
  refine (span_le (p := C.ker)).2 ?_ this
  rintro _ ⟨_, ⟨y, rfl⟩, _, ⟨g, hg, P, hP, rfl⟩, rfl⟩
  have hP := pow_le_pow_left' ht 7 hP
  obtain ⟨a, h, e⟩ := key (P * (A.θ y - z (A.θ y / s) • s)) (pow_succ (span Qbar (range A.θ)) 7 ▸
    mul_mem_mul hP (sub_mem (subset_span ⟨y, rfl⟩) (smul_mem _ _ (ht (subset_span hz.1)))))
  have h' := (hasValue_of_mem hz (pow_le_forms A 7 hP)).mul
    ((hasValue_θ hz y).sub ((HasValue.self hs).smul (z (A.θ y / s))))
  rw [pow_one] at h'
  obtain rfl : a = 0 := by simpa [thetaNull, hκ0] using h.2.symm.trans h'.2
  exact (congrArg C (by ring)).trans ((e g hg).trans (zero_mul _))

theorem Generates.eventually_exists_evaluations [Fintype I] (hf : Generates A l f) (hD : A.Division)
    (hF : A.FibreDivision) : ∀ᶠ m in atTop, ∀ (C : F →ₗ[Qbar] Qbar) (c : I → Qbar) (ϑ : _ → Qbar),
      (∀ i x, thetaMoment A C (f i) m x = c i * tensorPower m ϑ x) → ∀ n > 0,
        ∃ E ∈ evaluations A (l + 8 * n), ∀ i y, thetaMoment A E (f i) n y = c i * tensorPower n ϑ y := by
  classical
  rw [← map_add_atTop_eq_nat 1, eventually_map]
  filter_upwards [hf.le_half, eventually_weight (eventually_eq_zero_of_fibre hD hF) (w := (l + 8 * ·))
    fun _ => by omega] with m hm H C c ϑ hC n hn
  by_cases! h0 : ∀ y, ϑ y = 0
  · exact ⟨0, zero_mem _, by simp [thetaMoment, tensorPower, h0, hn.ne']⟩
  obtain ⟨y₀, h0⟩ := h0
  have hC' (i x y) : C (f i * tensorPower m (half A.θ) x * half A.θ y) = c i * tensorPower m ϑ x * ϑ y := by
    simpa [thetaMoment, tensorPower, Fin.prod_univ_castSucc, mul_assoc] using hC i (Fin.snoc x y)
  replace H := H C ((ϑ y₀)⁻¹ • ϑ) y₀ fun g hg y => LinearMap.eqOn_span (f := C ∘ₗ .mulRight _ (half A.θ y))
    (g := ((ϑ y₀)⁻¹ * ϑ y) • C ∘ₗ .mulRight _ (half A.θ y₀)) (forall_mem_range.2 fun x => by simp [hC', field]) (hm hg)
  let S : Set (I → Qbar) := {v | ∃ (z : Point F) (s : F) (κ : Qbar), z.InChart A.t s ∧ κ ≠ 0 ∧
    half (thetaNull A z s) = κ • ϑ ∧ v = fun i => z (f i / s ^ l)}
  have hc : c ∈ span Qbar S := by
    by_contra hc
    obtain ⟨a, ha, hS⟩ := exists_le_ker_of_notMem hc
    obtain ⟨a, rfl⟩ := (dotProductEquiv Qbar I).surjective a
    have := H ((∑ i, a i • f i) * tensorPower (m + 1) (half A.θ) fun _ => y₀)
      (forms_mul_le A l (8 * (m + 1)) (mul_mem_mul (sum_mem fun i _ => smul_mem _ _ (hf.mem i))
        (((areBounded_half A).tensorPower _).mem _))) fun z s κ hz hκ e =>
      ((HasValue.sum fun i _ => (hasValue_of_mem hz (hf.mem i)).smul (a i)).mul
        (.tensorPower (n := m + 1) (hasValue_half hz) _)).2.trans (mul_eq_zero_of_left
        (hS (subset_span ⟨z, s, _, hz, mul_ne_zero hκ (inv_ne_zero h0), e.trans (smul_smul _ _ _), rfl⟩)) _)
    simp only [thetaMoment] at hC
    simp only [Finset.sum_mul, map_sum, smul_mul_assoc, map_smul, hC, smul_eq_mul, ← mul_assoc] at this
    rw [← Finset.sum_mul] at this
    exact mul_ne_zero ha (by simpa [tensorPower] using h0) this
  clear hC hC'
  unfold thetaMoment
  induction hc using span_induction with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add _ _ _ _ h h' =>
    obtain ⟨⟨E, hE, h⟩, E', hE', h'⟩ := And.intro h h'
    exact ⟨_, add_mem hE hE', by simp [h, h', add_mul]⟩
  | smul a _ _ h =>
    obtain ⟨E, hE, h⟩ := h
    exact ⟨_, smul_mem _ a hE, by simp [h, mul_assoc]⟩
  | mem v hv =>
    obtain ⟨z, s, κ, hz, hκ, e, rfl⟩ := hv
    refine ⟨_, smul_mem _ (κ ^ n)⁻¹ (subset_span ⟨z, s, hz, rfl⟩), fun i y => ?_⟩
    rw [LinearMap.smul_apply,
      ((hasValue_of_mem hz (hf.mem i)).mul (.tensorPower (hasValue_half hz) y)).evaluation_eq, e, tensorPower_smul]
    simp [field]

end MainClauses.AnabelianReciprocity.Forms.Theta.Tower
