import Gln.GaussianModel.ArthurParameters.BaseChange.CocharacterCone

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Change
open Matrix Filter Topology Chevalley Arithmetic
open Polynomial (aeval X)
open scoped Pointwise Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι] {C : Cartan ι} {χ χ₀ : ι → ℂˣ}

theorem dini {Z : Type} [TopologicalSpace Z] {S : Set Z} (k : IsCompact S) {f g : Z → ℂ} (p : Continuous f) (q : Continuous g)
    (h : ∀ z ∈ S, ‖f z‖ < 1 ∨ ‖f z‖ ≤ 1 ∧ ‖g z‖ < 1 ∨ g z = 0) : ∀ᶠ N : ℕ in atTop, ∀ z ∈ S, ‖f z ^ N * g z‖ < 1 := by
  refine k.induction_on (p := fun S => ∀ᶠ N : ℕ in atTop, ∀ z ∈ S, ‖f z ^ N * g z‖ < 1) (by simp) (fun _ _ le h => h.mono fun _ h z m => h z (le m))
    (fun _ _ a b => (a.and b).mono fun _ h z m => m.elim (h.1 z) (h.2 z)) fun z m => ?_
  obtain ⟨M, lt⟩ : ∃ M : ℕ, ‖f z ^ M * g z‖ < 1 := by
    obtain h | h | h := h z m
    exacts [(((tendsto_pow_atTop_nhds_zero_of_norm_lt_one h).mul_const _).norm.eventually_lt_const (by simp)).exists, ⟨0, by simp [h]⟩, by simp [h]]
  refine ⟨_, inter_mem_nhdsWithin S ((((p.pow M).mul q).norm.tendsto z).eventually_lt_const lt), (eventually_ge_atTop M).mono fun N le y m =>
    lt_of_le_of_lt ?_ m.2⟩
  obtain h | h : ‖f y‖ ≤ 1 ∨ g y = 0 := by have := h y m.1; grind
  · simpa using mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (norm_nonneg _) h le) (norm_nonneg (g y))
  · simp [h]

variable (ι) in
abbrev Laurent := AddMonoidAlgebra ℂ (ι → ℤ)

def mono (μ : ι → ℤ) : Laurent ι := .single μ 1
def polys (Λ : Set (ι → ℤ)) : Submodule ℂ (Laurent ι) := .span ℂ (mono '' Λ)
def evalAt {B : Type} [AddCommGroup B] [Module ℂ B] (U : (ι → ℤ) → B) : Laurent ι →ₗ[ℂ] B := (AddMonoidAlgebra.basis _ ℂ).constr ℂ U

variable (C) in
def contracting : AddSubsemigroup (ι → ℤ) := ⟨{μ | Contracts C μ}, fun p q i => by simpa using add_pos (p i) (q i)⟩

variable {Λ : AddSubsemigroup (ι → ℤ)} {P Q : Laurent ι}

section
omit [Fintype ι] [DecidableEq ι]
variable {B : Type} [Ring B] [Algebra ℂ B] {U : (ι → ℤ) → B}

theorem mono_mul (μ ν : ι → ℤ) : mono μ * mono ν = mono (μ + ν) := by simp [mono]
theorem mono_mem {s} {μ : ι → ℤ} (m : μ ∈ s) : mono μ ∈ polys s := Submodule.subset_span ⟨_, m, rfl⟩
theorem polys_mono {s t : Set (ι → ℤ)} (le : s ⊆ t) : polys s ≤ polys t := Submodule.span_mono (Set.image_mono le)
@[simp] theorem evalAt_mono {B : Type} [AddCommGroup B] [Module ℂ B] (U : (ι → ℤ) → B) (μ) : evalAt U (mono μ) = U μ :=
  (AddMonoidAlgebra.basis _ ℂ).constr_basis ℂ U μ

theorem mul_mem_polys {s t} (p : P ∈ polys s) (q : Q ∈ polys t) : P * Q ∈ polys (s + t) :=
  Submodule.span_mono (s := mono '' s * mono '' t) (t := mono '' (s + t)) (Set.mul_subset_iff.2 fun _ ⟨_, a, e⟩ _ ⟨_, b, f⟩ => ⟨_, Set.add_mem_add a b, by rw [← mono_mul, e, f]⟩)
    ((Submodule.span_mul_span ℂ _ _).le (Submodule.mul_mem_mul p q))

theorem mul_mem_cone (p : P ∈ polys Λ) (q : Q ∈ polys Λ) : P * Q ∈ polys Λ := polys_mono (Set.add_subset_iff.2 fun _ a _ b => Λ.add_mem a b) (mul_mem_polys p q)

theorem pow_mul_mem (p : P ∈ polys Λ) (q : Q ∈ polys Λ) (k : ℕ) : P ^ k * Q ∈ polys Λ := by
  induction k <;> simp [pow_succ', mul_assoc, mul_mem_cone p, *]

theorem aeval_mul_mem (p : P ∈ polys Λ) (r : Polynomial ℂ) : aeval P r * P ∈ polys Λ := by
  simpa only [Polynomial.aeval_eq_sum_range, Finset.sum_mul, smul_mul_assoc] using sum_mem fun k _ => Submodule.smul_mem _ _ (pow_mul_mem p p k)

@[fun_prop] theorem continuous_evalAt (P : Laurent ι) : Continuous fun z : _ → ℂ => evalAt z P := by
  simp only [evalAt, Module.Basis.constr_apply, Finsupp.sum]; fun_prop

def Multiplies (Λ : AddSubsemigroup (ι → ℤ)) (U : (ι → ℤ) → B) : Prop := ∀ μ ∈ Λ, ∀ ν ∈ Λ, U (μ + ν) = U μ * U ν

theorem Multiplies.mul (h : Multiplies Λ U) (p : P ∈ polys Λ) (q : Q ∈ polys Λ) : evalAt U (P * Q) = evalAt U P * evalAt U Q := by
  induction p, q using Submodule.span_induction₂ with
  | mem_mem _ _ a b => obtain ⟨⟨_, c, rfl⟩, _, d, rfl⟩ := And.intro a b; simp [mono_mul, h _ c _ d]
  | _ => simp [add_mul, mul_add, *]

theorem Multiplies.pow_mul (h : Multiplies Λ U) (p : P ∈ polys Λ) (q : Q ∈ polys Λ) (k : ℕ) : evalAt U (P ^ k * Q) = evalAt U P ^ k * evalAt U Q := by
  induction k <;> simp [pow_succ', mul_assoc, h.mul p (pow_mul_mem p q _), *]

theorem Multiplies.aeval_mul (h : Multiplies Λ U) (p : P ∈ polys Λ) (r : Polynomial ℂ) : evalAt U (aeval P r * P) = aeval (evalAt U P) (r * X) := by
  rw [Polynomial.aeval_mul, Polynomial.aeval_X]
  simp only [Polynomial.aeval_eq_sum_range, Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, h.pow_mul p p]

end

variable (C) in
def point (χ : ι → ℂˣ) (μ : ι → ℤ) : ℂ := if μ ∈ contracting C then char μ χ else 0

@[fun_prop] theorem continuous_point : Continuous (point C) := continuous_pi fun _ => .if_const _ (by fun_prop) continuous_const

theorem multiplies_point (le : Λ ≤ contracting C) (χ) : Multiplies Λ (point C χ) := fun _ p _ q => by simp [point, le p, le q, add_mem, char_add]

variable (C Λ χ₀) in
def Peaks (S : Set ((ι → ℤ) → ℂ)) : Prop := ∃ P ∈ polys Λ, evalAt (point C χ₀) P = 1 ∧ ∀ z ∈ S, ‖evalAt z P‖ < 1

theorem Follows.exists_add {a : ι → ℝ} (h : Follows Λ a) (ν : ι → ℤ) : ∃ μ ∈ Λ, μ + ν ∈ Λ := by
  obtain ⟨μ, h⟩ := h
  have m : μ ∈ Λ := by simpa using h 0 le_rfl 0
  let S : AddSubgroup (ι → ℤ) := ⟨⟨⟨{ν | ∃ μ ∈ Λ, μ + ν ∈ Λ}, fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, add_mem a c, by rw [add_add_add_comm]; exact add_mem b d⟩⟩,
    ⟨μ, by simpa⟩⟩, fun ⟨_, a, b⟩ => ⟨_, b, by simpa⟩⟩
  exact (pi_eq_sum_univ' ν ▸ sum_mem fun i _ => S.zsmul_mem ⟨μ, m, h 0 le_rfl _ fun _ => by simp [Pi.single_apply]; split <;> simp⟩ _ : ν ∈ S)

theorem peaks_ball (le : Λ ≤ contracting C) {a} (fol : Follows Λ a) {K} (k : IsCompact K) (out : χ₀ ∉ K)
    (low : ∀ χ ∈ K, exponent χ = exponent χ₀ ∨ a ⬝ᵥ (exponent χ - exponent χ₀) < 0) : Peaks C χ₀ Λ (point C '' K) := by
  obtain ⟨μ, fol⟩ := fol
  let u (μ) : Laurent ι := (char μ χ₀).1⁻¹ • mono μ
  have val {μ} (m : μ ∈ Λ) (χ) : evalAt (point C χ) (u μ) = char μ χ / char μ χ₀ := by simp [u, point, le m, div_eq_inv_mul]
  let e (o : Option ι) := μ + o.elim 0 (Pi.single · 1)
  have mem (o) : e o ∈ Λ := fol 0 le_rfl _ fun i => by cases o <;> simp [Pi.single_apply]; split <;> simp
  let c : ℝ := (Fintype.card (Option ι) : ℝ)⁻¹
  have sum : ∑ _ : Option ι, c = 1 := by simp [c]; field_simp
  let Q := ∑ o, (c : ℂ) • u (e o)
  have hQ : Q ∈ polys Λ := sum_mem fun o _ => Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (mono_mem (mem o)))
  have ev (χ) : evalAt (point C χ) Q = ∑ o, c • (char (e o) χ / char (e o) χ₀ : ℂ) := by simp [Q, val (mem _), -Fintype.sum_option]
  clear_value Q
  let f (χ) : ℂ := (a ⬝ᵥ (exponent χ - exponent χ₀)).exp
  have cf : Continuous f := by fun_prop
  have cQ := (continuous_evalAt Q).comp' (continuous_point (C := C))
  obtain ⟨N, h⟩ := (dini k cf cQ fun χ m => (low χ m).symm.imp (by simp [f, -Complex.ofReal_exp]) fun same => .inl ⟨by simp [f, same], by
    obtain ⟨i, ne⟩ := Function.ne_iff.1 (ne_of_mem_of_not_mem m out)
    rw [ev]
    refine norm_sum_lt_of_strictConvexSpace (fun _ _ => by positivity) sum (Finset.mem_univ (some i)) (Finset.mem_univ none) ?_ (by positivity) (by positivity)
      (by simp [norm_char, same])
    simpa [e, char_add, mul_div_mul_comm, div_eq_one_iff_eq, Units.ext_iff] using ne⟩).exists
  obtain ⟨M, h⟩ := ((tendsto_add_atTop_nat 1).eventually (dini k (f := fun χ => f χ ^ N * evalAt (point C χ) Q)
    (g := fun χ => char μ χ / char μ χ₀ * (∑ i, |exponent χ i - exponent χ₀ i|).exp) ((cf.pow N).mul cQ) (by fun_prop) fun χ m => .inl (h χ m))).exists
  let t : ℝ := (N * (M + 1) : ℕ)
  have m := fol t (by positivity) _ fun i => abs_round_le (t * a i)
  have hu : u _ ∈ polys Λ := Submodule.smul_mem _ _ (mono_mem m)
  refine ⟨_, pow_mul_mem hQ hu (M + 1), ?_, Set.forall_mem_image.2 fun χ k => lt_of_le_of_lt ?_ (h χ k)⟩ <;> rw [(multiplies_point le _).pow_mul hQ hu, val m]
  · simp only [ev, div_self (Units.ne_zero _), ← Finset.sum_smul, sum]; simp
  rw [char_add, char_add, Units.val_mul, Units.val_mul, mul_div_mul_comm, mul_pow, ← pow_mul, mul_assoc, mul_comm (f χ ^ _), mul_assoc, mul_assoc]
  simp only [norm_mul]
  gcongr _ * (_ * ?_)
  simp only [norm_div, norm_char, f, norm_pow, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp, ← Real.exp_sub, ← Real.exp_nat_mul, ← Real.exp_add,
    pair_apply, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Pi.sub_apply]
  gcongr with i
  have := (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_of_le_one_left (abs_nonneg (exponent χ i - exponent χ₀ i)) (abs_round_le (t * a i))))
  change _ ≤ _ + t * _
  linarith

variable (C χ₀) in
def Avoids (S : Set ((ι → ℤ) → ℂ)) : Prop := IsCompact S ∧ ∃ D : Set ℂ, D.Countable ∧ ∀ z ∈ S, z = 0 ∨ ∃ χ ≠ χ₀, Thin C D χ ∧ z = point C χ

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem evalAt_zero : evalAt (0 : (ι → ℤ) → ℂ) P = 0 := by simp [evalAt]

theorem exists_smaller {Z J : Type} [TopologicalSpace Z] [T2Space Z] [Countable J] {S B : Set Z} (k : IsCompact S) (closed : IsClosed B) {f : J → Z → ℂ}
    (c : ∀ j, Continuous (f j)) (cover : ∀ z ∈ S, z ∈ B ∨ ∃ j, f j z = 0) (out : ¬S ⊆ B) : ∃ j S', IsCompact S' ∧ S' ⊂ S ∧ ∀ z ∈ S, z ∈ S' ∨ f j z = 0 := by
  have := isCompact_iff_compactSpace.1 k
  replace closed := closed.preimage (continuous_subtype_val (p := (· ∈ S)))
  let Y : Option J → Set S := Option.elim' ((↑) ⁻¹' B) fun j => {z | f j z = 0}
  obtain ⟨z, m, out⟩ := (dense_iUnion_interior_of_closed (f := Y) (Option.rec closed fun j => isClosed_eq ((c j).comp continuous_subtype_val) continuous_const)
    (Set.iUnion_eq_univ_iff.2 fun z => Option.exists.2 (cover z z.2))).exists_mem_open closed.isOpen_compl (let ⟨z, m, h⟩ := Set.not_subset.1 out; ⟨⟨z, m⟩, h⟩)
  obtain ⟨_ | j, m⟩ := Set.mem_iUnion.1 m
  · exact (out (interior_subset m)).elim
  exact ⟨j, (↑) '' (interior (Y j))ᶜ, isOpen_interior.isClosed_compl.isCompact.image continuous_subtype_val,
    ⟨Subtype.coe_image_subset _ _, fun h => Subtype.val_injective.mem_set_image.1 (h z.2) m⟩,
    fun z m => (em' (⟨z, m⟩ ∈ interior (Y j))).imp (⟨_, ·, rfl⟩) fun i => interior_subset (s := Y j) i⟩

theorem exists_peaks (dom : Dominant χ₀) (M : Finset (ι → ℤ)) :
    ∃ Λ ≤ contracting C, (∀ μ ∈ Λ, ∀ β ∈ M, β ⬝ᵥ μ = 0 → β = 0) ∧ ∀ S, Avoids C χ₀ S → Peaks C χ₀ Λ S := by
  obtain ⟨a, pos, normal⟩ := exists_normal (C := C) dom
  obtain ⟨Λ, fol, h⟩ := exists_cone pos M
  have le : Λ ≤ contracting C := fun μ m => (h μ m).1
  refine ⟨Λ, le, fun μ m => (h μ m).2, fun S₀ ⟨k, D, count, thin⟩ => by_contra fun bad => ?_⟩
  obtain ⟨S, sub, ⟨k, bad⟩, min⟩ := zorn_superset_nonempty {S | IsCompact S ∧ ¬Peaks C χ₀ Λ S} (fun c sub chain ⟨S, m⟩ => ⟨⋂₀ c,
    ⟨(sub m).1.of_isClosed_subset (isClosed_sInter fun _ m => (sub m).1.isClosed) (Set.sInter_subset_of_mem m), fun ⟨P, p, one, lt⟩ => by
      have : Nonempty c := ⟨S, m⟩
      obtain ⟨S, h⟩ := exists_subset_nhds_of_isCompact (V := fun S : c => S.1) (U := {z | ‖evalAt z P‖ < 1})
        (fun S T => (chain.total S.2 T.2).elim (⟨S, subset_rfl, ·⟩) (⟨T, ·, subset_rfl⟩)) (fun S => (sub S.2).1)
        ((isOpen_lt (by fun_prop) continuous_const).mem_nhdsSet.2 fun z m => lt z (by simpa using m))
      exact (sub S.2).2 ⟨P, p, one, h⟩⟩, fun _ => Set.sInter_subset_of_mem⟩) S₀ ⟨k, bad⟩
  set r := form C (exponent χ₀) (exponent χ₀)
  let B := {χ | form C (exponent χ) (exponent χ) ≤ r}
  have ball : IsCompact B := by
    refine (isCompact_univ_pi fun _ => ((isCompact_Icc (a := -√r) (b := √r)).reProdIm (isCompact_Icc (a := -Real.pi) (b := Real.pi))).image
      (f := fun z => Units.mk0 _ (Complex.exp_ne_zero z)) (Units.isEmbedding_val₀.continuous_iff.2 Complex.continuous_exp)).of_isClosed_subset
      (isClosed_le (by simp only [form_apply, pair_apply]; fun_prop) continuous_const) fun χ m i _ => ⟨Complex.log (χ i), ⟨?_, ?_⟩, by simp [Complex.exp_log]⟩
    · simpa [Complex.log_re, exponent] using abs_le.1 (Real.abs_le_sqrt ((sq_le_form _ i).trans m))
    · exact ⟨(Complex.neg_pi_lt_log_im _).le, Complex.log_im_le_pi _⟩
  obtain ⟨P, p, one, lt⟩ := peaks_ball le fol (ball.inter_right (k.isClosed.preimage (continuous_point (C := C)))) (χ₀ := χ₀) (fun m => by
    obtain ⟨μ, fol⟩ := fol
    have a := le (fol 0 le_rfl 0 (by simp))
    obtain e | ⟨χ, ne, -, e⟩ := thin _ (sub m.2) <;> have f := congrFun e (μ + 0) <;> simp only [point, a, ite_true] at f
    · simp at f
    refine ne (funext fun i => Units.ext ?_)
    have b : μ + Pi.single i 1 ∈ contracting C := le (fol 0 le_rfl (Pi.single i 1) fun _ => by simp [Pi.single_apply]; split <;> simp)
    rw [add_zero] at f
    have := (ite_eq_left b).symm.trans ((congrFun e.symm (μ + Pi.single i 1)).trans (ite_eq_left b))
    simpa [char_add, f] using this) fun χ m => normal _ m.1
  obtain ⟨Z, count, Z1, cover⟩ : ∃ Z : Set (Laurent ι), Z.Countable ∧ (∀ Q ∈ Z, Q ∈ polys Λ ∧ evalAt (point C χ₀) Q ≠ 0) ∧
      ∀ z ∈ S, z ∈ insert 0 (point C '' B) ∨ ∃ Q ∈ Z, evalAt z Q = 0 := by
    have := count.to_subtype
    let f (x : (ι → ℤ) × (ι → ℤ) × D) : Laurent ι := mono x.1 - x.2.2.1 • mono x.2.1
    refine ⟨{Q ∈ Set.range f | Q ∈ polys Λ ∧ evalAt (point C χ₀) Q ≠ 0}, (Set.countable_range f).mono (Set.sep_subset _ _), ?_, fun z m => ?_⟩
    · exact fun Q m => (Set.mem_sep_iff.1 m).2
    obtain rfl | ⟨χ, -, thin, rfl⟩ := thin z (sub m)
    · simp
    by_cases! e : ∀ μ, (char μ χ).1 ∈ D → char μ χ = char μ χ₀
    · exact .inl (.inr ⟨χ, thin.form_le e, rfl⟩)
    obtain ⟨ν, mem, ne⟩ := e
    obtain ⟨μ, p, q⟩ := fol.exists_add ν
    refine .inr ⟨mono (μ + ν) - (char ν χ).1 • mono μ, ⟨⟨(μ + ν, μ, ⟨_, mem⟩), rfl⟩, sub_mem (mono_mem q) (Submodule.smul_mem _ _ (mono_mem p)), ?_⟩, ?_⟩ <;>
      simp [point, le p, le q, char_add, mul_comm (char μ _).1, sub_eq_zero, Units.val_inj, ne.symm]
  have := count.to_subtype
  obtain ⟨Q, S', k', lt', zero⟩ := exists_smaller k ((ball.image (continuous_point (C := C))).insert 0).isClosed (f := fun (Q : Z) z => evalAt z Q.1)
    (fun _ => continuous_evalAt _) (by simpa only [Subtype.exists, exists_prop] using cover) fun sub => bad ⟨P, p, one, fun z m => by
      obtain rfl | ⟨χ, b, rfl⟩ := sub m
      exacts [by simp, lt _ ⟨χ, ⟨b, m⟩, rfl⟩]⟩
  obtain ⟨P, p, one, lt⟩ : Peaks C χ₀ Λ S' := by_contra fun no => lt'.2 (@min S' (And.intro k' no) lt'.1)
  have q := Submodule.smul_mem _ (evalAt (point C χ₀) Q.1)⁻¹ (Z1 Q Q.2).1
  obtain ⟨N, h⟩ := (dini k (continuous_evalAt P) (continuous_evalAt ((evalAt (point C χ₀) Q.1)⁻¹ • Q.1)) fun z m => (zero z m).imp (lt z) (by simp +contextual)).exists
  refine bad ⟨_, pow_mul_mem p q N, by rw [(multiplies_point le _).pow_mul p q]; simp [one, (Z1 Q Q.2).2], fun z m => ?_⟩
  obtain rfl | ⟨χ, -, -, rfl⟩ := thin z (sub m)
  exacts [by simp, (multiplies_point le χ).pow_mul p q N ▸ h _ m]

variable (C χ₀) in
def peaks : Filter (Laurent ι) where
  sets := {s | ∃ S, Avoids C χ₀ S ∧ ∀ P ∈ polys (contracting C), ∃ p ≠ 0, ∀ r : Polynomial ℂ, p ∣ r * X * (1 - r * X) →
    evalAt (point C χ₀) (aeval P r * P) = 1 → (∀ z ∈ S, ‖evalAt z (aeval P r * P)‖ < 1) → aeval P r * P ∈ s}
  univ_sets := ⟨∅, ⟨isCompact_empty, ∅, by simp⟩, fun _ _ => ⟨1, by simp⟩⟩
  sets_of_superset := fun ⟨S, a, h⟩ le => ⟨S, a, fun P m => (h P m).imp fun _ h => ⟨h.1, fun r a b c => le (h.2 r a b c)⟩⟩
  inter_sets := by
    rintro _ _ ⟨S, ⟨k, D, c, t⟩, h⟩ ⟨S', ⟨k', D', c', t'⟩, h'⟩
    refine ⟨S ∪ S', ⟨k.union k', D ∪ D', c.union c', ?_⟩, fun P m => ?_⟩
    · rintro z (m | m)
      exacts [(t z m).imp_right fun ⟨χ, a, b, c⟩ => ⟨χ, a, Thin.mono b le_sup_left, c⟩, (t' z m).imp_right fun ⟨χ, a, b, c⟩ => ⟨χ, a, Thin.mono b le_sup_right, c⟩]
    obtain ⟨⟨p, ne, h⟩, p', ne', h'⟩ := And.intro (h P m) (h' P m)
    exact ⟨_, mul_ne_zero ne ne', fun r d one lt =>
      ⟨h r (dvd_of_mul_right_dvd d) one fun z m => lt z (.inl m), h' r (dvd_of_mul_left_dvd d) one fun z m => lt z (.inr m)⟩⟩

theorem frequently_peaks (dom : Dominant χ₀) (M : Finset (ι → ℤ)) :
    ∃ Λ ≤ contracting C, (∀ μ ∈ Λ, ∀ β ∈ M, β ⬝ᵥ μ = 0 → β = 0) ∧ ∃ᶠ P in peaks C χ₀, P ∈ polys Λ := by
  obtain ⟨Λ, le, generic, peak⟩ := exists_peaks (C := C) dom M
  refine ⟨Λ, le, generic, fun ⟨S, a, h⟩ => ?_⟩
  obtain ⟨P, m, one, lt⟩ := peak S a
  obtain ⟨p, ne, h⟩ := h P (polys_mono le m)
  obtain ⟨q, e, ne⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd ne 1
  generalize p.rootMultiplicity 1 = d at e
  replace ne : q.eval 1 ≠ 0 := mt Polynomial.dvd_iff_isRoot.2 ne
  obtain ⟨δ, pos, small⟩ := Metric.continuousAt_iff.1 (show ContinuousAt (fun u : ℂ => 1 - (1 - u) ^ (d + 1)) 0 by fun_prop) 1 one_pos
  obtain ⟨N, lt⟩ := (dini a.1 (g := fun z => evalAt z P * q.eval (evalAt z P) * (q.eval 1)⁻¹ / δ) (continuous_evalAt P) (by fun_prop) fun z m => .inl (lt z m)).exists
  let s := X ^ N * (X * q * .C (q.eval 1)⁻¹)
  have dvd : s ∣ 1 - (1 - s) ^ (d + 1) := by simpa using one_sub_dvd_one_sub_pow (1 - s) (d + 1)
  obtain ⟨r, f⟩ := exists_eq_mul_left_of_dvd (dvd_trans (((dvd_mul_right X q).mul_right _).mul_left _) dvd)
  refine h r ?_ ?_ (fun z k => ?_) (aeval_mul_mem m r)
  · rw [← f, e, sub_sub_cancel, mul_comm]
    exact mul_dvd_mul (dvd_trans (((dvd_mul_left q X).mul_right _).mul_left _) dvd)
      (pow_dvd_pow_of_dvd_of_le (Polynomial.dvd_iff_isRoot.2 (by simp [s, ne])) d.le_succ)
  · rw [(multiplies_point le _).aeval_mul m, ← f]; simp [one, s, ne]
  obtain ⟨D, -, thin⟩ := a.2
  obtain rfl | ⟨χ, -, -, rfl⟩ := thin z k
  · simp
  rw [(multiplies_point le _).aeval_mul m, ← f]
  simpa using @small (s.eval (evalAt (point C χ) P)) (by simpa [s, ← mul_div_assoc, abs_of_pos pos, div_lt_one pos] using lt _ k)

end ArthurParameters.Change
