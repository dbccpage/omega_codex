import Gln.AnabelianGeometry.TeichmullerForms.Theta.HankelRank.Moments

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta
open MeasureTheory Filter Topology Nil

variable {p : ℕ} [Fact p.Prime] {U V ι : Type} [NormedAddCommGroup U] [NormedSpace ℚ_[p] U]
  [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [FiniteDimensional ℚ_[p] V] {f g : U → Qbar}

variable (p) in
theorem isFraction_const (c : Qbar) : IsFraction p fun _ : U => c := (isMoment_const p c).isFraction

namespace IsFraction

theorem neg (hf : IsFraction p f) : IsFraction p fun y => -f y := by
  simpa using (isFraction_const p (-1)).mul hf

theorem sub (hf : IsFraction p f) (hg : IsFraction p g) : IsFraction p fun y => f y - g y := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem div (hf : IsFraction p f) (hg : IsFraction p g) : IsFraction p fun y => f y / g y := by
  simpa only [div_eq_mul_inv] using hf.mul hg.inv

theorem sum {s : Finset ι} {f : ι → U → Qbar} (hf : ∀ i ∈ s, IsFraction p (f i)) :
    IsFraction p fun y => ∑ i ∈ s, f i y :=
  Finset.sum_fn s f ▸ Finset.sum_induction f (IsFraction p) (fun _ _ => add) (isFraction_const p 0) hf

theorem prod {s : Finset ι} {f : ι → U → Qbar} (hf : ∀ i ∈ s, IsFraction p (f i)) :
    IsFraction p fun y => ∏ i ∈ s, f i y :=
  Finset.prod_fn s f ▸ Finset.prod_induction f (IsFraction p) (fun _ _ => mul) (isFraction_const p 1) hf

theorem eval {f : ι → U → Qbar} (hf : ∀ i, IsFraction p (f i)) (P : MvPolynomial ι Qbar) :
    IsFraction p fun y => P.eval (f · y) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using isFraction_const p a
  | add P Q hP hQ => simpa using hP.add hQ
  | mul_X P i hP => simpa using hP.mul (hf i)

theorem det [Fintype ι] [DecidableEq ι] {A : U → Matrix ι ι Qbar}
    (hA : ∀ i j, IsFraction p (A · i j)) : IsFraction p fun y => (A y).det := by
  simp only [Matrix.det_apply']
  exact sum fun _ _ => (isFraction_const p _).mul (prod fun _ _ => hA _ _)

theorem comp (hf : IsFraction p f) (φ : V →ₗ[ℚ_[p]] U) : IsFraction p fun y => f (φ y) := by
  induction hf with
  | of_isMoment h => exact (h.comp φ).isFraction
  | add _ _ h h' => exact h.add h'
  | mul _ _ h h' => exact h.mul h'
  | inv _ h => exact h.inv

theorem translate (hf : IsFraction p f) (a : U) : IsFraction p fun y => f (y + a) := by
  induction hf with
  | of_isMoment h => exact (h.translate a).isFraction
  | add _ _ h h' => exact h.add h'
  | mul _ _ h h' => exact h.mul h'
  | inv _ h => exact h.inv

theorem periodic (hf : IsFraction p f) : ∀ᶠ a in 𝓝 0, Function.Periodic f a := by
  induction hf with
  | of_isMoment h => exact h.periodic
  | add _ _ h h' => exact (h.and h').mono fun _ h => h.1.add h.2
  | mul _ _ h h' => exact (h.and h').mono fun _ h => h.1.mul h.2
  | inv _ h => exact h.mono fun _ h => h.comp Inv.inv

theorem exists_height_le (hf : IsFraction p f) : ∃ H, ∀ y, height (f y) ≤ H := by
  induction hf with
  | of_isMoment h => exact h.height.exists_height_le
  | add _ _ h h' =>
    exact ⟨_, fun y => (height_add_le _ _).trans
      (add_le_add_three (h.choose_spec y) (h'.choose_spec y) le_rfl)⟩
  | mul _ _ h h' =>
    exact ⟨_, fun y => (height_mul_le _ _).trans (add_le_add (h.choose_spec y) (h'.choose_spec y))⟩
  | inv _ h => simpa only [height_inv]

variable [FiniteDimensional ℚ_[p] U]

omit [FiniteDimensional ℚ_[p] V] in
theorem slice {f : U × V → Qbar} (hf : IsFraction p f) (y : V) : IsFraction p fun x => f (x, y) := by
  simpa using (hf.translate (0, y)).comp (.inl ℚ_[p] U V)

theorem exists_eq_div (hf : IsFraction p f) : ∃ P Q : U → Qbar, IsMoment p P ∧ IsMoment p Q ∧
    ∀ᶠ y in conull U, Q y ≠ 0 ∧ f y = P y / Q y := by
  induction hf with
  | of_isMoment h => exact ⟨_, _, h, isMoment_const p 1, by simp⟩
  | add _ _ h h' =>
    obtain ⟨⟨P, Q, hP, hQ, h⟩, P', Q', hP', hQ', h'⟩ := And.intro h h'
    refine ⟨_, _, (hP.mul hQ').add (hQ.mul hP'), hQ.mul hQ', ?_⟩
    filter_upwards [h, h'] with y h h'
    exact ⟨mul_ne_zero h.1 h'.1, by rw [h.2, h'.2, div_add_div _ _ h.1 h'.1]⟩
  | mul _ _ h h' =>
    obtain ⟨⟨P, Q, hP, hQ, h⟩, P', Q', hP', hQ', h'⟩ := And.intro h h'
    refine ⟨_, _, hP.mul hP', hQ.mul hQ', ?_⟩
    filter_upwards [h, h'] with y h h'
    exact ⟨mul_ne_zero h.1 h'.1, by rw [h.2, h'.2, div_mul_div_comm]⟩
  | inv _ h =>
    obtain ⟨P, Q, hP, hQ, h⟩ := h
    obtain h0 | h0 := hP.eq_zero_or_ne_zero
    · exact ⟨P, Q, hP, hQ, (h.and h0).mono fun y h => by simp [h]⟩
    · exact ⟨Q, P, hQ, hP, (h.and h0).mono fun y h => by simp [h]⟩

theorem eq_zero_or_ne_zero (hf : IsFraction p f) :
    (∀ᶠ y in conull U, f y = 0) ∨ ∀ᶠ y in conull U, f y ≠ 0 := by
  obtain ⟨P, Q, hP, -, h⟩ := hf.exists_eq_div
  apply hP.eq_zero_or_ne_zero.imp <;> exact fun h0 => (h.and h0).mono fun y h => by simp [h]

theorem eventually_eq_zero (hf : IsFraction p f) (h : ∃ᶠ y in conull U, f y = 0) :
    ∀ᶠ y in conull U, f y = 0 := hf.eq_zero_or_ne_zero.resolve_right h

theorem eventually_ne_zero (hf : IsFraction p f) (h : ∃ᶠ y in conull U, f y ≠ 0) :
    ∀ᶠ y in conull U, f y ≠ 0 := hf.eq_zero_or_ne_zero.resolve_left (not_eventually.2 h)

theorem eventually_eq (hf : IsFraction p f) (hg : IsFraction p g) (h : ∃ᶠ y in conull U, f y = g y) :
    ∀ᶠ y in conull U, f y = g y := by
  simpa only [sub_eq_zero] using (hf.sub hg).eventually_eq_zero (by simpa only [sub_eq_zero])

theorem eventually_prod_iff {f : U × V → Qbar} (hf : IsFraction p f) :
    (∀ᶠ z in conull (U × V), f z = 0) ↔ ∀ᶠ y in conull V, ∀ᶠ x in conull U, f (x, y) = 0 := by
  refine ⟨fun h => (eventually_frequently_of_prod h).mono fun y => (hf.slice y).eventually_eq_zero,
    fun h => hf.eventually_eq_zero fun h' => ?_⟩
  obtain ⟨y, h, h'⟩ := (h.and (eventually_frequently_of_prod h')).exists
  exact not_eventually.2 h' h

theorem eventually_lt_measure (hf : IsFraction p f) {P : Embedding → Qbar → Prop}
    (hP : ∀ a, MeasurableSet {σ | P σ a}) {t : ℝ}
    (ht : t < volume.real {σ | ∀ᶠ y in conull U, P σ (f y)}) :
    ∀ᶠ y in conull U, t < volume.real {σ | P σ (f y)} :=
  have := FiniteDimensional.proper ℚ_[p] U
  eventually_conull_lt_measure (P := fun y σ => P σ (f y)) (fun _ => hP _)
    (hf.periodic.mono fun _ h => h.comp fun a σ => P σ a) ht

theorem ae_boundedInDensity (hf : IsFraction p f) :
    ∀ᵐ σ : Embedding, BoundedInDensity fun y => σ (f y) := by
  classical
  obtain ⟨P, Q, hP, hQ, h⟩ := hf.exists_eq_div
  obtain ⟨h0, h⟩ := eventually_and.1 h
  filter_upwards [hP.ae_isAlmostNil, hQ.ae_meanLE h0] with σ ⟨⟨C, hC⟩, _⟩ hσ δ hδ
  obtain ⟨ε, hε, hσ⟩ := hσ _ (half_pos hδ)
  refine ⟨C / ε, show MeanLE (fun y => if ‖σ (f y)‖ ≤ C / ε then 0 else 1) δ from ?_⟩
  refine add_halves δ ▸ (hσ.add (eventually_iff_meanLE.1 h _ (half_pos hδ))).mono fun y => ?_
  have (h : ε ≤ ‖σ (Q y)‖) (e : f y = P y / Q y) : ‖σ (f y)‖ ≤ C / ε := by
    rw [e, map_div₀, norm_div]
    exact div_le_div₀ ((norm_nonneg _).trans (hC y)) (hC y) hε h
  split_ifs <;> first | (norm_num; done) | tauto

theorem ae_limit_ne_zero (hf : IsFraction p f) (h0 : ∃ᶠ y in conull U, f y ≠ 0) :
    ∀ᵐ σ : Embedding, ∀ G, HasLimit σ f G → ∀ᶠ y in conull U, G y ≠ 0 := by
  filter_upwards [hf.inv.ae_boundedInDensity] with σ hσ G hG
  filter_upwards [(hσ.tendsto_mul hG).eventually_ne zero_ne_one, hf.eventually_ne_zero h0]
    with y h1 h0 h
  simp [h, h0] at h1

theorem exists_relation_of_det [Fintype ι] [DecidableEq ι] {f : ι → U → Qbar}
    (hf : ∀ i, IsFraction p (f i))
    (h : ∃ᶠ z in conull (ι → U), (Matrix.of fun i k => f i (z k)).det = 0) :
    ∃ q : ι → Qbar, q ≠ 0 ∧ ∀ᶠ y in conull U, ∑ i, q i * f i y = 0 := by
  by_contra hq
  let M (s : Finset ι) (z : ι → U) : Matrix ι ι Qbar :=
    .of fun i k => if k ∈ s then (1 : Matrix ι ι Qbar) i k else f i (z k)
  suffices ∀ s, ∀ᶠ z in conull (ι → U), (M s z).det = 0 by
    obtain ⟨z, hz⟩ := (this .univ).exists
    simp [show M .univ z = 1 by ext; simp [M]] at hz
  intro s
  induction s using Finset.induction with
  | empty =>
    simpa [M] using (det (A := fun z : ι → U => .of fun i k => f i (z k))
      fun i k => (hf i).comp (LinearMap.proj k : (ι → U) →ₗ[ℚ_[p]] U)).eventually_eq_zero h
  | insert k s hk ih =>
    filter_upwards [eventually_frequently_of_prod ((tendsto_update_conull k).eventually ih)] with z hz
    let A := M (insert k s) z
    have e (y : U) : (M s (Function.update z k y)).det = ∑ i, A.adjugate k i * f i y := by
      refine .trans ?_ (congrFun (A.cramer_eq_adjugate_mulVec (f · y)) k)
      refine congrArg Matrix.det (Matrix.ext fun i l => ?_)
      by_cases h : l = k <;> simp [A, M, h, hk]
    have : A.adjugate k = 0 := by_contra fun h => hq ⟨_, h,
      (sum fun i _ => (isFraction_const p _).mul (hf i)).eventually_eq_zero (by simpa only [e] using hz)⟩
    simpa [Matrix.mul_apply, this] using congr($(A.adjugate_mul.symm) k k)

theorem exists_relation_of_complex [Fintype ι] {f : ι → U → Qbar} (hf : ∀ i, IsFraction p (f i))
    (h : ∃ᵐ σ : Embedding, ∃ (c : ι → ℂ) (E : U → ℂ), c ≠ 0 ∧ Tendsto E (conull U) (𝓝 0) ∧
      ∃ᶠ y in conull U, ∑ i, c i * σ (f i y) = E y) :
    ∃ q : ι → Qbar, q ≠ 0 ∧ ∀ᶠ y in conull U, ∑ i, q i * f i y = 0 := by
  classical
  refine exists_relation_of_det hf fun hdet => ?_
  let A (z : ι → U) : Matrix ι ι Qbar := .of fun i k => f i (z k)
  have hA (i k : ι) : IsFraction p (A · i k) := (hf i).comp (LinearMap.proj k : (ι → U) →ₗ[ℚ_[p]] U)
  have hB (k l : ι) : IsFraction p fun z => (A z)⁻¹ k l := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, Matrix.adjugate_apply]
    refine (det hA).inv.mul (det fun i j => ?_)
    by_cases h : i = l <;> simp [h, hA, isFraction_const]
  obtain ⟨σ, ⟨c, E, hc, hE, h⟩, hσ⟩ := (h.and_eventually
    (eventually_all.2 fun k => eventually_all.2 fun l => (hB k l).ae_boundedInDensity)).exists
  refine hc (funext fun l => ?_)
  have := tendsto_finsetSum .univ fun k _ => (hσ k l).tendsto_mul
    (hE.comp (map_conull (Pi.evalAddMonoidHom (fun _ => U) k) (Function.surjective_eval k)).le)
  rw [Finset.sum_const_zero] at this
  refine tendsto_nhds_unique_of_frequently_eq tendsto_const_nhds this
    (((frequently_conull_pi h).and_eventually hdet).mono fun z ⟨h, hdet⟩ => ?_)
  calc c l = ∑ i, c i * σ ((A z * (A z)⁻¹) i l) := by
        simp [(A z).mul_nonsing_inv (Ne.isUnit hdet), Matrix.one_apply]
    _ = ∑ k, σ ((A z)⁻¹ k l) * E (z k) := by
        simp only [← h, Matrix.mul_apply, map_sum, map_mul, Finset.mul_sum]
        exact Finset.sum_comm.trans (by congr! 2; rw [← mul_assoc, mul_comm]; rfl)

theorem exists_eq_const (hf : IsFraction p f) (h : ∀ a, ∀ᶠ y in conull U, f (y + a) = f y) :
    ∃ c, ∀ᶠ y in conull U, f y = c := by
  have := ((hf.comp (.fst ℚ_[p] U U + .snd ℚ_[p] U U)).sub (hf.comp (.fst ℚ_[p] U U))
    ).eventually_prod_iff.2 (.of_forall fun a => by simpa [sub_eq_zero] using h a)
  obtain ⟨x, hx⟩ := (eventually_frequently_of_prod <| eventually_comp_conull this
    (.prod (.snd U U) (.fst U U - .snd U U)) fun z => ⟨(z.1 + z.2, z.1), by simp⟩).exists
  exact ⟨f x, hf.eventually_eq (isFraction_const p _) (by simpa [sub_eq_zero] using hx)⟩

end IsFraction

end MainClauses.AnabelianReciprocity.Forms.Theta
