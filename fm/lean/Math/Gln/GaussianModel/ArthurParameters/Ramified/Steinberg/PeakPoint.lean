import Gln.GaussianModel.ArthurParameters.BaseChange.FiniteRankProjection

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Change.Steinberg
open NumberField Matrix MeasureTheory Filter Topology Chevalley Module
open Polynomial (aeval X)
open GaussianFoundations.Ideles (Place)
open scoped InnerProductSpace ComplexOrder
variable {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} {E H : Type} [Field E] [NumberField E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {χ χ₀ : ι → ℂˣ}

theorem exists_runge {Y : Set ℂ} (k : IsCompact Y) (c : Y.Countable) {a} (out : a ∉ Y) {ε : ℝ} (pos : 0 < ε) :
    ∃ r : Polynomial ℂ, r.eval a = 1 ∧ ∀ y ∈ Y, ‖r.eval y‖ < ε := by
  have := isCompact_iff_compactSpace.1 k
  let x : C(Y, ℂ) := ⟨(↑), continuous_subtype_val⟩
  have e : spectrum ℂ x = Y := x.spectrum_eq_range.trans Subtype.range_coe
  have := Algebra.elemental.isClosed ℂ x
  rw [← e, ← Subalgebra.spectrum_eq_of_isPreconnected_compl (Algebra.elemental ℂ x) ⟨x, Algebra.elemental.self_mem ℂ x⟩
    (by rw [e]; exact (c.isConnected_compl_of_one_lt_rank (by simp)).2)] at out
  obtain ⟨⟨y, m⟩, inv⟩ := (spectrum.notMem_iff.1 out).exists_right_inv
  replace inv : (algebraMap ℂ _ a - x) * y = 1 := congr($(inv).1)
  obtain ⟨z, lt, mem⟩ := mem_closure_iff.1 m {z | ‖1 - (algebraMap ℂ _ a - x) * z‖ < ε} (isOpen_lt (by fun_prop) continuous_const) (by simpa [inv])
  obtain ⟨r, rfl⟩ := (Algebra.adjoin_singleton_eq_range_aeval ℂ x).le mem
  refine ⟨1 - (.C a - X) * r, by simp, fun t h => lt_of_le_of_lt (.trans (le_of_eq ?_) (ContinuousMap.norm_coe_le_norm _ ⟨t, h⟩)) lt⟩
  simp [x]

variable (C χ₀) in
def Misses (S : Set ((ι → ℤ) → ℂ)) : Prop := IsCompact S ∧ ∃ D : Set (ι → ℂˣ), D.Countable ∧ ∀ z ∈ S, z = 0 ∨ ∃ χ ≠ χ₀, χ ∈ D ∧ z = point C χ

variable (χ₀) in
theorem exists_peakingPolynomialFilter (M : Finset (ι → ℤ)) : ∃ Λ ≤ contracting C, (∀ μ ∈ Λ, ∀ β ∈ M, β ⬝ᵥ μ = 0 → β = 0) ∧ ∀ S, Misses C χ₀ S → Peaks C χ₀ Λ S := by
  obtain ⟨Λ, fol, h⟩ := exists_cone (C := C) (a := 0) (by simp [pair_apply]) M
  have le : Λ ≤ contracting C := fun μ m => (h μ m).1
  refine ⟨Λ, le, fun μ m => (h μ m).2, fun S ⟨k, D, c, sub⟩ => ?_⟩
  obtain ⟨μ, mem, add⟩ : ∃ μ : Option ι → ι → ℤ, (∀ j, μ j ∈ Λ) ∧ ∀ i : ι, μ i = μ none + Pi.single i 1 := fol.elim fun μ h =>
    ⟨fun j => μ + j.elim 0 (Pi.single · 1), fun j => h 0 le_rfl _ fun i => by cases j <;> simp [Pi.single_apply, apply_ite (|·| ≤ (1 : ℝ))], by simp⟩
  have count : (insert 0 S).Countable := .insert _ (((c.image (point C)).insert 0).mono fun z m => (sub z m).imp_right fun ⟨χ, _, m, e⟩ => ⟨χ, m, e.symm⟩)
  let Q := Fintype.linearCombination ℂ fun j => mono (μ j)
  have (z) (m : z ∈ insert 0 S) : ∀ᵐ c : Option ι → ℂ, evalAt z (Q c) ≠ evalAt (point C χ₀) (Q c) := by
    refine compl_mem_ae_iff.2 (Measure.addHaar_submodule _ (((evalAt z ∘ₗ Q).eqLocus (evalAt (point C χ₀) ∘ₗ Q)).restrictScalars ℝ) fun e => ?_)
    have e (j) : z (μ j) = char (μ j) χ₀ := by simpa [Q, point, le (mem j)] using e.ge (Submodule.mem_top (x := Pi.single j 1))
    obtain rfl | ⟨χ, ne, -, rfl⟩ := m.elim .inl (sub z)
    · exact Units.ne_zero _ (e none).symm
    simp only [point, le (mem _), ↓reduceIte, Units.val_inj] at e
    exact ne (funext fun i => by simpa [add, char_add, e none] using e i)
  obtain ⟨c, ne⟩ := ((ae_ball_iff count).2 this).exists
  have m : Q c ∈ polys Λ := Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (mono_mem (mem j))
  generalize Q c = P at ne m
  have a0 : evalAt (point C χ₀) P ≠ 0 := by simpa using (ne 0 (.inl rfl)).symm
  have cY := (k.insert 0).image (continuous_evalAt P)
  obtain ⟨b, pos, bound⟩ := cY.isBounded.exists_pos_norm_le
  obtain ⟨r, one, small⟩ := exists_runge cY (count.image _) (fun ⟨z, m, e⟩ => ne z m e) (div_pos (norm_pos_iff.2 a0) pos)
  refine ⟨_, aeval_mul_mem m (r * .C (evalAt (point C χ₀) P)⁻¹), by rw [(multiplies_point le _).aeval_mul m]; simp [one, a0], fun z h => ?_⟩
  obtain rfl | ⟨χ, -, -, rfl⟩ := sub z h
  · simp
  rw [(multiplies_point le _).aeval_mul m]
  simp only [Polynomial.coe_aeval_eq_eval, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, norm_mul, norm_inv]
  grw [bound _ ⟨_, .inr h, rfl⟩]
  rw [mul_right_comm, mul_inv_lt_iff₀ (norm_pos_iff.2 a0), one_mul, ← lt_div_iff₀ pos]
  exact small _ ⟨_, .inr h, rfl⟩

variable (C χ₀) in
def peakingPolynomialFilter : Filter (Laurent ι) where
  sets := {s | ∃ S, Misses C χ₀ S ∧ ∀ P ∈ polys (contracting C), ∃ p ≠ 0, ∀ r : Polynomial ℂ, p ∣ r * X * (1 - r * X) →
    evalAt (point C χ₀) (aeval P r * P) = 1 → (∀ z ∈ S, ‖evalAt z (aeval P r * P)‖ < 1) → aeval P r * P ∈ s}
  univ_sets := ⟨∅, ⟨isCompact_empty, ∅, by simp⟩, fun _ _ => ⟨1, by simp⟩⟩
  sets_of_superset := fun ⟨S, a, h⟩ le => ⟨S, a, fun P m => (h P m).imp fun _ h => ⟨h.1, fun r a b c => le (h.2 r a b c)⟩⟩
  inter_sets := by
    rintro _ _ ⟨S, ⟨k, D, c, t⟩, h⟩ ⟨S', ⟨k', D', c', t'⟩, h'⟩
    refine ⟨S ∪ S', ⟨k.union k', D ∪ D', c.union c', ?_⟩, fun P m => ?_⟩
    · rintro z (m | m)
      exacts [(t z m).imp_right fun ⟨χ, a, b, c⟩ => ⟨χ, a, .inl b, c⟩, (t' z m).imp_right fun ⟨χ, a, b, c⟩ => ⟨χ, a, .inr b, c⟩]
    obtain ⟨⟨p, ne, h⟩, p', ne', h'⟩ := And.intro (h P m) (h' P m)
    exact ⟨_, mul_ne_zero ne ne', fun r d one lt =>
      ⟨h r (dvd_of_mul_right_dvd d) one fun z m => lt z (.inl m), h' r (dvd_of_mul_left_dvd d) one fun z m => lt z (.inr m)⟩⟩

variable (χ₀) in
theorem frequently_peakingPolynomialFilter (M : Finset (ι → ℤ)) :
    ∃ Λ ≤ contracting C, (∀ μ ∈ Λ, ∀ β ∈ M, β ⬝ᵥ μ = 0 → β = 0) ∧ ∃ᶠ P in peakingPolynomialFilter C χ₀, P ∈ polys Λ := by
  obtain ⟨Λ, le, generic, peak⟩ := exists_peakingPolynomialFilter (C := C) χ₀ M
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

variable {v : Place E} {ℓ : Tame v} {π : G.points (v.adicCompletion E) →* H ≃ₗᵢ[ℂ] H} {ψ : H →L[ℂ] H}

set_option maxHeartbeats 800000 in
open Classical in
theorem converges (h : Isolated G ℓ π χ ψ) (count : {χ | ∃ φ, IsEigen G ℓ π χ φ ∧ Acts φ ψ 1}.Countable) :
    ∀ᶠ P in peakingPolynomialFilter C χ, ∀ᶠ k : ℕ in atTop, ∃ R, Converges G ℓ π χ ψ (ψ ^ k * evalAt (shift G ℓ π) P) R := by
  have := h.finite
  set V := core G ℓ π χ ψ
  let Q := V.starProjection
  have idem : IsIdempotentElem Q := V.isIdempotentElem_starProjection
  have fix : ψ * Q = Q := ContinuousLinearMap.ext fun x => h.fix (V.starProjection_apply_mem x)
  have ψQ : Commute ψ Q := fix.trans (by simpa [h.positive.isSelfAdjoint.star_eq, Q, (isSelfAdjoint_starProjection V).star_eq] using congrArg star fix.symm)
  have ψU (μ) : Commute ψ (shift G ℓ π μ) := (h.commute _).smul_right _
  have QU (μ) : Commute Q (shift G ℓ π μ) := (commute_starProjection (fun g _ => coset_mem_core g) _).smul_right _
  let T := Sum.elim (fun μ => if Contracts C μ then shift G ℓ π μ else 0) (cond · ψ Q)
  have TU (j μ) (p : Contracts C μ) : Commute (T j) (shift G ℓ π μ) := by
    obtain ν | _ | _ := j
    · by_cases q : Contracts C ν <;> simp [T, q, commute_iff_eq, ← shift_add, p, add_comm]
    exacts [QU μ, ψU μ]
  have comm (i j) : Commute (T i) (T j) := by
    have this (i μ) : Commute (T i) (T (.inl μ)) := by by_cases p : Contracts C μ; exacts [by simpa [T, p] using TU i μ p, by simp [T, p]]
    obtain μ | _ | _ := i <;> obtain ν | _ | _ := j
    exacts [this _ _, (this _ _).symm, (this _ _).symm, this _ _, .refl _, ψQ.symm, this _ _, ψQ, .refl _]
  have acts {φ} {z : _ → ℂ} (a : ∀ j, Acts φ (T j) (z j)) (μ) (p : Contracts C μ) : Acts φ (shift G ℓ π μ) ((z ∘ .inl) μ) := by simpa [T, p] using a (.inl μ)
  refine ⟨(· ∘ .inl) '' (joint T ∩ {z | (z (.inr true), z (.inr false)) = (1, 0)}),
    ⟨((isCompact_joint T).inter_right (isClosed_eq (by fun_prop) continuous_const)).image (by fun_prop), _, count, ?_⟩, fun P m => ?_⟩
  · rintro _ ⟨z, ⟨m, e⟩, rfl⟩
    obtain ⟨φ, one, a⟩ := mem_joint.1 m
    obtain ⟨e, f⟩ := Prod.mk.inj e
    have off (μ) (p : ¬Contracts C μ) : z (.inl μ) = 0 := (a (.inl μ)).unique (by simp [T, p, Acts.zero]) one
    refine (exists_character (z := z ∘ .inl) fun μ p ν q => (acts a _ ((contracting C).add_mem p q)).unique
      (shift_add G ℓ π p q ▸ (acts a μ p).mul (acts a ν q)) one).imp (fun h => funext fun μ => Classical.byCases (h μ) (off μ)) fun ⟨χ', eq⟩ => ?_
    have eigen : IsEigen G ℓ π χ' φ := ⟨one, fun μ p => eq μ p ▸ acts a μ p⟩
    have b : Acts φ ψ 1 := e ▸ a (.inr true)
    refine ⟨χ', ?_, ⟨φ, eigen, b⟩, funext fun μ => (ite_eq_iff'.2 ⟨fun p => (eq μ p).symm, fun p => (off μ p).symm⟩).symm⟩
    rintro rfl
    obtain ⟨x, ne, exact⟩ := exists_exact one (h.tight φ eigen b)
    exact ne ((V.starProjection_eq_self_iff.2 (le_core ⟨(exact _ _ b).trans (one_smul ..), fun μ p => exact _ _ (eigen.2 μ p)⟩)).symm.trans
      ((exact _ _ (a (.inr false))).trans (by simp [f])))
  have stable (x) (k : x ∈ V) : evalAt (shift G ℓ π) P x ∈ V := V.starProjection_eq_self_iff.1
    (congr($(commute_evalAt m fun μ _ => QU μ) x).trans (congrArg (evalAt (shift G ℓ π) P) (V.starProjection_eq_self_iff.2 k)))
  let B := (evalAt (shift G ℓ π) P).1.restrict stable
  refine ⟨B.charpoly, B.charpoly_monic.ne_zero, fun r dvd one small => ?_⟩
  have sq (x : V) : aeval (evalAt (shift G ℓ π) P) (r * X * (1 - r * X)) x = 0 := by
    have (p : Polynomial ℂ) : aeval (evalAt (shift G ℓ π) P) p x = (aeval B p x).1 := aeval_restrict _ stable p x
    rw [this, Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero dvd B.aeval_self_charpoly]; rfl
  rw [Polynomial.aeval_mul, map_sub, map_one, ← (multiplies_shift G ℓ π).aeval_mul m] at sq
  have mem := aeval_mul_mem m r
  generalize aeval P r * P = P' at mem sq one small
  have TA (j) := commute_evalAt mem (TU j)
  have eigen (x) (k : x ∈ eigenvectors G ℓ π χ ψ) : evalAt (shift G ℓ π) P' x = x := by
    simpa [Acts, one, sub_eq_zero] using Acts.evalAt (φ := fun _ => x) (U := shift G ℓ π) (z := point C χ) (fun μ (p : μ ∈ contracting C) => by
      simp [Acts, point, p, k.2 μ p]) mem
  set A := evalAt (shift G ℓ π) P'
  filter_upwards [dini (isCompact_joint T) (f := (· (.inr true))) (g := fun z => evalAt (z ∘ .inl) P' * (1 - z (.inr false))) (by fun_prop)
    (((continuous_evalAt P').comp (by fun_prop)).mul (by fun_prop)) fun z m => by
      obtain ⟨φ, one, a⟩ := mem_joint.1 m
      have p : 0 ≤ z (.inr true) := ge_of_tendsto' ((a (.inr true)).inner one) fun _ => h.positive.inner_nonneg_right _
      have le := (Approx.norm_le (m {.inr true}) (Finset.mem_singleton_self _)).trans h.norm
      refine le.lt_or_eq.imp_right fun e => (IsIdempotentElem.iff_eq_zero_or_one.1 (((a (.inr false)).mul (a (.inr false))).unique
        (idem.symm ▸ a (.inr false) : Acts φ (Q * Q) _) one)).imp (fun f => ⟨le, ?_⟩) (by simp +contextual)
      simpa [f] using small _ ⟨z, ⟨m, Prod.ext (by simpa [e] using Complex.eq_coe_norm_of_nonneg p) f⟩, rfl⟩] with k lt
  have QA : Commute Q A := TA (.inr false)
  have sq : IsIdempotentElem (A * Q) := by
    rw [IsIdempotentElem, QA.mul_mul_mul_comm, idem.eq]
    exact ContinuousLinearMap.ext fun x => .symm (by simpa [sub_eq_zero] using sq ⟨Q x, V.starProjection_apply_mem x⟩)
  refine ⟨A * Q, sq, fun x => QA.eq ▸ V.starProjection_apply_mem _, fun x k => (congrArg A (V.starProjection_eq_self_iff.2 (le_core k))).trans (eigen x k),
    fun x k => (congrArg A (V.starProjection_apply_eq_zero_iff.2 k)).trans A.map_zero, fun d => ?_⟩
  refine ((decay_of_joint comm (A := ψ ^ k * A * (1 - Q)) (fun j => (((comm (.inr true) j).pow_left k).mul_left (TA j).symm).mul_left
    ((Commute.one_left _).sub_left (comm (.inr false) j))) (fun φ z one a => ⟨_, (((a (.inr true)).pow k).mul (.evalAt (acts a) mem)).mul (Acts.one.sub (a (.inr false))),
      by rw [mul_assoc]; exact lt z (mem_joint.2 ⟨φ, one, a⟩)⟩) d).comp (tendsto_add_atTop_nat 1)).congr fun m => ?_
  have c := (ψQ.pow_left k).mul_left QA.symm
  have : ψ ^ k * Q = Q := by clear lt c; induction k <;> simp only [pow_zero, one_mul, pow_succ, mul_assoc, *]
  rw [Function.comp, ((Commute.one_right _).sub_right c).mul_pow, idem.one_sub.pow_succ_eq, mul_one_sub, ← idem.pow_succ_eq m, ← c.mul_pow, idem.pow_succ_eq,
    QA.symm.right_comm, this, QA.eq, sq.pow_succ_eq, Nat.cast_succ]

end ArthurParameters.Change.Steinberg
