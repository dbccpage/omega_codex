import Gln.GaussianModel.ArthurParameters.BaseChange.PeakPolynomial
import Gln.GaussianModel.ArthurParameters.BaseChange.JointSpectrum
import Gln.GaussianModel.ArthurParameters.BaseChange.KatoIdentity.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Change
open NumberField Matrix Filter Topology Chevalley Module
open Polynomial (aeval X)
open GaussianFoundations.Ideles (Place)
open scoped InnerProductSpace ComplexOrder
variable {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} (G : Chevalley C n) {E H : Type} [Field E] [NumberField E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {φ : ℕ → H}

theorem exists_character {z : (ι → ℤ) → ℂ} (h : Multiplies (contracting C) z) :
    (∀ μ, Contracts C μ → z μ = 0) ∨ ∃ χ : ι → ℂˣ, ∀ μ, Contracts C μ → z μ = char μ χ := by
  have deep {μ} (p : Contracts C μ) (ν) : ∃ k : ℕ, Contracts C ((k + 1) • μ + ν) := (eventually_all.2 fun i =>
    (eventually_ge_atTop (C.A i ⬝ᵥ ν).natAbs).mono fun k le => by
      rw [dotProduct_add, dotProduct_smul, nsmul_eq_mul]
      zify at le ⊢
      nlinarith [p i, neg_abs_le (C.A i ⬝ᵥ ν), abs_nonneg (C.A i ⬝ᵥ ν)]).exists
  have pow {μ} (p : Contracts C μ) (k : ℕ) : Contracts C ((k + 1) • μ) ∧ z ((k + 1) • μ) = z μ ^ (k + 1) := by
    induction k with
    | zero => simpa
    | succ k ih => rw [succ_nsmul, h _ ih.1 _ p, ih.2]; exact ⟨(contracting C).add_mem ih.1 p, rfl⟩
  refine or_iff_not_imp_left.2 fun no => ?_
  have ne {ν} (q : Contracts C ν) : z ν ≠ 0 := fun e => no fun μ p => by
    obtain ⟨k, c⟩ := deep p (-ν)
    exact eq_zero_of_pow_eq_zero (by simpa only [neg_add_cancel_right, (pow p k).2, e, mul_zero] using h _ c _ q)
  choose μ p q using fun ν => (deep C.A_reg_pos ν).imp' (q := fun μ => Contracts C μ ∧ Contracts C (μ + ν)) _ fun k c => ⟨(pow C.A_reg_pos k).1, c⟩
  let f (ν) := Units.mk0 _ (div_ne_zero (ne (q ν)) (ne (p ν)))
  have key {a ν} (r : Contracts C a) (s : Contracts C (a + ν)) : z (a + ν) = z a * f ν := by
    rw [Units.val_mk0, ← mul_div_assoc, eq_div_iff (ne (p ν)), ← h _ s _ (p ν), ← h _ r _ (q ν)]; ac_rfl
  refine ⟨fun i => f (Pi.single i 1), fun ν c => (mul_left_cancel₀ (ne c) ((h _ c _ c).symm.trans (key c ((contracting C).add_mem c c)))).trans
    (congrArg Units.val (char_eq ν (.mk' (fun ν => .ofMul (f ν)) fun a b => Units.ext ?_)).symm)⟩
  have r := (contracting C).add_mem (p a) (p b)
  have s := add_right_comm (μ a) a _ ▸ (contracting C).add_mem (q a) (p b)
  have t := add_add_add_comm (μ a) a _ _ ▸ (contracting C).add_mem (q a) (q b)
  refine mul_left_cancel₀ (ne r) ((key r t).symm.trans ?_)
  rw [← add_assoc] at t ⊢
  rw [key s t, key r s, mul_assoc]; rfl

theorem Acts.evalAt {U z} {s : Set (ι → ℤ)} {P} (h : ∀ μ ∈ s, Acts φ (U μ) (z μ)) (m : P ∈ polys s) : Acts φ (evalAt U P) (evalAt z P) := by
  induction m using Submodule.span_induction with
  | mem _ m => obtain ⟨μ, k, rfl⟩ := m; simpa using h μ k
  | _ => simp [Acts.zero, Acts.add, Acts.smul, *]

theorem evalAt_mem {B : Type} [AddCommGroup B] [Module ℂ B] (S : Submodule ℂ B) {U} {s : Set (ι → ℤ)} {P} (m : P ∈ polys s) (h : ∀ μ ∈ s, U μ ∈ S) :
    evalAt U P ∈ S := (Submodule.span_le (p := S.comap (evalAt U))).2 (Set.forall_mem_image.2 (by simpa)) m

theorem commute_evalAt {B : H →L[ℂ] H} {U} {s : Set (ι → ℤ)} {P} (m : P ∈ polys s) (h : ∀ μ ∈ s, Commute B (U μ)) : Commute B (evalAt U P) :=
  evalAt_mem (Subalgebra.centralizer ℂ {B}).toSubmodule m (fun μ m _ e => e ▸ h μ m) B rfl

theorem aeval_restrict (A : H →L[ℂ] H) {V : Submodule ℂ H} (h : ∀ x ∈ V, A x ∈ V) (p : Polynomial ℂ) (x : V) : aeval A p x = (aeval (A.1.restrict h) p x).1 := by
  induction p using Polynomial.induction_on generalizing x with
  | monomial k c ih => rw [pow_succ, ← mul_assoc, Polynomial.aeval_mul, Polynomial.aeval_mul (q := X), Polynomial.aeval_X, Polynomial.aeval_X]; exact ih ⟨_, h _ x.2⟩
  | _ => simp [*]

variable [CompleteSpace H]

theorem exists_exact (one : ∀ k, ‖φ k‖ = 1) (h : ¬IsNull φ) : ∃ x ≠ 0, ∀ A a, Acts φ A a → A x = a • x := by
  let N : Submodule ℂ H := ⟨⟨⟨{y | Tendsto (fun k => ⟪φ k, y⟫_ℂ) atTop (𝓝 0)}, fun p q => by simpa [inner_add_right] using Tendsto.add p q⟩, by simp⟩,
    fun c _ p => by simpa [inner_smul_right] using Tendsto.const_mul c p⟩
  have : IsClosed (N : Set H) := (LipschitzWith.uniformEquicontinuous (fun k => innerSL ℂ (φ k)) 1 fun k =>
    (innerSL ℂ (φ k)).lipschitzWith_of_opNorm_le (by simp [one])).equicontinuous.isClosed_setOfPred_tendsto continuous_const
  obtain ⟨x, m, ne⟩ := Nᗮ.ne_bot_iff.1 fun e => h fun y => by
    simpa using Tendsto.star (show y ∈ N by simp [Submodule.orthogonal_eq_bot_iff.1 e])
  refine ⟨x, ne, fun A a p => sub_eq_zero.1 (ext_inner_left ℂ fun y => ?_)⟩
  refine ((A - a • 1).adjoint_inner_left x y).symm.trans ((m _ ?_).trans (by simp))
  change Tendsto _ _ _
  simp only [ContinuousLinearMap.adjoint_inner_right]
  exact inner_zero_left (𝕜 := ℂ) y ▸ Tendsto.inner p tendsto_const_nhds

variable {v : Place E} (ℓ : Tame v) (π : G.points (v.adicCompletion E) →* H ≃ₗᵢ[ℂ] H) (χ : ι → ℂˣ) (ψ : H →L[ℂ] H)

theorem multiplies_shift : Multiplies (contracting C) (shift G ℓ π) := fun _ p _ q => shift_add G ℓ π p q

def eigenvectors : Submodule ℂ H where
  carrier := {x | ψ x = x ∧ ∀ μ, Contracts C μ → shift G ℓ π μ x = (char μ χ).1 • x}
  zero_mem' := by simp
  add_mem' := by simp +contextual
  smul_mem' c := by simp +contextual [smul_comm c]

def core : Submodule ℂ H := sInf {V | eigenvectors G ℓ π χ ψ ≤ V ∧ ∀ g, ∀ x ∈ V, coset π (iwahori G ℓ) g x ∈ V}

structure Isolated : Prop where
  positive : ψ.IsPositive
  norm : ‖ψ‖ ≤ 1
  commute (g) : Commute ψ (coset π (iwahori G ℓ) g)
  tight (φ : ℕ → H) : IsEigen G ℓ π χ φ → Acts φ ψ 1 → ¬IsNull φ
  thin : ∃ D : Set ℂ, D.Countable ∧ ∀ χ φ, IsEigen G ℓ π χ φ → Acts φ ψ 1 → Thin C D χ

structure Converges (A P : H →L[ℂ] H) : Prop where
  idem : P * P = P
  mem (x) : P x ∈ core G ℓ π χ ψ
  fix : ∀ x ∈ eigenvectors G ℓ π χ ψ, P x = x
  kill : ∀ x ∈ (core G ℓ π χ ψ)ᗮ, P x = 0
  decay (d : ℕ) : Tendsto (fun m : ℕ => (m + 1) ^ d * ‖A ^ (m + 1) - P‖) atTop (𝓝 0)

variable {G ℓ π χ ψ}

theorem le_core : eigenvectors G ℓ π χ ψ ≤ core G ℓ π χ ψ := le_sInf fun _ h => h.1

theorem coset_mem_core (g) {x} (m : x ∈ core G ℓ π χ ψ) : coset π (iwahori G ℓ) g x ∈ core G ℓ π χ ψ :=
  Submodule.mem_sInf.2 fun V h => h.2 g x (Submodule.mem_sInf.1 m V h)

theorem commute_starProjection {Γ : Type} [Group Γ] {π : Γ →* H ≃ₗᵢ[ℂ] H} {I} {V : Submodule ℂ H} [CompleteSpace V] (h : ∀ g, ∀ x ∈ V, coset π I g x ∈ V) (g) :
    Commute V.starProjection (coset π I g) := ContinuousLinearMap.ext fun x =>
  V.eq_starProjection_of_mem_of_inner_eq_zero (h g _ (V.starProjection_apply_mem x)) fun y m =>
    ((congrArg (⟪·, y⟫_ℂ) ((coset π I g).map_sub _ _).symm).trans (inner_coset ..)).trans (V.starProjection_inner_eq_zero x _ (h _ y m))

namespace Isolated
variable (h : Isolated G ℓ π χ ψ)
include h

theorem fix {x : H} (m : x ∈ core G ℓ π χ ψ) : ψ x = x := by
  obtain ⟨V, e⟩ : ∃ V : Submodule ℂ H, ∀ x, x ∈ V ↔ ψ x = x := ⟨ψ.1.eqLocus .id, fun _ => .rfl⟩
  rw [core, Submodule.mem_sInf] at m
  simp only [Set.mem_ofPred_eq] at m
  refine (e x).1 (m V ⟨fun y k => (e y).2 k.1, fun g y k => ?_⟩)
  rw [e] at k ⊢
  simpa [k] using DFunLike.congr_fun (h.commute g).eq y

theorem finite : FiniteDimensional ℂ (core G ℓ π χ ψ) := by
  have : FiniteDimensional ℂ (eigenvectors G ℓ π χ ψ) := by
    let b := Basis.ofVectorSpace ℂ (eigenvectors G ℓ π χ ψ)
    refine (finite_or_infinite (Basis.ofVectorSpaceIndex ℂ (eigenvectors G ℓ π χ ψ))).elim (fun _ => .of_basis b) fun _ => ?_
    have o := InnerProductSpace.gramSchmidtNormed_orthonormal (b.linearIndependent.comp _ (Infinite.natEmbedding _).injective)
    generalize InnerProductSpace.gramSchmidtNormed ℂ (b ∘ Infinite.natEmbedding _) = φ at o
    refine (h.tight (φ ·) ⟨o.1, fun μ p => by simp [(φ _).2.2 μ p]⟩ (by simp [Acts, (φ _).2.1]) fun y => tendsto_zero_iff_norm_tendsto_zero.2 ?_).elim
    simpa [norm_inner_symm y] using ((o.comp_linearIsometry (Submodule.subtypeₗᵢ _)).inner_products_summable y).tendsto_atTop_zero.sqrt
  obtain ⟨s, e⟩ := (Submodule.fg_iff_finiteDimensional _).2 this
  choose V fin mem stable using fun x : s => exists_module G ℓ π (e.le (Submodule.subset_span x.2)).2
  exact Submodule.finiteDimensional_of_le (S₂ := ⨆ x, V x) (sInf_le ⟨e.ge.trans (Submodule.span_le.2 fun x m => le_iSup V ⟨x, m⟩ (mem _)),
    fun g => show _ ≤ (⨆ x, V x).comap (coset π _ g).1 from iSup_le fun x y m => le_iSup V x (stable x g y m)⟩)

set_option maxHeartbeats 800000 in
open Classical in
theorem converges : ∀ᶠ P in peaks C χ, ∀ᶠ k : ℕ in atTop, ∃ R, Converges G ℓ π χ ψ (ψ ^ k * evalAt (shift G ℓ π) P) R := by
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
  obtain ⟨D, count, thin⟩ := h.thin
  refine ⟨(· ∘ .inl) '' (joint T ∩ {z | (z (.inr true), z (.inr false)) = (1, 0)}),
    ⟨((isCompact_joint T).inter_right (isClosed_eq (by fun_prop) continuous_const)).image (by fun_prop), D, count, ?_⟩, fun P m => ?_⟩
  · rintro _ ⟨z, ⟨m, e⟩, rfl⟩
    obtain ⟨φ, one, a⟩ := mem_joint.1 m
    obtain ⟨e, f⟩ := Prod.mk.inj e
    have off (μ) (p : ¬Contracts C μ) : z (.inl μ) = 0 := (a (.inl μ)).unique (by simp [T, p, Acts.zero]) one
    refine (exists_character (z := z ∘ .inl) fun μ p ν q => (acts a _ ((contracting C).add_mem p q)).unique
      (shift_add G ℓ π p q ▸ (acts a μ p).mul (acts a ν q)) one).imp (fun h => funext fun μ => Classical.byCases (h μ) (off μ)) fun ⟨χ', eq⟩ => ?_
    have eigen : IsEigen G ℓ π χ' φ := ⟨one, fun μ p => eq μ p ▸ acts a μ p⟩
    have b : Acts φ ψ 1 := e ▸ a (.inr true)
    refine ⟨χ', ?_, thin _ _ eigen b, funext fun μ => (ite_eq_iff'.2 ⟨fun p => (eq μ p).symm, fun p => (off μ p).symm⟩).symm⟩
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

end Isolated
end ArthurParameters.Change
