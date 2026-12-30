import Gln.GaussianModel.FiniteCovers.Companions.VirtualSystems.TranslateRepresentation

noncomputable section
namespace FiniteCoverTheory.FrobeniusIntegralMatrices.Virtual
open GaussianFoundations.SlidingFunctions Systems Set Matrix Module Polynomial Function

section
variable {A : Type} [Ring A] {p e e' : A}

structure Below (p e : A) : Prop where
  idem : p * p = p
  left : e * p = p
  right : p * e = p

theorem Below.lt (h : Below p e) (n : p ≠ e) : Ideal.span {p} < Ideal.span {e} :=
  lt_of_le_not_ge ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_span_singleton'.2 ⟨p, h.3⟩)) fun l => n <| by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 (l (Ideal.mem_span_singleton_self e))
    exact h.2.symm.trans (by rw [mul_assoc, h.1])

theorem Below.sub (h : Below p e) (i : e * e = e) : Below (e - p) e := by constructor <;> simp [mul_sub, sub_mul, h.1, h.2, h.3, i]

variable [Algebra ℂ A]

theorem mem_span_idempotents {a : A} {Q : ℂ[X]} (n : Q ≠ 0) (d : Q.roots.Nodup) (z : aeval a Q = 0) : a ∈ Submodule.span ℂ {p | p * p = p} := by
  classical
  let s := Q.roots.toFinset
  have eq {P P' : ℂ[X]} (h : ∀ z ∈ s, P.eval z = P'.eval z) : aeval a P = aeval a P' := by
    rw [← sub_eq_zero, ← map_sub]
    obtain e | e := eq_or_ne (P - P') 0; · rw [e, map_zero]
    exact aeval_eq_zero_of_dvd_aeval_eq_zero ((IsAlgClosed.splits Q).dvd_of_roots_le_roots n
      ((Multiset.le_iff_subset d).2 fun z m => by simp [e, h z (Multiset.mem_toFinset.2 m)])) z
  rw [← aeval_X (R := ℂ) a, ← eq (P := Lagrange.interpolate s id id) fun z m =>
    (Lagrange.eval_interpolate_at_node id (injOn_id _) m).trans eval_X.symm, Lagrange.interpolate_apply, map_sum]
  refine sum_mem fun z m => ?_
  rw [C_mul', map_smul]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ((map_mul ..).symm.trans (eq fun w l => ?_)))
  obtain rfl | ne := eq_or_ne z w
  · simp [show Polynomial.eval z _ = _ from Lagrange.eval_basis_self (injOn_id _) m]
  · simp [show Polynomial.eval w _ = _ from Lagrange.eval_basis_of_ne (v := id) ne l]

variable [FiniteDimensional ℂ A]

theorem fitting (a : A) : ∃ (q : A) (k : ℕ), q * a = a * q ∧ a * q * (a * q) = a * q ∧ a ^ k * (a * q) = a ^ k := by
  obtain ⟨ν, e, n⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ (minpoly.ne_zero_of_finite ℂ a) 0
  generalize rootMultiplicity 0 (minpoly ℂ a) = k at e
  rw [C_0, sub_zero] at e n
  obtain ⟨α, β, c⟩ := (irreducible_X.coprime_iff_not_dvd.2 n).pow_left (m := k + 1)
  have eq {P P' : ℂ[X]} (R) (h : P = P' + minpoly ℂ a * R) : aeval a P = aeval a P' := by simp [h]
  obtain ⟨q, hq⟩ : ∃ q, α * X ^ k = q := ⟨_, rfl⟩
  have h₁ := congrArg (aeval a) (mul_comm q X)
  have h₂ := @eq (X * q * (X * q)) (X * q) (-α * β * X) (by rw [e, ← hq]; linear_combination α * X ^ (k + 1) * c)
  have h₃ := @eq (X ^ k * (X * q)) (X ^ k) (-β) (by rw [e, ← hq]; linear_combination X ^ k * c)
  repeat rw [aeval_mul] at h₂
  repeat rw [aeval_mul] at h₃
  simp only [map_mul, map_pow, aeval_X] at h₁ h₂ h₃
  exact ⟨_, k, h₁, h₂, h₃⟩

theorem exists_below {d} {ρ : A →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ} (onto : Surjective ρ) (i : e * e = e) (i' : e' * e' = e') (n : ρ e ≠ 0) (n' : ρ e' ≠ 0) :
    ∃ x y, Below (x * y) e ∧ Below (y * x) e' ∧ ρ (x * y) ≠ 0 ∧ ρ (y * x) ≠ 0 := by
  obtain ⟨a, ha⟩ : ∃ a, ρ (e * a * e') ≠ 0 := by
    simp only [ne_eq, ← Matrix.ext_iff, not_forall, Matrix.zero_apply] at n n' ⊢
    obtain ⟨i, j, n⟩ := n; obtain ⟨k, l, n'⟩ := n'
    obtain ⟨a, h⟩ := onto (.single j k 1)
    exact ⟨a, i, l, by simp [h, Matrix.mul_apply, Matrix.single_apply, ite_and, n, n']⟩
  obtain ⟨b, hb⟩ : ∃ b, (ρ (e * a * e' * b)).trace ≠ 0 := by
    contrapose! ha
    exact ext_iff_trace_mul_right.2 (onto.forall.2 fun b => by simpa using ha b)
  obtain ⟨s, t, s1, s2, t1, t2, tr⟩ : ∃ s t, e * s = s ∧ s * e' = s ∧ e' * t = t ∧ t * e = t ∧ (ρ (s * t)).trace ≠ 0 := by
    refine ⟨e * a * e', e' * b * e, by simp [← mul_assoc, i], by simp [mul_assoc, i'], by simp [← mul_assoc, i'], by simp [mul_assoc, i], ?_⟩
    rw [← mul_assoc, map_mul, trace_mul_comm, ← map_mul, ← mul_assoc _ e', mul_assoc _ e' e', i']
    simpa only [← mul_assoc, i] using hb
  obtain ⟨q, k, c, p, pow⟩ := fitting (s * t)
  have xy : s * (t * q * (s * t * q)) = s * t * q := by simpa only [mul_assoc] using p
  have ne : ρ (s * t * q) ≠ 0 := fun z => tr (isNilpotent_trace_of_isNilpotent ⟨k, by rw [← map_pow, ← pow, map_mul, z, mul_zero]⟩).eq_zero
  refine ⟨s, t * q * (s * t * q), ?_, ⟨?_, by simp only [← mul_assoc, t1], by simp only [mul_assoc, s2]⟩, by rwa [xy], fun z => ne ?_⟩
  · rw [xy]; exact ⟨p, by simp only [← mul_assoc, s1], by rw [← c]; simp only [mul_assoc, t2]⟩
  · calc _ = t * q * (s * t * q * (s * t * q) * (s * t * q)) * s := by noncomm_ring
      _ = _ := by rw [p, p]
  · calc _ = ρ (s * t * q * (s * t * q) * (s * t * q)) := by rw [p, p]
      _ = ρ s * ρ (t * q * (s * t * q) * s) * ρ (t * q) := by simp only [map_mul, mul_assoc]
      _ = _ := by rw [z]; simp

theorem exists_family_trace_idempotent_eq_zero {I : Type} {d : I → ℕ} {ρ : ∀ i, A →ₐ[ℂ] Matrix (Fin (d i)) (Fin (d i)) ℂ} (onto : ∀ i, Surjective (ρ i)) (pos : ∀ i, 0 < d i)
    (all : ∀ e, e * e = e → (∀ i, ρ i e = 0) → e = 0) :
    ∃ e : I → A, ∀ t : Dual ℂ A, (∀ x y, t (x * y) = t (y * x)) → (∀ i, t (e i) = 0) → ∀ p, p * p = p → t p = 0 := by
  have : IsArtinianRing A := .of_finite ℂ A
  have wf : WellFounded fun p e : A => Ideal.span {p} < Ideal.span {e} := InvImage.wf _ wellFounded_lt
  choose e h least using fun i => wf.has_min {e | e * e = e ∧ ρ i e ≠ 0} ⟨1, have := NeZero.of_pos (pos i); by simp⟩
  refine ⟨e, fun t c z => wf.fix fun p ih idem => ?_⟩
  by_cases! n : ∀ i, ρ i p = 0
  · rw [all p idem n, map_zero]
  obtain ⟨i, n⟩ := n
  obtain ⟨x, y, b, b', n, n'⟩ := exists_below (onto i) idem (h i).1 n (h i).2
  have : y * x = e i := by_contra fun ne => least i _ ⟨b'.1, n'⟩ (b'.lt ne)
  simpa [c x, this, z] using ih _ ((b.sub idem).lt fun e => n (by rw [sub_eq_self.1 e, map_zero])) (b.sub idem).1

end

theorem exists_family_trace_eq_zero_of_semisimple {A I : Type} [Ring A] [Algebra ℂ A] {n} (f : A →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) {d : I → ℕ}
    (ρ : ∀ i, A →ₐ[ℂ] Matrix (Fin (d i)) (Fin (d i)) ℂ) (onto : ∀ i, Surjective (ρ i)) (pos : ∀ i, 0 < d i) (ker : ∀ i a, f a = 0 → ρ i a = 0)
    (all : ∀ a, (∀ i, ρ i a = 0) → IsNilpotent (f a)) : ∃ e : I → A, ∀ t : Dual ℂ A, (∀ a, f a = 0 → t a = 0) → (∀ x y, t (x * y) = t (y * x)) →
      (∀ i, t (e i) = 0) → ∀ (a : A) (Q : ℂ[X]), Q ≠ 0 → Q.roots.Nodup → f (aeval a Q) = 0 → t a = 0 := by
  let J := RingHom.ker f
  have : FiniteDimensional ℂ (A ⧸ J) := .of_injective (Ideal.kerLiftAlg f).toLinearMap (Ideal.kerLiftAlg_injective f)
  have lifts := Ideal.Quotient.mk_surjective (I := J)
  obtain ⟨e, test⟩ := exists_family_trace_idempotent_eq_zero (ρ := fun i => Ideal.Quotient.liftₐ J (ρ i) (ker i)) (fun i => .of_comp (g := Ideal.Quotient.mk J) (onto i)) pos <|
    lifts.forall.2 fun a idem z => Ideal.Quotient.eq_zero_iff_mem.2 <| show f a = 0 from
      IsIdempotentElem.eq_zero_of_isNilpotent ((map_mul f a a).symm.trans (congrArg (Ideal.kerLiftAlg f) idem)) (all a z)
  choose e' he using fun i => lifts (e i)
  refine ⟨e', fun t k c z a Q n d q => ?_⟩
  let t' : Dual ℂ (A ⧸ J) := (J.restrictScalars ℂ).liftQ t k ∘ₗ (Submodule.Quotient.restrictScalarsEquiv ℂ J).symm.toLinearMap
  exact Submodule.span_le (p := t'.ker).2 (test t' (lifts.forall₂.2 c) fun i => he i ▸ z i)
    (mem_span_idempotents (a := Ideal.Quotient.mkₐ ℂ J a) n d ((aeval_algHom_apply ..).trans (Ideal.Quotient.eq_zero_iff_mem.2 q)))

open MonoidAlgebra in
theorem mem_span_irr {G : Type} [Group G] {x : G → ℂ} (c : x ∈ classes ℂ ⊤) [FiniteDimensional ℂ (translates ⊤ x)]
    (dense : ∀ y ∈ translates ⊤ x, (∀ (g : (⊤ : Subgroup G)) (Q : Polynomial ℂ), Q ≠ 0 → Q.roots.Nodup → shift (aeval (.single g 1) Q) x = 0 → y g = 0) → y = 0) :
    x ∈ Submodule.span ℂ {u | IsIrr ⊤ u} := by
  obtain ⟨_, ρ, mem, ker⟩ := exists_rep c
  have w := isChar_char ρ
  let P := parts ⊤ (char ρ)
  have irr (u : P) := isIrr_of_mem (mem_parts.1 u.2)
  have sub (u : P) := translates_le_of_mem mem (w.mem_translates (mem_parts.1 u.2))
  choose d π i hπ using id irr
  obtain ⟨e, test⟩ := exists_family_trace_eq_zero_of_semisimple (alg ρ) (fun u => alg (π u)) (fun u => alg_surjective (i u)) (fun u => (i u).1)
    (fun u a z => isSemisimple_iff.1 (i u).semisimple a (by rw [← shift_char, hπ]; exact shift_eq_zero c ((ker a).1 z) (sub u))) fun a z => by
      have : shift a (char ρ) = 0 := by
        rw [← w.sum_parts, map_sum]
        refine Finset.sum_eq_zero fun u m => ?_
        have := shift_char (π ⟨u, m⟩) a
        rw [hπ, z, map_zero] at this
        rw [map_nsmul, this, smul_zero]
      exact (entry_alg_eq_zero.1 (shift_char ρ a ▸ this) 1).imp fun j h => by rwa [one_mul, map_pow] at h
  let C := translates ⊤ x ⊓ classes ℂ ⊤
  have inj : Injective (LinearMap.pi fun u : P => LinearMap.proj (1 : G) ∘ₗ shift (e u) ∘ₗ C.subtype) :=
    (injective_iff_map_eq_zero _).2 fun ⟨y, m, cl⟩ z => Subtype.ext <| dense y m fun g Q n d k => by
      refine .trans (by simp) (test (LinearMap.proj (1 : G) ∘ₗ shift.toLinearMap.flip y) (fun a z => congrFun (shift_eq_zero c ((ker a).1 z) m) 1)
        (fun a b => ?_) (congrFun z) _ Q n d ((ker _).2 k))
      change shift (a * b) y 1 = shift (b * a) y 1
      induction a using induction_linear with
      | zero => simp
      | add _ _ h k => simp only [add_mul, mul_add, map_add, LinearMap.add_apply, Pi.add_apply, h, k]
      | single g _ => simp only [map_mul, End.mul_apply, shift_single, shift_apply b]; simp [Finsupp.mul_sum, cl.2 g trivial, mul_left_comm]
  have le : Submodule.span ℂ (range ((↑) : P → G → ℂ)) ≤ C := Submodule.span_le.2 (range_subset_iff.2 fun u => ⟨sub u, (irr u).isChar.mem_classes⟩)
  refine Submodule.span_mono (by rintro _ ⟨u, rfl⟩; exact irr u) ((Submodule.eq_of_le_of_finrank_le le ?_).ge ⟨self_mem_translates, c⟩)
  rw [finrank_span_eq_card (b := ((↑) : P → G → ℂ)) ((Characters.independent ⊤).mono fun u m => irr ⟨u, m⟩)]
  simpa using LinearMap.finrank_le_finrank_of_injective inj

end FiniteCoverTheory.FrobeniusIntegralMatrices.Virtual
