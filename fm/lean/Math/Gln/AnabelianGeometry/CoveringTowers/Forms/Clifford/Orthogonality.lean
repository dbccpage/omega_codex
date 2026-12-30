import Gln.AnabelianGeometry.CoveringTowers.Algebra.Burnside
import Gln.AnabelianGeometry.CoveringTowers.Forms.Clifford.Mean

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Clifford

open Matrix

variable {P K : Type*} [Group P] [TopologicalSpace P] [Field K] {n n' : ℕ}
  {r : P →* Matrix (Fin n) (Fin n) K} {r' : P →* Matrix (Fin n') (Fin n') K}

structure IsIrreducibleRep (r : P →* Matrix (Fin n) (Fin n) K) : Prop where
  pos : 0 < n
  isLocallyConstant : IsLocallyConstant r
  span : Submodule.span K (Set.range r) = ⊤

theorem IsIrreducibleRep.comp {P' : Type*} [Group P'] [TopologicalSpace P'] (hr : IsIrreducibleRep r)
    {σ : P' →* P} (hc : Continuous σ) (hs : Function.Surjective σ) : IsIrreducibleRep (r.comp σ) :=
  ⟨hr.pos, hr.isLocallyConstant.comp_continuous hc, by rw [MonoidHom.coe_comp, hs.range_comp, hr.span]⟩

theorem IsIrreducibleRep.trace_eq_of_intertwines (hr : IsIrreducibleRep r) (hr' : IsIrreducibleRep r')
    {M : Matrix (Fin n') (Fin n) K} (hM : M ≠ 0) (h : ∀ x, r' x * M = M * r x) (x : P) :
    (r' x).trace = (r x).trace := by
  have hv (x v) : r' x *ᵥ M *ᵥ v = M *ᵥ r x *ᵥ v := by simp only [mulVec_mulVec, h]
  have hi := (Burnside.eq_bot_or_eq_top hr.span (U := LinearMap.ker (toLin' M))
    fun x v (h0 : M *ᵥ v = 0) => show M *ᵥ r x *ᵥ v = 0 by
      rw [← hv, h0, mulVec_zero]).resolve_right (by simpa)
  have hs := (Burnside.eq_bot_or_eq_top hr'.span (U := LinearMap.range (toLin' M)) <| by
    rintro x _ ⟨v, rfl⟩
    exact ⟨_, (hv x v).symm⟩).resolve_left (by simpa [LinearMap.range_eq_bot])
  let e := LinearEquiv.ofBijective (toLin' M) ⟨LinearMap.ker_eq_bot.1 hi, LinearMap.range_eq_top.1 hs⟩
  rw [← trace_toLin'_eq, ← trace_toLin'_eq (r x), ← LinearMap.trace_conj' (toLin' (r x)) e]
  refine congrArg _ (LinearMap.ext (e.surjective.forall.2 fun v => ?_))
  rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply]
  exact hv x v

theorem IsIrreducibleRep.eq_one (hr : IsIrreducibleRep r) (h : ∀ x y : P, x * y = y * x) : n = 1 := by
  have : Submodule.span K {(1 : Matrix (Fin n) (Fin n) K)} = ⊤ := by
    refine eq_top_mono (Submodule.span_le.2 (Set.range_subset_iff.2 fun x => ?_)) hr.span
    obtain ⟨c, hc⟩ := Burnside.exists_eq_smul_one hr.span (a := r x)
      (Set.forall_mem_range.2 fun y => by rw [← map_mul, h, map_mul])
    exact Submodule.mem_span_singleton.2 ⟨c, hc.symm⟩
  have := finrank_le_one (1 : Matrix (Fin n) (Fin n) K) ((Submodule.span_singleton_eq_top_iff K _).1 this)
  simp only [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self] at this
  nlinarith [hr.pos]

variable [IsTopologicalGroup P] [CompactSpace P] [CharZero K]

section

variable (hr : IsLocallyConstant r) (hr' : IsLocallyConstant r')

include hr hr'

omit [CompactSpace P] [CharZero K] in
theorem isLocallyConstant_conj (C : Matrix (Fin n') (Fin n) K) :
    IsLocallyConstant fun x => r' x * C * r x⁻¹ :=
  hr'.comp₂ (hr.comp_continuous continuous_inv) (· * C * ·)

theorem mean_conj_intertwines (C : Matrix (Fin n') (Fin n) K) (y : P) :
    r' y * mean (fun x => r' x * C * r x⁻¹) = mean (fun x => r' x * C * r x⁻¹) * r y := by
  rw [mul_mean (isLocallyConstant_conj hr hr' C), mean_mul (isLocallyConstant_conj hr hr' C), eq_comm,
    ← mean_comp_mul_left _ y]
  refine mean_congr fun x => ?_
  rw [Matrix.mul_assoc, ← map_mul]
  simp [Matrix.mul_assoc]

theorem mean_trace_mul_trace_eq_sum (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n') (Fin n') K) :
    mean (fun x => (A * r x⁻¹).trace * (r' x * B).trace) = ∑ z : Fin n' × Fin n,
      (B * mean (fun x => r' x * single z.1 z.2 (1 : K) * r x⁻¹) * A) z.1 z.2 := by
  have hc (z : Fin n' × Fin n) := isLocallyConstant_conj hr hr' (single z.1 z.2 (1 : K))
  rw [Finset.sum_congr rfl fun z _ => map_mean (hc z) (fun C => (B * C * A) z.1 z.2) fun _ _ => by
      simp [Matrix.mul_add, Matrix.add_mul],
    ← mean_sum fun z _ => by exact (hc z).comp fun C => (B * C * A) z.1 z.2]
  refine mean_congr fun x => ?_
  rw [mul_comm, trace_mul_comm, trace_mul_comm A, trace, trace, Finset.sum_mul_sum,
    ← Fintype.sum_prod_type']
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (r x⁻¹), Matrix.mul_apply,
    Fintype.sum_eq_single z.2 fun j hj => by simp [hj]]
  simp

end

theorem IsIrreducibleRep.orthogonal (hr : IsIrreducibleRep r) (hr' : IsIrreducibleRep r')
    (h : ¬ ∀ x, (r' x).trace = (r x).trace) (A : Matrix (Fin n) (Fin n) K)
    (B : Matrix (Fin n') (Fin n') K) : mean (fun x => (A * r x⁻¹).trace * (r' x * B).trace) = 0 := by
  have (C : Matrix (Fin n') (Fin n) K) : mean (fun x => r' x * C * r x⁻¹) = 0 := by_contra fun hC =>
    h (hr.trace_eq_of_intertwines hr' hC
      (mean_conj_intertwines hr.isLocallyConstant hr'.isLocallyConstant C))
  simp [mean_trace_mul_trace_eq_sum hr.isLocallyConstant hr'.isLocallyConstant, this]

theorem IsIrreducibleRep.mean_trace_mul_trace (hr : IsIrreducibleRep r)
    (A B : Matrix (Fin n) (Fin n) K) :
    mean (fun x => (A * r x⁻¹).trace * (r x * B).trace) = (n : K)⁻¹ * (B * A).trace := by
  have hl := hr.isLocallyConstant
  have (C : Matrix (Fin n) (Fin n) K) : mean (fun x => r x * C * r x⁻¹) = (C.trace / n) • 1 := by
    obtain ⟨c, hc⟩ := Burnside.exists_eq_smul_one hr.span
      (Set.forall_mem_range.2 (mean_conj_intertwines hl hl C))
    have : c * n = C.trace := by
      simpa [hc, trace_mul_cycle _ C, ← map_mul] using trace_mean (isLocallyConstant_conj hl hl C)
    rw [hc, ← this, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 hr.pos.ne')]
  rw [mean_trace_mul_trace_eq_sum hl hl, Fintype.sum_prod_type, trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [this]
  rw [Fintype.sum_eq_single i fun j hj => by simp [hj.symm]]
  simp

variable (K) in
theorem exists_complete_family [IsAlgClosed K] {N : Subgroup P} [N.Normal] (hN : IsOpen (N : Set P)) :
    ∃ (m : ℕ) (d : Fin m → ℕ) (r : ∀ j, P →* Matrix (Fin (d j)) (Fin (d j)) K),
      (∀ j, IsIrreducibleRep (r j)) ∧ ∀ f : P → K, N ≤ periods f →
        (∀ j y, mean (fun x => (r j x⁻¹).trace * f (x * y)) = 0) → f 1 = 0 := by
  classical
  have := @Fintype.ofFinite _ (N.quotient_finite_of_isOpen hN)
  have : NeZero (Nat.card (P ⧸ N) : K) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩
  obtain ⟨m, d, hd, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed K (MonoidAlgebra K (P ⧸ N))
  let φ j := (Pi.evalAlgHom K _ j).comp e.toAlgHom
  let r j := ((φ j).toMonoidHom.comp (MonoidAlgebra.of K _)).comp (QuotientGroup.mk' N)
  have hφ (j x) : r j x = φ j (MonoidAlgebra.of K _ (x : P ⧸ N)) := rfl
  have hr j : IsIrreducibleRep (r j) := by
    refine ⟨(hd j).pos, isLocallyConstant_of_le_periods hN fun n hn x => by
      rw [hφ, hφ, QuotientGroup.mk_mul_of_mem x hn], top_unique fun A _ => ?_⟩
    obtain ⟨a, rfl⟩ : ∃ a, φ j a = A := (Function.surjective_eval j).comp e.surjective A
    exact MonoidAlgebra.induction_on (motive := fun a => φ j a ∈ Submodule.span K (Set.range (r j))) a
      (fun x => QuotientGroup.induction_on x fun x => Submodule.subset_span ⟨x, rfl⟩)
      (fun _ _ ha hb => by simpa using add_mem ha hb)
      fun c _ ha => by simpa using Submodule.smul_mem _ c ha
  refine ⟨m, d, r, hr, fun f hf h => ?_⟩
  have : ∑ x : P ⧸ N, f x.out • MonoidAlgebra.of K _ x⁻¹ = 0 := by
    refine (map_eq_zero_iff e e.injective).1 (funext fun j => ?_)
    refine Burnside.eq_of_trace_mul_eq (a := φ j _) (b := 0) (hr j).span fun y => ?_
    have := h j y
    rw [← mean_comp_mul_right _ y⁻¹] at this
    simp only [_root_.mul_inv_rev, inv_inv, inv_mul_cancel_right, map_mul] at this
    rw [mean_eq (N := N) fun n hn x => by
      simp only [hφ, QuotientGroup.mk_inv, QuotientGroup.mk_mul_of_mem x hn, hf hn x],
      smul_eq_zero_iff_right (by simp [Subgroup.index_ne_zero_of_finite])] at this
    rw [zero_mul, trace_zero, ← this, trace_mul_comm]
    simp only [map_sum, map_smul, Finset.mul_sum, trace_sum, hφ, QuotientGroup.mk_inv,
      QuotientGroup.out_eq', mul_smul_comm, trace_smul, smul_eq_mul, mul_comm (f _)]
  rw [← apply_out hf]
  simpa [Finsupp.single_apply] using congrArg (·.coeff 1) this

end MainClauses.AnabelianReciprocity.Tower.Clifford
