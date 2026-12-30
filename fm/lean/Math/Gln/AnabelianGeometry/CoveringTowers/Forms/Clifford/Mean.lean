import Mathlib

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Clifford

open Topology

variable {P M M' K ι : Type*} [Group P] {N : Subgroup P} {f f' : P → M}

def periods (f : P → M) : Subgroup P where
  carrier := {n | ∀ x, f (x * n) = f x}
  one_mem' := by simp
  mul_mem' ha hb x := by rw [← mul_assoc, hb, ha]
  inv_mem' ha x := by rw [← ha, inv_mul_cancel_right]

theorem mem_periods {n : P} : n ∈ periods f ↔ ∀ x, f (x * n) = f x := .rfl

theorem apply_out (h : N ≤ periods f) (x : P) : f (x : P ⧸ N).out = f x := by
  obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul N x
  rw [hn, h n.2]

section

variable [TopologicalSpace P] [IsTopologicalGroup P]

theorem isLocallyConstant_of_le_periods (hN : IsOpen (N : Set P)) (h : N ≤ periods f) :
    IsLocallyConstant f :=
  (IsLocallyConstant.iff_exists_open f).2 fun x =>
    ⟨(x⁻¹ * ·) ⁻¹' N, hN.preimage (by fun_prop), by simp, fun y hy => by simpa using h hy x⟩

theorem isLocallyConstant_of_isOpen_ker [Monoid M] {r : P →* M} (h : IsOpen {x | r x = 1}) :
    IsLocallyConstant r :=
  isLocallyConstant_of_le_periods (N := r.ker) h fun n (hn : r n = 1) x => by simp [hn]

theorem finite_quotient_periods [CompactSpace P] (hf : IsLocallyConstant f) :
    Finite (P ⧸ periods f) := by
  have : ∀ᶠ n in 𝓝 (1 : P), ∀ x ∈ Set.univ, f (x * n) = f x :=
    isCompact_univ.eventually_forall_of_forall_eventually fun x _ => by
      filter_upwards [(hf.comp_continuous (continuous_snd.mul continuous_fst)).eventually_eq (1, x),
        (hf.comp_continuous continuous_snd).eventually_eq ((1 : P), x)] with z h h'
      simp_all
  exact Subgroup.quotient_finite_of_isOpen _
    (Subgroup.isOpen_of_mem_nhds _ (this.mono fun n hn x => hn x trivial))

end

variable [AddCommGroup M] [Module ℚ M] [AddCommGroup M'] [Module ℚ M'] [Field K] [CharZero K]

def mean (f : P → M) : M := ((periods f).index : ℚ)⁻¹ • ∑ᶠ x : P ⧸ periods f, f x.out

theorem mean_eq [Fintype (P ⧸ N)] (h : N ≤ periods f) :
    mean f = (N.index : ℚ)⁻¹ • ∑ x : P ⧸ N, f x.out := by
  have := N.finiteIndex_of_finite_quotient
  have := Subgroup.finiteIndex_of_le h
  have := Fintype.ofFinite (P ⧸ periods f)
  have := Fintype.ofFinite (periods f ⧸ N.subgroupOf (periods f))
  have hi : (N.relIndex (periods f) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Subgroup.FiniteIndex.index_ne_zero
  have : ∑ x : P ⧸ N, f x.out = (N.relIndex (periods f) : ℚ) • ∑ x : P ⧸ periods f, f x.out := by
    rw [Fintype.sum_equiv (Subgroup.quotientEquivProdOfLE h) _ (fun z => f z.1.out) fun x =>
      QuotientGroup.induction_on x fun x => (apply_out h x).trans (apply_out le_rfl x).symm]
    simp [Fintype.sum_prod_type_right, Nat.cast_smul_eq_nsmul, Subgroup.relIndex, Subgroup.index]
  rw [this, mean, finsum_eq_sum_of_fintype, smul_smul, ← Subgroup.relIndex_mul_index h, Nat.cast_mul,
    mul_inv_rev, inv_mul_cancel_right₀ hi]

@[simp]
theorem mean_const (c : M) : mean (fun _ : P => c) = c := by
  have := Fintype.ofFinite (P ⧸ (⊤ : Subgroup P))
  rw [mean_eq (N := ⊤) fun _ _ _ => rfl]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card, ← Subgroup.index_eq_card]
  simp

theorem mean_congr (h : ∀ x, f x = f' x) : mean f = mean f' := congrArg mean (funext h)

theorem mean_comp_affine (f : P → M) (a : P) (σ : P ≃* P) : mean (fun x => f (a * σ x)) = mean f := by
  let τ := σ.toEquiv.trans (Equiv.mulLeft a)
  let e : P ⧸ periods (fun x => f (a * σ x)) ≃ P ⧸ periods f := Quotient.congr τ fun x y => by
    simp only [QuotientGroup.leftRel_apply, mem_periods]
    exact τ.forall_congr fun z => by simp [τ, mul_assoc]
  rw [mean, mean, Subgroup.index, Subgroup.index, Nat.card_congr e, ← finsum_comp_equiv e]
  exact congrArg _ (finsum_congr fun x => QuotientGroup.induction_on x fun x =>
    (apply_out (f := fun x => f (a * σ x)) le_rfl x).trans (apply_out (f := f) le_rfl (τ x)).symm)

theorem mean_comp_mulEquiv (f : P → M) (σ : P ≃* P) : mean (fun x => f (σ x)) = mean f := by
  simpa using mean_comp_affine f 1 σ

theorem mean_comp_mul_left (f : P → M) (a : P) : mean (fun x => f (a * x)) = mean f :=
  mean_comp_affine f a (.refl P)

theorem mean_comp_mul_right (f : P → M) (a : P) : mean (fun x => f (x * a)) = mean f := by
  simpa [mul_assoc] using mean_comp_affine f a (MulAut.conj a⁻¹)

theorem mean_const_mul (c : K) (f : P → K) : mean (fun x => c * f x) = c * mean f := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have : periods (fun x => c * f x) = periods f := by ext; simp [mem_periods, hc]
  rw [mean, mean, this, mul_smul_comm, mul_finsum]

theorem mean_mul_const (f : P → K) (c : K) : mean (fun x => f x * c) = mean f * c := by
  simpa only [mul_comm c] using mean_const_mul c f

theorem mean_indicator [N.FiniteIndex] [DecidablePred (· ∈ N)] (c : K) :
    mean (fun x => if x ∈ N then N.index * c else 0) = c := by
  classical
  have := Fintype.ofFinite (P ⧸ N)
  have key (x : P ⧸ N) : x.out ∈ N ↔ ((1 : P) : P ⧸ N) = x := by
    conv_rhs => rw [← x.out_eq', QuotientGroup.eq, inv_one, one_mul]
  rw [mean_eq (N := N) fun n hn x => by simp only [N.mul_mem_cancel_right hn]]
  simp [key, Rat.smul_def, Subgroup.FiniteIndex.index_ne_zero]

variable [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]

theorem map_mean (hf : IsLocallyConstant f) (L : M → M') (hL : ∀ a b, L (a + b) = L a + L b) :
    L (mean f) = mean fun x => L (f x) := by
  have := @Fintype.ofFinite _ (finite_quotient_periods hf)
  rw [mean_eq le_rfl, mean_eq (N := periods f) (f := fun x => L (f x)) fun n hn x => congrArg L (hn x)]
  exact (map_rat_smul (AddMonoidHom.mk' L hL) _ _).trans (congrArg _ (map_sum _ _ _))

theorem mean_add (hf : IsLocallyConstant f) (hf' : IsLocallyConstant f') :
    mean (fun x => f x + f' x) = mean f + mean f' := by
  have h := map_mean (M' := M) (hf.prodMk hf')
  rw [← h (fun z => z.1 + z.2) fun _ _ => add_add_add_comm .., h Prod.fst fun _ _ => rfl,
    h Prod.snd fun _ _ => rfl]

theorem mean_sub (hf : IsLocallyConstant f) (hf' : IsLocallyConstant f') :
    mean (fun x => f x - f' x) = mean f - mean f' := by
  rw [eq_sub_iff_add_eq, ← mean_add (hf.comp₂ hf' (· - ·)) hf']
  simp only [sub_add_cancel]

omit [Group P] [Module ℚ M] [IsTopologicalGroup P] [CompactSpace P] in
theorem isLocallyConstant_sum {s : Finset ι} {f : ι → P → M} (h : ∀ i ∈ s, IsLocallyConstant (f i)) :
    IsLocallyConstant fun x => ∑ i ∈ s, f i x := by
  rw [← Finset.sum_fn]
  exact Finset.sum_induction _ _ (fun _ _ ha hb => IsLocallyConstant.add ha hb) .zero h

theorem mean_sum {s : Finset ι} {f : ι → P → M} (h : ∀ i ∈ s, IsLocallyConstant (f i)) :
    mean (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, mean (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.forall_mem_cons] at h
    simp only [Finset.sum_cons, mean_add h.1 (isLocallyConstant_sum h.2), ih h.2]

section Matrices

variable {l m n : Type*} [Fintype m]

theorem mul_mean {f : P → Matrix m n K} (hf : IsLocallyConstant f) (A : Matrix l m K) :
    A * mean f = mean fun x => A * f x :=
  map_mean hf (A * ·) (Matrix.mul_add A)

theorem mean_mul {f : P → Matrix l m K} (hf : IsLocallyConstant f) (A : Matrix m n K) :
    mean f * A = mean fun x => f x * A :=
  map_mean hf (· * A) fun _ _ => Matrix.add_mul ..

theorem trace_mul_mean {f : P → Matrix m m K} (hf : IsLocallyConstant f) (A : Matrix m m K) :
    (A * mean f).trace = mean fun x => (A * f x).trace :=
  map_mean hf (fun B => (A * B).trace) fun _ _ => by rw [mul_add, Matrix.trace_add]

theorem trace_mean {f : P → Matrix m m K} (hf : IsLocallyConstant f) :
    (mean f).trace = mean fun x => (f x).trace :=
  map_mean hf _ Matrix.trace_add

end Matrices

end MainClauses.AnabelianReciprocity.Tower.Clifford
