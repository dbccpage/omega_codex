import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.CoversOfLine.DiscInertia

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Line.Disc
open Pointwise MulAction Matrix

variable {K Γ M : Type} [Field K] [Field M] [Algebra K M] {V : ValuationSubring M} {u : M}

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι M}

theorem coe_det (hA : ∀ i j, A i j ∈ V) : ((of fun i j => (⟨A i j, hA i j⟩ : V)).det : M) = A.det :=
  V.subtype.map_det _

theorem det_le_one (hA : ∀ i j, A i j ∈ V) : V.valuation A.det ≤ 1 := coe_det hA ▸ V.valuation_le_one _

theorem det_sub_lt_one (hA : ∀ i j, A i j ∈ V) (h : ∀ i j, V.valuation (A i j - B i j) < 1) :
    V.valuation (A.det - B.det) < 1 := by
  rw [← coe_det hA, ← coe_det fun i j => mem_of_sub_lt_one (hA i j) (h i j), ← residue_eq_iff,
    RingHom.map_det, RingHom.map_det]
  exact congrArg det (Matrix.ext fun i j => residue_eq_iff.2 (h i j))

theorem det_le_of_congr {β : Type} [Finite β] [Nonempty ι] (κ : ι → β) (hA : ∀ i j, A i j ∈ V)
    (h0 : u ≠ 0) (h1 : V.valuation u ≤ 1)
    (h : ∀ i i', κ i = κ i' → ∀ j, V.valuation (A i j - A i' j) ≤ V.valuation u) :
    V.valuation A.det * V.valuation u ^ Nat.card β ≤ V.valuation u ^ Nat.card ι := by
  obtain ⟨φ, hκ, hφ⟩ : ∃ φ : ι → ι, (∀ i, κ (φ i) = κ i) ∧ ∀ i i', κ i = κ i' → φ i = φ i' :=
    ⟨fun i => κ.invFun (κ i), fun i => Function.invFun_eq ⟨i, rfl⟩, fun _ _ => congrArg _⟩
  let L : Matrix ι ι M := of fun i k => if k = φ i then if φ i = i then 0 else 1 else 0
  let E : Matrix ι ι M := of fun i j => if φ i = i then A i j else (A i j - A (φ i) j) / u
  have e : A = (1 + L) * of fun i j => (if φ i = i then 1 else u) * E i j := by
    ext i j
    rw [add_mul, one_mul, Matrix.add_apply, mul_apply, Fintype.sum_eq_single (φ i) fun k hk => by simp [L, hk]]
    by_cases hi : φ i = i <;> simp [L, E, hi, hφ _ _ (hκ i), mul_div_cancel₀ _ h0]
  have hL := det_le_one (V := V) (A := 1 + L) fun i j => by
    simp only [Matrix.add_apply, one_apply, L, of_apply]
    apply add_mem <;> split_ifs <;> simp
  have hE := det_le_one (V := V) (A := E) fun i j => by
    simp only [E, of_apply]
    split_ifs
    exacts [hA i j, (valuation_le_iff_div_mem h0).1 (h _ _ (hκ i).symm j)]
  have : V.valuation A.det ≤ V.valuation u ^ Finset.card {i | ¬ φ i = i} := by
    rw [congrArg det e, det_mul, det_mul_column, map_mul, map_mul]
    refine (mul_le_of_le_one_left' hL).trans ((mul_le_of_le_one_right' hE).trans ?_)
    simp [Finset.prod_ite]
  refine (mul_le_mul' this le_rfl).trans ?_
  rw [← pow_add]
  refine pow_le_pow_right_of_le_one' h1 ?_
  have le := Nat.card_le_card_of_injective (fun i : {i // φ i = i} => κ i)
    fun i j e => Subtype.ext (i.2.symm.trans ((hφ _ _ e).trans j.2))
  have := Finset.card_filter_add_card_filter_not (s := .univ) fun i => φ i = i
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at le
  rw [Finset.card_univ, Fintype.card_eq_nat_card] at this
  omega

end

variable [Group Γ] [MulSemiringAction Γ M] [Fintype Γ] [DecidableEq Γ]

def conjugateDet (f : Γ → M) : M := (of fun g i : Γ => g • f i).det

theorem smul_discriminant (g : Γ) (f : Γ → M) : g • conjugateDet f ^ 2 = conjugateDet f ^ 2 := by
  have : g • conjugateDet f = ((of fun g i : Γ => g • f i).submatrix (Equiv.mulLeft g) id).det :=
    ((MulSemiringAction.toRingHom Γ M g).map_det _).trans (congrArg det (by ext; simp [mul_smul]))
  rw [smul_pow', this, det_permute]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.mulLeft g)) with e | e <;> simp [e, conjugateDet]

namespace IsCover
variable [TopologicalSpace Γ] [IsTopologicalGroup Γ] [FaithfulSMul Γ M] [IsAlgClosed K]
  (h : IsCover K Γ u) (hu : IsParameter K V u) (tame : V.valuation (Nat.card (stabilizer Γ V) : M) = 1)
  {f : Γ → M} (hf : ∀ (g : Γ) i, g • f i ∈ V)
include h hu tame hf

theorem exists_factorisation :
    ∃ (n : ℕ) (ε : Γ ≃ Fin (n + 1) × Γ ⧸ stabilizer Γ V) (B C : Matrix Γ Γ M),
    (of fun g i : Γ => g • f i) = B * C ∧ (∀ r i, B r i ∈ V) ∧
    V.valuation B.det ^ 2 = V.valuation u ^ (n * (stabilizer Γ V).index) ∧
    (∀ r i, C r i ∈ V ∧ ∀ s : stabilizer Γ V, s • C r i = C r i) ∧
    ∀ r i, (ε r).1 = 0 → V.valuation ((ε r).2.out⁻¹ • f i - C r i) < 1 := by
  classical
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.card_pos (α := stabilizer Γ V)).ne'
  have σ : Fin (n + 1) ≃ stabilizer Γ V := (Finite.equivFinOfCardEq hn).symm
  obtain ⟨π, π1, hπ, H⟩ := h.exists_integral_basis hu tame σ
  choose a ha sum using fun (c : Γ ⧸ stabilizer Γ V) i => H _ (hf c.out⁻¹ i)
  obtain ⟨ε, hε⟩ : ∃ ε : Fin (n + 1) × Γ ⧸ stabilizer Γ V ≃ Γ, ∀ p, ε p = σ p.1 * p.2.out⁻¹ := by
    refine ⟨.ofBijective (fun p => σ p.1 * p.2.out⁻¹)
      (Function.Surjective.bijective_of_nat_card_le (fun g => ?_) ?_), fun _ => rfl⟩
    · obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul (stabilizer Γ V) g⁻¹
      exact ⟨(σ.symm s, (g⁻¹ : Γ)), by simp [hs]⟩
    · rw [Nat.card_prod, Nat.card_congr σ]
      exact (Subgroup.card_mul_index _).le
  refine ⟨n, ε.symm, (blockDiagonal fun _ => vandermonde (σ · • π)).submatrix ε.symm ε.symm,
    of fun r i => a (ε.symm r).2 i (ε.symm r).1, ?_, fun r i => ?_, ?_, fun r i => ha _ _ _,
    fun r i hr => ?_⟩
  · ext g i
    obtain ⟨p, rfl⟩ := ε.surjective g
    rw [mul_apply, ← ε.sum_comp]
    simp only [of_apply, submatrix_apply, Equiv.symm_apply_apply]
    simpa [Fintype.sum_prod_type, blockDiagonal_apply, hε, mul_smul, Subgroup.smul_def] using
      sum p.2 i (σ p.1)
  · rw [submatrix_apply, blockDiagonal_apply]
    split_ifs
    exacts [pow_mem (V.mem_of_valuation_le_one _ ((h.valuation_smul _ _).trans_le π1.le)) _, zero_mem _]
  · rw [det_submatrix_equiv_self, det_blockDiagonal, Finset.prod_const, map_pow, pow_right_comm, hπ,
      pow_mul, Finset.card_univ, Fintype.card_eq_nat_card, Subgroup.index]
  · have := sum (ε.symm r).2 i 1
    simp only [one_smul, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul] at this
    rw [of_apply, hr, this, add_sub_cancel_left]
    refine V.valuation.map_sum_lt one_ne_zero fun j _ => ?_
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 (ha _ _ _).1)).trans_lt
      (pow_lt_one₀ zero_le π1 (by simp))

theorem discriminant_le (H : Subgroup Γ)
    (hH : ∀ k ∈ H, ∀ (g : Γ) i, V.valuation (k • g • f i - g • f i) < 1) :
    V.valuation (conjugateDet f) ^ 2 * V.valuation u ^ (2 * H.index) ≤
      V.valuation u ^ (Nat.card Γ + (stabilizer Γ V).index) := by
  obtain ⟨n, ε, B, C, e, -, hB, hC, first⟩ := h.exists_factorisation hu tame hf
  have key := det_le_of_congr (V := V) (A := C) (β := (Γ ⧸ H) ⊕ Fin n × Γ ⧸ stabilizer Γ V)
    (fun r => if k : (ε r).1 = 0 then .inl ((ε r).2.out : Γ) else .inr ((ε r).1.pred k, (ε r).2))
    (fun r i => (hC r i).1) hu.ne_zero hu.lt_one.le fun r r' k i => by
    split_ifs at k with hr hr' hr'
    · refine h.le_of_fixed hu (fun s => by rw [smul_sub, (hC r i).2, (hC r' i).2]) ?_
      have := hH _ (QuotientGroup.eq.1 (Sum.inl_injective k)) (ε r').2.out⁻¹ i
      rw [smul_smul, mul_inv_cancel_right] at this
      simpa using V.valuation.map_sub_lt (V.valuation.map_add_lt this (first r' i hr')) (first r i hr)
    · obtain rfl : r = r' := ε.injective (Prod.ext_iff.2 (by simpa using k))
      simp
  have card : Nat.card Γ = (n + 1) * (stabilizer Γ V).index := by
    rw [Nat.card_congr ε, Nat.card_prod, Nat.card_fin, Subgroup.index]
  rw [Nat.card_sum, Nat.card_prod, Nat.card_fin, ← Subgroup.index, ← Subgroup.index] at key
  rw [conjugateDet, e, det_mul, map_mul, mul_pow, hB, mul_comm _ (V.valuation C.det ^ 2),
    ← mul_le_mul_iff_left₀ (pow_pos hu.pos (n * (stabilizer Γ V).index))]
  have := pow_le_pow_left' key 2
  simp only [mul_pow, ← pow_mul, mul_assoc, ← pow_add, card] at this ⊢
  exact (le_of_eq (by congr 2; ring)).trans (this.trans_eq (by congr 1; ring))

theorem discriminant_eq_or (hK : ∀ c, algebraMap K M c ∈ V) :
    V.valuation (conjugateDet f) ^ 2 * V.valuation u ^ (stabilizer Γ V).index =
      V.valuation u ^ Nat.card Γ ∨
    ∃ c : Γ → K, c ≠ 0 ∧ ∀ g : Γ, V.valuation (∑ i, g • f i * algebraMap K M (c i)) ≤ V.valuation u := by
  obtain ⟨n, ε, B, C, e, hV, hB, hC, -⟩ := h.exists_factorisation hu tame hf
  choose C₀ near using fun r i => exists_constant hu.ne (h.isAlgebraic.1 _) (hC r i).1
  rcases (det_le_one fun r i => (hC r i).1).eq_or_lt with one | lt
  · left
    rw [conjugateDet, e, det_mul, map_mul, one, mul_one, hB, ← pow_add, Nat.card_congr ε, Nat.card_prod,
      Nat.card_fin, Subgroup.index, add_one_mul]
  have := (lt_one_congr (det_sub_lt_one (B := (algebraMap K M).mapMatrix (of C₀))
    (fun r i => (hC r i).1) near)).1 lt
  rw [← RingHom.map_det, ← V.mem_nonunits_iff, V.mem_nonunits_iff_or, ← map_inv₀, map_eq_zero] at this
  obtain ⟨c, c0, hc⟩ := exists_mulVec_eq_zero_iff.2 (this.resolve_right (not_not.2 (hK _)))
  refine .inr ⟨c, c0, fun g => ?_⟩
  change V.valuation (((of fun g i : Γ => g • f i) *ᵥ fun i => algebraMap K M (c i)) g) ≤ _
  rw [e, ← mulVec_mulVec]
  refine V.valuation.map_sum_le fun r _ => ?_
  rw [map_mul]
  refine (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (hV g r))).trans ?_
  have : (C *ᵥ fun i => algebraMap K M (c i)) r =
      ∑ i, (C r i - algebraMap K M (C₀ r i)) * algebraMap K M (c i) := by
    have := congrArg (algebraMap K M) (congrFun hc r)
    simp only [mulVec, dotProduct, of_apply, map_sum, map_mul, Pi.zero_apply, map_zero] at this
    simp [sub_mul, this, mulVec, dotProduct]
  rw [this]
  refine V.valuation.map_sum_le fun i _ => ?_
  rw [map_mul]
  exact (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 (hK _))).trans <| h.le_of_fixed hu
    (fun s => by rw [smul_sub, (hC r i).2, Subgroup.smul_def, h.smul_constant]) (near r i)

end IsCover
end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Line.Disc
