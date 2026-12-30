import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.UniformisersDigits
noncomputable section
open Filter Topology
namespace ArtinSoluble.C.Rec.LF
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]

def conj (b : Emb p K → K) : Matrix (Emb p K) (Emb p K) ℂ_[p] := .of fun σ τ => σ (b τ)

theorem norm_det_conj (b : Module.Basis (Emb p K) ℚ_[p] K) (hb : ∀ a : K, ‖a‖ ≤ 1 ↔ ∀ τ, ‖b.repr a τ‖ ≤ 1) :
    ‖(conj b).det‖ = rootDisc p K := by
  refine Eq.symm (IsGreatest.csSup_eq ⟨⟨fun τ => ⟨b τ, (hb _).2 fun σ => ?_⟩, rfl⟩, ?_⟩)
  · rw [b.repr_self_apply]; split_ifs <;> simp
  rintro _ ⟨c, rfl⟩
  let A : Matrix (Emb p K) (Emb p K) (padicComplexIntegers₄ p) := .of fun σ τ =>
    ⟨algebraMap _ _ (b.repr (c τ) σ), (norm_algebraMap' _ _).trans_le ((hb _).1 (c τ).2 σ)⟩
  have : (Matrix.of fun σ τ : Emb p K => σ (c τ)) = conj b * (padicComplexIntegers₄ p).subtype.mapMatrix A := by
    ext σ τ
    rw [Matrix.of_apply, ← b.sum_repr (c τ), map_sum, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, Algebra.smul_def, mul_comm]; rfl
  dsimp only
  rw [this, Matrix.det_mul, ← RingHom.map_det, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) A.det.2

theorem exists_different (U : Unif p K) : ∃ m : ℕ, rootDisc p K ^ 2 * (p ^ U.f) ^ m = 1 ∧
    ∀ y : K, (∀ a : K, ‖a‖ ≤ 1 → ‖Algebra.trace ℚ_[p] K (a * y)‖ ≤ 1) ↔ ‖U.π‖ ^ m * ‖y‖ ≤ 1 := by
  obtain ⟨b, hb⟩ := exists_basis p K
  let S := {y : K | ∀ a : K, ‖a‖ ≤ 1 → ‖Algebra.trace ℚ_[p] K (a * y)‖ ≤ 1}
  have hS (y : K) : y ∈ S ↔ ∀ τ, ‖b.traceDual.repr y τ‖ ≤ 1 := by
    simp only [Module.Basis.traceDual_repr_apply, Algebra.traceForm_apply, mul_comm y]
    refine ⟨fun h τ => h _ ((hb _).2 fun σ => ?_), fun h a ha => ?_⟩
    · rw [b.repr_self_apply]; split_ifs <;> simp
    rw [← b.sum_repr a, Finset.sum_mul, map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun τ _ => ?_
    rw [smul_mul_assoc, map_smul, norm_smul]
    exact mul_le_one₀ ((hb a).1 ha τ) (norm_nonneg _) (h τ)
  have h1 : 1 ∈ S := fun a ha => by
    rw [mul_one, ← norm_algebraMap' ℂ_[p], trace_eq_sum_embeddings]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun τ _ => (norm_emb τ a).trans_le ha
  have hc : IsCompact S := by
    convert b.traceDual.equivFunL.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall 0 1)
    ext y
    rw [hS, Set.mem_preimage, mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]; rfl
  obtain ⟨d, hd, hm⟩ := hc.exists_isMaxOn (f := norm) ⟨1, h1⟩ (by fun_prop)
  have d1 : 1 ≤ ‖d‖ := by simpa using hm h1
  have d0 : 0 < ‖d‖ := one_pos.trans_le d1
  have dne := norm_pos_iff.1 d0
  have hS' (y : K) : y ∈ S ↔ ‖y‖ ≤ ‖d‖ := ⟨fun h => hm h, fun h a ha => by
    simpa [dne] using hd (a * y / d) (by
      rw [norm_div, div_le_one d0, norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans h)⟩
  obtain ⟨m, hm⟩ := exists_pow U.ne U.lt U.max (inv_ne_zero dne) (by simpa using inv_le_one_of_one_le₀ d1)
  rw [norm_inv] at hm
  refine ⟨m, ?_, fun y => (hS' y).trans (by rw [← hm, inv_mul_le_iff₀ d0, mul_one])⟩
  let c := b.traceDual.map ((LinearEquiv.smulOfNeZero K K d dne).restrictScalars ℚ_[p]).symm
  have e1 := norm_det_conj c fun a => Iff.trans (by rw [hS', norm_mul, mul_le_iff_le_one_right d0]) (hS (d * a))
  have e2 : conj c = .of fun σ τ => σ d⁻¹ * conj b.traceDual σ τ := by ext σ τ; exact map_mul σ d⁻¹ _
  have e3 : (conj b.traceDual).transpose * conj b = 1 := by
    ext σ τ
    simp only [Matrix.mul_apply, conj, Matrix.transpose_apply, Matrix.of_apply, ← map_mul]
    rw [← trace_eq_sum_embeddings, b.trace_traceDual_mul, Matrix.one_apply]
    by_cases h : σ = τ <;> simp [h, eq_comm]
  have e4 := congrArg (‖·.det‖) e3
  simp only [Matrix.det_mul, Matrix.det_transpose, norm_mul, norm_det_conj b hb, Matrix.det_one, norm_one] at e4
  rw [e2, Matrix.det_mul_column, norm_mul, norm_prod] at e1
  simp only [norm_emb, norm_inv, hm, Finset.prod_const, Finset.card_univ, card_emb] at e1
  rw [sq]
  nth_rw 1 [← e1]
  rw [mul_assoc _ ‖_‖, e4, mul_one, pow_right_comm, ← mul_pow, U.norm_pow, one_pow]

theorem rootDisc_pos : 0 < rootDisc p K := by
  obtain ⟨m, hm, -⟩ := exists_different (nonempty_unif p K).some
  refine (Real.iSup_nonneg fun _ => norm_nonneg _).lt_of_ne' fun (h : rootDisc p K = 0) => ?_
  simp [h] at hm

variable (z : P.Roots p)

def ee : AddChar ℚ_[p] ℂ_[p] where
  toFun x := algebraMap (PadicAlgCl p) ℂ_[p] (z.e (.ofAdd x))
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by rw [ofAdd_add, map_mul, Units.val_mul, map_mul]

theorem standardAddChar_eq_one_iff {x : ℚ_[p]} : ee z x = 1 ↔ ‖x‖ ≤ 1 :=
  (map_eq_one_iff _ (algebraMap (PadicAlgCl p) ℂ_[p]).injective).trans (Units.val_eq_one.trans (z.ker x))

theorem psi_eq (a : K) : psi z a = ee z (Algebra.trace ℚ_[p] K a) := rfl

theorem psi_add (a b : K) : psi z (a + b) = psi z a * psi z b := by
  simp only [psi_eq, map_add, AddChar.map_add_eq_mul]

theorem psi_eq_one {a : K} (h : ‖a‖ ≤ 1) : psi z a = 1 := by
  rw [psi_eq, standardAddChar_eq_one_iff, ← norm_algebraMap' ℂ_[p], trace_eq_sum_embeddings]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun τ _ => (norm_emb τ a).trans_le h

theorem isLocallyConstant_addChar {F : Type} [NormedField F] (ψ : AddChar F ℂ_[p]) (h : ∀ᶠ a in 𝓝 0, ψ a = 1) :
    IsLocallyConstant ψ := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  rw [← map_add_left_nhds_zero, eventually_map]
  exact h.mono fun a ha => by rw [AddChar.map_add_eq_mul, ha, mul_one]

theorem isLocallyConstant_standardAddChar : IsLocallyConstant (ee z) := isLocallyConstant_addChar _
  (mem_of_superset (Metric.closedBall_mem_nhds 0 one_pos) fun _ h => (standardAddChar_eq_one_iff z).2 (mem_closedBall_zero_iff.1 h))

theorem isLocallyConstant_psi : IsLocallyConstant (psi (K := K) z) :=
  (isLocallyConstant_standardAddChar z).comp_continuous (Algebra.trace ℚ_[p] K).continuous_of_finiteDimensional

theorem exists_ann (U : Unif p K) : ∃ m : ℕ, rootDisc p K ^ 2 * (p ^ U.f) ^ m = 1 ∧
    ∀ (j : ℤ) (y : K), (∀ a : K, ‖a‖ ≤ ‖U.π‖ ^ j → psi z (a * y) = 1) ↔ ‖y‖ ≤ ‖U.π‖ ^ (-(m + j)) := by
  have π0 := norm_pos_iff.2 U.ne
  obtain ⟨m, h, hm⟩ := exists_different U
  refine ⟨m, h, fun j y => ?_⟩
  have := hm (U.π ^ j * y)
  rw [norm_mul, norm_zpow, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ π0.ne', ← le_inv_mul_iff₀ (by positivity), mul_one,
    ← zpow_neg] at this
  rw [← this, (mul_right_surjective₀ (zpow_ne_zero j U.ne)).forall]
  simp only [norm_mul, norm_zpow, mul_le_iff_le_one_left (zpow_pos π0 j), psi_eq, standardAddChar_eq_one_iff, mul_assoc]

theorem exists_eq_standardAddChar_mul (ψ : AddChar ℚ_[p] ℂ_[p]) (h : ∀ᶠ a in 𝓝 0, ψ a = 1) : ∃ y, ∀ a, ψ a = ee z (a * y) := by
  have ce := (isLocallyConstant_standardAddChar z).continuous
  have cψ := (isLocallyConstant_addChar ψ h).continuous
  let S (a : ℚ_[p]ˣ) := {y | ψ a = ee z (a * y)}
  have cl (a) : IsClosed (S a) := isClosed_eq continuous_const (by fun_prop)
  have ne (a) : (S a).Nonempty := by
    have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (norm_p_lt p ℚ_[p])).mul_const (a : ℚ_[p])
    rw [zero_mul] at this
    obtain ⟨k, hk⟩ := (this.eventually h).exists
    have key (l : ℕ) : ee z (p ^ k)⁻¹ ^ l = 1 ↔ p ^ k ∣ l := by
      rw [← AddChar.map_nsmul_eq_pow, standardAddChar_eq_one_iff, nsmul_eq_mul, ← div_eq_mul_inv, norm_div,
        div_le_one (norm_pos_iff.2 (pow_ne_zero _ (p_ne p _))), Padic.norm_p_pow, ← Int.cast_natCast,
        Padic.norm_int_le_pow_iff_dvd]
      norm_cast
    have : IsPrimitiveRoot (ee z (p ^ k)⁻¹) (p ^ k) := ⟨(key _).2 dvd_rfl, fun l => (key l).1⟩
    obtain ⟨i, -, hi⟩ := this.eq_pow_of_pow_eq_one (ξ := ψ a) (by rw [← AddChar.map_nsmul_eq_pow]; simpa using hk)
    exact ⟨i • (p ^ k : ℚ_[p])⁻¹ / a, show _ = _ by rw [mul_div_cancel₀ _ a.ne_zero, AddChar.map_nsmul_eq_pow, hi]⟩
  have mono (a b : ℚ_[p]ˣ) (hab : ‖(a : ℚ_[p])‖ ≤ ‖(b : ℚ_[p])‖) : S b ⊆ S a := fun y (hy : _ = _) => by
    have cv : Continuous fun c : ℤ_[p] => (c : ℚ_[p]) := continuous_subtype_val
    have : ∀ c : ℤ_[p], ψ (c * b) = ee z (c * b * y) := fun c =>
      PadicInt.denseRange_natCast.induction_on c (isClosed_eq (by fun_prop) (by fun_prop)) fun n => by
        rw [PadicInt.coe_natCast, mul_assoc, ← nsmul_eq_mul, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow,
          AddChar.map_nsmul_eq_pow, hy]
    simpa [S] using this ⟨a / b, by rw [norm_div]; exact div_le_one_of_le₀ hab (norm_nonneg _)⟩
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S
    (fun a b => (le_total ‖(a : ℚ_[p])‖ ‖(b : ℚ_[p])‖).elim (fun h => ⟨b, mono _ _ h, subset_rfl⟩)
      fun h => ⟨a, subset_rfl, mono _ _ h⟩) ne (fun a => by
      obtain ⟨y, hy⟩ := ne a
      refine (isCompact_closedBall y (1 / ‖(a : ℚ_[p])‖)).of_isClosed_subset (cl a) fun x hx => ?_
      rw [mem_closedBall_iff_norm, le_div_iff₀' (norm_pos_iff.2 a.ne_zero), ← norm_mul, ← standardAddChar_eq_one_iff z, mul_sub,
        AddChar.map_sub_eq_div, ← hx, ← hy, div_self (ψ.val_isUnit _).ne_zero]) cl
  refine ⟨y, fun a => ?_⟩
  obtain rfl | a0 := eq_or_ne a 0
  · simp
  · exact Set.mem_iInter.1 hy (.mk0 a a0)

theorem existsUnique_psi (ψ : AddChar K ℂ_[p]) (h : ∀ᶠ a in 𝓝 0, ψ a = 1) : ∃! y : K, ∀ a, ψ a = psi z (a * y) := by
  refine existsUnique_of_exists_of_unique ?_ fun x y hx hy => ?_
  · let b := Module.finBasis ℚ_[p] K
    have key (i) : ∃ y, ∀ c : ℚ_[p], ψ (c • b i) = ee z (c * y) :=
      exists_eq_standardAddChar_mul z (ψ.compAddMonoidHom (LinearMap.toSpanSingleton ℚ_[p] K (b i)).toAddMonoidHom)
        (((by fun_prop : Continuous fun c : ℚ_[p] => c • b i).tendsto' 0 0 (by simp)).eventually h)
    choose y hy using key
    obtain ⟨x, rfl⟩ := b.traceDual.equivFun.surjective y
    refine ⟨x, fun a => ?_⟩
    rw [← b.sum_repr a]
    refine Finset.sum_induction _ (fun a => ψ a = psi z (a * x)) (fun a c ha hc => ?_) (by simp [psi_eq]) fun i _ => ?_
    · rw [AddChar.map_add_eq_mul, add_mul, psi_add, ha, hc]
    · simp [hy, psi_eq, mul_comm x]
  · by_contra ne
    obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm ℚ_[p]
    obtain ⟨a, rfl⟩ := Algebra.trace_surjective ℚ_[p] K c
    obtain ⟨a, rfl⟩ := mul_right_surjective₀ (sub_ne_zero.2 ne) a
    refine hc.not_ge ((standardAddChar_eq_one_iff z).1 ?_)
    dsimp only
    rw [mul_sub, map_sub, AddChar.map_sub_eq_div, ← psi_eq, ← psi_eq, ← hx, ← hy, div_self (ψ.val_isUnit _).ne_zero]

end ArtinSoluble.C.Rec.LF
