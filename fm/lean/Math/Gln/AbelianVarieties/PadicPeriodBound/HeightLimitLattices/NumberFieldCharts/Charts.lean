import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.ComplexReduction.Basic

open Matrix NumberField
noncomputable section
namespace HeightLimitLattices
open AbcFoundations
variable {L : Type} [Field L] [NumberField L] {G G' G'' P : Type}

theorem realImagPart_sum {J : Type} (e : Bool) (s : Finset J) (f : J → ℂ) : realOrImaginaryPart e (∑ j ∈ s, f j) = ∑ j ∈ s, realOrImaginaryPart e (f j) := by
  cases e <;> simp [realOrImaginaryPart]
theorem realImagPart_mul_real (e : Bool) (z : ℂ) (a : ℝ) : realOrImaginaryPart e (z * a) = realOrImaginaryPart e z * a := by cases e <;> simp [realOrImaginaryPart]
theorem realImagPart_add (e : Bool) (z w : ℂ) : realOrImaginaryPart e (z + w) = realOrImaginaryPart e z + realOrImaginaryPart e w := by cases e <;> simp [realOrImaginaryPart]
theorem realImagPart_sub (e : Bool) (z w : ℂ) : realOrImaginaryPart e (z - w) = realOrImaginaryPart e z - realOrImaginaryPart e w := by cases e <;> simp [realOrImaginaryPart]
theorem realImagPart_mul_eq_sum (e : Bool) (z w : ℂ) :
    realOrImaginaryPart e (z * w) = ∑ e' : Bool, realOrImaginaryPart e (z * (if e' then Complex.I else 1)) * realOrImaginaryPart e' w := by
  cases e <;> simp [realOrImaginaryPart] <;> ring

def cx (v : G × (P × Bool) → ℝ) (p : P) (g : G) : ℂ := ⟨v (g, p, false), v (g, p, true)⟩
theorem realImagPart_complexVector (v : G × (P × Bool) → ℝ) (g p e) : realOrImaginaryPart e (cx v p g) = v (g, p, e) := by cases e <;> rfl
theorem complexCoordinate_eq_of_re_im {v : G × (P × Bool) → ℝ} {p g z} (h : ∀ e, v (g, p, e) = realOrImaginaryPart e z) : cx v p g = z :=
  Complex.ext (h false) (h true)
theorem euclideanForm_eq_sum_normSq_complexVector [Fintype G] [Fintype P] (v : G × (P × Bool) → ℝ) : euc _ v = ∑ p, ∑ g, ‖cx v p g‖ ^ 2 := by
  rw [euclideanForm_apply, Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply, Fintype.sum_bool]
  simp only [cx]; ring
theorem realMatrixOfComplexFamily_mulVec [Fintype G] [Fintype P] (t : P → Matrix G' G ℂ) (v : G × (P × Bool) → ℝ) (g p e) :
    (realMatrixOfComplexFamily t *ᵥ v) (g, p, e) = realOrImaginaryPart e ((t p *ᵥ cx v p) g) := by
  simp only [mulVec, dotProduct, realImagPart_sum, Fintype.sum_prod_type, realMatrixOfComplexFamily]
  refine Finset.sum_congr rfl fun g' _ => ?_
  rw [Finset.sum_eq_single p (fun q _ hq => by simp [hq.symm]) (by simp), realImagPart_mul_eq_sum]
  simp only [realImagPart_complexVector, if_true]
theorem complexVector_realMatrixOfComplexFamily_mulVec [Fintype G] [Fintype P] (t : P → Matrix G' G ℂ) (v : G × (P × Bool) → ℝ) (p) :
    cx (realMatrixOfComplexFamily t *ᵥ v) p = t p *ᵥ cx v p := funext fun g => complexCoordinate_eq_of_re_im fun e => realMatrixOfComplexFamily_mulVec t v g p e

def ev (τ : L →+* ℂ) (x : G × B L → ℝ) (g : G) : ℂ := ∑ b, τ (integralBasis L b) * x (g, b)
theorem embeddingMatrix_mulVec [Fintype G] (σ : P → L →+* ℂ) (x : G × B L → ℝ) (g p e) :
    (embM σ G *ᵥ x) (g, p, e) = realOrImaginaryPart e (ev (σ p) x g) := by
  simp only [mulVec, dotProduct, ev, realImagPart_sum, Fintype.sum_prod_type, embM]
  rw [Finset.sum_eq_single g (fun q _ hq => by simp [hq.symm]) (by simp)]
  simp only [realImagPart_mul_real, if_true]
theorem complexVector_embeddingMatrix_mulVec [Fintype G] (σ : P → L →+* ℂ) (x : G × B L → ℝ) (p) : cx (embM σ G *ᵥ x) p = ev (σ p) x :=
  funext fun g => complexCoordinate_eq_of_re_im fun e => embeddingMatrix_mulVec σ x g p e
theorem euclideanForm_embeddingMatrix_mulVec [Fintype G] [Fintype P] (σ : P → L →+* ℂ) (x : G × B L → ℝ) :
    euc _ (embM σ G *ᵥ x) = ∑ p, ∑ g, ‖ev (σ p) x g‖ ^ 2 := by simp only [euclideanForm_eq_sum_normSq_complexVector, complexVector_embeddingMatrix_mulVec]
theorem QL_apply [Fintype G] (x : G × B L → ℝ) : EmbeddingNormSqForm L G x = ∑ τ : L →+* ℂ, ∑ g, ‖ev τ x g‖ ^ 2 := euclideanForm_embeddingMatrix_mulVec _ x
theorem ev_conj (τ : L →+* ℂ) (x : G × B L → ℝ) (g) :
    ev (ComplexEmbedding.conjugate τ) x g = (starRingEnd ℂ) (ev τ x g) := by
  simp [ev]
theorem emb_repr (τ : L →+* ℂ) (y : L) :
    ∑ b, τ (integralBasis L b) * (((integralBasis L).repr y b : ℝ) : ℂ) = τ y := by
  conv_rhs => rw [← (integralBasis L).sum_repr y, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Rat.smul_def, map_mul, map_ratCast, mul_comm]; norm_cast
theorem eval_rationalMatrix_mulVec [Fintype G] (τ : L →+* ℂ) (θ : Matrix G' G L) (x : G × B L → ℝ) :
    ev τ (re (ratM θ) *ᵥ x) = θ.map τ *ᵥ ev τ x := by
  ext g
  simp only [ev, mulVec, dotProduct, re, ratM, map_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g' _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [← mul_assoc]
  rw [← Finset.sum_mul, emb_repr, map_mul]

theorem embeddingForm_posDef [Fintype G] : (EmbeddingNormSqForm L G).PosDef := fun x hx => by
  refine lt_of_le_of_ne (euclideanForm_nonneg _) fun h => hx ?_
  have h0 : embM (fun σ : L →+* ℂ => σ) G *ᵥ x = 0 := by
    by_contra hne; exact (euclideanForm_posDef _ hne).ne h
  ext ⟨g, b⟩
  have := Fintype.linearIndependent_iff.1 (canonicalEmbedding.latticeBasis L).linearIndependent
    (fun b => (x (g, b) : ℂ)) (by
      ext τ
      have e := congrFun (complexVector_embeddingMatrix_mulVec (fun σ : L →+* ℂ => σ) x τ) g
      rw [h0] at e
      have e' : ev τ x g = 0 := e.symm
      simpa [ev, mul_comm] using e') b
  simpa using this

omit [NumberField L] in
theorem Places.inj {σ : P → L →+* ℂ} (h : Places σ) : Function.Injective σ := fun _ _ e => h.2 (congrArg _ e)
omit [NumberField L] in
theorem Places.conj_ne {σ : P → L →+* ℂ} (h : Places σ) (p q) : ComplexEmbedding.conjugate (σ p) ≠ σ q := by
  intro e
  obtain rfl : p = q := h.2 (InfinitePlace.mk_eq_iff.2 (.inr e))
  exact h.1 p (ComplexEmbedding.isReal_iff.2 e)

theorem two_mul_euclideanForm_embedding_le [Fintype G] [Fintype P] {σ : P → L →+* ℂ} (h : Places σ) (x) :
    2 * euc _ (embM σ G *ᵥ x) ≤ EmbeddingNormSqForm L G x := by
  classical
  have inj : Function.Injective (Sum.elim σ fun p => ComplexEmbedding.conjugate (σ p)) :=
    h.inj.sumElim (fun p q e => h.inj (star_injective e)) fun p q => (h.conj_ne q p).symm
  rw [euclideanForm_embeddingMatrix_mulVec, QL_apply]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (Finset.univ.map ⟨_, inj⟩)) fun _ _ _ => by positivity)
  rw [Finset.sum_map, Fintype.sum_sum_type]
  simp [ev_conj, two_mul]

theorem exists_near (y : (L →+* ℂ) → ℂ) {ε : ℝ} (hε : 0 < ε) : ∃ α : L, ∀ τ : L →+* ℂ,
    ‖τ α - (y τ + (starRingEnd ℂ) (y (ComplexEmbedding.conjugate τ))) / 2‖ < ε := by
  obtain ⟨c, hc⟩ : ∃ c : B L → ℂ, ∀ τ, y τ = ∑ b, c b * τ (integralBasis L b) :=
    ⟨(canonicalEmbedding.latticeBasis L).repr y, fun τ => by
      have := congrFun ((canonicalEmbedding.latticeBasis L).sum_repr y) τ
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, canonicalEmbedding.latticeBasis_apply,
        canonicalEmbedding.apply_at] using this.symm⟩
  set K : ℝ := ∑ τ : L →+* ℂ, ∑ b, ‖τ (integralBasis L b)‖ with hK
  have K0 : 0 ≤ K := by positivity
  choose q hq using fun b => exists_rat_near (c b).re (show 0 < ε / (K + 1) by positivity)
  refine ⟨∑ b, (q b : L) * integralBasis L b, fun τ => ?_⟩
  have e : τ (∑ b, (q b : L) * integralBasis L b) -
      (y τ + (starRingEnd ℂ) (y (ComplexEmbedding.conjugate τ))) / 2 =
      ∑ b, ((q b - (c b).re : ℝ) : ℂ) * τ (integralBasis L b) := by
    rw [hc, hc, map_sum, map_sum, ← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, map_mul, map_ratCast, ComplexEmbedding.conjugate_coe_eq, Complex.conj_conj,
      Complex.ofReal_sub, Complex.re_eq_add_conj, Complex.ofReal_ratCast]
    ring
  rw [e]
  calc _ ≤ ∑ b, ε / (K + 1) * ‖τ (integralBasis L b)‖ := by
        refine norm_sum_le_of_le _ fun b _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
        exact mul_le_mul_of_nonneg_right (hq b).le (norm_nonneg _)
    _ ≤ ε / (K + 1) * K := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
          (f := fun τ : L →+* ℂ => ∑ b, ‖τ (integralBasis L b)‖) (fun _ _ => by positivity) (Finset.mem_univ τ))
          (by positivity)
    _ < ε := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith

theorem chart_approx [Fintype P] (σ : P → L →+* ℂ) (h : Places σ) (z : P → ℂ) (c ε : ℝ) (hε : 0 < ε) : ∃ α : L,
    (∀ p, ‖σ p α - z p‖ < ε) ∧
      ∀ τ : L →+* ℂ, (∀ p, InfinitePlace.mk τ ≠ InfinitePlace.mk (σ p)) → ‖τ α - c‖ < ε := by
  classical
  obtain ⟨α, hα⟩ := exists_near (fun τ => (∑ p, if τ = σ p then 2 * (z p - c) else 0) + c) hε
  refine ⟨α, fun p => ?_, fun τ hτ => ?_⟩
  · have := hα (σ p)
    simp only [h.conj_ne, h.inj.eq_iff, if_false, Finset.sum_const_zero, zero_add, Complex.conj_ofReal,
      Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
    convert this using 3; ring
  · have := hα τ
    have h1 : ∀ p, τ ≠ σ p := fun p e => hτ p (congrArg _ e)
    have h2 : ∀ p, ComplexEmbedding.conjugate τ ≠ σ p := fun p e => hτ p (InfinitePlace.mk_eq_iff.2 (.inr e))
    simp only [h1, h2, if_false, Finset.sum_const_zero, zero_add, Complex.conj_ofReal] at this
    convert this using 3; ring

theorem ratM_mul [Fintype G'] (θ' : Matrix G'' G' L) (θ : Matrix G' G L) : ratM (θ' * θ) = ratM θ' * ratM θ := by
  ext ⟨g, b⟩ ⟨g', b'⟩
  simp only [ratM, mul_apply, Finset.sum_mul, map_sum, Finsupp.finsetSum_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_assoc]
  generalize θ k g' * integralBasis L b' = y
  conv_lhs => rw [← (integralBasis L).sum_repr y]
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem ext_mulVec {ι κ : Type} [Fintype ι] {a b : Matrix κ ι ℝ} (h : ∀ v, a *ᵥ v = b *ᵥ v) : a = b := by
  classical
  ext k i
  simpa using congrFun (h (Pi.single i 1)) k

theorem chartLaws (L : Type) [Field L] [NumberField L] : ChartLaws L where
  pos _ _ := embeddingForm_posDef
  le _ _ _ _ _ h := two_mul_euclideanForm_embedding_le h
  rat_one G _ := by
    ext ⟨g, b⟩ ⟨g', b'⟩
    by_cases h : g = g'
    · simp only [ratM, one_apply, h, if_true, one_mul, Module.Basis.repr_self, Finsupp.single_apply, Prod.mk.injEq,
        true_and, @eq_comm _ b']
    · simp [ratM, one_apply, h]
  rat_mul := ratM_mul
  rat_add θ θ' := by
    ext p q
    simp only [ratM, Matrix.add_apply, add_mul, map_add, Finsupp.add_apply]
  rat_int θ := ⟨fun p q => (RingOfIntegers.basis L).repr (θ p.1 q.1 * RingOfIntegers.basis L q.2) p.2, by
    ext p q
    have := integralBasis_repr_apply L (θ p.1 q.1 * RingOfIntegers.basis L q.2) p.2
    rw [map_mul, ← integralBasis_apply] at this
    exact this⟩
  real_one G P := by
    ext ⟨g, p, e⟩ ⟨g', p', e'⟩
    by_cases h : g = g' <;> by_cases h' : p = p' <;> cases e <;> cases e' <;> simp [realMatrixOfComplexFamily, realOrImaginaryPart, one_apply, h, h']
  real_mul t' t := ext_mulVec fun v => by
    ext ⟨g, p, e⟩
    rw [← mulVec_mulVec, realMatrixOfComplexFamily_mulVec, realMatrixOfComplexFamily_mulVec, complexVector_realMatrixOfComplexFamily_mulVec, mulVec_mulVec]
  real_sub t t' := by
    ext p q
    simp only [realMatrixOfComplexFamily, Matrix.sub_apply, sub_mul, realImagPart_sub]
    split_ifs <;> simp
  real_bd t h H v := by
    simp only [euclideanForm_eq_sum_normSq_complexVector, complexVector_realMatrixOfComplexFamily_mulVec]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun p _ => H p _
  emb_rat σ θ := ext_mulVec fun v => by
    ext ⟨g, p, e⟩
    rw [← mulVec_mulVec, ← mulVec_mulVec, realMatrixOfComplexFamily_mulVec, embeddingMatrix_mulVec, complexVector_embeddingMatrix_mulVec, eval_rationalMatrix_mulVec]
  approx := chart_approx

end HeightLimitLattices
