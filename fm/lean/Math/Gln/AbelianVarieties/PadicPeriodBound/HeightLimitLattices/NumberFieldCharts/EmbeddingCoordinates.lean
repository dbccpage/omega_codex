import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Heights.Laws

open Matrix NumberField
noncomputable section
namespace HeightLimitLattices
open AbcFoundations Fintype
variable {L : Type} [Field L] [NumberField L] {G P : Type} [Fintype G] [Fintype P]

def ev4 (σ : L →+* ℂ) (x : G × B L → ℝ) (g : G) : ℂ := ∑ b, (x (g, b) : ℂ) * σ (integralBasis L b)
def nsq (σ : L →+* ℂ) (x : G × B L → ℝ) : ℝ := ∑ g, ‖ev4 σ x g‖ ^ 2
theorem embeddingNormSq_nonneg (σ : L →+* ℂ) (x : G × B L → ℝ) : 0 ≤ nsq σ x := by unfold nsq; positivity
open Classical in
def blk {R : Type} [Zero R] (G : Type) (m : Matrix (B L) (B L) R) : Matrix (G × B L) (G × B L) R :=
  fun p q => if p.1 = q.1 then m p.2 q.2 else 0
theorem blk_mulVec {R : Type} [CommRing R] (m : Matrix (B L) (B L) R) (x : G × B L → R) (g a) :
    (blk G m *ᵥ x) (g, a) = ∑ b, m a b * x (g, b) := by
  classical
  simp only [mulVec, dotProduct, blk, Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp
omit [Fintype G] in
theorem re_blk (m : Matrix (B L) (B L) ℚ) : re (blk G m) = blk G (re m) := by
  ext p q; by_cases e : p.1 = q.1 <;> simp [re, blk, e]
omit [Fintype G] in
theorem cast_blk (m : Matrix (B L) (B L) ℤ) : intCastMatrix₂ ℚ (blk G m) = blk G (intCastMatrix₂ ℚ m) := by
  ext p q; by_cases e : p.1 = q.1 <;> simp [intCastMatrix₂, blk, e]
theorem blk_inj {m : Matrix (B L) (B L) ℚ} (h : ∀ x, m *ᵥ x = 0 → x = 0) :
    Function.Injective (blk G m).mulVec := by
  intro x y e
  have : blk G m *ᵥ (x - y) = 0 := by rw [mulVec_sub, e, sub_self]
  rw [← sub_eq_zero]
  funext p
  exact congrFun (h (fun b => (x - y) (p.1, b)) (funext fun a =>
    (blk_mulVec m (x - y) p.1 a).symm.trans (congrFun this _))) p.2
omit [Fintype P] in
theorem embeddingMatrix_mulVec_apply (σ : P → L →+* ℂ) (x : G × B L → ℝ) (g p e) :
    (embM σ G *ᵥ x) (g, (p, e)) = realOrImaginaryPart e (ev4 (σ p) x g) := by
  classical
  simp only [mulVec, dotProduct, embM, Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  cases e <;> simp [realOrImaginaryPart, ev4, mul_comm]
theorem euclideanForm_embeddingMatrix_eq_sum_normSq (σ : P → L →+* ℂ) (x : G × B L → ℝ) : euc _ (embM σ G *ᵥ x) = ∑ p, nsq (σ p) x := by
  rw [euclideanForm_apply, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, embeddingMatrix_mulVec_apply, nsq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun g _ => ?_
  rw [Complex.sq_norm]
  simp [realOrImaginaryPart, Complex.normSq_apply, sq, add_comm]
theorem embeddingForm_eq_sum_normSq (x : G × B L → ℝ) : EmbeddingNormSqForm L G x = ∑ σ : L →+* ℂ, nsq σ x := euclideanForm_embeddingMatrix_eq_sum_normSq _ x
def colM (y : B L → L) : Matrix (B L) (B L) ℚ := fun a b => (integralBasis L).repr (y b) a
theorem emb_repr4 (σ : L →+* ℂ) (y : L) :
    ∑ a, (((integralBasis L).repr y a : ℚ) : ℂ) * σ (integralBasis L a) = σ y := by
  conv_rhs => rw [← (integralBasis L).sum_repr y]
  simp [Rat.smul_def]
theorem ev_col (σ : L →+* ℂ) (y : B L → L) (x : G × B L → ℝ) (g : G) :
    ev4 σ (re (blk G (colM y)) *ᵥ x) g = ∑ b, (x (g, b) : ℂ) * σ (y b) := by
  rw [re_blk]
  simp only [ev4, blk_mulVec]
  simp only [re, map_apply, colM]
  push_cast
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← emb_repr4 σ (y b), Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring
open Classical in
abbrev sc (G : Type) (α : L) : Matrix (G × B L) (G × B L) ℚ := ratM (diagonal fun _ : G => α)
omit [Fintype G] in
theorem sc_eq (α : L) : sc G α = blk G (colM fun b => α * integralBasis L b) := by
  ext p q; by_cases e : p.1 = q.1 <;> simp [ratM, blk, colM, diagonal_apply, e]
theorem normSqAt_scalar_mulVec (σ : L →+* ℂ) (α : L) (x : G × B L → ℝ) : nsq σ (re (sc G α) *ᵥ x) = ‖σ α‖ ^ 2 * nsq σ x := by
  simp only [nsq, sc_eq, ev_col, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← mul_pow, ← norm_mul, ev4, Finset.mul_sum]
  congr 2
  exact Finset.sum_congr rfl fun b _ => by rw [map_mul]; ring
theorem normSqAt_congr_infinitePlace {σ τ : L →+* ℂ} (h : InfinitePlace.mk σ = InfinitePlace.mk τ) (x : G × B L → ℝ) :
    nsq σ x = nsq τ x := by
  rcases InfinitePlace.mk_eq_iff.1 h with rfl | rfl
  · rfl
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Complex.norm_conj (ev4 σ x g)]
  simp [ev4]
theorem card_B : card (B L) = Module.finrank ℚ L := (Module.finrank_eq_card_basis (integralBasis L)).symm
theorem card_emb : card (L →+* ℂ) = card (B L) := (Embeddings.card L ℂ).trans card_B.symm
theorem card_B_pos : 0 < card (B L) := card_B (L := L) ▸ Module.finrank_pos
theorem log_norm {α : L} (h : α ≠ 0) : Real.log |(Algebra.norm ℚ α : ℝ)| = ∑ σ : L →+* ℂ, Real.log ‖σ α‖ := by
  rw [← Real.log_prod (fun σ _ => by simpa using h)]
  congr 1
  have := congr_arg (‖·‖) (Algebra.norm_eq_prod_embeddings ℚ ℂ α)
  simp only [eq_ratCast, Complex.norm_ratCast, norm_prod] at this
  rw [this]
  exact (Fintype.prod_equiv (RingHom.equivRatAlgHom L ℂ) _ _ fun _ => rfl).symm
open Classical in
theorem sum_above {σ : P → L →+* ℂ} (h : Places σ) (f : (L →+* ℂ) → ℝ)
    (hf : ∀ a b, InfinitePlace.mk a = InfinitePlace.mk b → f a = f b) :
    ∑ τ, (if ∃ p, InfinitePlace.mk τ = InfinitePlace.mk (σ p) then f τ else 0) = 2 * ∑ p, f (σ p) := by
  have e : ∀ τ, (if ∃ p, InfinitePlace.mk τ = InfinitePlace.mk (σ p) then f τ else 0) =
      ∑ p, if InfinitePlace.mk τ = InfinitePlace.mk (σ p) then f (σ p) else 0 := fun τ => by
    split_ifs with c
    · obtain ⟨p, hp⟩ := c
      rw [Finset.sum_eq_single p (fun q _ hq => if_neg fun e => hq (h.2 (e.symm.trans hp))) (by simp), if_pos hp,
        hf _ _ hp]
    · exact (Finset.sum_eq_zero fun p _ => if_neg fun e => c ⟨p, e⟩).symm
  simp only [e]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, InfinitePlace.card_filter_mk_eq, InfinitePlace.mult,
    if_neg (by rw [InfinitePlace.isReal_mk_iff]; exact h.1 p)]
  simp

end HeightLimitLattices
