import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.NumberFieldCharts.MorphismsIntoFamilies

open Matrix
noncomputable section
namespace HeightLimitLattices
open AbcFoundations FiniteLengthSystem Fintype NumberField Classical
variable {A : Arith} {L : Type} [Field L] [NumberField L] {G P : Type} [Fintype G] [Fintype P]

def cxA (τ : L →+* ℂ) (y : G × B L → ℝ) (g : G) : ℂ := ∑ b, y (g, b) * τ (integralBasis L b)
def nq (τ : L →+* ℂ) (y : G × B L → ℝ) : ℝ := ∑ g, ‖cxA τ y g‖ ^ 2
theorem placeNormSq_nonneg (τ : L →+* ℂ) (y : G × B L → ℝ) : 0 ≤ nq τ y := Finset.sum_nonneg fun _ _ => sq_nonneg _
omit [Fintype P] in
theorem embeddingMatrix_mulVec_eq_realImagPart (σ : P → L →+* ℂ) (y : G × B L → ℝ) (p : G × (P × Bool)) :
    (embM σ G *ᵥ y) p = realOrImaginaryPart p.2.2 (cxA (σ p.2.1) y p.1) := by
  rw [cxA, realImagPart_sum_real_mul]
  simp [Matrix.mulVec, dotProduct, embM, Fintype.sum_prod_type, mul_comm]
theorem euclideanForm_embedding_eq_sum_placeNormSq (σ : P → L →+* ℂ) (y : G × B L → ℝ) : euc _ (embM σ G *ᵥ y) = ∑ p, nq (σ p) y := by
  rw [euclideanForm_apply, Fintype.sum_prod_type_right, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm, nq]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [embeddingMatrix_mulVec_eq_realImagPart, realOrImaginaryPart, sq, add_comm]
omit [Fintype G] in
theorem complexCoord_sub₂ (τ : L →+* ℂ) (y z : G × B L → ℝ) (g : G) : cxA τ (y - z) g = cxA τ y g - cxA τ z g := by
  simp [cxA, sub_mul]
theorem complexCoord_diagonal_mulVec (τ : L →+* ℂ) (α : L) (y : G × B L → ℝ) (g : G) :
    cxA τ (re (ratM (diagonal fun _ : G => α)) *ᵥ y) g = τ α * cxA τ y g := by
  have e : ∀ b', (re (ratM (diagonal fun _ : G => α)) *ᵥ y) (g, b') =
      ∑ b, ((integralBasis L).repr (α * integralBasis L b) b' : ℝ) * y (g, b) := by
    intro b'
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single g]
    · simp [re, ratM]
    · intro g' _ h
      simp [re, ratM, h.symm]
    · simp
  have e2 : ∀ b, τ α * τ (integralBasis L b) =
      ∑ b', ((integralBasis L).repr (α * integralBasis L b) b' : ℂ) * τ (integralBasis L b') := by
    intro b
    rw [← map_mul]
    conv_lhs => rw [← (integralBasis L).sum_repr (α * integralBasis L b)]
    simp only [map_sum, Rat.smul_def, map_mul, map_ratCast]
  simp only [cxA, e, Finset.mul_sum, mul_left_comm (τ α), e2]
  push_cast
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem placeNormSq_congr_infinitePlace {τ τ' : L →+* ℂ} (h : InfinitePlace.mk τ = InfinitePlace.mk τ') (y : G × B L → ℝ) :
    nq τ y = nq τ' y := by
  rcases InfinitePlace.mk_eq_iff.1 h with rfl | rfl
  · rfl
  · refine Finset.sum_congr rfl fun g _ => ?_
    rw [← Complex.norm_conj]
    simp [cxA]
theorem placeNormSq_le_of_eq_mul {τ : L →+* ℂ} {y z : G × B L → ℝ} {c : ℂ} {ε : ℝ} (h : ∀ g, cxA τ z g = c * cxA τ y g) (hc : ‖c‖ < ε) :
    nq τ z ≤ ε ^ 2 * nq τ y := by
  rw [nq, nq, Finset.mul_sum]
  refine Finset.sum_le_sum fun g _ => ?_
  rw [h, norm_mul, mul_pow]
  gcongr

theorem exists_scalar (K : ChartLaws L) (σ : P → L →+* ℂ) (hσ : Places σ) {ε : ℝ} (hε : 0 < ε) : ∃ α : L,
    ∀ y : G × B L → ℝ,
      euc _ (embM σ G *ᵥ y - embM σ G *ᵥ (re (ratM (diagonal fun _ : G => α)) *ᵥ y)) ≤ ε ^ 2 * EmbeddingNormSqForm L G y ∧
      EmbeddingNormSqForm L G (re (ratM (diagonal fun _ : G => α)) *ᵥ y) ≤
        ε ^ 2 * EmbeddingNormSqForm L G y + 2 * euc _ (embM σ G *ᵥ (re (ratM (diagonal fun _ : G => α)) *ᵥ y)) := by
  obtain ⟨α, h1, h2⟩ := K.approx σ hσ (fun _ => 1) 0 ε hε
  refine ⟨α, fun y => ⟨?_, ?_⟩⟩
  · have a := K.le G σ hσ y
    have b := euclideanForm_nonneg (embM σ G *ᵥ y)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (show euc _ (embM σ G *ᵥ y) ≤ _ by linarith) (sq_nonneg ε))
    rw [← Matrix.mulVec_sub, euclideanForm_embedding_eq_sum_placeNormSq, euclideanForm_embedding_eq_sum_placeNormSq, Finset.mul_sum]
    exact Finset.sum_le_sum fun p _ => placeNormSq_le_of_eq_mul (c := 1 - σ p α) (fun g => by rw [complexCoord_sub₂, complexCoord_diagonal_mulVec]; ring)
      (by rw [norm_sub_rev]; exact h1 p)
  · have hz := complexCoord_diagonal_mulVec (G := G) (α := α) (y := y)
    generalize re (ratM (diagonal fun _ : G => α)) *ᵥ y = z at *
    simp only [EmbeddingNormSqForm, normSqForm_apply, euclideanForm_embedding_eq_sum_placeNormSq]
    have key : ∀ τ : L →+* ℂ, nq τ z ≤ ε ^ 2 * nq τ y + ∑ p, ((if τ = σ p then nq (σ p) z else 0) +
        if τ = ComplexEmbedding.conjugate (σ p) then nq (σ p) z else 0) := by
      intro τ
      have nn : ∀ (c : Prop) [Decidable c] p, 0 ≤ if c then nq (σ p) z else 0 := fun c _ p => by
        split_ifs; exacts [placeNormSq_nonneg _ _, le_rfl]
      by_cases h : ∀ p, InfinitePlace.mk τ ≠ InfinitePlace.mk (σ p)
      · exact (placeNormSq_le_of_eq_mul (hz τ) (by simpa using h2 τ h)).trans
          (le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => add_nonneg (nn _ p) (nn _ p)))
      · obtain ⟨p, hp⟩ := not_forall.1 h
        have hp := not_not.1 hp
        refine le_trans (le_trans ?_ (Finset.single_le_sum (fun p _ => add_nonneg (nn _ p) (nn _ p))
          (Finset.mem_univ p))) (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (placeNormSq_nonneg _ _)))
        rw [placeNormSq_congr_infinitePlace hp]
        rcases InfinitePlace.mk_eq_iff.1 hp.symm with e | e
        · rw [if_pos e.symm]; exact le_add_of_nonneg_right (nn _ p)
        · rw [if_pos e.symm]; exact le_add_of_nonneg_left (nn _ p)
    refine (Finset.sum_le_sum fun τ _ => key τ).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
    simp [Finset.sum_add_distrib, two_mul]

theorem exists_eps (F : FormLaws) {ι κ : Type} [Fintype ι] [Fintype κ] {Q : Form ι} (Q' : Form κ) (hQ : Q.PosDef)
    (d : Matrix κ ι ℝ) {η : ℝ} (hη : 0 < η) : ∃ ε > 0, ∀ x, ε ^ 2 * Q' (d *ᵥ x) ≤ η * Q x := by
  obtain ⟨δ, hδ, h⟩ := F.small Q Q' η hQ hη
  obtain ⟨M, hM⟩ := Finite.bddAbove_range fun w : κ × ι => |d w.1 w.2|
  have hδ' : 0 < δ / (|M| + 1) := by positivity
  refine ⟨_, hδ', fun x => ?_⟩
  have := h ((δ / (|M| + 1)) • d) (fun k i => by
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hδ', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have := hM ⟨(k, i), rfl⟩
    exact mul_le_mul_of_nonneg_left (this.trans (by linarith [le_abs_self M])) hδ.le) x
  rwa [Matrix.smul_mulVec, QuadraticMap.map_smul, smul_eq_mul, ← sq] at this

theorem field_off (F : FormLaws) (K : ChartLaws L) :
    ∀ {G G' P ρ} [Fintype G] [Fintype G'] [Fintype P] [Fintype ρ] (σ : P → L →+* ℂ) (θ : Matrix G' G L)
    (S : A.M.Sub (G × B L)) (S' : A.M.Sub (G' × B L)) (t : Matrix (G' × (P × Bool)) (G × (P × Bool)) ℝ)
    (b : Matrix ρ (G × (P × Bool)) ℝ) (r h : ℝ), Places σ → 0 ≤ r → 0 ≤ h → Stable S' → S.map (ratM θ) ≤ S' →
    (∀ v, b *ᵥ v = 0 → euc _ ((t - realMatrixOfComplexFamily fun p => θ.map (σ p)) *ᵥ v) ≤ Real.exp (2 * (h - r)) * euc _ v) →
    Obj.MorOn r (h + 2) ((redL σ S).map t) (redL σ S') (b * embM σ G) := by
  intro G G' P ρ _ _ _ _ σ θ S S' t b r h hσ hr hh hS' hS ht
  obtain ⟨ε, hε, h1⟩ := exists_eps F (EmbeddingNormSqForm L G') (K.pos G) (re (ratM θ)) (Real.exp_pos (-(2 * r)))
  obtain ⟨α, h2⟩ := exists_scalar (G := G') K σ hσ hε
  let φ : Matrix (G' × B L) (G × B L) ℚ := ratM (diagonal fun _ : G' => α) * ratM θ
  refine ⟨φ, ?_, fun (x : G × B L → ℝ) (hx : (b * embM σ G) *ᵥ x = 0) => ?_⟩
  · change S.map φ ≤ S'
    rw [← PP.Sub.map_map]
    exact (PP.Sub.map_mono _ hS).trans (hS' α)
  have q0 := (K.pos G).nonneg x
  have e : re φ *ᵥ x = re (ratM (diagonal fun _ : G' => α)) *ᵥ (re (ratM θ) *ᵥ x) := by
    rw [Matrix.mulVec_mulVec, ← re_mul]
  obtain ⟨a1, a2⟩ := h2 (re (ratM θ) *ᵥ x)
  rw [← e] at a1 a2
  refine near_of (redL σ S) (redL σ S') t φ x (embM σ G' *ᵥ (re (ratM θ) *ᵥ x)) hr hh q0 ?_ (a1.trans (h1 x)) ?_
  · have a := ht (embM σ G *ᵥ x) (by rwa [Matrix.mulVec_mulVec])
    rw [Matrix.sub_mulVec, Matrix.mulVec_mulVec x (realMatrixOfComplexFamily _), ← K.emb_rat, ← Matrix.mulVec_mulVec] at a
    refine a.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    change _ ≤ EmbeddingNormSqForm L G x
    linarith [K.le G σ hσ x, euclideanForm_nonneg (embM σ G *ᵥ x)]
  · have := mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.2 (show -(2 * r) ≤ 0 by linarith)) q0
    change EmbeddingNormSqForm L G' (re φ *ᵥ x) ≤ EmbeddingNormSqForm L G x + 2 * euc _ (embM σ G' *ᵥ (re φ *ᵥ x))
    linarith [h1 x]

end HeightLimitLattices
