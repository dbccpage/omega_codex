import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open MeasureTheory Complex Matrix
open scoped Classical ComplexConjugate ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.A6Kern

section kron
variable {V : Type} [Fintype V] {n : V → Type} [∀ v, Fintype (n v)]

def qf (F : ∀ v, n v → n v → ℂ) (Z : (∀ v, n v) → ℂ) : ℂ :=
  ∑ α, ∑ α', star (Z α) * (∏ v, F v (α v) (α' v)) * Z α'

lemma qf_nonneg_of_gram (F : ∀ v, n v → n v → ℂ) (m : V → ℕ) (u : ∀ v, Fin (m v) → n v → ℂ)
    (hF : ∀ v a a', F v a a' = ∑ i, u v i a * star (u v i a')) (Z : (∀ v, n v) → ℂ) : 0 ≤ qf F Z := by
  set A : (∀ v, Fin (m v)) → (∀ v, n v) → ℂ := fun r α => ∏ v, u v (r v) (α v) with hA
  have h1 : ∀ α α' : ∀ v, n v, ∏ v, F v (α v) (α' v) = ∑ r, A r α * star (A r α') := by
    intro α α'
    simp_rw [hF, Fintype.prod_sum, hA, star_prod, ← Finset.prod_mul_distrib]
  have h2 : ∀ α α' : ∀ v, n v, star (Z α) * (∏ v, F v (α v) (α' v)) * Z α' =
      ∑ r, (star (Z α) * A r α) * (star (A r α') * Z α') := by
    intro α α'; rw [h1, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ => by ring
  have h3 : qf F Z = ∑ r, star (∑ α', star (A r α') * Z α') * (∑ α', star (A r α') * Z α') := by
    unfold qf; simp_rw [h2]
    calc _ = ∑ α, ∑ r, ∑ α', (star (Z α) * A r α) * (star (A r α') * Z α') :=
          Finset.sum_congr rfl fun α _ => Finset.sum_comm
      _ = ∑ r, ∑ α, ∑ α', (star (Z α) * A r α) * (star (A r α') * Z α') := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun r _ => by
          simp only [star_sum, star_mul, star_star, Finset.sum_mul_sum]
  rw [h3]
  exact Finset.sum_nonneg fun r _ => star_mul_self_nonneg _

lemma qf_sub_qf_eq (F F' D : ∀ v, n v → n v → ℂ) (Z : (∀ v, n v) → ℂ)
    (h : ∀ α α' : ∀ v, n v, ∏ v, F v (α v) (α' v) - ∏ v, F' v (α v) (α' v) = ∏ v, D v (α v) (α' v)) :
    qf F Z - qf F' Z = qf D Z := by
  unfold qf; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α' _ => ?_
  rw [← h]; ring

lemma exists_gram_of_posSemidef {k : Type} [Fintype k] (A : Matrix k k ℂ) (hA : A.PosSemidef) :
    ∃ (m : ℕ) (u : Fin m → k → ℂ), ∀ a a', A a a' = ∑ i, u i a * star (u i a') := by
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hA
  exact ⟨m, v, fun a a' => by rw [hv]; simp [Matrix.sum_apply, vecMulVec_apply]⟩

lemma quadraticForm_le_of_posSemidef_sub (H D : ∀ v, n v → n v → ℂ) (hH : ∀ v, (Matrix.of (H v)).PosSemidef)
    (hD : ∀ v, (Matrix.of fun x y => D v x y - H v x y).PosSemidef)
    (hD0 : ∀ v, (Matrix.of (D v)).PosSemidef) (Z : (∀ v, n v) → ℂ) :
    qf H Z ≤ qf D Z := by
  have key : ∀ s : Finset V, qf (fun v => if v ∈ s then H v else D v) Z ≤ qf D Z := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      refine le_trans ?_ ih
      set G : ∀ v, n v → n v → ℂ := fun v => if v = a then (fun x y => D v x y - H v x y) else if v ∈ s then H v else D v with hG
      have hpsd : ∀ v, (Matrix.of (G v)).PosSemidef := by
        intro v; simp only [hG]; split_ifs
        · exact hD v
        · exact hH v
        · exact hD0 v
      choose m u hu using fun v => exists_gram_of_posSemidef _ (hpsd v)
      have hnn := qf_nonneg_of_gram G m u (fun v a a' => by simpa using hu v a a') Z
      have hsub := qf_sub_qf_eq (fun v => if v ∈ s then H v else D v) (fun v => if v ∈ insert a s then H v else D v)
        G Z (by
          intro α α'
          rw [Fintype.prod_eq_mul_prod_compl a, Fintype.prod_eq_mul_prod_compl a, Fintype.prod_eq_mul_prod_compl a]
          have hr1 : ∏ v ∈ ({a} : Finset V)ᶜ, (if v ∈ insert a s then H v else D v) (α v) (α' v) =
              ∏ v ∈ ({a} : Finset V)ᶜ, (if v ∈ s then H v else D v) (α v) (α' v) := by
            refine Finset.prod_congr rfl fun v hv => ?_
            have : v ≠ a := by simpa using hv
            simp [this]
          have hr2 : ∏ v ∈ ({a} : Finset V)ᶜ, G v (α v) (α' v) =
              ∏ v ∈ ({a} : Finset V)ᶜ, (if v ∈ s then H v else D v) (α v) (α' v) := by
            refine Finset.prod_congr rfl fun v hv => ?_
            have : v ≠ a := by simpa using hv
            simp [hG, this]
          rw [hr1, hr2]; simp [hG, ha]; ring)
      rw [← hsub] at hnn
      exact sub_nonneg.mp hnn
  simpa using key Finset.univ

lemma qf_diagonal_eq_sum [∀ v, DecidableEq (n v)] (lam : ∀ v, n v → ℝ) (Z : (∀ v, n v) → ℂ) :
    qf (fun v m m' => if m = m' then (lam v m : ℂ) else 0) Z = ((∑ α, (∏ v, lam v (α v)) * ‖Z α‖ ^ 2 : ℝ) : ℂ) := by
  unfold qf
  push_cast
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_eq_single α]
  · simp only [if_true]
    rw [mul_comm, ← mul_assoc, mul_comm (Z α), RCLike.star_def]
    rw [mul_assoc, ← mul_assoc (starRingEnd ℂ (Z α)), Complex.conj_mul']; ring
  · intro α' _ hne
    obtain ⟨v, hv⟩ : ∃ v, α v ≠ α' v := by
      by_contra hc; push Not at hc; exact hne (funext hc).symm
    rw [Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])]; ring
  · simp

end kron

section blocks
variable {k : Type} [Fintype k]

lemma posSemidef_of_eq_gram_sum {R : Type} [Fintype R] (H : k → k → ℂ) (u : R → k → ℂ)
    (hH : ∀ a a', H a a' = ∑ r, star (u r a) * u r a') : (Matrix.of H).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext a a'; simp [Matrix.conjTranspose_apply, hH, star_sum, mul_comm]
  · intro x
    have : star x ⬝ᵥ (Matrix.of H *ᵥ x) = ∑ r, star (∑ a, u r a * x a) * (∑ a, u r a * x a) := by
      calc star x ⬝ᵥ (Matrix.of H *ᵥ x) = ∑ a, ∑ a', ∑ r, star (x a) * star (u r a) * (u r a' * x a') := by
            simp only [dotProduct, mulVec, Matrix.of_apply, hH, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun r _ => by ring
        _ = ∑ a, ∑ r, ∑ a', star (x a) * star (u r a) * (u r a' * x a') :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ r, ∑ a, ∑ a', star (x a) * star (u r a) * (u r a' * x a') := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun r _ => by
            rw [star_sum, Finset.sum_mul_sum]; simp only [star_mul]
            try exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => by ring
    rw [this]; exact Finset.sum_nonneg fun r _ => star_mul_self_nonneg _

omit [Fintype k] in
lemma posSemidef_ite_diagonal [DecidableEq k] (Λ : k → ℝ) (h : ∀ a, 0 ≤ Λ a) :
    (Matrix.of fun a a' : k => if a = a' then (Λ a : ℂ) else 0).PosSemidef := by
  have : (Matrix.of fun a a' : k => if a = a' then (Λ a : ℂ) else 0) = Matrix.diagonal fun a => (Λ a : ℂ) := by
    ext a a'; simp [Matrix.diagonal_apply]
  rw [this]; exact Matrix.PosSemidef.diagonal fun a => by simpa using h a

lemma posSemidef_diagonal_sub_of_blocks [DecidableEq k] (H : k → k → ℂ) (deg : k → ℕ) (Λ : ℕ → ℝ)
    (hherm : ∀ a a', star (H a' a) = H a a') (hblk : ∀ a a', deg a ≠ deg a' → H a a' = 0)
    (hb : ∀ m (x : k → ℂ), (∀ a, deg a ≠ m → x a = 0) →
      (∑ a, ∑ a', star (x a) * H a a' * x a').re ≤ Λ m * ∑ a, ‖x a‖ ^ 2) :
    (Matrix.of fun a a' => (if a = a' then (Λ (deg a) : ℂ) else 0) - H a a').PosSemidef := by
  set M : Matrix k k ℂ := Matrix.of fun a a' => (if a = a' then (Λ (deg a) : ℂ) else 0) - H a a' with hM
  have hMh : M.IsHermitian := by
    ext a a'; simp only [hM, Matrix.conjTranspose_apply, Matrix.of_apply, star_sub]
    rw [hherm]; congr 1; by_cases h : a = a' <;> simp [h, eq_comm]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hMh fun x => ?_
  rw [Complex.nonneg_iff]
  refine ⟨?_, (hMh.im_star_dotProduct_mulVec_self x).symm⟩
  set S := Finset.univ.image deg
  set xm : ℕ → k → ℂ := fun m a => if deg a = m then x a else 0 with hxm
  have hsplit : ∑ a, ∑ a', star (x a) * H a a' * x a' = ∑ m ∈ S, ∑ a, ∑ a', star (xm m a) * H a a' * xm m a' := by
    symm
    calc ∑ m ∈ S, ∑ a, ∑ a', star (xm m a) * H a a' * xm m a' = ∑ a, ∑ m ∈ S, ∑ a', star (xm m a) * H a a' * xm m a' :=
          Finset.sum_comm
      _ = ∑ a, ∑ a', ∑ m ∈ S, star (xm m a) * H a a' * xm m a' := Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
    by_cases h : deg a = deg a'
    · rw [Finset.sum_eq_single (deg a)]
      · simp [hxm, h]
      · intro m _ hm; simp [hxm, Ne.symm hm]
      · intro hn; exact absurd (Finset.mem_image_of_mem deg (Finset.mem_univ a)) hn
    · rw [hblk a a' h]; simp only [mul_zero, zero_mul]
      refine (Finset.sum_eq_zero fun m _ => ?_)
      by_cases ha : deg a = m
      · have : deg a' ≠ m := fun h' => h (ha.trans h'.symm)
        simp [xm, this]
      · simp [xm, ha]
  have hdiag : ∑ a, Λ (deg a) * ‖x a‖ ^ 2 = ∑ m ∈ S, Λ m * ∑ a, ‖xm m a‖ ^ 2 := by
    simp_rw [Finset.mul_sum]
    refine (Finset.sum_comm.trans (Finset.sum_congr rfl fun a _ => ?_)).symm
    rw [Finset.sum_eq_single (deg a)]
    · simp [hxm]
    · intro m _ hm; simp [hxm, Ne.symm hm]
    · intro hn; exact absurd (Finset.mem_image_of_mem deg (Finset.mem_univ a)) hn
  have hval : (star x ⬝ᵥ (M *ᵥ x)).re = ∑ a, Λ (deg a) * ‖x a‖ ^ 2 - (∑ a, ∑ a', star (x a) * H a a' * x a').re := by
    have : star x ⬝ᵥ (M *ᵥ x) = ∑ a, ((Λ (deg a) * ‖x a‖ ^ 2 : ℝ) : ℂ) - ∑ a, ∑ a', star (x a) * H a a' * x a' := by
      simp only [dotProduct, mulVec, hM, Matrix.of_apply, Pi.star_apply, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_sub]
      congr 1
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single a (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
        simp only [if_true]; push_cast
        rw [RCLike.star_def, mul_left_comm, Complex.conj_mul']
      · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => by ring
    rw [this, Complex.sub_re, Complex.re_sum]; simp only [Complex.ofReal_re]
  rw [hval, hdiag, hsplit, Complex.re_sum, sub_nonneg]
  exact Finset.sum_le_sum fun m _ => hb m (xm m) fun a ha => by simp [hxm, ha]

end blocks

lemma integrable_of_continuous_compact₃ {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℂ} (hf : Continuous f) : Integrable f μ := by
  obtain ⟨C, hC⟩ := (isCompact_range hf).isBounded.exists_norm_le
  exact Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall fun x => hC _ ⟨x, rfl⟩)

lemma integrable_of_continuous_compact_real {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ} (hf : Continuous f) : Integrable f μ := by
  obtain ⟨C, hC⟩ := (isCompact_range hf).isBounded.exists_norm_le
  exact Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall fun x => hC _ ⟨x, rfl⟩)

end ArtinGaloisProofs.A6Kern
