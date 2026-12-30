import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.EigenrowBasis
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.BigImage.IrreducibleModuloScalars
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.BigImage.TwoSidedEigenvector

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter
open scoped Matrix Kronecker
section
variable {K G : Type} [Field K] [Group G] {a r : ℕ} (ρ : G →* Matrix (Fin a) (Fin a) K) (τ : G →* Matrix (Fin r) (Fin r) K)
def IntertwinesOnCommutators (X : Matrix (Fin a) (Fin r) K) : Prop := ∀ g h : G, ρ (g * h * g⁻¹ * h⁻¹) * X = X * τ (g * h * g⁻¹ * h⁻¹)
theorem span_commutators_eq_top [CharZero K] (hr : 2 ≤ r) (b : HasMaximalConjugationSpan (Set.range τ)) : Submodule.span K {Y | ∃ g h : G, τ (g * h * g⁻¹ * h⁻¹) = Y} = ⊤ := by
  obtain ⟨g, h, n⟩ : ∃ g h : G, ¬ ∃ c : K, τ (g * h * g⁻¹ * h⁻¹) = c • 1 := by
    by_contra! s
    refine not_commute_kronecker_adjugate_of_bg hr b b ?_
    rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩
    obtain ⟨c, e⟩ := s g h
    have d : c ^ r = 1 := by
      have := congrArg Matrix.det e
      have i : ∀ g, (τ g).det * (τ g⁻¹).det = 1 := fun g => by rw [← Matrix.det_mul, ← map_mul, mul_inv_cancel, map_one, Matrix.det_one]
      simp only [map_mul, Matrix.det_mul, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one] at this
      linear_combination (τ h).det * (τ h⁻¹).det * i g + i h - this
    have e2 : τ g * τ h = c • (τ h * τ g) := by
      have := congrArg (· * τ (h * g)) e
      simp only [← map_mul, smul_mul_assoc, one_mul] at this ⊢
      rw [← this]; congr 1; group
    rw [Commute, SemiconjBy, ← mul_kronecker_adjugate_transpose, ← mul_kronecker_adjugate_transpose, e2, Matrix.adjugate_smul, Matrix.transpose_smul, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, Fintype.card_fin,
      ← pow_succ', Nat.sub_add_cancel (by omega), d, one_smul]
  refine eq_top_of_conj_stable_of_not_scalar τ (by omega) Set.univ (by rwa [Set.image_univ]) _ (Submodule.subset_span ⟨1, 1, by simp⟩) (fun k _ Y m => ?_) _ (Submodule.subset_span ⟨g, h, rfl⟩) n
  refine Submodule.mem_comap.1 ((Submodule.span_le.2 ?_ : _ ≤ Submodule.comap (matrixGroupAdjoint τ k) _) m)
  rintro _ ⟨g, h, rfl⟩
  refine Submodule.subset_span ⟨k * g * k⁻¹, k * h * k⁻¹, ?_⟩
  rw [matrixGroupAdjoint_apply, ← map_mul, ← map_mul]; congr 1; group
variable {ρ τ}
theorem intertwinesOnCommutators_eq_zero_of_col_eq_zero [CharZero K] (hr : 2 ≤ r) (b : HasMaximalConjugationSpan (Set.range τ)) {X : Matrix (Fin a) (Fin r) K} (h : IntertwinesOnCommutators ρ τ X) (j : Fin r) (z : ∀ i, X i j = 0) : X = 0 := by
  have key : ∀ Y ∈ Submodule.span K {Y | ∃ g h : G, τ (g * h * g⁻¹ * h⁻¹) = Y}, ∀ i, (X * Y) i j = 0 := fun Y m i => by
    induction m using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, k, rfl⟩ := hx
      rw [← h g k]; simp [Matrix.mul_apply, z]
    | zero => simp
    | add _ _ _ _ p q => simp [Matrix.mul_add, p, q]
    | smul t _ _ p => simp [p]
  ext i l
  simpa using key (Matrix.single l j 1) (by rw [span_commutators_eq_top τ hr b]; trivial) i
theorem exists_intertwinesOnCommutators_of_map {L : Type} [Field L] [Algebra K L] {B : Matrix (Fin a) (Fin r) L} (n : B ≠ 0)
    (h : ∀ g, ∃ c : L, (ρ g).map (algebraMap K L) * B = c • B * (τ g).map (algebraMap K L)) : ∃ X ≠ 0, IntertwinesOnCommutators ρ τ X := by
  choose c h using h
  have m : ∀ g k d d', (ρ g).map (algebraMap K L) * B = d • B * (τ g).map (algebraMap K L) → (ρ k).map (algebraMap K L) * B = d' • B * (τ k).map (algebraMap K L) →
      (ρ (g * k)).map (algebraMap K L) * B = (d * d' : L) • B * (τ (g * k)).map (algebraMap K L) := fun g k d d' p q => by
    rw [map_mul, map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, q, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, p]
    simp only [Matrix.smul_mul, smul_smul, Matrix.mul_assoc, mul_comm d]
  have i : ∀ g, c g * c g⁻¹ = 1 := fun g => by
    have := m _ _ _ _ (h g) (h g⁻¹)
    simp only [mul_inv_cancel, map_one, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, Matrix.mul_one] at this
    exact smul_left_injective L n (this.symm.trans (one_smul _ _).symm)
  obtain ⟨p, q, e⟩ : ∃ p q, B p q ≠ 0 := by
    by_contra! s
    exact n (Matrix.ext s)
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual K L, f (B p q) ≠ 0 := by
    by_contra! s
    exact e ((Module.forall_dual_apply_eq_zero_iff K _).1 s)
  refine ⟨B.map f, fun z => hf (congrFun (congrFun z p) q), fun g k => Matrix.ext fun x y => ?_⟩
  have := m _ _ _ _ (m _ _ _ _ (m _ _ _ _ (h g) (h k)) (h g⁻¹)) (h k⁻¹)
  rw [show c g * c k * c g⁻¹ * c k⁻¹ = 1 by linear_combination c k * c k⁻¹ * i g + i k, one_smul] at this
  have := congrArg f (congrFun (congrFun this x) y)
  simp only [Matrix.mul_apply, Matrix.map_apply, mul_comm (B _ _), ← Algebra.smul_def, map_sum, map_smul, smul_eq_mul] at this
  simpa only [Matrix.mul_apply, Matrix.map_apply, mul_comm (f _)] using this
end
theorem y6_holds : Y6 := by
  intro K L G E _ _ _ _ _ a r ρ τ B 𝓔 σ v w hr n b h ev
  have fst : ∀ X ≠ 0, IntertwinesOnCommutators ρ τ X → ∀ j, ∃ i, X i j ≠ 0 ∧ ∀ i' < i, X i' j = 0 := fun X x p j => by
    obtain ⟨i, i1, i2⟩ := wellFounded_lt.has_min {i | X i j ≠ 0} (by
      by_contra s
      exact x (intertwinesOnCommutators_eq_zero_of_col_eq_zero hr b p j fun i => by_contra fun o => s ⟨i, o⟩))
    exact ⟨i, i1, fun i' l => by_contra fun o => i2 i' o l⟩
  let o : Fin r := ⟨0, by omega⟩
  obtain ⟨i, ⟨X, p, x1, x2⟩, mx⟩ := wellFounded_gt.has_min {i | ∃ X, IntertwinesOnCommutators ρ τ X ∧ X i o ≠ 0 ∧ ∀ i' < i, X i' o = 0} (by
    obtain ⟨X, x, p⟩ := exists_intertwinesOnCommutators_of_map n h
    obtain ⟨i, m⟩ := fst X x p o
    exact ⟨i, X, p, m⟩)
  choose z z1 z2 using fst X (fun e => x1 (by rw [e]; rfl)) p
  refine ⟨z, fun j => Units.mk0 _ (z1 j), ev.mono fun e ⟨t, k, hk⟩ => ?_⟩
  let D : Matrix (Fin r) (Fin r) K := Matrix.diagonal fun j => ((w e j)⁻¹ : Kˣ)
  let Y := v e * X.map (σ e) * D
  have y1 : ∀ i j, (∀ i' < i, X i' j = 0) → Y i j * w e j = v e i i * σ e (X i j) := fun i j s => by
    simp only [Y, D]
    rw [Matrix.mul_diagonal, mul_assoc, Units.inv_mul, mul_one, Matrix.mul_apply, Finset.sum_eq_single i (fun i' _ d => ?_) (by simp), Matrix.map_apply]
    rcases d.lt_or_gt with l | l
    · simp [s i' l]
    · simp [(t i i').2 l]
  have y2 : IntertwinesOnCommutators ρ τ Y := fun g g' => by
    obtain ⟨g, rfl⟩ := k.surjective g
    obtain ⟨g', rfl⟩ := k.surjective g'
    simp only [← map_inv, ← map_mul k]
    have d : ∀ g, (τ g).map (σ e) * D = D * τ (k g) := fun g => Matrix.ext fun i j => by
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply, Units.mul_inv_eq_iff_eq_mul, mul_assoc, (hk g).2, Units.inv_mul_cancel_left]
    have := congrArg (·.map (σ e)) (p g g')
    simp only [Matrix.map_mul] at this
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (hk _).1, Matrix.mul_assoc (v e), this, Matrix.mul_assoc _ D, ← d]
    simp only [Matrix.mul_assoc]
  have y3 : Y = (Y i o / X i o) • X := by
    by_contra s
    obtain ⟨i', a1, a2⟩ := fst _ (sub_ne_zero.2 s) (fun g g' => by rw [Matrix.mul_sub, Matrix.sub_mul, y2, Matrix.mul_smul, p, Matrix.smul_mul]) o
    refine mx i' ⟨_, fun g g' => by rw [Matrix.mul_sub, Matrix.sub_mul, y2, Matrix.mul_smul, p, Matrix.smul_mul], a1, a2⟩ (lt_of_not_ge fun l => a1 ?_)
    rcases l.eq_or_lt with rfl | l
    · simp [x1]
    · have := y1 i' o fun q m => x2 q (m.trans l)
      rw [x2 i' l, map_zero, mul_zero, Units.mul_left_eq_zero] at this
      simp [this, x2 i' l]
  generalize Y i o / X i o = c at y3
  intro j l
  have a1 := y1 _ j (z2 j)
  have a2 := y1 _ l (z2 l)
  rw [y3, Matrix.smul_apply, smul_eq_mul] at a1 a2
  simp only [Units.val_mk0]
  linear_combination (w e j * X (z j) j) * a2 - (w e l * X (z l) l) * a1
end ProPGrothendieck.HyperbolicCurves
