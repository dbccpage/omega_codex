import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Deformations.DeterminantDerivative
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.FreeProPEvaluation

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix
open ProPGrothendieck.SurfaceGroupOuterActions.B (freeAlgebra_span_pow_induction iteratedDifference_append_singleton₃ exists_eq_X_pow_mul_of_coeff_eq dualNumberMapAlgHom fst_dualNumberMapAlgHom snd_dualNumberMapAlgHom matrixOfDualParts fst_matrixOfDualParts snd_matrixOfDualParts matrixOfDualParts_mul matrixOfDualParts_one_zero matrixOfDualParts_one_add_smul map_freeAlgebra_lift_matrix constantCoeffAlgHom powerSeriesVariable)
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {n : Type} [Fintype n] [DecidableEq n]
section
theorem Sy_zero_of_lt_degree {w : WordCombination X} {m i : ℕ} {δ} (h : HasOrderWithLeadingTerm w m δ) (d : ∀ k, δ k ∈ Submodule.span ℚ_[p] (Set.range (FreeAlgebra.ι ℚ_[p] : X.I → GeneratorFreeAlgebra₂ X)) ^ (m + 1)) (l : i < m) : HasOrderWithLeadingTerm w i 0 := by
  intro f hf k
  have key := freeAlgebra_span_pow_induction (P := fun c x => ∀ L : MonoidAlgebra ℚ_[p] X.Q →ₗ[ℚ_[p]] ℂ_[p], (∀ l : List X.Q, l.length = c → IteratedDifference₂ l (fun q => L (.of _ _ q)) = 0) →
      L (FreeAlgebra.lift ℚ_[p] (fun k => (MonoidAlgebra.of ℚ_[p] X.Q (X.z k) - 1)) x) = 0)
    (fun L e => by rw [map_one, ← map_one (MonoidAlgebra.of ℚ_[p] X.Q)]; exact congrFun (e [] rfl) 1) (fun _ _ _ => by rw [map_zero, map_zero])
    (fun c x y a b L e => by rw [map_add, map_add, a L e, b L e, add_zero]) (fun c a x b L e => by rw [map_smul, map_smul, b L e, smul_zero])
    (fun c k x a L e => by
      rw [map_mul, FreeAlgebra.lift_ι_apply]
      refine a (L ∘ₗ LinearMap.mulLeft _ _) fun l u => ?_
      rw [← e (l ++ [X.z k]) (by simp [u]), iteratedDifference_append_singleton₃]
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, sub_mul, one_mul, map_sub, map_mul]) (d k)
    (Finsupp.linearCombination ℚ_[p] f ∘ₗ (MonoidAlgebra.coeffLinearEquiv ℚ_[p]).toLinearMap) fun l u => by
      rw [← (unipotent_mono hf le_rfl (show i + 2 ≤ m + 1 by omega)).2 l u fun _ _ => trivial]
      congr 1; funext q
      exact (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)
  rw [h f (unipotent_mono hf le_rfl (by omega)) k, Pi.zero_apply, map_zero]
  exact key.trans (by simp)
variable {A : Type} [CommRing A] [Algebra ℚ_[p] A] {t : A} (r : X.Q →* Matrix n n A) (hr : ∀ q, ∃ y, r q = 1 + t • y) {Y : X.I → Matrix n n A} (hY : ∀ i, r (X.z i) = 1 + t • Y i)
  {w : WordCombination X} {m : ℕ} {δ} (h : HasOrderWithLeadingTerm w m δ) (d : ∀ k, δ k ∈ Submodule.span ℚ_[p] (Set.range (FreeAlgebra.ι ℚ_[p] : X.I → GeneratorFreeAlgebra₂ X)) ^ (m + 1))
include hr hY h d
theorem word_eval_generator_leading_term (L : A →ₗ[ℚ_[p]] ℂ_[p]) (hL : ∀ a, L (t ^ (m + 2) * a) = 0) (k l : n) (c : Continuous fun q => L (r q k l)) (i) :
    ev w (fun q => L (r q k l)) (X.z i) = L (t ^ (m + 1) * FreeAlgebra.lift ℚ_[p] Y (δ i) k l) := by
  have e : ∀ s : List X.Q, ∃ P : Matrix n n A, ∀ y, IteratedDifference₂ s (fun q => L (r q k l)) y = L (t ^ s.length * (P * r y) k l) := fun s => by
    induction s with
    | nil => exact ⟨1, fun y => by simp [IteratedDifference₂]⟩
    | cons a s j =>
      obtain ⟨P, j⟩ := j; obtain ⟨u, b⟩ := hr a
      refine ⟨P * u, fun y => ?_⟩
      simp only [IteratedDifference₂, j, map_mul, b, add_mul, mul_add, one_mul, smul_mul_assoc, mul_smul_comm, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, add_sub_cancel_left, List.length_cons, pow_succ, mul_assoc]
  rw [h _ ⟨c, fun s u _ => funext fun y => by obtain ⟨P, j⟩ := e s; rw [j, u, hL]; rfl⟩ i]
  have a : ∀ x : MonoidAlgebra ℚ_[p] X.Q, (x.coeff.sum fun q c => c • L (r q k l)) = L (MonoidAlgebra.lift ℚ_[p] _ _ r x k l) := fun x => by
    simp [MonoidAlgebra.lift_apply, Finsupp.sum, Matrix.sum_apply]
  rw [a, ← smul_eq_mul, ← Matrix.smul_apply]
  refine congrArg (fun M : Matrix n n A => L (M k l)) ?_
  refine freeAlgebra_span_pow_induction (P := fun c x => MonoidAlgebra.lift ℚ_[p] _ _ r (FreeAlgebra.lift ℚ_[p] (fun k => (MonoidAlgebra.of ℚ_[p] X.Q (X.z k) - 1)) x) = t ^ c • FreeAlgebra.lift ℚ_[p] Y x)
    (by simp only [map_one, pow_zero, one_smul]) (fun _ => by simp only [map_zero, smul_zero]) (fun c x y a b => by simp only [map_add, a, b, smul_add])
    (fun c a x b => by simp only [map_smul, b, smul_comm a]) (fun c k x b => ?_) (d i)
  simp only [map_mul, b, FreeAlgebra.lift_ι_apply, map_sub, MonoidAlgebra.lift_of, map_one, hY, add_sub_cancel_left, smul_mul_smul_comm, pow_succ']
theorem exists_X_pow_mul_leading_constantCoeff (π : A →ₗ[ℚ_[p]] PS p Unit) (hπ : ∀ (j : ℕ) a, π (t ^ j * a) = PowerSeries.X ^ j * π a) {D : X.Q → Matrix n n (PS p Unit)} (hD : ∀ q k l, D q k l = π (r q k l))
    (c : ∀ k l I, Continuous fun q => D q k l I) : ∃ U : X.I → Matrix n n (PS p Unit), ∀ i k l, cw (ev w) D (X.z i) k l = PowerSeries.X ^ (m + 1) * U i k l ∧
    PowerSeries.constantCoeff (U i k l) = PowerSeries.constantCoeff (π (FreeAlgebra.lift ℚ_[p] Y (δ i) k l)) := by
  choose U hU using fun i k l => exists_eq_X_pow_mul_of_coeff_eq (f := cw (ev w) D (X.z i) k l) (g := π (FreeAlgebra.lift ℚ_[p] Y (δ i) k l)) (m := m + 1) fun j hj => by
    have := word_eval_generator_leading_term r hr hY h d ((PowerSeries.coeff j).restrictScalars ℚ_[p] ∘ₗ π) (fun a => by
      exact PowerSeries.X_pow_dvd_iff.1 ⟨_, hπ _ a⟩ j hj) k l (by have := c k l (.single () j); simp only [hD] at this; exact this) i
    rw [← hπ]
    refine Eq.trans ?_ this
    change ev w (fun y => D y k l _) _ = _
    simp only [hD]; rfl
  exact ⟨fun i => of (U i), hU⟩
end
section
variable {α : X.Q →* Matrix n n (PS p Unit)} (f : IsIntegralFamily₂ α) {y : X.Q → Matrix n n (PS p Unit)} (hy : ∀ q, α q = 1 + powerSeriesVariable p • y q)
include f hy
theorem leadingTerm_dual_eq_lift {D E : X.Q → Matrix n n (PS p Unit)} (hD : IsFamilyDerivation α D) (e : D = powerSeriesVariable p • E) {w : WordCombination X} {m δ} (h : HasOrderWithLeadingTerm w m δ) (d : IsHomogeneousLeadingTerm₂ m δ) :
    ∃ U : X.I → Matrix n n (DualNumber (PS p Unit)), du (cw (ev w) α ∘ X.z) (cw (ev w) D ∘ X.z) = (TrivSqZeroExt.inl (powerSeriesVariable p ^ (m + 1)) : DualNumber (PS p Unit)) • U ∧
      (fun i => (U i).map (dualNumberMapAlgHom (constantCoeffAlgHom p))) = FreeAlgebra.lift ℚ_[p] (du (fun k => (y (X.z k)).map (constantCoeffAlgHom p)) fun k => (E (X.z k)).map (constantCoeffAlgHom p)) ∘ δ := by
  let r : X.Q →* Matrix n n (DualNumber (PS p Unit)) :=
    { toFun := fun q => matrixOfDualParts (α q) (D q)
      map_one' := by rw [map_one, show D 1 = 0 by simpa using hD.2 1 1, matrixOfDualParts_one_zero]
      map_mul' := fun a b => by rw [matrixOfDualParts_mul, map_mul, hD.2] }
  have hr : ∀ q, r q = 1 + (TrivSqZeroExt.inl (powerSeriesVariable p) : DualNumber (PS p Unit)) • matrixOfDualParts (y q) (E q) := fun q => by rw [← matrixOfDualParts_one_add_smul, ← hy, ← Pi.smul_apply, ← e]; rfl
  obtain ⟨U, u⟩ := exists_X_pow_mul_leading_constantCoeff r (fun q => ⟨_, hr q⟩) (fun i => hr _) h d.2 (TrivSqZeroExt.fstHom ℚ_[p] _ _).toLinearMap (fun j a => by simp) (D := α) (fun _ _ _ => rfl) fun k l I => (f k l I).1
  obtain ⟨V, v⟩ := exists_X_pow_mul_leading_constantCoeff r (fun q => ⟨_, hr q⟩) (fun i => hr _) h d.2 ((TrivSqZeroExt.sndHom _ _).restrictScalars ℚ_[p]) (fun j a => by simp [TrivSqZeroExt.inl_pow]) (D := D) (fun _ _ _ => rfl) hD.1
  refine ⟨fun i => matrixOfDualParts (U i) (V i), funext fun i => Matrix.ext fun k l => TrivSqZeroExt.ext ((u i k l).1.trans (by simp [fst_matrixOfDualParts])) ((v i k l).1.trans (by simp [fst_matrixOfDualParts, snd_matrixOfDualParts])), funext fun i => ?_⟩
  rw [show du (fun k => (y (X.z k)).map (constantCoeffAlgHom p)) (fun k => (E (X.z k)).map (constantCoeffAlgHom p)) = fun k => (matrixOfDualParts (y (X.z k)) (E (X.z k))).map (dualNumberMapAlgHom (constantCoeffAlgHom p)) from
    funext fun i => Matrix.ext fun k l => TrivSqZeroExt.ext (fst_dualNumberMapAlgHom (constantCoeffAlgHom p) (matrixOfDualParts _ _ k l)).symm (snd_dualNumberMapAlgHom (constantCoeffAlgHom p) (matrixOfDualParts _ _ k l)).symm, Function.comp_apply, ← map_freeAlgebra_lift_matrix]
  refine Matrix.ext fun k l => TrivSqZeroExt.ext ?_ ?_
  · simp only [map_apply, fst_dualNumberMapAlgHom]; exact (u i k l).2
  · simp only [map_apply, snd_dualNumberMapAlgHom]; exact (v i k l).2
end
end ProPGrothendieck.SurfaceGroupOuterActions.K
