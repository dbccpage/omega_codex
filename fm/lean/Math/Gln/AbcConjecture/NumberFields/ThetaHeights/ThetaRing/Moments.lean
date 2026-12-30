module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaForms.Statements

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

open AbcNumberFields.Preliminaries₃

def momentAlgebra (g M : ℕ) : Subalgebra ℚ (BaseRing g) :=
  Algebra.adjoin ℚ (insert (algebraMap ℂ (BaseRing g) (levelRoot M)) (insert (baseScale g)
    (Set.range fun p : Multiset (Fin g) × Characteristic g M => nullMoment p.1 M p.2)))

private def derivWeight (t : BaseIndex g) : ℂ := t.elim 1 fun _ => (2 * Real.pi * I)⁻¹

private def scaledDerivation (t : BaseIndex g) : Derivation ℂ (BaseRing g) (BaseRing g) :=
  derivWeight t • smoothRing.derivation (baseOpen g) (Pi.single t 1)

private theorem det_mem_of_forall_mem {n : Type} [Fintype n] [DecidableEq n] {S : Subalgebra ℚ (BaseRing g)}
    (A : Matrix n n (BaseRing g)) (hA : ∀ i j, A i j ∈ S) : A.det ∈ S := by
  have h := RingHom.map_det S.val.toRingHom (Matrix.of fun i j => (⟨A i j, hA i j⟩ : S))
  have hm : S.val.toRingHom.mapMatrix (Matrix.of fun i j => (⟨A i j, hA i j⟩ : S)) = A := by
    ext i j
    rfl
  rw [hm] at h
  rw [← h]
  exact Subtype.property _

private theorem baseScale_mem (M : ℕ) : baseScale g ∈ momentAlgebra g M :=
  Algebra.subset_adjoin (Or.inr (Or.inl rfl))

private theorem nullMoment_mem (s : Multiset (Fin g)) (M : ℕ) (c : Characteristic g M) :
    nullMoment s M c ∈ momentAlgebra g M :=
  Algebra.subset_adjoin (Or.inr (Or.inr ⟨(s, c), rfl⟩))

private theorem scaledDerivation_mem {M : ℕ} (t : BaseIndex g) {F : BaseRing g} (hF : F ∈ momentAlgebra g M) :
    scaledDerivation t F ∈ momentAlgebra g M := by
  induction hF using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | ⟨⟨s, c⟩, rfl⟩
    · rw [scaledDerivation, Derivation.smul_apply, Derivation.map_algebraMap, smul_zero]
      exact zero_mem _
    · rw [scaledDerivation, Derivation.smul_apply, derivation_baseScale]
      split_ifs with ht
      · subst ht
        rw [derivWeight, Option.elim_none, one_smul]
        exact one_mem _
      · rw [smul_zero]
        exact zero_mem _
    · cases t with
      | none =>
        rw [scaledDerivation, Derivation.smul_apply, derivation_none_nullMoment, smul_zero]
        exact zero_mem _
      | some p =>
        rw [scaledDerivation, Derivation.smul_apply, derivation_some_nullMoment, smul_smul, derivWeight,
          Option.elim_some, inv_mul_cancel₀ two_pi_I_ne_zero, one_smul]
        exact nullMoment_mem _ M c
  | algebraMap r =>
    rw [IsScalarTower.algebraMap_apply ℚ ℂ (BaseRing g), Derivation.map_algebraMap]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

private theorem modularJacobian_eq (G : BaseIndex g → BaseRing g) :
    modularJacobian G = baseScale g ^ (2 * g + 3) * (Matrix.of fun s t => scaledDerivation t (G s)).det := by
  have hB : (Matrix.of fun s t => scaledDerivation t (G s)) = Matrix.of fun s t =>
      (fun t => algebraMap ℂ (BaseRing g) (derivWeight t)) t *
        (Matrix.of fun s t => smoothRing.derivation (baseOpen g) (Pi.single t 1) (G s)) s t := by
    ext s t
    rw [Matrix.of_apply, Matrix.of_apply, Matrix.of_apply, scaledDerivation, Derivation.smul_apply,
      Algebra.smul_def]
  rw [hB, Matrix.det_mul_row, Fintype.prod_option, modularJacobian, smoothRing.jacobian]
  simp only [derivWeight, Option.elim_none, Option.elim_some, map_one, one_mul, Finset.prod_const,
    Finset.card_univ, ← map_pow, inv_pow, Algebra.smul_def]
  ring

theorem modularRing_le_momentAlgebra (g M : ℕ) : modularRing g M ≤ momentAlgebra g M := by
  refine sInf_le ⟨Algebra.subset_adjoin (Set.mem_insert _ _), fun c => ?_, fun E => ?_, fun F hF f i => ?_⟩
  · exact mul_mem (baseScale_mem M) (nullMoment_mem 0 M c)
  · exact mul_mem (pow_mem (baseScale_mem M) _)
      (det_mem_of_forall_mem _ fun i j => nullMoment_mem {j} M (E i))
  · have hG : ∀ s, Function.update (fun s => thetaNull M (f s)) i F s ∈ momentAlgebra g M := by
      intro s
      rcases eq_or_ne s i with rfl | hs
      · rw [Function.update_self]
        exact hF
      · rw [Function.update_of_ne hs]
        exact mul_mem (baseScale_mem M) (nullMoment_mem 0 M (f s))
    rw [modularJacobian_eq]
    exact mul_mem (pow_mem (baseScale_mem M) _)
      (det_mem_of_forall_mem _ fun s t => scaledDerivation_mem t (hG s))

end AbcNumberFields.ThetaHeights
