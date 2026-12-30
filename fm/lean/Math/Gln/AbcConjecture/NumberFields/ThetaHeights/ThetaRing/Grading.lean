module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaRing.Forms
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaForms.ReductionAndIntegrality

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

open AbcNumberFields.Preliminaries₃

theorem modularRing_induction {M : ℕ} {p : BaseRing g → Prop}
    (root : p (algebraMap ℂ (BaseRing g) (levelRoot M))) (rat : ∀ q : ℚ, p (algebraMap ℚ (BaseRing g) q))
    (theta : ∀ c, p (thetaNull M c)) (gradient : ∀ E, p (gradientForm M E))
    (add : ∀ F G, F ∈ modularRing g M → G ∈ modularRing g M → p F → p G → p (F + G))
    (mul : ∀ F G, F ∈ modularRing g M → G ∈ modularRing g M → p F → p G → p (F * G))
    (jacobian : ∀ F, F ∈ modularRing g M → p F → ∀ (f : Frame g M) (i : BaseIndex g),
      p (modularJacobian (Function.update (fun s => thetaNull M (f s)) i F))) :
    ∀ F ∈ modularRing g M, p F := by
  let S : Subalgebra ℚ (BaseRing g) :=
    { carrier := {F | F ∈ modularRing g M ∧ p F}
      mul_mem' := fun {F G} hF hG => ⟨mul_mem hF.1 hG.1, mul F G hF.1 hG.1 hF.2 hG.2⟩
      add_mem' := fun {F G} hF hG => ⟨add_mem hF.1 hG.1, add F G hF.1 hG.1 hF.2 hG.2⟩
      algebraMap_mem' := fun q => ⟨Subalgebra.algebraMap_mem _ q, rat q⟩ }
  have hS : modularRing g M ≤ S := by
    refine sInf_le ⟨⟨levelRoot_mem_modularRing M, root⟩, fun c => ⟨thetaNull_mem_modularRing M c, theta c⟩,
      fun E => ⟨gradientForm_mem_modularRing M E, gradient E⟩, fun F hF f i => ?_⟩
    exact ⟨modularJacobian_mem_modularRing hF.1 f i, jacobian F hF.1 hF.2 f i⟩
  exact fun F hF => (hS hF).2

private def IsGradedSum (g M : ℕ) (F : BaseRing g) : Prop :=
  ∃ (D : ℕ) (G : ℕ → BaseRing g),
    (∀ d, G d ∈ modularRing g M ∧ IsFormOfDegree d (G d)) ∧ F = ∑ d ∈ Finset.range D, G d

private theorem isGradedSum_of_form {M k : ℕ} {H : BaseRing g} (hH : H ∈ modularRing g M)
    (hk : IsFormOfDegree k H) : IsGradedSum g M H := by
  refine ⟨k + 1, fun j => if j = k then H else 0, fun j => ?_, ?_⟩
  · dsimp only
    split_ifs with hj
    · exact ⟨hH, hj ▸ hk⟩
    · exact ⟨zero_mem _, isFormOfDegree_zero j⟩
  · rw [Finset.sum_ite_eq']
    simp

private theorem isGradedSum_zero (M : ℕ) : IsGradedSum g M 0 :=
  isGradedSum_of_form (zero_mem _) (isFormOfDegree_zero 0)

private theorem sum_range_cutoff (D E : ℕ) (G : ℕ → BaseRing g) :
    ∑ d ∈ Finset.range (D + E), (if d < D then G d else 0) = ∑ d ∈ Finset.range D, G d := by
  rw [Finset.sum_range_add]
  have h : ∑ x ∈ Finset.range E, (if D + x < D then G (D + x) else 0) = 0 :=
    Finset.sum_eq_zero fun x _ => by simp
  rw [h, add_zero]
  exact Finset.sum_congr rfl fun d hd => by simp [Finset.mem_range.mp hd]

private theorem cutoff_mem {M D : ℕ} {G : ℕ → BaseRing g}
    (h : ∀ d, G d ∈ modularRing g M ∧ IsFormOfDegree d (G d)) (d : ℕ) :
    (if d < D then G d else 0) ∈ modularRing g M ∧ IsFormOfDegree d (if d < D then G d else 0) := by
  split_ifs
  · exact h d
  · exact ⟨zero_mem _, isFormOfDegree_zero d⟩

private theorem IsGradedSum.add {M : ℕ} {F G : BaseRing g} (hF : IsGradedSum g M F) (hG : IsGradedSum g M G) :
    IsGradedSum g M (F + G) := by
  obtain ⟨D, A, hA, rfl⟩ := hF
  obtain ⟨E, B, hB, rfl⟩ := hG
  refine ⟨D + E, fun d => (if d < D then A d else 0) + (if d < E then B d else 0), fun d => ?_, ?_⟩
  · exact ⟨add_mem (cutoff_mem hA d).1 (cutoff_mem hB d).1, (cutoff_mem hA d).2.add (cutoff_mem hB d).2⟩
  · rw [Finset.sum_add_distrib, sum_range_cutoff, add_comm D E, sum_range_cutoff]

private theorem isGradedSum_sum {M : ℕ} {ι : Type*} (s : Finset ι) (f : ι → BaseRing g)
    (h : ∀ i ∈ s, IsGradedSum g M (f i)) : IsGradedSum g M (∑ i ∈ s, f i) :=
  Finset.sum_induction f (IsGradedSum g M) (fun _ _ => IsGradedSum.add) (isGradedSum_zero M) h

private theorem modularJacobian_update_add (v : BaseIndex g → BaseRing g) (i : BaseIndex g)
    (F G : BaseRing g) : modularJacobian (Function.update v i (F + G)) =
      modularJacobian (Function.update v i F) + modularJacobian (Function.update v i G) := by
  have key : ∀ H : BaseRing g, smoothRing.jacobian (Function.update v i H) =
      (Matrix.updateRow (Matrix.of fun s t : BaseIndex g => smoothRing.derivation (baseOpen g) (Pi.single t 1) (v s))
        i (fun t => smoothRing.derivation (baseOpen g) (Pi.single t 1) H)).det := by
    intro H
    unfold smoothRing.jacobian
    congr 1
    ext s t
    rcases eq_or_ne s i with rfl | hs
    · simp
    · simp [Matrix.updateRow_ne hs, Function.update_of_ne hs]
  have hrow : (fun t => smoothRing.derivation (baseOpen g) (Pi.single t 1) (F + G)) =
      (fun t => smoothRing.derivation (baseOpen g) (Pi.single t 1) F) +
        fun t => smoothRing.derivation (baseOpen g) (Pi.single t 1) G := by
    ext1 t
    simp
  unfold modularJacobian
  rw [key, key, key, hrow, Matrix.det_updateRow_add, mul_add, smul_add]

private theorem modularJacobian_update_sum (v : BaseIndex g → BaseRing g) (i : BaseIndex g) {ι : Type*}
    (s : Finset ι) (A : ι → BaseRing g) : modularJacobian (Function.update v i (∑ d ∈ s, A d)) =
      ∑ d ∈ s, modularJacobian (Function.update v i (A d)) :=
  map_sum (AddMonoidHom.mk' (fun F => modularJacobian (Function.update v i F))
    (modularJacobian_update_add v i)) A s

private theorem isFormOfDegree_algebraMap_rat (q : ℚ) : IsFormOfDegree 0 (algebraMap ℚ (BaseRing g) q) := by
  rw [IsScalarTower.algebraMap_apply ℚ ℂ (BaseRing g)]
  exact isFormOfDegree_algebraMap _

theorem modularGraded (g M : ℕ) : ModularGraded g M := by
  intro F hF
  refine modularRing_induction (p := IsGradedSum g M)
    (isGradedSum_of_form (levelRoot_mem_modularRing M) (isFormOfDegree_algebraMap _))
    (fun q => isGradedSum_of_form (Subalgebra.algebraMap_mem _ q) (isFormOfDegree_algebraMap_rat q))
    (fun c => isGradedSum_of_form (thetaNull_mem_modularRing M c) (isFormOfDegree_thetaNull M c))
    (fun E => isGradedSum_of_form (gradientForm_mem_modularRing M E) (isFormOfDegree_gradientForm M E))
    (fun _ _ _ _ hF hG => hF.add hG) ?_ ?_ F hF
  · rintro _ _ _ _ ⟨D, A, hA, rfl⟩ ⟨E, B, hB, rfl⟩
    rw [Finset.sum_mul_sum]
    exact isGradedSum_sum _ _ fun d _ => isGradedSum_sum _ _ fun e _ =>
      isGradedSum_of_form (mul_mem (hA d).1 (hB e).1) ((hA d).2.mul (hB e).2)
  · rintro _ _ ⟨D, A, hA, rfl⟩ f i
    rw [modularJacobian_update_sum]
    refine isGradedSum_sum _ _ fun d _ => isGradedSum_of_form (modularJacobian_mem_modularRing (hA d).1 f i)
      (isFormOfDegree_modularJacobian (d := Function.update (fun _ => 1) i d) fun s => ?_)
    rcases eq_or_ne s i with rfl | hs
    · simpa using (hA d).2
    · simpa [Function.update_of_ne hs] using isFormOfDegree_thetaNull M (f s)

def formSpan (g M d : ℕ) : Submodule ℂ (BaseRing g) :=
  Submodule.span ℂ {F | F ∈ modularRing g M ∧ IsFormOfDegree d F}

end AbcNumberFields.ThetaHeights
