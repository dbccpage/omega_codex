import Gln.AutomorphicForms.GeneralLinear.WhittakerRays.Defs

open Polynomial
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaIwahoriEigenvector
open GeneralLinearForms.WhittakerRays

variable {H : Type} [Group H]

def tr (y : H) : Module.End ℂ (H → ℂ) := LinearMap.funLeft ℂ ℂ (· * y)

theorem tr_apply (y : H) (F : H → ℂ) (g : H) : tr y F g = F (g * y) := rfl

def IsRightTranslateSum (Q : Submonoid H) (A : Module.End ℂ (H → ℂ)) : Prop := ∃ μ : H →₀ ℂ, (∀ y ∈ μ.support, y ∈ Q) ∧ ∀ F, A F = act μ F

variable {Q : Submonoid H}

theorem isRightTranslateSum_smul_translate {y : H} (hy : y ∈ Q) (a : ℂ) : IsRightTranslateSum Q (a • tr y) := by
  refine ⟨Finsupp.single y a, fun z hz => ?_, fun F => ?_⟩
  · have := Finsupp.support_single_subset hz
    rw [Finset.mem_singleton] at this; rwa [this]
  · funext g; simp [act, tr_apply]

theorem isRightTranslateSum_zero : IsRightTranslateSum Q 0 := ⟨0, by simp, fun F => by funext g; simp [act]⟩

theorem isRightTranslateSum_add {A B : Module.End ℂ (H → ℂ)} (hA : IsRightTranslateSum Q A) (hB : IsRightTranslateSum Q B) : IsRightTranslateSum Q (A + B) := by
  obtain ⟨μ, h1, h2⟩ := hA
  obtain ⟨ν, h3, h4⟩ := hB
  refine ⟨μ + ν, fun z hz => ?_, fun F => ?_⟩
  · rcases Finset.mem_union.1 (Finsupp.support_add hz) with h | h
    · exact h1 z h
    · exact h3 z h
  · funext g
    rw [LinearMap.add_apply, h2, h4]
    simp only [act, Pi.add_apply]
    rw [Finsupp.sum_add_index' (by simp) (by intros; ring)]

theorem isRightTranslateSum_sum {ι : Type} (s : Finset ι) (A : ι → Module.End ℂ (H → ℂ)) (h : ∀ i ∈ s, IsRightTranslateSum Q (A i)) : IsRightTranslateSum Q (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isRightTranslateSum_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isRightTranslateSum_add (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

theorem Rp_iff_exists_sum_smul_tr (A : Module.End ℂ (H → ℂ)) : IsRightTranslateSum Q A ↔ ∃ μ : H →₀ ℂ, (∀ y ∈ μ.support, y ∈ Q) ∧ A = ∑ y ∈ μ.support, μ y • tr y := by
  constructor
  · rintro ⟨μ, h1, h2⟩
    refine ⟨μ, h1, LinearMap.ext fun F => ?_⟩
    rw [h2]; funext g
    simp [act, Finsupp.sum, LinearMap.sum_apply, Finset.sum_apply, tr_apply]
  · rintro ⟨μ, h1, rfl⟩
    exact isRightTranslateSum_sum _ _ fun y hy => isRightTranslateSum_smul_translate (h1 y hy) _

theorem tr_mul (y z : H) : tr y * tr z = tr (y * z) := by
  ext F g; simp [tr_apply, mul_assoc]

theorem isRightTranslateSum_mul {A B : Module.End ℂ (H → ℂ)} (hA : IsRightTranslateSum Q A) (hB : IsRightTranslateSum Q B) : IsRightTranslateSum Q (A * B) := by
  obtain ⟨μ, h1, rfl⟩ := (Rp_iff_exists_sum_smul_tr A).1 hA
  obtain ⟨ν, h3, rfl⟩ := (Rp_iff_exists_sum_smul_tr B).1 hB
  rw [Finset.sum_mul]
  refine isRightTranslateSum_sum _ _ fun y hy => ?_
  rw [Finset.mul_sum]
  refine isRightTranslateSum_sum _ _ fun z hz => ?_
  rw [smul_mul_smul_comm, tr_mul]
  exact isRightTranslateSum_smul_translate (Q.mul_mem (h1 y hy) (h3 z hz)) _

theorem isRightTranslateSum_algebraMap (a : ℂ) : IsRightTranslateSum Q (algebraMap ℂ _ a) := by
  have := isRightTranslateSum_smul_translate (Q := Q) Q.one_mem a
  have h : (a • tr (1 : H)) = algebraMap ℂ (Module.End ℂ (H → ℂ)) a := by
    ext F g; simp [tr_apply]
  rwa [h] at this

theorem isRightTranslateSum_pow {A : Module.End ℂ (H → ℂ)} (hA : IsRightTranslateSum Q A) (m : ℕ) : IsRightTranslateSum Q (A ^ m) := by
  induction m with
  | zero => simpa using isRightTranslateSum_algebraMap (Q := Q) 1
  | succ m ih => rw [pow_succ]; exact isRightTranslateSum_mul ih hA

theorem Rp_aeval_of_Rp {A : Module.End ℂ (H → ℂ)} (hA : IsRightTranslateSum Q A) (p : ℂ[X]) : IsRightTranslateSum Q (aeval A p) := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add]; exact isRightTranslateSum_add ha hb
  | monomial m a => rw [aeval_monomial]; exact isRightTranslateSum_mul (isRightTranslateSum_algebraMap a) (isRightTranslateSum_pow hA m)

theorem isRightTranslateSum_list_prod (L : List (Module.End ℂ (H → ℂ))) (h : ∀ A ∈ L, IsRightTranslateSum Q A) : IsRightTranslateSum Q L.prod := by
  induction L with
  | nil => simpa using isRightTranslateSum_algebraMap (Q := Q) 1
  | cons b t ih => rw [List.prod_cons]; exact isRightTranslateSum_mul (h b (by simp)) (ih fun A hA => h A (List.mem_cons_of_mem _ hA))

end GeneralLinearForms.Proofs₂.LocalZetaIwahoriEigenvector
