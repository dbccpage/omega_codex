import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LieTheory.RowDeterminants.ActionOnSmoothFunctions

open Complex Matrix Set

noncomputable section
namespace GeneralLinearForms.Proofs₂.FirstRowExpansion
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.GodementJacquet RamanujanSelberg GeneralLinearForms.Proofs₂.MatrixDerivatives

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

abbrev al (c : ℂ) : W 𝕜 n := algebraMap ℂ (W 𝕜 n) c

def evalOperator (f : V 𝕜 n) (g : GL (Fin n) 𝕜) : W 𝕜 n →ₗ[ℂ] ℂ where
  toFun D := (D.1 f).1 g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem evalOperator_apply (f : V 𝕜 n) (g : GL (Fin n) 𝕜) (D : W 𝕜 n) : evalOperator f g D = (D.1 f).1 g := rfl
theorem evl_mul_eq_evl_apply (f : V 𝕜 n) (g : GL (Fin n) 𝕜) (D D' : W 𝕜 n) : evalOperator f g (D * D') = evalOperator (D'.1 f) g D := rfl
theorem evl_Ed_eq_dE (f : V 𝕜 n) (g : GL (Fin n) 𝕜) (a b : Fin n) : evalOperator f g (ComplexifiedBasisField a b) = elementaryLieDerivative (MonoidHom.id _) a b f.1 g := complexifiedBasisField_apply a b f g
theorem evl_al_eq_mul (f : V 𝕜 n) (g : GL (Fin n) 𝕜) (c : ℂ) : evalOperator f g (al c) = c * f.1 g := rfl

def G {m : ℕ} (r s : Fin m → Fin n) (t : Fin m → ℂ) (u : ℂ) (a c : Fin m) : W 𝕜 n :=
  ComplexifiedBasisField (r a) (s c) + if r a = s c then al (u + t a) else 0

theorem exists_rowDet_eq_polynomial {m : ℕ} (r s : Fin m → Fin n) (t : Fin m → ℂ) : ∃ C : ℕ → W 𝕜 n, ∀ u : ℂ,
    rdt (G r s t u) = ∑ j ∈ Finset.range (m + 1), u ^ j • C j := by
  obtain ⟨C, hC⟩ := pol (k := ℂ) m (fun a c => (ComplexifiedBasisField (r a) (s c) + if r a = s c then al (t a) else 0 : W 𝕜 n)) (fun a c => r a = s c)
  refine ⟨C, fun u => ?_⟩
  rw [← hC u]
  congr 1
  funext a c
  unfold G
  split_ifs
  · rw [al, al, map_add]; abel
  · simp

theorem G_val {m : ℕ} (r s : Fin m → Fin n) (t : Fin m → ℂ) (u : ℂ) (f : V 𝕜 n) (g : GL (Fin n) 𝕜) :
    evalOperator f g (rdt (G r s t u)) = ∑ σ : Equiv.Perm (Fin m), (σ.sign : ℤ) * (List.finRange m).foldr
      (fun a h y => elementaryLieDerivative (MonoidHom.id _) (r a) (s (σ a)) h y + if r a = s (σ a) then (u + t a) * h y else 0) f.1 g := by
  refine rowDet_val_apply_eq_sum_perm _ (fun σ a h y => elementaryLieDerivative (MonoidHom.id _) (r a) (s (σ a)) h y + if r a = s (σ a) then (u + t a) * h y else 0) ?_ f g
  intro σ a f
  funext y
  change evalOperator f y (G r s t u a (σ a)) = _
  unfold G
  rw [map_add, evl_Ed_eq_dE]
  split_ifs
  · rw [evl_al_eq_mul]
  · rw [map_zero]

end GeneralLinearForms.Proofs₂.FirstRowExpansion
