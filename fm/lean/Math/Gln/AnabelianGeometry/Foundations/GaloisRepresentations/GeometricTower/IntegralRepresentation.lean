import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.LefschetzRationality.SubgroupStatements
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.Representation

noncomputable section

namespace PadicSections
namespace G

open GeometricTowerFields FunctionFieldLFunctionRoots

def NormalizedRepMatrixHom {l : ℕ} [Fact l.Prime] {C E : Type} [Field C] [Field E] [Algebra ℚ_[l] E]
    (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l) (W : HE.GK C →* Matrix.GeneralLinearGroup (Fin 2) E)
    (s : HE.GK C →* (EllAdicAlgClosure l)ˣ) : HE.GK C →* Matrix (Fin 2) (Fin 2) (EllAdicAlgClosure l) where
  toFun := normalizedRepMatrix j W s
  map_one' := by
    simp [normalizedRepMatrix]
  map_mul' := by
    intro σ τ
    simp only [normalizedRepMatrix, map_mul, mul_inv, Units.val_mul]
    rw [show ((W σ : Matrix (Fin 2) (Fin 2) E) * (W τ : Matrix (Fin 2) (Fin 2) E)).map j =
      ((W σ : Matrix (Fin 2) (Fin 2) E).map j) * ((W τ : Matrix (Fin 2) (Fin 2) E).map j) from
      Matrix.map_mul (f := (j : E →+* EllAdicAlgClosure l))]
    rw [smul_mul_smul_comm]

def NormalizedRepGLHom {l : ℕ} [Fact l.Prime] {C E : Type} [Field C] [Field E] [Algebra ℚ_[l] E]
    (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l) (W : HE.GK C →* Matrix.GeneralLinearGroup (Fin 2) E)
    (s : HE.GK C →* (EllAdicAlgClosure l)ˣ) : HE.GK C →* Matrix.GeneralLinearGroup (Fin 2) (EllAdicAlgClosure l) :=
  (NormalizedRepMatrixHom j W s).toHomUnits

theorem normalizedRepGLHom_val {l : ℕ} [Fact l.Prime] {C E : Type} [Field C] [Field E] [Algebra ℚ_[l] E]
    (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l) (W : HE.GK C →* Matrix.GeneralLinearGroup (Fin 2) E)
    (s : HE.GK C →* (EllAdicAlgClosure l)ˣ) (σ : HE.GK C) :
    (NormalizedRepGLHom j W s σ : Matrix (Fin 2) (Fin 2) (EllAdicAlgClosure l)) = normalizedRepMatrix j W s σ := rfl


theorem exists_order_rep_of_entries_mem_range {G O E : Type} [Group G] [CommRing O] [Field E] (ι : O →+* E)
    (hι : Function.Injective ι) {n : ℕ} (R : G →* Matrix.GeneralLinearGroup (Fin n) E)
    (hR : ∀ h i j, (R h : Matrix (Fin n) (Fin n) E) i j ∈ Set.range ι) :
    ∃ Ψ : G →* ((Fin n → O) ≃ₗ[O] (Fin n → O)),
      ∀ σ, Cmp ι (R σ : Matrix (Fin n) (Fin n) E) (Ψ σ) := by
  obtain ⟨ρ, hρ⟩ := IntegralMatrixRepresentationTower.exists_representation_compatible_of_rel ι hι R hR (fun g σ => σ = g)
    (fun g => ⟨g, rfl⟩) (fun g σ σ' h h' => by rw [h, h']) rfl
    (fun g g' σ σ' h h' => by rw [h, h'])
  refine ⟨(LinearMap.GeneralLinearGroup.generalLinearEquiv O (Fin n → O)).toMonoidHom.comp
    ρ.asGroupHom, fun σ => ?_⟩
  intro v
  exact hρ σ σ rfl v

theorem rep_conj_compat_of_rel {G D O E : Type} [Group G] [Group D] [CommRing O] [Field E]
    (ι : O →+* E) (hι : Function.Injective ι) {n : ℕ}
    (R : G →* Matrix.GeneralLinearGroup (Fin n) E) (ρ : Representation O D (Fin n → O))
    (Ψ : G →* ((Fin n → O) ≃ₗ[O] (Fin n → O))) (rel : D → G → Prop)
    (hρ : ∀ g σ, rel g σ → Cmp ι (R σ : Matrix (Fin n) (Fin n) E) (ρ g))
    (hΨ : ∀ σ, Cmp ι (R σ : Matrix (Fin n) (Fin n) E) (Ψ σ)) (σ τ : G) (g g' : D)
    (hτ : rel g τ) (hτ' : rel g' (σ * τ * σ⁻¹)) : ∀ v, Ψ σ (ρ g v) = ρ g' (Ψ σ v) := by
  intro v
  have h1 : (fun i => ι (Ψ σ (ρ g v) i)) = (fun i => ι (ρ g' (Ψ σ v) i)) := by
    rw [hΨ σ (ρ g v), hρ g τ hτ v, hρ g' _ hτ' (Ψ σ v), hΨ σ v, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, ← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul,
      inv_mul_cancel_right]
  funext i
  exact hι (congrFun h1 i)

end G
end PadicSections
