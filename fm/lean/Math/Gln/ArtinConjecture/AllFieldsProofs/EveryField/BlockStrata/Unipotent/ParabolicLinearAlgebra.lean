import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Unipotent.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.StrataBlockAnnihilation
open CategoryTheory ArtinAllFields.Ch ArtinAllFields.Cx ArtinAllFields.EF.Sh

variable {N : ℕ} {K : Type} [Field K] [NumberField K]

theorem par_mem {F : CoordSubspace K N} (γ : par F) {x : Fin N → K} (hx : x ∈ F) : (γ : GeneralLinearOver K N).1.mulVec x ∈ F := by
  have h : Submodule.map ((γ : GeneralLinearOver K N) : Matrix (Fin N) (Fin N) K).mulVecLin F = F := γ.2
  have m : (γ : GeneralLinearOver K N).1.mulVec x ∈ Submodule.map ((γ : GeneralLinearOver K N) : Matrix (Fin N) (Fin N) K).mulVecLin F := ⟨x, hx, rfl⟩
  rwa [h] at m

theorem mulVec_mul' {F : CoordSubspace K N} (a b : par F) (x : Fin N → K) :
    ((a * b : par F) : GeneralLinearOver K N).1.mulVec x = (a : GeneralLinearOver K N).1.mulVec ((b : GeneralLinearOver K N).1.mulVec x) := by
  simp [Matrix.mulVec_mulVec]

theorem mulVec_inv_cancel {F : CoordSubspace K N} (a : par F) (x : Fin N → K) :
    (a : GeneralLinearOver K N).1.mulVec (((a⁻¹ : par F) : GeneralLinearOver K N).1.mulVec x) = x := by
  rw [← mulVec_mul']; simp

theorem mulVec_cancel_inv {F : CoordSubspace K N} (a : par F) (x : Fin N → K) :
    ((a⁻¹ : par F) : GeneralLinearOver K N).1.mulVec ((a : GeneralLinearOver K N).1.mulVec x) = x := by
  rw [← mulVec_mul']; simp

theorem rad_normal (F : CoordSubspace K N) : (rad F).Normal where
  conj_mem n hn g := by
    obtain ⟨n1, n2⟩ := hn
    refine ⟨fun x hx => ?_, fun x => ?_⟩
    · rw [mulVec_mul', mulVec_mul', n1 _ (par_mem g⁻¹ hx), mulVec_inv_cancel]
    · rw [mulVec_mul', mulVec_mul']
      have e : (g : GeneralLinearOver K N).1.mulVec ((n : GeneralLinearOver K N).1.mulVec (((g⁻¹ : par F) : GeneralLinearOver K N).1.mulVec x)) - x =
          (g : GeneralLinearOver K N).1.mulVec ((n : GeneralLinearOver K N).1.mulVec (((g⁻¹ : par F) : GeneralLinearOver K N).1.mulVec x) -
            ((g⁻¹ : par F) : GeneralLinearOver K N).1.mulVec x) := by
        rw [Matrix.mulVec_sub, mulVec_inv_cancel]
      rw [e]
      exact par_mem g (n2 _)

theorem blockScalarElement_mulVec (k : ℕ) (u : Kˣ) (z : GeneralLinearOver K N) (hz : IsBlockScalarElement k u z) :
    (∀ x ∈ EndAndLeviPositions.stp N K k, z.1.mulVec x = (u : K) • x) ∧ ∀ x, z.1.mulVec x - x ∈ EndAndLeviPositions.stp N K k := by
  have hd : z.1 = Matrix.diagonal fun i : Fin N => if i.1 < k then (u : K) else 1 := by
    ext i j
    rw [hz i j, Matrix.diagonal_apply]
  have mv : ∀ x i, z.1.mulVec x i = (if i.1 < k then (u : K) else 1) * x i := fun x i => by
    rw [hd, Matrix.mulVec_diagonal]
  refine ⟨fun x hx => funext fun i => ?_, fun x => ?_⟩
  · simp only [EndAndLeviPositions.stp, Submodule.mem_pi, Set.mem_ofPred_eq, Submodule.mem_bot] at hx
    rw [mv, Pi.smul_apply, smul_eq_mul]
    split_ifs with h
    · rfl
    · rw [hx i (not_lt.1 h)]; simp
  · simp only [EndAndLeviPositions.stp, Submodule.mem_pi, Set.mem_ofPred_eq, Submodule.mem_bot]
    intro i hi
    rw [Pi.sub_apply, mv, if_neg (not_lt.2 hi), one_mul, sub_self]

theorem comm_rad (F : CoordSubspace K N) (a : K) (z : par F) (h₁ : ∀ x ∈ F, (z : GeneralLinearOver K N).1.mulVec x = a • x)
    (h₂ : ∀ x, (z : GeneralLinearOver K N).1.mulVec x - x ∈ F) (γ : par F) : γ * z * γ⁻¹ * z⁻¹ ∈ rad F := by
  refine ⟨fun x hx => ?_, fun x => ?_⟩
  · simp only [mulVec_mul']
    set y := ((z⁻¹ : par F) : GeneralLinearOver K N).1.mulVec x
    have hy : y ∈ F := par_mem z⁻¹ hx
    have zy : (z : GeneralLinearOver K N).1.mulVec y = x := mulVec_inv_cancel z x
    rw [h₁ _ (par_mem γ⁻¹ hy), Matrix.mulVec_smul, mulVec_inv_cancel, ← h₁ _ hy, zy]
  · simp only [mulVec_mul']
    set w := ((z⁻¹ : par F) : GeneralLinearOver K N).1.mulVec x
    have hw : x - w ∈ F := by
      have := h₂ w
      rwa [show (z : GeneralLinearOver K N).1.mulVec w = x from mulVec_inv_cancel z x] at this
    have e : (γ : GeneralLinearOver K N).1.mulVec ((z : GeneralLinearOver K N).1.mulVec (((γ⁻¹ : par F) : GeneralLinearOver K N).1.mulVec w)) - x =
        (γ : GeneralLinearOver K N).1.mulVec ((z : GeneralLinearOver K N).1.mulVec (((γ⁻¹ : par F) : GeneralLinearOver K N).1.mulVec w) -
          ((γ⁻¹ : par F) : GeneralLinearOver K N).1.mulVec w) - (x - w) := by
      rw [Matrix.mulVec_sub, mulVec_inv_cancel]; abel
    rw [e]
    exact F.sub_mem (par_mem γ (h₂ _)) hw

end ArtinAllFieldsProofs.StrataBlockAnnihilation
