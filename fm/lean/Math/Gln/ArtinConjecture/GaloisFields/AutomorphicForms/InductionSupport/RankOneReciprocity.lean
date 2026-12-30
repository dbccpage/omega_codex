import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Statement
import Mathlib
open Matrix
open scoped Classical
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.l3b
variable {x : LocalCorrespondence.LF}

def sc {y : LocalCorrespondence.LF} (P : LocalCorrespondence.WD y 1) (w : y.W) : ℂ := P.ρ w 0 0

theorem mul_rho_mulVec_one_eq_smul {n : ℕ} {y : LocalCorrespondence.LF} (J : Matrix (Fin n) (Fin 1) ℂ) (P : LocalCorrespondence.WD y 1) (w : y.W) :
    (J * P.ρ w) *ᵥ (fun _ => (1 : ℂ)) = sc P w • (J *ᵥ fun _ => (1 : ℂ)) := by
  ext a; simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, sc, mul_comm]

theorem range1 {n : ℕ} (J : Matrix (Fin n) (Fin 1) ℂ) (a : Fin 1 → ℂ) :
    J *ᵥ a = a 0 • (J *ᵥ fun _ => (1 : ℂ)) := by
  ext b; simp [Matrix.mulVec, dotProduct, mul_comm]

theorem recip {ι : Type} [Fintype ι] {y : ι → LocalCorrespondence.LF} {e : ∀ i, LocalCorrespondence.Ext x (y i)} {P : ∀ i, LocalCorrespondence.WD (y i) 1}
    {n : ℕ} {Vi : LocalCorrespondence.WD x n} (hI : LocalCorrespondence.WD.IsInd e P Vi) {U : Fin n → LocalCorrespondence.WD x 1} (hU : LocalCorrespondence.WD.IsSum U 0 Vi)
    (χ : x.W → ℂ) :
    Nat.card {i // ∀ w, sc (U i) w = χ w} ≤
      Nat.card {j // ∀ w' w, (e j).Im w' w → sc (P j) w' = χ w} := by
  have : Fintype {i // ∀ w, sc (U i) w = χ w} := Fintype.ofFinite _
  have : Fintype {j // ∀ w' w, (e j).Im w' w → sc (P j) w' = χ w} := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  obtain ⟨-, J, hJ, hJi⟩ := hI
  obtain ⟨-, K, hK, hKi⟩ := hU
  let b0 : Fin n → (Fin n → ℂ) := fun i => K i *ᵥ fun _ => (1 : ℂ)
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range b0) := by
    rw [← hK]
    refine iSup_le fun i => ?_
    rintro _ ⟨a, rfl⟩
    rw [Matrix.mulVecLin_apply, range1 (K i) a]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let b := basisOfTopLeSpanOfCardEqFinrank b0 hsp (by simp)
  have hb : ∀ i w, Vi.ρ w *ᵥ b i = sc (U i) w • b i := fun i w => by
    have h := (hKi i).2 w
    have e1 : b i = b0 i := by simp [b]
    rw [e1, Matrix.mulVec_mulVec, h, Pi.zero_apply]
    simp [LocalCorrespondence.LF.nrm, mul_rho_mulVec_one_eq_smul, b0]
  let T : {i // ∀ w, sc (U i) w = χ w} → Module.Dual ℂ (Fin n → ℂ) := fun i => b.coord i.1
  let H : Submodule ℂ (Module.Dual ℂ (Fin n → ℂ)) :=
    { carrier := {φ | ∀ w a, φ (Vi.ρ w *ᵥ a) = χ w * φ a}
      zero_mem' := by simp
      add_mem' := fun {p q} hp hq w a => by
        simp only [LinearMap.add_apply]; rw [hp w a, hq w a]; ring
      smul_mem' := fun c p hp w a => by
        simp only [LinearMap.smul_apply, smul_eq_mul]; rw [hp w a]; ring }
  have hT : ∀ i, T i ∈ H := fun i w a => by
    have : (T i).comp (Vi.ρ w).mulVecLin = χ w • T i := b.ext fun k => by
      simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, LinearMap.smul_apply, hb, map_smul, smul_eq_mul, T,
        Module.Basis.coord_apply, Module.Basis.repr_self]
      by_cases h : k = i.1
      · subst h; rw [i.2 w]
      · simp [Finsupp.single_eq_of_ne (Ne.symm h)]
    exact LinearMap.congr_fun this a
  have li : LinearIndependent ℂ fun i => (⟨T i, hT i⟩ : H) := by
    refine LinearIndependent.of_comp H.subtype ?_
    have h0 : LinearIndependent ℂ b.coord := b.coe_dualBasis ▸ b.dualBasis.linearIndependent
    exact h0.comp Subtype.val Subtype.val_injective
  refine li.fintype_card_le_finrank.trans ?_
  let L : H →ₗ[ℂ] ({j // ∀ w' w, (e j).Im w' w → sc (P j) w' = χ w} → ℂ) :=
    { toFun := fun φ j => (φ : Module.Dual ℂ (Fin n → ℂ)) (J j.1 *ᵥ fun _ => (1 : ℂ))
      map_add' := fun _ _ => funext fun _ => rfl
      map_smul' := fun _ _ => funext fun _ => rfl }
  have hL : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro φ h0
    have z : ∀ j, (φ : Module.Dual ℂ (Fin n → ℂ)) (J j *ᵥ fun _ => (1 : ℂ)) = 0 := by
      intro j
      by_cases hj : ∀ w' w, (e j).Im w' w → sc (P j) w' = χ w
      · exact congrFun h0 ⟨j, hj⟩
      · push Not at hj
        obtain ⟨w', w, hw, ne⟩ := hj
        have h1 := φ.2 w (J j *ᵥ fun _ => (1 : ℂ))
        rw [Matrix.mulVec_mulVec, (hJi j).2 w' w hw, mul_rho_mulVec_one_eq_smul, map_smul, smul_eq_mul] at h1
        exact (mul_eq_mul_right_iff.1 h1).resolve_left ne
    refine Subtype.ext (LinearMap.ext fun a => ?_)
    have ha : a ∈ (⊤ : Submodule ℂ (Fin n → ℂ)) := trivial
    rw [← hJ] at ha
    have hk : (⨆ i, ⨆ w, LinearMap.range (Vi.ρ w * J i).mulVecLin) ≤ LinearMap.ker (φ : Module.Dual ℂ (Fin n → ℂ)) := by
      refine iSup_le fun i => iSup_le fun w => ?_
      rintro _ ⟨c, rfl⟩
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, range1 (J i) c, Matrix.mulVec_smul,
        map_smul, φ.2 w, z i]
      simp
    exact hk ha
  exact (LinearMap.finrank_le_finrank_of_injective hL).trans (le_of_eq (Module.finrank_fintype_fun_eq_card ℂ))

end ArtinGaloisProofs.l3b
end
