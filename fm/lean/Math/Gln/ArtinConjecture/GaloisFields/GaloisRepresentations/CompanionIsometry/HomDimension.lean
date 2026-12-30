import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.WeilRepresentations
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.HomSpaces
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalComparison.CharacterMultiplicities
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RanksAndTraces.Traces
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Matrix LocalCorrespondence LocalCorrespondence.LF Module
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TensorDualHomDimension
open ArtinGalois.EL
variable {x : LF} {n m : ℕ}

def vec : Matrix (Fin n) (Fin m) ℂ ≃ₗ[ℂ] (Fin (n * m) → ℂ) where
  toFun X p := X (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
  invFun v i j := v (finProdFinEquiv (i, j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv X := by ext i j; simp
  right_inv v := by
    funext p
    show v (finProdFinEquiv (finProdFinEquiv.symm p)) = v p
    rw [Equiv.apply_symm_apply]

theorem kronecker_mulVec_vec₂ (A : Mat n) (B : Mat m) (X : Matrix (Fin n) (Fin m) ℂ) :
    WeilDeligneTheory.kr A B *ᵥ vec X = vec (A * X * Bᵀ) := by
  ext p
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective p
  simp only [vec, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, WeilDeligneTheory.kr, Matrix.mulVec, dotProduct,
    Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.kroneckerMap_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Equiv.symm_apply_apply]
  ring

def td (M : LocalFieldModel x) (V : WD x n) (U : WD x m) : WD x (n * m) := WeilDeligneDictionary.WeilDeligneTensorProduct.U0 M V (WeilDeligneDictionary.WeilDeligneDualParameter.dualWeilDeligne U)

theorem isTen_dual_td (M : LocalFieldModel x) (V : WD x n) (U : WD x m) : V.IsTensorProductWD (WeilDeligneDictionary.WeilDeligneDualParameter.dualWeilDeligne U) (td M V U) :=
  ⟨rfl, WeilDeligneDictionary.WeilDeligneTensorProduct.tensorVecBilin, WeilDeligneDictionary.WeilDeligneTensorProduct.span_t0, fun a b => ⟨WeilDeligneDictionary.WeilDeligneTensorProduct.N_t0 M V _ a b, fun w => WeilDeligneDictionary.WeilDeligneTensorProduct.r_t0 M V _ w a b⟩⟩

theorem mult_tensor_dual_eq_hom (M : LocalFieldModel x) (V : WD x n) (U : WD x m) (ν : x.W →* ℂˣ) (h : IsOpen {w | ν w = 1}) :
    ArtinGalois.Par.mult (td M V U) ν = hom V (ArtinGaloisProofs.e_e22.tw U ν h) := by
  have key : ∀ X : Matrix (Fin n) (Fin m) ℂ,
      (∀ w, (td M V U).ρ w *ᵥ vec X = (ν w : ℂ) • vec X) ↔ ∀ w, V.ρ w * X = X * ((ν w : ℂ) • U.ρ w) := by
    refine fun X => forall_congr' fun w => ?_
    show WeilDeligneTheory.kr (V.ρ w) (U.ρ w⁻¹)ᵀ *ᵥ vec X = _ ↔ _
    rw [kronecker_mulVec_vec₂, Matrix.transpose_transpose, ← map_smul, vec.injective.eq_iff, Matrix.mul_smul]
    constructor
    · intro e
      have := congrArg (fun Y : Matrix (Fin n) (Fin m) ℂ => Y * U.ρ w) e
      simpa [Matrix.mul_assoc, ← map_mul, Matrix.smul_mul] using this
    · intro e
      rw [e, Matrix.smul_mul, Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]
  have hs : (⨅ w, LinearMap.ker ((td M V U).ρ w - (ν w : ℂ) • (1 : LocalCorrespondence.Mat _)).mulVecLin) =
      Submodule.map (vec (n := n) (m := m)).toLinearMap (Hom V (ArtinGaloisProofs.e_e22.tw U ν h)) := by
   ext u
   obtain ⟨X, rfl⟩ := vec.surjective u
   simp only [Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, sub_eq_zero,
    Matrix.smul_mulVec, Matrix.one_mulVec]
   rw [key]
   constructor
   · exact fun e => ⟨X, e, rfl⟩
   · rintro ⟨Y, hY, e⟩
     exact (vec.injective e) ▸ hY
  rw [ArtinGalois.Par.mult, hs]
  exact LinearEquiv.finrank_map_eq vec _

theorem dual_fin (U : WD x m) (h : (Set.range U.ρ).Finite) : (Set.range (WeilDeligneDictionary.WeilDeligneDualParameter.dualWeilDeligne U).ρ).Finite := by
  refine (h.image Matrix.transpose).subset ?_
  rintro _ ⟨w, rfl⟩
  exact ⟨U.ρ w⁻¹, ⟨_, rfl⟩, rfl⟩

theorem trace_eq_unramified_twist {U : WD x n} {U₀ : WD x n} {z : ℂ} (h : WD.IsSum (fun _ : Unit => U₀) (fun _ => z) U) :
    U.tr = (ArtinGaloisProofs.e_e22.tw U₀ (ArtinGaloisProofs.e_e22.nrmHom x z) (ArtinGaloisProofs.e_e22.open_nrm x z)).tr := by
  obtain ⟨-, j, hj', hr⟩ := h
  have hj : LinearMap.range (j () : LocalCorrespondence.Mat n).mulVecLin = ⊤ := top_le_iff.1 (hj' ▸ iSup_le fun _ => le_rfl)
  rw [LinearMap.range_eq_top, Matrix.coe_mulVecLin, Matrix.mulVec_surjective_iff_isUnit] at hj
  obtain ⟨g, hg⟩ := hj
  funext w
  have e := (hr ()).2 w
  rw [← hg] at e
  have e' : U.ρ w = g.val * (nrm z w • U₀.ρ w) * (g⁻¹).val := by
    rw [Matrix.mul_smul, ← e, Matrix.mul_assoc, g.mul_inv, Matrix.mul_one]
  show (U.ρ w).trace = (nrm z w • U₀.ρ w).trace
  rw [e', Matrix.trace_mul_cycle, g.inv_mul, Matrix.one_mul]

theorem hom_add (hA : WDa) {a b c k : ℕ} (V₁ : WD x a) (V₂ : WD x b) (V₃ : WD x c) (U : WD x k)
    (e : V₁.tr + V₂.tr = V₃.tr) : hom V₁ U + hom V₂ U = hom V₃ U := by
  let d : Fin 2 → ℕ := ![a, b]
  let V : ∀ i, WD x (d i) := Fin.cons (α := fun i => WD x (d i)) V₁ (Fin.cons (α := fun i => WD x (d i.succ)) V₂ finZeroElim)
  have := (hA x).2.2.2.1 2 1 k d (fun _ => c) V (fun _ => V₃) U (by rw [Fin.sum_univ_two, Fin.sum_univ_one]; exact e)
  rwa [Fin.sum_univ_two, Fin.sum_univ_one] at this

theorem hom_congr (hA : WDa) {a b k : ℕ} (V : WD x a) (U : WD x b) (U' : WD x k) (e : U.tr = U'.tr) :
    hom V U = hom V U' := by
  rw [((hA x).2.2.1 a b V U).1, ((hA x).2.2.1 a k V U').1]
  have := (hA x).2.2.2.1 1 1 a (fun _ => b) (fun _ => k) (fun _ => U) (fun _ => U') V (by simpa using e)
  simpa using this

end ArtinGaloisProofs.TensorDualHomDimension
end
