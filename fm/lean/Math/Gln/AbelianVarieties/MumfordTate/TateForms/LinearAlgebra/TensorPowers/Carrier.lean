import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.TensorPowers.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.TensorPowers.CyclicModule
import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.TensorPowers.Shears
import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.TensorPowers.SlotwiseMatrix

open Matrix

namespace MumfordTateTateForms

open ShearMatrices CyclicModuleMatrices in
open scoped Classical in
theorem shear_carrier_holds : ShearCarrierStatement := by
  intro n J _ j
  exact ⟨{
    R := R0 n j ⊕ Fin 3
    sp := ⟨Sum.inr, Sum.inr_injective⟩
    top := topE n j
    lv := lv0
    co := co0
    top_co := fun x => ⟨by simp [co0, topEmbedding_apply₂], by
      rintro ⟨t, ht⟩
      exact Sum.inr_ne_inl ht⟩
    ι := Σ i : J, Fin (j i)
    A := A
    sq := A_sq
    supp := A_supp
    inj := A_inj
    gen := A_gen
    θ := fun S _ => th S
    θ_A := fun S _ M i a => th_A M i a
    θ_zero := fun S _ M r r' h => th_zero M r r' h
    level_sp_eq_zero := fun _ => rfl
    θ_top := fun S _ M w => th_top M w
    slot := sl
    θs := fun S _ => shearMatricesHom S
    θ_eq := fun S _ M => th_eq M
    θs_A := fun S _ M i a => slotwiseRep_mul_generator M i a
    θs_zero := fun S _ M r r' h => slotwiseRep_apply_of_level_zero M r r' h
    θs_top := fun S _ M w => extend_top_vecMul_slotwiseRep M w
    θs_col := fun S _ M w => slotwiseRep_mulVec_extend_top M w }⟩

section
variable {n r : ℕ} {S S' : Type} [CommRing S] [CommRing S'] (M M' : Fin r → Matrix (Fin n) (Fin n) S) (v w : (Fin r → Fin n) → S)
theorem tensorProdAction_one : slotwiseTensorAction (fun _ => (1 : Matrix (Fin n) (Fin n) S)) v = v := by
  rw [ShearMatrices.slotwisePower_eq_kroneckerFamily_mulVec, ShearMatrices.kroneckerFamily_one, one_mulVec]
theorem tensorProdAction_mul : slotwiseTensorAction (fun s => M s * M' s) v = slotwiseTensorAction M (slotwiseTensorAction M' v) := by
  simp only [ShearMatrices.slotwisePower_eq_kroneckerFamily_mulVec, ShearMatrices.kroneckerFamily_mul, mulVec_mulVec]
theorem tensorProdAction_add : slotwiseTensorAction M (v + w) = slotwiseTensorAction M v + slotwiseTensorAction M w := by
  simp only [ShearMatrices.slotwisePower_eq_kroneckerFamily_mulVec, mulVec_add]
theorem tensorProdAction_smul (c : S) : slotwiseTensorAction M (c • v) = c • slotwiseTensorAction M v := by
  simp only [ShearMatrices.slotwisePower_eq_kroneckerFamily_mulVec, mulVec_smul]
theorem slotwisePower_smul (c : S) : slotwiseTensorAction (fun s => c • M s) v = c ^ r • slotwiseTensorAction M v := by
  simp only [ShearMatrices.slotwisePower_eq_kroneckerFamily_mulVec, ShearMatrices.kroneckerFamily_smul, smul_mulVec]
theorem slotwisePower_dotProduct : slotwiseTensorAction M v ⬝ᵥ w = v ⬝ᵥ slotwiseTensorAction (fun s => (M s)ᵀ) w := by
  rw [ShearMatrices.slotwisePower_eq_kroneckerFamily_mulVec, ShearMatrices.slotwisePower_eq_kroneckerFamily_mulVec, ShearMatrices.kroneckerFamily_transpose, dotProduct_mulVec, vecMul_transpose]
theorem tensorProdAction_map (f : S →+* S') : f ∘ slotwiseTensorAction M v = slotwiseTensorAction (fun s => (M s).map f) (f ∘ v) := by
  rw [ShearMatrices.slotwisePower_eq_kroneckerFamily_mulVec, ShearMatrices.slotwisePower_eq_kroneckerFamily_mulVec, ShearMatrices.kroneckerFamily_map]
  funext x
  exact RingHom.map_mulVec f _ v x
def matrixTensorProductEntry {k : ℕ} (E : Fin k → Matrix (Fin n) (Fin n) S) (x : Fin (2 * k) → Fin n) : S :=
  ∏ t : Fin k, E t (x ⟨2 * t, by omega⟩) (x ⟨2 * t + 1, by omega⟩)
theorem slotwisePower_matrixTensorProductEntry {k : ℕ} (M : Fin (2 * k) → Matrix (Fin n) (Fin n) S) (E : Fin k → Matrix (Fin n) (Fin n) S) :
    slotwiseTensorAction M (matrixTensorProductEntry E) = matrixTensorProductEntry fun t => M ⟨2 * t, by omega⟩ * E t * (M ⟨2 * t + 1, by omega⟩)ᵀ := by
  funext x
  simp only [slotwiseTensorAction, matrixTensorProductEntry]
  have h1 : ∀ b : Fin (2 * k) → Fin n, (∏ s, M s (x s) (b s)) *
      ∏ t : Fin k, E t (b ⟨2 * t, by omega⟩) (b ⟨2 * t + 1, by omega⟩) =
      ∏ t : Fin k, (M ⟨2 * t, by omega⟩ (x ⟨2 * t, by omega⟩) (b ⟨2 * t, by omega⟩) *
        M ⟨2 * t + 1, by omega⟩ (x ⟨2 * t + 1, by omega⟩) (b ⟨2 * t + 1, by omega⟩) *
        E t (b ⟨2 * t, by omega⟩) (b ⟨2 * t + 1, by omega⟩)) := by
    intro b
    rw [ShearMatrices.prod_pairs (fun s => M s (x s) (b s)), ← Finset.prod_mul_distrib]
  simp only [h1]
  refine (ShearMatrices.sum_pairs (fun t c d => M ⟨2 * t, by omega⟩ (x ⟨2 * t, by omega⟩) c *
    M ⟨2 * t + 1, by omega⟩ (x ⟨2 * t + 1, by omega⟩) d * E t c d)).trans ?_
  refine Finset.prod_congr rfl fun t _ => ?_
  simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  ring
theorem matrixTensorProductEntry_dotProduct {k : ℕ} (E E' : Fin k → Matrix (Fin n) (Fin n) S) :
    matrixTensorProductEntry E ⬝ᵥ matrixTensorProductEntry E' = ∏ t, (E t * (E' t)ᵀ).trace := by
  simp only [dotProduct, matrixTensorProductEntry, ← Finset.prod_mul_distrib]
  refine (ShearMatrices.sum_pairs (fun t a b => E t a b * E' t a b)).trans ?_
  simp [Matrix.trace, Matrix.mul_apply]
end

end MumfordTateTateForms
