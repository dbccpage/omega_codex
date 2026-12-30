import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.ArtinSchreierWitt
set_option autoImplicit false
open scoped TensorProduct
namespace ArtinGaloisProofs.FrobeniusFixedPeriods₂
open PadicHodge PadicHodge.G PadicHodge.W PadicHodge.Z
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def e : Ainf p →+* PadicHodge.Z.TT p :=
  (Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := Qp p) (B := B1 p)).toRingHom.comp
    ((bT p ℤ_[p]).comp ((rB p ℤ_[p]).comp (iR p ℤ_[p])))

theorem e_φ (a : Ainf p) : algClosureTensorMap φT (e a) = e (φA a) := by
  simp only [e, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Algebra.TensorProduct.includeRight_apply, algClosureTensorMap, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  rw [φT_b, Mor.morphism_map_toBmax, Mor.morphism_map_ainf]
  rfl

theorem e_σ (g : Γ p) (a : Ainf p) : algClosureTensorMap (σT ℤ_[p] g) (e a) = e (σA g a) := by
  simp only [e, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Algebra.TensorProduct.includeRight_apply, algClosureTensorMap, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  rw [σT_b, Mor.morphism_map_toBmax, Mor.morphism_map_ainf]
  rfl

theorem e_F0 (a : Ainf p) : e a ∈ F0 p := by
  rw [mem_F0]
  intro δ
  refine ⟨fD p (δ 1) * ιp (rB p ℤ_[p] (iR p ℤ_[p] a)), ?_⟩
  simp only [e, evT, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Algebra.TensorProduct.includeRight_apply, coeffTensorMap, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  rw [κT_b, map_mul]
  rfl

end
end ArtinGaloisProofs.FrobeniusFixedPeriods₂
