import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalSphericalIntegrals.GindikinKarpelevich.ChangeOfVariables

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GindikinKarpelevichBorelVector
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.SpinorGroup GeneralLinearForms.LocalSphericalIntegrals

section main
variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ} {d : Bool}

theorem order_one_of_haar (hmu : LocalHaarMeasureProperties) : od (1 : kv v) = 0 := by
  have := ((hmu k v).2.2.2.1 1).2.2.2.2 1
  simp only [mul_one, Units.val_one] at this
  linarith

theorem order_units_inv₂ (hmu : LocalHaarMeasureProperties) (t : (kv v)ˣ) : od (t⁻¹ : (kv v)ˣ).val = -od t.val := by
  have := ((hmu k v).2.2.2.1 t⁻¹).2.2.2.2 t
  rw [inv_mul_cancel, Units.val_one, order_one_of_haar hmu] at this
  linarith

theorem levi_inv₂ (hmt : AllLeviEmbeddingProperties) (h : GL (Fin n) (kv v)) : (lv h)⁻¹ = lv h⁻¹ := by
  refine (eq_inv_of_mul_eq_one_left ?_).symm
  rw [← ((hmt (kv v) n).mul).2, inv_mul_cancel, ((hmt (kv v) n).mul).1]

theorem scalar_one_spinor_local (hmt : AllLeviEmbeddingProperties) : (blockScalarDiagonal (2 ^ n) (1 : (kv v)ˣ) : SpinorGL (kv v) n) = 1 :=
  Units.ext (by rw [((hmt (kv v) n).mem false 1 1).2.2.1, Units.val_one, one_smul, Units.val_one])

theorem apply_weylElement_eq (hmt : AllLeviEmbeddingProperties) (hwi : AllWeylElementProperties) (hkv : LocalSphericalDataStatement) (hmu : LocalHaarMeasureProperties) {θ : ℤ} {ε : ℂ} {χ : Fin n → ℂ} {τ : ℤ}
    {G : SpinorGL (kv v) n → ℂ} (hG : ChamberTransformationLaws d θ ε χ τ G) (t : (kv v)ˣ) (ht : od t.val = θ) :
    G (ww _ n) = ε ^ (θ * n) * (∏ i, χ i ^ (-θ)) * G 1 := by
  let T0 : Fin n → (kv v)ˣ := fun i => if i ∈ Finset.univ then t else 1
  have hK := (hkv k v n d θ).w t Finset.univ ht
  rw [Finset.card_univ, Fintype.card_fin] at hK
  have hL : lv (dg T0) ∈ SpinorNormaliser (kv v) n d := ((hmt (kv v) n).mem d (dg T0) 1).1
  have hW : wI (kv v) (Finset.univ : Finset (Fin n)) ∈ SpinorNormaliser (kv v) n d := (hwi (kv v) n).mem d Finset.univ
  have hsplit : ww (kv v) n = (lv (dg T0))⁻¹ * (lv (dg T0) * wI (kv v) Finset.univ) := by
    show wI (kv v) Finset.univ = _; group
  rw [hsplit, hG.rt _ (inv_mem hL) _ (mul_mem hL hW) _ hK]
  have hinv : (lv (dg T0))⁻¹ = blockScalarDiagonal (2 ^ n) 1 * lv (dg fun i => (T0 i)⁻¹) * 1 := by
    rw [levi_inv₂ hmt, scalar_one_spinor_local hmt, one_mul, mul_one]; rfl
  rw [hinv, hG.tor 1 (one_mem _) 1 _, Units.val_one, order_one_of_haar hmu, mul_zero, zpow_zero, one_mul]
  simp only [T0, Finset.mem_univ, if_true, order_units_inv₂ hmu, ht]
  ring

end main

end GeneralLinearForms.Proofs₂.GindikinKarpelevichBorelVector
