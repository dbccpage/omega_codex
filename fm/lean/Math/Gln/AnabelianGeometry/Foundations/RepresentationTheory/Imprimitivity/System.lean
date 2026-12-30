import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CliffordTheory.ImprimitivityStatement
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.Imprimitivity.EigenvalueSumInvariance

namespace PadicSections
namespace G
namespace GreenBrauerCharacters

open Matrix Module

variable {k : Type} [Field k] {G : Type} [Group G] {m : ℕ}

noncomputable def RepElementLinearEnd (U : G →* Matrix.GeneralLinearGroup (Fin m) k) (g : G) :
    Module.End k (Fin m → k) :=
  Matrix.toLin' ((U g).1 : Matrix (Fin m) (Fin m) k)

variable (U : G →* Matrix.GeneralLinearGroup (Fin m) k)

theorem repElementLinearEnd_mul (g h : G) :
    RepElementLinearEnd U (g * h) = RepElementLinearEnd U g * RepElementLinearEnd U h := by
  unfold RepElementLinearEnd
  rw [map_mul, Units.val_mul, Matrix.toLin'_mul]
  rfl

theorem repElementLinearEnd_one : RepElementLinearEnd U 1 = 1 := by
  unfold RepElementLinearEnd
  rw [map_one, Units.val_one, Matrix.toLin'_one]
  rfl

theorem repElementLinearEnd_pow (g : G) (n : ℕ) : RepElementLinearEnd U (g ^ n) = RepElementLinearEnd U g ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, repElementLinearEnd_one]
  | succ n ih => rw [pow_succ, pow_succ, repElementLinearEnd_mul, ih]

theorem repSubspaceImage_mul_eq_map_repLinearMap (W : Submodule k (Fin m → k)) (g h : G) :
    RepSubspaceImage U W (g * h) = (RepSubspaceImage U W h).map (RepElementLinearEnd U g) := by
  change W.map (RepElementLinearEnd U (g * h)) = (W.map (RepElementLinearEnd U h)).map (RepElementLinearEnd U g)
  rw [repElementLinearEnd_mul, Module.End.mul_eq_comp, Submodule.map_comp]

theorem repSubspaceImage_one_eq_self (W : Submodule k (Fin m → k)) : RepSubspaceImage U W 1 = W := by
  change W.map (RepElementLinearEnd U 1) = W
  rw [repElementLinearEnd_one, Module.End.one_eq_id, Submodule.map_id]

theorem repSubspaceImage_eq_iff_inv_mul_mem (K : Subgroup G) (W : Submodule k (Fin m → k)) (hS : IsImprimitivitySystem U K W)
    (x y : G) : RepSubspaceImage U W x = RepSubspaceImage U W y ↔ x⁻¹ * y ∈ K := by
  constructor
  · intro h
    apply (hS.2.1 (x⁻¹ * y)).mpr
    rw [repSubspaceImage_mul_eq_map_repLinearMap, ← h, ← repSubspaceImage_mul_eq_map_repLinearMap, inv_mul_cancel, repSubspaceImage_one_eq_self]
  · intro h
    have h1 := (hS.2.1 (x⁻¹ * y)).mp h
    have : y = x * (x⁻¹ * y) := by group
    rw [this, repSubspaceImage_mul_eq_map_repLinearMap, h1]
    rfl

noncomputable def CosetSubspaceImage (W : Submodule k (Fin m → k)) (K : Subgroup G) (q : G ⧸ K) :
    Submodule k (Fin m → k) :=
  RepSubspaceImage U W (Quotient.out q)

theorem img_mk (K : Subgroup G) (W : Submodule k (Fin m → k)) (hS : IsImprimitivitySystem U K W)
    (g : G) : RepSubspaceImage U W g = CosetSubspaceImage U W K (g : G ⧸ K) := by
  unfold CosetSubspaceImage
  rw [repSubspaceImage_eq_iff_inv_mul_mem U K W hS]
  have h := QuotientGroup.eq.mp (QuotientGroup.out_eq' (g : G ⧸ K))
  have h2 := K.inv_mem h
  simpa using h2

theorem smul_quotient_eq_mk_mul_out (K : Subgroup G) (g : G) (q : G ⧸ K) :
    g • q = ((g * Quotient.out q : G) : G ⧸ K) := by
  conv_lhs => rw [← QuotientGroup.out_eq' q]
  rw [MulAction.Quotient.smul_coe, smul_eq_mul]

theorem map_cosetSubspaceImage (K : Subgroup G) (W : Submodule k (Fin m → k)) (hS : IsImprimitivitySystem U K W)
    (g : G) (q : G ⧸ K) :
    (CosetSubspaceImage U W K q).map (RepElementLinearEnd U g) = CosetSubspaceImage U W K (g • q) := by
  unfold CosetSubspaceImage
  rw [← repSubspaceImage_mul_eq_map_repLinearMap, smul_quotient_eq_mk_mul_out]
  exact img_mk U K W hS _

theorem repLinearMap_mem_cosetSubspaceImage_smul (K : Subgroup G) (W : Submodule k (Fin m → k)) (hS : IsImprimitivitySystem U K W)
    (g : G) (q : G ⧸ K) :
    ∀ v ∈ CosetSubspaceImage U W K q, RepElementLinearEnd U g v ∈ CosetSubspaceImage U W K (g • q) := by
  intro v hv
  rw [← map_cosetSubspaceImage U K W hS]
  exact Submodule.mem_map_of_mem hv

theorem iSup_cosetSubspaceImage_eq_top (K : Subgroup G) (W : Submodule k (Fin m → k)) (hS : IsImprimitivitySystem U K W) :
    iSup (CosetSubspaceImage U W K) = ⊤ := by
  apply le_antisymm le_top
  rw [← hS.2.2.1]
  refine iSup_le (fun g => ?_)
  rw [img_mk U K W hS]
  exact le_iSup (CosetSubspaceImage U W K) _

theorem smul_quotient_eq_iff_conj_out_mem₂ (K : Subgroup G) (g : G) (q : G ⧸ K) :
    g • q = q ↔ (Quotient.out q)⁻¹ * g * Quotient.out q ∈ K := by
  rw [smul_quotient_eq_mk_mul_out]
  conv_lhs => rhs; rw [← QuotientGroup.out_eq' q]
  rw [QuotientGroup.eq, ← K.inv_mem_iff]
  constructor <;> intro h <;> simpa [mul_assoc] using h

end GreenBrauerCharacters
end G
end PadicSections
