import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Defs
namespace AbsoluteGrothendieck.SenOperatorTraceBound.AugmentationNilpotence
open MonoidAlgebra
noncomputable section

variable {F : Type} [Group F]

def augmentationProd (l : List F) : MonoidAlgebra ℤ F := (l.map fun v => of ℤ F v - 1).prod

def groupAlgebraLinearExtension {M : Type} [AddCommGroup M] (h : F → M) : MonoidAlgebra ℤ F →+ M :=
  (Finsupp.linearCombination ℤ h).toAddMonoidHom.comp
    (MonoidAlgebra.coeffAddEquiv (R := ℤ) (M := F)).toAddMonoidHom

variable {M : Type} [AddCommGroup M]

theorem groupAlgebraLinearExtension_single (h : F → M) (g : F) (r : ℤ) : groupAlgebraLinearExtension h (single g r) = r • h g := by
  show Finsupp.linearCombination ℤ h (single g r).coeff = _
  simp [MonoidAlgebra.coeff_single]

theorem groupAlgebraLinearExtension_of (h : F → M) (g : F) : groupAlgebraLinearExtension h (of ℤ F g) = h g := by
  rw [of_apply, groupAlgebraLinearExtension_single, one_smul]

theorem groupAlgebraLinearExtension_of_mul (h : F → M) (v : F) (x : MonoidAlgebra ℤ F) :
    groupAlgebraLinearExtension h (of ℤ F v * x) = groupAlgebraLinearExtension (fun y => h (v * y)) x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [mul_add, map_add, map_add, hx, hy]
  | single m r => rw [of_apply, single_mul_single, one_mul, groupAlgebraLinearExtension_single, groupAlgebraLinearExtension_single]

theorem groupAlgebraLinearExtension_mul_of (h : F → M) (y : F) (x : MonoidAlgebra ℤ F) :
    groupAlgebraLinearExtension h (x * of ℤ F y) = groupAlgebraLinearExtension (fun z => h (z * y)) x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x z hx hz => rw [add_mul, map_add, map_add, hx, hz]
  | single m r => rw [of_apply, single_mul_single, mul_one, groupAlgebraLinearExtension_single, groupAlgebraLinearExtension_single]

theorem monoidAlgebra_linearExtension_fun_sub (h1 h2 : F → M) (x : MonoidAlgebra ℤ F) :
    groupAlgebraLinearExtension (fun y => h1 y - h2 y) x = groupAlgebraLinearExtension h1 x - groupAlgebraLinearExtension h2 x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x z hx hz => rw [map_add, map_add, map_add, hx, hz]; abel
  | single m r => rw [groupAlgebraLinearExtension_single, groupAlgebraLinearExtension_single, groupAlgebraLinearExtension_single, smul_sub]

theorem augmentationProd_nil : augmentationProd ([] : List F) = 1 := rfl

theorem augmentationProd_cons (v : F) (l : List F) : augmentationProd (v :: l) = (of ℤ F v - 1) * augmentationProd l := by
  simp [augmentationProd]

theorem augmentationProd_append (l l' : List F) : augmentationProd (l ++ l') = augmentationProd l * augmentationProd l' := by
  simp [augmentationProd, List.map_append, List.prod_append]

theorem dif_eq_linearExtension_augmentationProd (l : List F) : ∀ h : F → M, dif l h = groupAlgebraLinearExtension h (augmentationProd l) := by
  induction l with
  | nil => intro h; rw [augmentationProd_nil, ← map_one (of ℤ F), groupAlgebraLinearExtension_of]; rfl
  | cons v l ih =>
    intro h
    show dif l (fun y => h (v * y) - h y) = _
    rw [ih, monoidAlgebra_linearExtension_fun_sub, augmentationProd_cons, sub_mul, one_mul, map_sub, groupAlgebraLinearExtension_of_mul]

theorem of_mul_of_sub_one_eq_conj (g v : F) :
    of ℤ F g * (of ℤ F v - 1) = (of ℤ F (g * v * g⁻¹) - 1) * of ℤ F g := by
  rw [mul_sub, sub_mul, mul_one, one_mul, ← map_mul, ← map_mul]
  congr 2; group

theorem of_mul_augmentationProd (g : F) (l : List F) :
    of ℤ F g * augmentationProd l = augmentationProd (l.map fun v => g * v * g⁻¹) * of ℤ F g := by
  induction l with
  | nil => simp [augmentationProd_nil]
  | cons v l ih =>
    rw [List.map_cons, augmentationProd_cons, augmentationProd_cons, ← mul_assoc, of_mul_of_sub_one_eq_conj, mul_assoc _ (of ℤ F g), ih, ← mul_assoc]

end
end AbsoluteGrothendieck.SenOperatorTraceBound.AugmentationNilpotence
