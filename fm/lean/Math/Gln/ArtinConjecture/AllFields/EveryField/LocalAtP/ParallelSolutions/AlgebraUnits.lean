import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Defs
noncomputable section
namespace ArtinAllFields.EF.LocalAtP
open ArtinSoluble Gal RankInduction₂ Finset IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {J R R' : Type} [Fintype J] {n : ℕ} [CommRing R] [CommRing R'] {d : Exp J n} {t : Fin n → R} {l : J → R}
  {x y z : Mat n R} {r : R} (f : R →+* R') {g h : 𝔾 p}

theorem isAssociativeExponents_zero : (0 : Exp J n).Ok := ⟨by simp, by simp, by simp⟩
theorem disc_ok : (disc n).Ok := by constructor <;> unfold disc <;> grind

variable (d t l) in
def scaledStructureConst (i m k : Fin (n + 1)) : R := cst t i m k * ∏ a, l a ^ (d a i m + d a m k - d a i k)

theorem dmul_apply_eq_sum (i k) : scaledMul d t l x y i k = ∑ m, scaledStructureConst d t l i m k * x i m * y m k := rfl
@[simp] theorem dmul_zero_left : scaledMul d t l 0 y = 0 := by ext; simp [dmul_apply_eq_sum]
@[simp] theorem dmul_zero_right : scaledMul d t l y 0 = 0 := by ext; simp [dmul_apply_eq_sum]
theorem dmul_add_right : scaledMul d t l x (y + z) = scaledMul d t l x y + scaledMul d t l x z := by ext; simp [dmul_apply_eq_sum, mul_add, sum_add_distrib]
theorem dmul_add_left : scaledMul d t l (x + y) z = scaledMul d t l x z + scaledMul d t l y z := by ext; simp [dmul_apply_eq_sum, mul_add, add_mul, sum_add_distrib]
theorem dmul_smul_left : scaledMul d t l (r • x) y = r • scaledMul d t l x y := by ext; simp [dmul_apply_eq_sum, mul_sum, mul_assoc, mul_left_comm]
theorem dmul_smul_right : scaledMul d t l x (r • y) = r • scaledMul d t l x y := by ext; simp [dmul_apply_eq_sum, mul_sum, mul_assoc, mul_left_comm]
theorem map_scaledMul : (scaledMul d t l x y).map f = scaledMul d (f ∘ t) (f ∘ l) (x.map f) (y.map f) := by ext; simp [scaledMul, map_cst]
theorem map_scale : (scale d l x).map f = scale d (f ∘ l) (x.map f) := by ext; simp [scale]
theorem dmul_zero_exp_eq_omul : scaledMul 0 t l = triangularAlgebraMul t := by ext; simp [scaledMul, triangularAlgebraMul]

variable (d l) in
@[simps] def scaleLin : Mat n R →ₗ[R] Mat n R :=
  ⟨⟨scale d l, fun _ _ => by ext; simp [scale, mul_add]⟩, fun _ _ => by ext; simp [scale, mul_left_comm]⟩

variable (ok : d.Ok)
namespace Exp.Ok
include ok

theorem one_mul : scaledMul d t l 1 y = y := by ext; simp [scaledMul, Matrix.one_apply, ok.self]
theorem mul_one : scaledMul d t l y 1 = y := by ext; simp [scaledMul, Matrix.one_apply, ok.self]

theorem scaledStructureConst_assoc (i a b k) : scaledStructureConst d t l i a b * scaledStructureConst d t l i b k = scaledStructureConst d t l a b k * scaledStructureConst d t l i a k := by
  unfold scaledStructureConst
  rw [mul_mul_mul_comm, cst_assoc, mul_mul_mul_comm (cst t a b k) (∏ _, _)]
  simp only [← prod_mul_distrib, ← pow_add]
  congr! 3 with j
  have := ok.tri j i a b; have := ok.tri j i b k; have := ok.tri j a b k; have := ok.tri j i a k
  omega

theorem scaledStructureConst_symm (i m k) : scaledStructureConst d t l i m k = scaledStructureConst d t l k m i := by
  rw [scaledStructureConst, scaledStructureConst, cst_symm]
  congr! 3 with j
  have := ok.symm j i m k
  omega

theorem assoc : scaledMul d t l (scaledMul d t l x y) z = scaledMul d t l x (scaledMul d t l y z) := by
  ext i k
  simp only [dmul_apply_eq_sum, mul_sum, sum_mul]
  exact sum_comm.trans (sum_congr rfl fun a _ => sum_congr rfl fun b _ => by linear_combination x i a * y a b * z b k * ok.scaledStructureConst_assoc (t := t) (l := l) i a b k)

theorem transpose : (scaledMul d t l x y)ᵀ = scaledMul d t l yᵀ xᵀ := by
  ext i k
  simp only [dmul_apply_eq_sum, Matrix.transpose_apply]
  exact sum_congr rfl fun m _ => by rw [ok.scaledStructureConst_symm, mul_right_comm]

theorem scale_one : scale d l (1 : Mat n R) = 1 := by ext i k; by_cases e : i = k <;> simp [scale, e, ok.self, Matrix.one_apply]

theorem scale_mul : scale d l (scaledMul d t l x y) = triangularAlgebraMul t (scale d l x) (scale d l y) := by
  ext i k
  simp only [scale, scaledMul, triangularAlgebraMul, Matrix.of_apply, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  have e : (∏ a, l a ^ d a i k) * ∏ a, l a ^ (d a i m + d a m k - d a i k) = (∏ a, l a ^ d a i m) * ∏ a, l a ^ d a m k := by
    simp only [← prod_mul_distrib, ← pow_add, Nat.add_sub_of_le (ok.tri _ i m k)]
  linear_combination cst t i m k * x i m * y m k * e

end Exp.Ok

section
variable (t : Fin n → R) (l : J → R) {x y : Mat n R}
def ScaledMatrixAlgebra (_ : d.Ok) (_t : Fin n → R) (_l : J → R) : Type := Mat n R

instance : Ring (ScaledMatrixAlgebra ok t l) :=
  { (inferInstance : AddCommGroup (Mat n R)) with
    mul := scaledMul d t l, one := (1 : Mat n R), mul_assoc _ _ _ := ok.assoc, one_mul _ := ok.one_mul, mul_one _ := ok.mul_one, zero_mul _ := dmul_zero_left,
    mul_zero _ := dmul_zero_right, left_distrib _ _ _ := dmul_add_right, right_distrib _ _ _ := dmul_add_left }

instance : Algebra R (ScaledMatrixAlgebra ok t l) :=
  @Algebra.ofModule _ _ _ _ (inferInstanceAs (Module R (Mat n R))) (fun _ _ _ => dmul_smul_left) fun _ _ _ => dmul_smul_right

def ScaledMatrixAlgebra.of : Mat n R ≃ₗ[R] ScaledMatrixAlgebra ok t l :=
  { toFun y := y, invFun y := y, map_add' _ _ := rfl, map_smul' _ _ := rfl, left_inv _ := rfl, right_inv _ := rfl }

instance : Module.Finite R (ScaledMatrixAlgebra ok t l) := .equiv (ScaledMatrixAlgebra.of ok t l)
instance : Module.Free R (ScaledMatrixAlgebra ok t l) := .of_equiv (ScaledMatrixAlgebra.of ok t l)
instance : IsDedekindFiniteMonoid (ScaledMatrixAlgebra ok t l) := .of_injective _ (Algebra.leftMulMatrix_injective (Module.Free.chooseBasis R _))

@[simp] theorem ScaledMatrixAlgebra.of_mul : of ok t l (scaledMul d t l x y) = of ok t l x * of ok t l y := rfl
@[simp] theorem ScaledMatrixAlgebra.of_one : of ok t l 1 = 1 := rfl
theorem ScaledMatrixAlgebra.symm_mul (x y) : (of ok t l).symm (x * y) = scaledMul d t l ((of ok t l).symm x) ((of ok t l).symm y) := rfl
@[simp] theorem ScaledMatrixAlgebra.of_iterate (i) : of ok t l ((scaledMul d t l y)^[i] 1) = of ok t l y ^ i := by
  induction i <;> simp [-Function.iterate_succ, Function.iterate_succ_apply', pow_succ', *]

def ScaledMatrixAlgebra.toTwistedAlgebra : ScaledMatrixAlgebra ok t l →ₐ[R] Ot t :=
  .ofLinearMap ((Ot.of t).toLinearMap ∘ₗ scaleLin d l ∘ₗ (of ok t l).symm.toLinearMap) ok.scale_one fun _ _ => ok.scale_mul

@[simp] theorem ScaledMatrixAlgebra.toOt_of_eq_of_scale : toTwistedAlgebra ok t l (of ok t l y) = Ot.of t (scale d l y) := rfl

variable (d y)
def IsScaledMulUnit : Prop := ∃ z, scaledMul d t l y z = 1

def scaledColumnAction (k : Fin (n + 1)) : Mat n R := .of fun i m => scaledStructureConst d t l i m k * y i m
end

theorem map_dpow (i) : ((scaledMul d t l y)^[i] 1).map f = (scaledMul d (f ∘ t) (f ∘ l) (y.map f))^[i] 1 := by
  induction i <;> simp [-Function.iterate_succ, Function.iterate_succ_apply', map_scaledMul, *]

theorem iterate_omul_one_eq_opow (i) : (triangularAlgebraMul t y)^[i] 1 = opow t y i := (Ot.of t).injective <| by
  rw [Ot.of_opow]
  induction i <;> simp [-Function.iterate_succ, Function.iterate_succ_apply', pow_succ', *]

theorem isScaledMulUnit_iff : IsScaledMulUnit d t l y ↔ IsUnit (ScaledMatrixAlgebra.of ok t l y) := (isUnit_iff_exists_inv (a := ScaledMatrixAlgebra.of ok t l y)).symm

theorem IsScaledMulUnit.map (u : IsScaledMulUnit d t l y) : IsScaledMulUnit d (f ∘ t) (f ∘ l) (y.map f) := let ⟨z, e⟩ := u; ⟨z.map f, by simp [← map_scaledMul, e]⟩

theorem star_of_mem (m : g ∈ D.E.E) : star D d t l g y = y := if_pos m

namespace Exp.Ok
include ok

theorem comm (e : scaledMul d t l x y = 1) : scaledMul d t l y x = 1 := mul_eq_one_symm (a := ScaledMatrixAlgebra.of ok t l x) (b := ScaledMatrixAlgebra.of ok t l y) e

theorem dcol_map_one (k) : scaledColumnAction d t l 1 k = 1 := by ext i m; by_cases e : i = m <;> simp [scaledColumnAction, scaledStructureConst, e, ok.self, Matrix.one_apply]

theorem dcol_dmul (k) : scaledColumnAction d t l (scaledMul d t l x y) k = scaledColumnAction d t l x k * scaledColumnAction d t l y k := by
  ext i b
  simp only [scaledColumnAction, Matrix.of_apply, Matrix.mul_apply, dmul_apply_eq_sum, mul_sum]
  exact sum_congr rfl fun a _ => by linear_combination x i a * y a b * ok.scaledStructureConst_assoc (t := t) (l := l) i a b k

theorem unit_iff_det : IsScaledMulUnit d t l y ↔ ∀ k, IsUnit (scaledColumnAction d t l y k).det :=
  ⟨fun ⟨z, e⟩ k => Matrix.isUnit_det_of_right_inverse (B := scaledColumnAction d t l z k) (by rw [← ok.dcol_dmul, e, ok.dcol_map_one]),
    fun u => ⟨.of fun m k => (scaledColumnAction d t l y k)⁻¹ m k, Matrix.ext fun i k => congrFun₂ (Matrix.mul_nonsing_inv _ (u k)) i k⟩⟩

theorem unit_of_map [IsLocalHom f] (u : IsScaledMulUnit d (f ∘ t) (f ∘ l) (y.map f)) : IsScaledMulUnit d t l y := ok.unit_iff_det.2 fun k => .of_map f _ <| by
  rw [f.map_det]
  convert ok.unit_iff_det.1 u k
  ext; simp [scaledColumnAction, scaledStructureConst, map_cst]

theorem unit_one : IsScaledMulUnit d t l 1 := ⟨1, ok.one_mul⟩

theorem unit_of_res [IsLocalRing R] (m : ∀ i k, (y - 1) i k ∈ maximalIdeal R) : IsScaledMulUnit d t l y := ok.unit_of_map (residue R) <| by
  rw [show y.map (residue R) = (1 : Mat n R).map (residue R) from Matrix.ext fun i k => Ideal.Quotient.eq.2 (m i k)]
  simpa using ok.unit_one

theorem unit_mul (u : IsScaledMulUnit d t l x) (v : IsScaledMulUnit d t l y) : IsScaledMulUnit d t l (scaledMul d t l x y) := by rw [isScaledMulUnit_iff ok] at *; exact u.mul v

theorem unit_transpose (u : IsScaledMulUnit d t l y) : IsScaledMulUnit d t l yᵀ := let ⟨z, e⟩ := u; ⟨zᵀ, by rw [← ok.transpose, ok.comm e, Matrix.transpose_one]⟩

theorem mul_star (m : g ∉ D.E.E) (u : IsScaledMulUnit d t l y) : scaledMul d t l yᵀ (star D d t l g y) = 1 := by
  rw [star, if_neg m]; exact Classical.epsilon_spec (ok.unit_transpose u)

theorem star_eq (m : g ∉ D.E.E) (e : scaledMul d t l yᵀ z = 1) : star D d t l g y = z :=
  ((isScaledMulUnit_iff ok).1 ⟨z, e⟩).mul_left_cancel ((ok.mul_star m (ok.unit_transpose ⟨z, e⟩)).trans e.symm)

theorem unit_star (u : IsScaledMulUnit d t l y) : IsScaledMulUnit d t l (star D d t l g y) :=
  if m : g ∈ D.E.E then by rwa [star_of_mem m] else ⟨_, ok.comm (ok.mul_star m u)⟩

theorem star_one : star D d t l g 1 = 1 := if m : g ∈ D.E.E then star_of_mem m else ok.star_eq m (by simp [ok.one_mul])

theorem star_mul (u : IsScaledMulUnit d t l x) (v : IsScaledMulUnit d t l y) : star D d t l g (scaledMul d t l x y) = scaledMul d t l (star D d t l g x) (star D d t l g y) :=
  if m : g ∈ D.E.E then by simp only [star_of_mem m] else
    ok.star_eq m (by rw [ok.transpose, ok.assoc, ← ok.assoc (x := xᵀ), ok.mul_star m u, ok.one_mul, ok.mul_star m v])

theorem star_star (u : IsScaledMulUnit d t l y) : star D d t l g (star D d t l h y) = star D d t l (g * h) y := by
  have e : g * h ∈ D.E.E ↔ (g ∈ D.E.E ↔ h ∈ D.E.E) := Subgroup.mul_mem_iff_of_index_two D.E.index_eq
  by_cases a : g ∈ D.E.E; · simp [star, e, a]
  by_cases b : h ∈ D.E.E; · simp [star, e, b]
  rw [star_of_mem (e.2 (iff_of_false a b))]
  exact ok.star_eq a (by simpa [ok.transpose] using congrArg Matrix.transpose (ok.mul_star b u))

theorem map_star (u : IsScaledMulUnit d t l y) : (star D d t l g y).map f = star D d (f ∘ t) (f ∘ l) g (y.map f) :=
  if m : g ∈ D.E.E then by simp only [star_of_mem m] else (ok.star_eq m (by rw [← Matrix.transpose_map, ← map_scaledMul, ok.mul_star m u]; simp)).symm

end Exp.Ok

variable {Λ : Type} [CommRing Λ] [Algebra Λ R] {H : Subgroup (𝔾 p)}

theorem IsPlainLocalData.unit_c {P : Loc D.K n R} (s : IsPlainLocalData d H Λ P l) (v g) : IsScaledMulUnit d P.t l (P.c v g).y :=
  ⟨(P.c v g⁻¹).y, by rw [← s.c_mul, mul_inv_cancel, s.c_one]⟩

theorem IsPlainSolution.unit_r {S} {P : Pl D J n R} (s : IsPlainSolution d H Λ S P) (ok : d.Ok) (g) : IsScaledMulUnit d P.t P.l (P.r g) :=
  if m : g ∈ H then ⟨_, (s.mul g m _ (inv_mem m)).symm.trans (s.junk _ (by simp))⟩ else s.junk g (.inl m) ▸ ok.unit_one

end ArtinAllFields.EF.LocalAtP
