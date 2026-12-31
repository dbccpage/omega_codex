import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
set_option linter.unusedSectionVars false
open TensorProduct
noncomputable section
namespace ArtinSoluble.L.Crys.CrystallineLifts
variable {k A B B' ν : Type} [Field k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B']
  [Module.Finite k A] [Fintype ν] [DecidableEq ν]

def co (μ : A →ₗ[k] k) : A ⊗[k] B →ₗ[k] B := lift (LinearMap.lsmul k B ∘ₗ μ)
@[simp] theorem co_tmul (μ : A →ₗ[k] k) (a) (b : B) : co μ (a ⊗ₜ b) = μ a • b := rfl

theorem co_ind (x : A ⊗[k] B) (P : A ⊗[k] B → Prop) (add : ∀ x y, P x → P y → P (x + y)) (tmul : ∀ a μ, P (a ⊗ₜ co μ x)) : P x := by
  have e := Module.finBasis k A
  have (x : A ⊗[k] B) : ∑ i, e i ⊗ₜ co (e.coord i) x = x := by
    induction x with
    | zero => simp
    | add x y a b => simp [tmul_add, Finset.sum_add_distrib, a, b]
    | tmul a b => simp only [co_tmul, ← smul_tmul, ← sum_tmul, e.coord_apply, e.sum_repr]
  rw [← this x]; exact Finset.sum_induction _ _ add (by simpa using tmul 0 0) fun _ _ => tmul _ _

variable (A) in
def tm (f : B →ₐ[k] B') : A ⊗[k] B →ₐ[A] A ⊗[k] B' := Algebra.TensorProduct.map (.id A A) f
@[simp] theorem tensorMap_tmul₃ (f : B →ₐ[k] B') (a b) : tm A f (a ⊗ₜ b) = a ⊗ₜ f b := rfl
theorem coord_tensorMap (f : B →ₐ[k] B') (μ x) : co μ (tm A f x) = f (co μ x) := by induction x <;> simp [*]

variable (A) in
def tensorSubalgebra (S : Subalgebra k B) : Subalgebra A (A ⊗[k] B) where
  carrier := {x | ∀ μ, co μ x ∈ S}
  add_mem' a b μ := by rw [map_add]; exact add_mem (a μ) (b μ)
  algebraMap_mem' a μ := S.smul_mem S.one_mem (μ a)
  mul_mem' {x y} a b μ := co_ind x (fun x => co μ (x * y) ∈ S) (fun _ _ a b => by simpa [add_mul] using add_mem a b) fun c φ =>
    co_ind y (fun y => co μ (c ⊗ₜ co φ x * y) ∈ S) (fun _ _ a b => by simpa [mul_add] using add_mem a b) fun _ _ => by
      simpa using S.smul_mem (mul_mem (a _) (b _)) _

theorem exists_inv {R : Type} [Ring R] [Algebra A R] (S : Subalgebra A R) {x} (m : x ∈ S) (n : IsNilpotent (x - 1)) :
    ∃ y ∈ S, x * y = 1 ∧ y * x = 1 := by
  have : IsNilpotent ((⟨x, m⟩ : S) - 1) := n.imp fun _ h => Subtype.ext h
  obtain ⟨y, a, b⟩ := isUnit_iff_exists.1 this.isUnit_add_one
  rw [sub_add_cancel] at a b
  exact ⟨y, y.2, congrArg Subtype.val a, congrArg Subtype.val b⟩

variable (k A) in
class Aug where
  r : A →ₐ[k] k
  nil : ∀ a, r a = 0 → IsNilpotent a

variable [R : Aug k A]

structure Cut (I J : Ideal A) (μ : A →ₗ[k] k) (ϑ : A) : Prop where
  small : ∀ x ∈ I, ∀ a, μ (a * x) = R.r a * μ x
  mem : ϑ ∈ I
  one : μ ϑ = 1
  ker : ∀ x ∈ I, μ x = 0 → x ∈ J

theorem Cut.mul {I J μ ϑ} (h : Cut I J μ ϑ) (a) : μ (ϑ * a) = R.r a := by rw [mul_comm, h.small _ h.mem, h.one, mul_one]

variable (k) in
theorem devissage (P : Ideal A → Prop) (I : Ideal A) (h : P I) (step : ∀ I' ≤ I, ∀ J (μ : A →ₗ[k] k) ϑ, Cut I' J μ ϑ → P I' → P J) : P ⊥ := by
  have : IsArtinianRing A := .of_finite k A
  induction I using WellFoundedLT.induction with | _ I ih
  by_cases l : I ≤ RingHom.ker R.r • I
  · rwa [← Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ I (IsNoetherian.noetherian I) l fun a h => Ideal.radical_le_jacobson (R.nil a h)]
  obtain ⟨ϑ, m, n⟩ := SetLike.not_le_iff_exists.1 l
  obtain ⟨μ, z, one⟩ := LinearMap.exists_extend_of_notMem (p := (RingHom.ker R.r • I).restrictScalars k) 0 n (1 : k)
  have s (x) (hx : x ∈ I) (a) : μ (a * x) = R.r a * μ x := by
    have : μ ((a - algebraMap k A (R.r a)) * x) = 0 := LinearMap.congr_fun z ⟨_, Ideal.mul_mem_mul (by simp) hx⟩
    simpa [sub_mul, ← Algebra.smul_def, sub_eq_zero] using this
  let J : Ideal A := ⟨(I.restrictScalars k ⊓ LinearMap.ker μ).toAddSubmonoid, fun a x h =>
    ⟨I.mul_mem_left a h.1, (s x h.1 a).trans (mul_eq_zero_of_right _ h.2)⟩⟩
  have lt : J < I := SetLike.lt_iff_le_and_exists.2 ⟨fun _ h => h.1, ϑ, m, fun h => one_ne_zero (one.symm.trans h.2)⟩
  exact ih J lt (step I le_rfl J μ ϑ ⟨s, m, one, fun _ a b => ⟨a, b⟩⟩ h) fun I' l => step I' (l.trans lt.le)

def rd : A ⊗[k] B →ₐ[k] B := Algebra.TensorProduct.productMap ((Algebra.ofId k B).comp R.r) (.id k B)
@[simp] theorem rd_tmul_eq_smul (a) (b : B) : rd (a ⊗ₜ[k] b) = R.r a • b := (Algebra.smul_def _ _).symm
@[simp] theorem rd_smul_eq_smul_rd (a) (x : A ⊗[k] B) : rd (a • x) = R.r a • rd x := by induction x <;> simp [smul_tmul', mul_smul, *]
@[simp] theorem residue_tensorMap (f : B →ₐ[k] B') (x) : rd (tm A f x) = f (rd x) := by induction x <;> simp [*]

theorem induction_of_rd_eq_zero {x : A ⊗[k] B} (h : rd x = 0) (P : A ⊗[k] B → Prop) (add : ∀ x y, P x → P y → P (x + y)) (smul : ∀ a x, R.r a = 0 → P (a • x)) : P x := by
  suffices P (x - 1 ⊗ₜ rd x) by simpa [h]
  clear h
  induction x with
  | zero => simpa using smul 0 0
  | add x y a b => rw [map_add, tmul_add, add_sub_add_comm]; exact add _ _ a b
  | tmul a b => simpa [smul_tmul', sub_tmul] using smul (a - R.r a • 1) (1 ⊗ₜ b)

theorem isNilpotent_of_rd_eq_zero {x : A ⊗[k] B} (h : rd x = 0) : IsNilpotent x :=
  induction_of_rd_eq_zero h _ (fun _ _ => (Commute.all _ _).isNilpotent_add) fun a _ h => (R.nil a h).imp fun _ h => by simp [smul_pow, h]

theorem isUnit_of_rd_eq_one {x : A ⊗[k] B} (h : rd x = 1) : IsUnit x := 
  (congrArg IsUnit (sub_add_cancel x 1)).mp (isNilpotent_of_rd_eq_zero (x := x - 1) (by simp [h])).isUnit_add_one

theorem isUnit_of_rd_mapMatrix_eq_one {Y : Matrix ν ν (A ⊗[k] B)} (h : rd.mapMatrix Y = 1) : IsUnit Y :=
  Y.isUnit_iff_isUnit_det.2 (isUnit_of_rd_eq_one (by rw [AlgHom.map_det, h, Matrix.det_one]))

theorem r_unit {a} (h : R.r a ≠ 0) : IsUnit a := by
  simpa using (R.nil (a - algebraMap k A (R.r a)) (by simp)).isUnit_add_right_of_commute (h.isUnit.map (algebraMap k A)) (.all _ _)

end ArtinSoluble.L.Crys.CrystallineLifts
