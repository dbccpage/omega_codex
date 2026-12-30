import Gln.GaussianModel.ArthurParameters.DualGroup.ChevalleyPresentation
import Gln.GaussianModel.ArthurParameters.DualGroup.TensorPower

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.DualLieAlgebra
open Matrix Module
attribute [local instance 100] LieRing.ofAssociativeRing
variable {ι m J L W : Type} [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m] [Fintype J] [DecidableEq J] {C : Cartan ι}
  [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L} {b : LieAlgebra.Basis ι H} [AddCommGroup W] [Module ℂ W]

theorem lie_diagonal {d : m → ℂ} {X : Matrix m m ℂ} {c : ℂ} : ⁅diagonal d, X⁆ = c • X ↔ ∀ a b, X a b ≠ 0 → d a = d b + c := by
  simp only [← Matrix.ext_iff, Ring.lie_def, Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  exact forall₂_congr fun a b => by by_cases X a b = 0 <;> grind

theorem diagonal_conj {d : m → ℂ} {X : Matrix m m ℂ} {c : ℂ} : diagonal d * X = c • (X * diagonal d) ↔ ∀ a b, X a b ≠ 0 → d a = c * d b := by
  simp only [← Matrix.ext_iff, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  exact forall₂_congr fun a b => by by_cases X a b = 0 <;> grind

variable (A : b.A = C.Aᵀ) (V : DualRep C m) (g g' : ι → ℂˣ)
include A

theorem exists_act : ∃ φ : L →ₗ⁅ℂ⁆ Matrix m m ℂ, ∀ i, φ (b.e i) = V.e i ∧ φ (b.f i) = V.f i := by
  refine exists_hom b (A ▸ C.finite.transpose) (fun i => diagonal fun a => ((C.A i ⬝ᵥ V.wt a : ℤ) : ℂ)) _ _
    (fun _ _ => (commute_diagonal _ _).lie_eq) (fun i j => ?_) (fun i j => ?_) V.lie <;> rw [← Int.cast_smul_eq_zsmul ℂ, lie_diagonal]
  · exact fun a b h => by simp [V.wt_e i a b h, A]
  · exact fun a b h => by simp [V.wt_f i a b h, A, sub_eq_add_neg]

def act : L →ₗ⁅ℂ⁆ Matrix m m ℂ := (exists_act A V).choose

@[simp] theorem act_e (i) : act A V (b.e i) = V.e i := ((exists_act A V).choose_spec i).1
@[simp] theorem act_f (i) : act A V (b.f i) = V.f i := ((exists_act A V).choose_spec i).2

theorem act_h (c : ι → ℂ) : act A V (∑ i, c i • b.h i) = diagonal fun a => ∑ i, c i * (C.A i ⬝ᵥ V.wt a : ℤ) := by
  ext a a'
  by_cases e : a = a' <;> simp [← (b.sl2 _).lie_e_f, Ring.lie_def, V.lie, Matrix.sum_apply, e]

theorem range_act : (act A V).range = V.lieAlgebra := by
  refine le_antisymm ?_ (LieSubalgebra.lieSpan_le.2 ?_)
  · rintro _ ⟨x, rfl⟩
    change act A V x ∈ _
    induction x using gen_induction b with
    | e | f => exact LieSubalgebra.subset_lieSpan (by simp)
    | zero => simp
    | add _ _ p q => simpa using add_mem p q
    | smul c _ p => simpa using V.lieAlgebra.smul_mem c p
    | lie _ _ p q => simpa using V.lieAlgebra.lie_mem p q
  · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    exacts [⟨_, act_e A V i⟩, ⟨_, act_f A V i⟩]

theorem act_pow (x) : act A (V.pow J) x = spread J (act A V x) := by induction x using gen_induction b <;> simp [*]

theorem exists_turn : ∃ φ : L →ₗ⁅ℂ⁆ L, ∀ i, φ (b.e i) = (g i : ℂ) • b.e i ∧ φ (b.f i) = (g i : ℂ)⁻¹ • b.f i :=
  exists_hom b (A ▸ C.finite.transpose) b.h _ _ b.lie_h_h (fun i j => by rw [lie_smul, b.lie_h_e, smul_comm])
    (fun i j => by rw [lie_smul, b.lie_h_f, smul_comm]) fun i j => by split_ifs with e <;> simp [e, b.lie_e_f_ne, (b.sl2 _).lie_e_f]

def turn : L →ₗ⁅ℂ⁆ L := (exists_turn A g).choose

@[simp] theorem turn_e (i) : turn A g (b.e i) = (g i : ℂ) • b.e i := ((exists_turn A g).choose_spec i).1
@[simp] theorem turn_f (i) : turn A g (b.f i) = (g i : ℂ)⁻¹ • b.f i := ((exists_turn A g).choose_spec i).2

theorem turn_inv (x) : turn A g⁻¹ (turn A g x) = x := by induction x using gen_induction b <;> simp [*]

theorem act_turn (x a a') : act A V (turn A g x) a a' = value g (V.wt a) / value g (V.wt a') * act A V x a a' := by
  induction x using gen_induction b generalizing a a' with
  | e i => by_cases h : V.e i a a' = 0; simp [h]; simp [V.wt_e i a a' h, value_add]
  | f i => by_cases h : V.f i a a' = 0; simp [h]; simp [V.wt_f i a a' h, value_sub, div_div_cancel_left']
  | zero => simp
  | add _ _ p q => simp [p, q, mul_add]
  | smul c _ p => simp [p, mul_left_comm]
  | lie _ _ p q =>
    simp only [LieHom.map_lie, Ring.lie_def, Matrix.sub_apply, mul_apply, p, q, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have := value_ne_zero g (V.wt c)
    field_simp

theorem mem_eigen (x : L) : x ∈ ⨆ c, End.eigenspace (turn A g).toLinearMap c := by
  have mem {c : ℂ} {x} (h : turn A g x = c • x) : x ∈ ⨆ c, End.eigenspace (turn A g).toLinearMap c :=
    Submodule.mem_iSup_of_mem c (End.mem_eigenspace_iff.2 h)
  induction x using gen_induction b with
  | e i => exact mem (turn_e A g i)
  | f i => exact mem (turn_f A g i)
  | zero => exact zero_mem _
  | add _ _ p q => exact add_mem p q
  | smul c _ p => exact Submodule.smul_mem _ c p
  | lie x y p q =>
    refine Submodule.iSup_induction _ (motive := fun x => ⁅x, y⁆ ∈ _) p (fun c x p => ?_) (by simp) fun _ _ p q => by simpa using add_mem p q
    refine Submodule.iSup_induction _ (motive := fun y => ⁅x, y⁆ ∈ _) q (fun d y q => ?_) (by simp) fun _ _ p q => by simpa using add_mem p q
    simp only [End.mem_eigenspace_iff, LieHom.coe_toLinearMap] at p q
    exact mem (c := d * c) (by simp [p, q, smul_smul])

theorem exists_eigen (φ : L →ₗ[ℂ] W) (δ : End ℂ W) (h : ∀ x, φ (turn A g x) = δ (φ x)) (c : ℂ) {x} (e : δ (φ x) = c • φ x) :
    ∃ y, turn A g y = c • y ∧ φ y = φ x := by
  have le (c) : End.eigenspace (turn A g).toLinearMap c ≤ (δ.eigenspace c).comap φ := fun x m => by
    simp only [End.mem_eigenspace_iff, LieHom.coe_toLinearMap] at m
    simp [← h, m]
  have m := mem_eigen A g x
  rw [iSup_split_single _ c, Submodule.mem_sup] at m
  obtain ⟨y, p, z, q, rfl⟩ := m
  refine ⟨y, End.mem_eigenspace_iff.1 p, ?_⟩
  rw [map_add, Submodule.disjoint_def.1 (δ.eigenspaces_iSupIndep c) (φ z), add_zero]
  · simpa using (δ.eigenspace c).sub_mem (End.mem_eigenspace_iff.2 e) (le c p)
  · exact (show _ ≤ (⨆ d ≠ c, δ.eigenspace d).comap φ from
      iSup₂_le fun d ne => (le d).trans (Submodule.comap_mono (le_iSup₂_of_le d ne le_rfl))) q

variable {V g}

theorem value_eq {c : ℂ} {x} (h : turn A g x = c • x) (a a') (ne : act A V x a a' ≠ 0) : value g (V.wt a) = c * value g (V.wt a') := by
  have := act_turn A V g x a a'
  simpa [h, ne, div_eq_iff] using this.symm

theorem isSolution_iff {q : ℕ} {X} : V.IsSolution q g X ↔ ∃ x, turn A g x = (q : ℂ) • x ∧ act A V x = X := by
  rw [DualRep.IsSolution, ← range_act A, DualRep.torus, diagonal_conj]
  refine ⟨?_, by rintro ⟨x, h, rfl⟩; exact ⟨⟨x, rfl⟩, value_eq A h⟩⟩
  rintro ⟨⟨x, rfl⟩, h⟩
  refine exists_eigen A g (act A V).toLinearMap
    { toFun X := of fun a a' => value g (V.wt a) / value g (V.wt a') * X a a'
      map_add' _ _ := by ext; simp [mul_add]
      map_smul' _ _ := by ext; simp [mul_left_comm] } (fun x => Matrix.ext (act_turn A V g x)) q (Matrix.ext fun a a' => ?_)
  by_cases z : act A V x a a' = 0
  · simp [z]
  · simp [h a a' z]

theorem lengthLe_iff {q k : ℕ} {P} : V.LengthLe P q g k ↔ ∀ x, turn A g x = (q : ℂ) • x → act A V x ^ (k + 1) * P = 0 := by
  simp [DualRep.LengthLe, isSolution_iff A]

variable (V) in
def form : LinearMap.BilinForm ℂ L := ((LinearMap.mul ℂ _).compr₂ (traceLinearMap m ℂ ℂ)).compl₁₂ (act A V).toLinearMap (act A V).toLinearMap

theorem form_apply (x y) : form A V x y = (act A V x * act A V y).trace := rfl

theorem form_lie (x y z) : form A V ⁅x, y⁆ z = form A V x ⁅y, z⁆ := by
  simp only [form_apply, LieHom.map_lie, Ring.lie_def, sub_mul, mul_sub, trace_sub, mul_assoc, trace_mul_comm (act A V y)]

theorem eq_zero_of_form (faithful : ∀ i, V.e i ≠ 0) {x} (h : ∀ y, form A V x y = 0) : x = 0 := by
  let I : LieIdeal ℂ L := ⟨LinearMap.ker (form A V), fun {x y} (m : form A V y = 0) => LinearMap.ext fun z => by
    rw [← lie_skew, map_neg, LinearMap.neg_apply, form_lie]; simp [m]⟩
  refine (LieSubmodule.eq_bot_iff _).1 (ideal_eq_bot b (A ▸ C.finite.transpose) I fun x (k : form A V x = 0) m => ?_) x (LinearMap.ext h)
  obtain ⟨c, rfl⟩ := (mem_cartan b).1 m
  have z (a) : ∑ i, c i * (C.A i ⬝ᵥ V.wt a : ℤ) = 0 := by
    have := congr($k (∑ i, star (c i) • b.h i))
    rw [form_apply, act_h, act_h, diagonal_mul_diagonal, trace_diagonal] at this
    open scoped ComplexOrder in
    exact congrFun ((dotProduct_self_star_eq_zero (v := fun a => ∑ i, c i * (C.A i ⬝ᵥ V.wt a : ℤ))).1 (by rw [dotProduct]; simpa using this)) a
  obtain rfl : c = 0 := by
    refine vecMul_injective_of_isUnit (C.finite.isUnit_map ℂ) (funext fun i => ?_)
    obtain ⟨a, a', ne⟩ : ∃ a a', V.e i a a' ≠ 0 := by simpa [← Matrix.ext_iff] using faithful i
    have := z a
    simp only [V.wt_e i a a' ne, dotProduct_add, Int.cast_add, mul_add, Finset.sum_add_distrib, z, dotProduct_single] at this
    simpa [vecMul, dotProduct] using this
  simp

theorem act_injective (faithful : ∀ i, V.e i ≠ 0) : Function.Injective (act A V) :=
  (injective_iff_map_eq_zero _).2 fun x z => eq_zero_of_form A faithful (by simp [form_apply, z])

end ArthurParameters.DualLieAlgebra
