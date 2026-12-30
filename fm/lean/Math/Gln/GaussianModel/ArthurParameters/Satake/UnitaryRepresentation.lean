import Gln.GaussianModel.ArthurParameters.DualGroup.TensorPower
import Gln.GaussianModel.ArthurParameters.ChevalleyGroup.RootSystem
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Polynomial.Basic

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Satake
open Matrix Cartan
open scoped Kronecker ComplexOrder
variable {ι m n k m' n' : Type} [Fintype ι] [DecidableEq ι] {C : Cartan ι} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
  [Fintype m'] [DecidableEq m'] [Fintype n'] [DecidableEq n']

theorem exists_trace {F : Type} [Field F] [CharZero F] {P : Matrix m m F} (h : P * P = P) : ∃ r : ℕ, P.trace = r ∧ (r = 0 ↔ P = 0) := by
  have i : IsIdempotentElem (toLin' P) := by rw [IsIdempotentElem, Module.End.mul_eq_comp, ← toLin'_mul, h]
  exact ⟨_, trace_toLin'_eq P ▸ (LinearMap.IsIdempotentElem.isProj_range _ i).trace, by simp [Submodule.finrank_eq_zero, LinearMap.range_eq_bot]⟩

theorem exists_block_trace {F : Type} [Field F] [CharZero F] {P : Matrix m m F} (h : P * P = P) (p : m → Prop) [DecidablePred p] (k : ∀ a b, P a b ≠ 0 → (p a ↔ p b)) :
    ∃ r : ℕ, ∑ a with p a, P a a = r ∧ (r = 0 ↔ ∀ a b, p a → P a b = 0) := by
  obtain ⟨r, e, z⟩ := exists_trace (P := .of fun a b => if p a then P a b else 0) (by
    ext a b; by_cases e : p a <;> simp only [mul_apply, of_apply, e, ite_true, ite_false, zero_mul, Finset.sum_const_zero]
    exact (Finset.sum_congr rfl fun c _ => by by_cases z : P a c = 0; simp [z]; simp [(k a c z).1 e]).trans congr($h a b))
  exact ⟨r, by rw [← e, Finset.sum_filter]; rfl, by simp [z, ← Matrix.ext_iff]⟩

theorem exists_projector (S : Submodule ℂ (m → ℂ)) : ∃ P : Matrix m m ℂ, Pᴴ = P ∧ (∀ v, P *ᵥ v ∈ S) ∧ ∀ v ∈ S, P *ᵥ v = v := by
  let T : Submodule ℂ (EuclideanSpace ℂ m) := S.comap (WithLp.linearEquiv 2 ℂ _).toLinearMap
  obtain ⟨P, e⟩ := (toEuclideanLin (𝕜 := ℂ) (m := m) (n := m)).surjective T.starProjection
  have k (v) : P *ᵥ v = (T.starProjection (.toLp 2 v)).ofLp := congr(($e (.toLp 2 v)).ofLp)
  exact ⟨P, toEuclideanLin.injective (by rw [toEuclideanLin_conjTranspose_eq_adjoint, e, T.starProjection_isSymmetric.adjoint_eq]),
    fun v => k v ▸ T.starProjection_apply_mem _, fun v h => by rw [k, Submodule.starProjection_eq_self_iff.2 h]⟩

structure Rep (C : Cartan ι) (m : Type) [Fintype m] [DecidableEq m] extends DualRep C m where
  adj (i) : (e i)ᴴ = f i

def ht : (ι → ℤ) →+ ℤ := .mk' (∑ i, · i) fun _ _ => Finset.sum_add_distrib

@[simp] theorem ht_single (i : ι) (k : ℤ) : ht (Pi.single i k) = k := by simp [ht]

def both {R : Type} [CommRing R] (A : Matrix m m R) (B : Matrix n n R) := A ⊗ₖ (1 : Matrix n n R) + (1 : Matrix m m R) ⊗ₖ B

theorem both_apply {R : Type} [CommRing R] (A : Matrix m m R) (B : Matrix n n R) (a b) :
    both A B a b = (if a.2 = b.2 then A a.1 b.1 else 0) + if a.1 = b.1 then B a.2 b.2 else 0 := by simp [both, one_apply]

theorem both_ne {A : Matrix m m ℂ} {B : Matrix n n ℂ} {a b} (h : both A B a b ≠ 0) : a.2 = b.2 ∧ A a.1 b.1 ≠ 0 ∨ a.1 = b.1 ∧ B a.2 b.2 ≠ 0 := by
  rw [both_apply] at h; grind

theorem both_lie (A A' : Matrix m m ℂ) (B B' : Matrix n n ℂ) : both A B * both A' B' - both A' B' * both A B = both (A * A' - A' * A) (B * B' - B' * B) := by
  simp only [both, mul_add, add_mul, ← mul_kronecker_mul, mul_one, one_mul]; ext; simp [-kroneckerMap_one_one]; ring

theorem both_diagonal {R : Type} [CommRing R] (u : m → R) (v : n → R) : both (diagonal u) (diagonal v) = diagonal fun a => u a.1 + v a.2 := by
  simp [both, ← diagonal_one, diagonal_kronecker_diagonal]

namespace Rep
variable (V : Rep C m) (W : Rep C n)

def gen : ι ⊕ ι → Matrix m m ℂ := Sum.elim V.e V.f

theorem gen_adj : ∀ i, (V.gen i)ᴴ = V.gen i.swap := by simp [gen, ← V.adj]

variable (C) in
@[simps -fullyApplied] def unit : Rep C Unit := ⟨⟨0, 0, 0, by simp, by simp, by simp⟩, by simp⟩

@[simps -fullyApplied] def tensor : Rep C (m × n) where
  wt a := V.wt a.1 + W.wt a.2
  e i := both (V.e i) (W.e i)
  f i := both (V.f i) (W.f i)
  wt_e i a b ne := by obtain ⟨e, h⟩ | ⟨e, h⟩ := both_ne ne <;> rw [e, DualRep.wt_e _ i _ _ h] <;> abel
  wt_f i a b ne := by obtain ⟨e, h⟩ | ⟨e, h⟩ := both_ne ne <;> rw [e, DualRep.wt_f _ i _ _ h] <;> abel
  lie i j := by rw [both_lie, V.lie, W.lie]; split_ifs; simp [both_diagonal]; simp [both]
  adj := by simp [both, conjTranspose_kronecker, adj]

@[simps -fullyApplied] def dual : Rep C m where
  wt a := -V.wt a
  e i := -(V.e i)ᵀ
  f i := -(V.f i)ᵀ
  wt_e i a b ne := by rw [V.wt_e i b a (neg_ne_zero.1 ne)]; abel
  wt_f i a b ne := by rw [V.wt_f i b a (neg_ne_zero.1 ne)]; abel
  lie i j := by simpa [apply_ite, -diagonal_neg, ← diagonal_neg] using congr(-$(V.lie i j)ᵀ)
  adj i := by ext; simp [← V.adj]

@[simps -fullyApplied] def sum : Rep C (m ⊕ n) where
  wt := Sum.elim V.wt W.wt
  e i := fromBlocks (V.e i) 0 0 (W.e i)
  f i := fromBlocks (V.f i) 0 0 (W.f i)
  wt_e i := by simpa using ⟨V.wt_e i, W.wt_e i⟩
  wt_f i := by simpa using ⟨V.wt_f i, W.wt_f i⟩
  lie i j := by
    simp only [fromBlocks_multiply]
    have p := V.lie i j; have q := W.lie i j
    rw [sub_eq_iff_eq_add] at p q
    split_ifs at p q ⊢ <;> ext (a | a) (b | b) <;> simp [p, q, diagonal_apply]
  adj := by simp [fromBlocks_conjTranspose, adj]

abbrev square := V.tensor V.dual

@[simp] theorem gen_unit : ∀ i, (unit C).gen i = 0 := by simp [gen]

@[simp] theorem gen_tensor : ∀ i, (V.tensor W).gen i = both (V.gen i) (W.gen i) := by simp [gen]

@[simp] theorem gen_dual : ∀ i, V.dual.gen i = -(V.gen i)ᵀ := by simp [gen]

@[simp] theorem gen_sum : ∀ i, (V.sum W).gen i = fromBlocks (V.gen i) 0 0 (W.gen i) := by simp [gen]

def Maps (A : Matrix n m ℂ) : Prop := ∀ i, W.gen i * A = A * V.gen i

namespace Maps
variable {V W} {U : Rep C k} {V' : Rep C m'} {W' : Rep C n'} {A B : Matrix n m ℂ}

theorem one : V.Maps V 1 := by simp [Maps]

theorem mul {B} (p : W.Maps U B) (q : V.Maps W A) : V.Maps U (B * A) := fun i => by rw [← Matrix.mul_assoc, p, Matrix.mul_assoc, q, Matrix.mul_assoc]

variable (V W) in
def space : Submodule ℂ (Matrix n m ℂ) where
  carrier := {A | V.Maps W A}
  zero_mem' := by simp [Maps]
  add_mem' p q i := by simp [Matrix.mul_add, Matrix.add_mul, p i, q i]
  smul_mem' _ _ p i := by simp [p i]

theorem sub (p : V.Maps W A) (q : V.Maps W B) : V.Maps W (A - B) := (space V W).sub_mem p q

theorem smul (c : ℂ) (p : V.Maps W A) : V.Maps W (c • A) := (space V W).smul_mem c p

theorem adj (h : V.Maps W A) : W.Maps V Aᴴ := fun i => by simpa [gen_adj] using congr($(h i.swap)ᴴ).symm

theorem kron {B} (p : V.Maps W A) (q : V'.Maps W' B) : (V.tensor V').Maps (W.tensor W') (A ⊗ₖ B) := fun i => by
  simp [both, Matrix.mul_add, Matrix.add_mul, ← mul_kronecker_mul, p i, q i]

theorem wt (h : V.Maps W A) {a b} (ne : A a b ≠ 0) : W.wt a = V.wt b := C.dual.vecMul_injective <| funext fun i => by
  have e : W.e i * A = A * V.e i := h (.inl i)
  have f : W.f i * A = A * V.f i := h (.inr i)
  have : (W.e i * W.f i - W.f i * W.e i) * A = A * (V.e i * V.f i - V.f i * V.e i) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, e, f]; simp only [← Matrix.mul_assoc, e, f]
  simpa [V.lie, W.lie, mul_comm (A a b), ne, Cartan.dual, vecMul_transpose, mulVec] using congr($this a b)

theorem torus (h : V.Maps W A) (g) : W.torus g * A = A * V.torus g := by
  ext a b; by_cases z : A a b = 0; simp [DualRep.torus, z]; simp [DualRep.torus, h.wt z, mul_comm]

theorem ext (p : V.Maps W A) (q : V.Maps W B) (h : ∀ X, W.Maps V X → (A * X).trace = (B * X).trace) : A = B :=
  sub_eq_zero.1 (trace_mul_conjTranspose_self_eq_zero_iff.1 (by rw [Matrix.sub_mul, trace_sub, h _ (p.sub q).adj, sub_self]))

end Maps

theorem exists_projector (S : Submodule ℂ (m → ℂ)) (h : ∀ i, ∀ v ∈ S, V.gen i *ᵥ v ∈ S) :
    ∃ P, V.Maps V P ∧ Pᴴ = P ∧ (∀ v, P *ᵥ v ∈ S) ∧ ∀ v ∈ S, P *ᵥ v = v := by
  obtain ⟨P, a, p, q⟩ := Satake.exists_projector S
  have e (i) : P * (V.gen i * P) = V.gen i * P := ext_iff_mulVec.2 fun v => by simp only [← mulVec_mulVec, q _ (h i _ (p v))]
  exact ⟨P, fun i => by simpa [a, gen_adj, mul_assoc, e i] using congr($(e i.swap)ᴴ), a, p, q⟩

theorem exists_mean (A : Matrix n m ℂ) : ∃ R, V.Maps W R ∧ ∀ X, W.Maps V X → (R * X).trace = (A * X).trace := by
  let f : Maps.space V W →ₗ[ℂ] Module.Dual ℂ (Maps.space W V) := .mk₂ ℂ (fun A X => (A.1 * X.1).trace) (by simp [Matrix.add_mul]) (by simp) (by simp [Matrix.mul_add]) (by simp)
  obtain ⟨R, e⟩ := (f.flip_injective_iff₁.1 fun X Y e => Subtype.ext (Maps.ext X.2 Y.2 fun A h => by simpa [f, trace_mul_comm A] using congr($e ⟨A, h⟩)))
    ⟨⟨fun X => (A * X.1).trace, by simp [Matrix.mul_add]⟩, by simp⟩
  exact ⟨R, R.2, fun X h => congr($e ⟨X, h⟩)⟩

structure IsMinimal (P : Matrix m m ℂ) : Prop where
  maps : V.Maps V P
  idem : P * P = P
  ne_zero : P ≠ 0
  scalar {A} : V.Maps V A → ∃ c : ℂ, P * A * P = c • P

variable {V} in
theorem Maps.exists_minimal {P} (h : V.Maps V P) (idem : P * P = P) : ∃ S : List _, S.sum = P ∧ ∀ Q ∈ S, V.IsMinimal Q ∧ P * Q = Q := by
  obtain ⟨r, tr, -⟩ := exists_trace idem
  induction r using Nat.strong_induction_on generalizing P with | _ r ih
  by_cases z : P = 0
  · exact ⟨[], by simp [z]⟩
  by_cases! min : ∀ A, V.Maps V A → ∃ c : ℂ, P * A * P = c • P
  · exact ⟨[P], by simp, by simpa using ⟨⟨h, idem, z, min _⟩, idem⟩⟩
  obtain ⟨A, a, no⟩ := min
  have : Nontrivial (toLin' P).range := Submodule.nontrivial_iff_ne_bot.2 (by simpa [LinearMap.range_eq_bot])
  obtain ⟨c, e⟩ := Module.End.exists_eigenvalue ((toLin' (P * A)).restrict (p := (toLin' P).range) (q := (toLin' P).range) fun v _ => ⟨A *ᵥ v, by simp⟩)
  obtain ⟨⟨_, v, rfl⟩, e⟩ := e.exists_hasEigenvector
  have ker : (P * A * P - c • P) *ᵥ v = 0 := by simpa [sub_mulVec, smul_mulVec, sub_eq_zero, mul_assoc] using congr($(e.apply_eq_smul).1)
  have b := (((h.mul a).mul h).sub (h.smul c))
  have bp : (P * A * P - c • P) * P = P * A * P - c • P := by simp [sub_mul, mul_assoc, idem]
  have ne := sub_ne_zero.2 (no c)
  generalize P * A * P - c • P = B at ker b bp ne
  obtain ⟨π, p, -, mem, fix⟩ := V.exists_projector ((toLin' B).ker ⊓ (toLin' P).eqLocus .id) fun i v ⟨k, l⟩ => by
    simp at k l ⊢; simp [← b i, ← h i, ← mulVec_mulVec, k, l]
  simp at mem fix
  have pq : P * π = π := ext_iff_mulVec.2 fun v => (mem v).2
  have bq : B * π = 0 := ext_iff_mulVec.2 (by simp [mem])
  have qq : π * π = π := ext_iff_mulVec.2 fun v => by simpa using fix (π *ᵥ v) (by simp [bq]) (by simp [pq])
  have i₁ : π * P * (π * P) = π * P := by rw [mul_assoc, ← mul_assoc P, pq, ← mul_assoc, qq]
  have l₁ : P * (π * P) = π * P := by rw [← mul_assoc, pq]
  have l₂ : P * (P - π * P) = P - π * P := by rw [mul_sub, idem, l₁]
  have i₂ : (P - π * P) * (P - π * P) = P - π * P := by rw [sub_mul, l₂, mul_sub, i₁, mul_assoc, idem]; simp
  obtain ⟨r₁, t₁, z₁⟩ := exists_trace i₁
  obtain ⟨r₂, t₂, z₂⟩ := exists_trace i₂
  have sum : r₁ + r₂ = r := Nat.cast_injective (R := ℂ) (by simp [← t₁, ← t₂, tr])
  have n₁ := mt z₁.1 fun z => e.2 (Subtype.ext (by simpa [z] using (fix (P *ᵥ v) (by simp [bp, ker]) (by simp [idem])).symm))
  have n₂ := mt z₂.1 fun z => ne (by rw [← bp, sub_eq_zero.1 z, ← mul_assoc, bq, zero_mul])
  obtain ⟨S₁, s₁, k₁⟩ := ih r₁ (by omega) (p.mul h) i₁ t₁
  obtain ⟨S₂, s₂, k₂⟩ := ih r₂ (by omega) (h.sub (p.mul h)) i₂ t₂
  exact ⟨S₁ ++ S₂, by simp [s₁, s₂], List.forall_mem_append.2 ⟨fun Q m => (k₁ Q m).imp_right fun e => by rw [← e, ← mul_assoc, l₁],
    fun Q m => (k₂ Q m).imp_right fun e => by rw [← e, ← mul_assoc, l₂]⟩⟩

variable {V} in
theorem maps_of_commute {A : Matrix m m ℂ} (wt : ∀ a b, A a b ≠ 0 → V.wt a = V.wt b) (h : (∑ i, V.e i) * A = A * ∑ i, V.e i) : V.Maps V A := by
  have w (i a b) (ne : (V.e i * A - A * V.e i) a b ≠ 0) : V.wt a = V.wt b + Pi.single i 1 := by
    contrapose! ne
    rw [Matrix.sub_apply, mul_apply, mul_apply, Finset.sum_eq_zero, Finset.sum_eq_zero, sub_self] <;> intro c _ <;> have := V.wt_e i <;> rw [mul_eq_zero] <;> grind only
  have e (i) : V.e i * A = A * V.e i := sub_eq_zero.1 <| Matrix.ext fun a b => by_contra fun ne => ne <| by
    have := congr($(sub_eq_zero.2 h) a b)
    rwa [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Matrix.sum_apply, Fintype.sum_eq_single i fun j n => by_contra fun z => ?_] at this
    simpa [n.symm] using congrFun ((w i a b ne).symm.trans (w j a b z)) i
  refine Sum.forall.2 ⟨e, fun i => sub_eq_zero.1 (trace_conjTranspose_mul_self_eq_zero_iff.1 ?_)⟩
  have k : (V.e i * V.f i - V.f i * V.e i) * A = A * (V.e i * V.f i - V.f i * V.e i) := by
    rw [V.lie]; ext a b; by_cases z : A a b = 0; simp [z]; simp [wt a b z, mul_comm]
  have k : V.e i * (V.f i * A - A * V.f i) = (V.f i * A - A * V.f i) * V.e i := by linear_combination (norm := noncomm_ring) k + V.f i * e i - e i * V.f i
  change ((V.f i * A - A * V.f i)ᴴ * (V.f i * A - A * V.f i)).trace = 0
  generalize hc : V.f i * A - A * V.f i = c at k
  nth_rw 1 [← hc]
  rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, ← V.adj, conjTranspose_conjTranspose, sub_mul, trace_sub, mul_assoc, k, ← mul_assoc, trace_mul_cycle, sub_self]

end Rep
end ArthurParameters.Satake
