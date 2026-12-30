import Gln.GaussianModel.ArthurParameters.Satake.LoopRotation

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Satake
open Matrix Cartan
open scoped Kronecker
variable {ι I J K I' J' : Type} [Fintype ι] [DecidableEq ι] {C : Cartan ι} [Fintype I] [Fintype J] [Fintype K] [Fintype I'] [Fintype J']
  [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq I'] [DecidableEq J'] {i j d : ℤ} {r : Frac ι} {u u' w : List C.Node}

structure Mod (C : Cartan ι) (I : Type) extends Obj C I where
  op : Matrix I I (Frac ι)
  keeps : Keeps toObj toObj op

structure IsMap (M : Mod C I) (N : Mod C J) (d : ℤ) (A : Matrix J I (Frac ι)) : Prop where
  hom : IsHom M.toObj N.toObj d A
  comm : N.op * A = A * M.op

theorem Keeps.one {M : Obj C I} : Keeps M M 1 := IsHom.one.keeps

theorem Keeps.add {M : Obj C I} {N : Obj C J} {A B} (p : Keeps M N A) (q : Keeps M N B) : Keeps M N (A + B) := fun y x ne =>
  (em (A y x = 0)).elim (fun z => q y x (by simpa [z] using ne)) (p y x)

theorem Keeps.kron {M : Obj C I} {N : Obj C J} {M' : Obj C I'} {N' : Obj C J'} {A B} (p : Keeps M M' A) (q : Keeps N N' B) :
    Keeps (M.tensor N) (M'.tensor N') (M.kron A B) := fun y x ne => by
  simp [p _ _ (left_ne_zero_of_mul ne), q _ _ (right_ne_zero_of_smul (right_ne_zero_of_mul ne))]

theorem Keeps.diagonal {M : Obj C I} (f) : Keeps M M (diagonal f) := fun y x ne => by rw [of_not_not (mt (diagonal_apply_ne f) ne)]

@[simps toObj] def Mod.tensor (M : Mod C I) (N : Mod C J) : Mod C (I × J) :=
  ⟨M.toObj.tensor N.toObj, M.kron M.op 1 + M.kron 1 N.op, (M.keeps.kron .one).add (Keeps.one.kron N.keeps)⟩

variable {M : Mod C I} {N : Mod C J} {P : Mod C K} {M' : Mod C I'} {N' : Mod C J'} {A B : Matrix J I (Frac ι)}

theorem Mod.tensor_op : (M.tensor N).op = M.kron M.op 1 + M.kron 1 N.op := rfl

namespace IsMap

theorem cast (h : IsMap M N i A) (e : i = d := by omega) : IsMap M N d A := e ▸ h

theorem congr (h : IsMap M N i A) (f : A = B) (e : i = d := by omega) : IsMap M N d B := f ▸ e ▸ h

theorem zero : IsMap M N d 0 := ⟨.zero, by simp⟩

theorem one : IsMap M M 0 1 := ⟨.one, by simp⟩

theorem add (p : IsMap M N d A) (q : IsMap M N d B) : IsMap M N d (A + B) := ⟨p.1.add q.1, by simp [Matrix.mul_add, Matrix.add_mul, p.2, q.2]⟩

theorem smul (c : ℂ) (p : IsMap M N d A) : IsMap M N d (c • A) := ⟨p.1.smul c, by simp [p.2]⟩

theorem left (h : r ∈ forms ι i) (p : IsMap M N j A) (e : i + j = d := by omega) : IsMap M N d (r • A) := ⟨p.1.left h, by simp [p.2]⟩

def _root_.ArthurParameters.Satake.maps (M : Mod C I) (N : Mod C J) (d : ℤ) : Submodule ℂ (Matrix J I (Frac ι)) := ⟨⟨⟨{A | IsMap M N d A}, add⟩, zero⟩, fun c _ => smul c⟩

theorem sub (p : IsMap M N d A) (q : IsMap M N d B) : IsMap M N d (A - B) := (maps M N d).sub_mem p q

theorem mul {B} (p : IsMap N P i B) (q : IsMap M N j A) (e : i + j = d := by omega) : IsMap M P d (B * A) :=
  ⟨p.1.mul q.1, by rw [← Matrix.mul_assoc, p.2, Matrix.mul_assoc, q.2, Matrix.mul_assoc]⟩

theorem pow {A} (h : IsMap M M d A) : ∀ n : ℕ, IsMap M M (n * d) (A ^ n)
  | 0 => by simpa using one
  | n + 1 => (pow h n).mul h (by push_cast; ring)

theorem kron {A B} (p : IsMap M M' i A) (q : IsMap N N' j B) (e : i + j = d := by omega) : IsMap (M.tensor N) (M'.tensor N') d (M.kron A B) :=
  ⟨p.1.kron q.1, by simp [Mod.tensor_op, Matrix.mul_add, Matrix.add_mul, Obj.kron_mul p.1.keeps, Obj.kron_mul M.keeps, Obj.kron_mul .one, p.2, q.2]⟩

theorem kron_one {A} (p : IsMap M M' d A) (N : Mod C J) : IsMap (M.tensor N) (M'.tensor N) d (A ⊗ₖ 1) := M.kron_one (J := J) A ▸ p.kron .one

end IsMap

structure Iso (M : Mod C I) (N : Mod C J) (e : I ≃ J) : Prop where
  same : Same M.toObj N.toObj e
  op (y x) : N.op (e y) (e x) = M.op y x

namespace Iso
variable {e : I ≃ J} {e' : I' ≃ J'}

theorem refl (M : Mod C I) : Iso M M (.refl _) := ⟨.refl _, fun _ _ => rfl⟩

theorem symm (h : Iso M N e) : Iso N M e.symm := ⟨h.1.symm, by simp [← h.2]⟩

theorem trans {f} (p : Iso M N e) (q : Iso N P f) : Iso M P (e.trans f) := ⟨p.1.trans q.1, by simp [p.2, q.2]⟩

theorem tensor (p : Iso M N e) (q : Iso M' N' e') : Iso (M.tensor M') (N.tensor N') (e.prodCongr e') :=
  ⟨p.1.tensor q.1, by simp [Mod.tensor_op, p.2, q.2, p.1.ep, one_apply]⟩

theorem assoc (M : Mod C I) (N : Mod C J) (P : Mod C K) : Iso ((M.tensor N).tensor P) (M.tensor (N.tensor P)) (.prodAssoc ..) :=
  ⟨.assoc .., fun y x => by simp [Mod.tensor_op, ← one_kronecker_one, mul_smul, -kroneckerMap_one_one]; ring⟩

end Iso

theorem IsMap.submatrix {e : I ≃ J} {e' : I' ≃ J'} {A} (h : IsMap N N' d A) (p : Iso M N e) (q : Iso M' N' e') : IsMap M M' d (A.submatrix e' e) :=
  ⟨h.1.submatrix p.1 q.1, by
    rw [show M.op = N.op.submatrix e e from (ext p.2).symm, show M'.op = N'.op.submatrix e' e' from (ext q.2).symm]; simp [h.2]⟩

structure Level (C : Cartan ι) where
  κ : (ι → ℤ) →+ Frac ι
  mem (ν) : κ ν ∈ forms ι 1
  smul (w : C.Weyl) (ν) : fin w • κ ν = κ (w.co ν)
  inj : Function.Injective κ

@[simp] theorem refl_zero (α : C.Root) : (⟨α, 0⟩ : C.AffRoot).refl = fin α.refl := by ext1 <;> simp

namespace Level
variable (l : Level C)

@[simps toObj] def word (w : List C.Node) : Mod C (Sub w) := ⟨wordOf flat w, diagonal fun x => l.κ (walk w x.1).shift, .diagonal _⟩

@[simps toObj] def cons (s : C.Node) (M : Mod C I) : Mod C (Bool × I) :=
  ⟨M.cons (flat s), diagonal (fun x => l.κ (step s.aff x.1).shift) + whisker (flat s) M.op,
    .add (.diagonal _) fun y x ne => by simp at ne; simp [ne.1, M.keeps _ _ (right_ne_zero_of_smul ne.2)]⟩

theorem iso_cons (s w) : Iso (l.cons s (l.word w)) (l.word (s :: w)) Sub.cons := ⟨.word .., fun ⟨b, y⟩ ⟨c, x⟩ => by
  by_cases e : y = x <;> cases b <;> cases c <;> simp [word, cons, e, flat, l.smul]⟩

theorem iso_append (u w) : Iso ((l.word u).tensor (l.word w)) (l.word (u ++ w)) Sub.append := ⟨.append .., fun ⟨b, y⟩ ⟨c, x⟩ => by
  by_cases e : y = x <;> by_cases f : b = c <;> simp [word, Mod.tensor_op, e, f, walk_append, wordOf_endpoint, walk_flat, l.smul, one_apply, diagonal_apply]⟩

theorem isMap_word {A} : IsMap (l.word u) (l.word u') d A ↔ IsHom (wordOf flat u) (wordOf flat u') d A ∧ Keeps (H u) (H u') A := by
  have : (l.word u').op * A = A * (l.word u).op ↔ ∀ y x, A y x ≠ 0 → ((H u').ep y).shift = ((H u).ep x).shift := by
    simp [← Matrix.ext_iff, word, mul_comm (l.κ _), l.inj.eq_iff, wordOf_endpoint, or_iff_not_imp_right]
  exact ⟨fun h => ⟨h.1, fun y x ne => AffWeyl.ext (this.1 h.2 y x ne) (by simpa [wordOf_endpoint, walk_flat] using congr($(h.1.ep y x ne).lin))⟩,
    fun h => ⟨h.1, this.2 fun y x ne => by rw [h.2 y x ne]⟩⟩

inductive Through (M : Mod C I) (N : Mod C J) (d : ℤ) : Matrix J I (Frac ι) → Prop
  | mk (u : List C.Node) {i j : ℤ} {α : Matrix _ _ _} {β : Matrix _ _ _} : IsMap (l.word u) N i α → IsMap M (l.word u) j β → i + j = d → Through M N d (α * β)
  | add {A B : Matrix J I _} : Through M N d A → Through M N d B → Through M N d (A + B)

abbrev Soergel (M : Mod C I) : Prop := l.Through M M 0 1

theorem soergel_word (u) : l.Soergel (l.word u) := by simpa using Through.mk (l := l) u .one .one (add_zero 0)

variable {l}

theorem _root_.ArthurParameters.Satake.IsMap.whisker (h : IsMap M N d A) (l : Level C) (s) : IsMap (l.cons s M) (l.cons s N) d (whisker (flat s) A) :=
  ⟨h.1.whisker _, by
    simp only [cons, Matrix.mul_add, Matrix.add_mul, whisker_mul, h.2, add_left_inj]
    ext y x; by_cases e : y.1 = x.1 <;> simp [e, mul_comm]⟩

namespace Through

theorem congr (h : l.Through M N i A) (f : A = B) (e : i = d := by omega) : l.Through M N d B := f ▸ e ▸ h

theorem map (h : l.Through M N d A) : IsMap M N d A := by
  induction h with
  | mk _ p q e => exact p.mul q
  | add _ _ p q => exact p.add q

theorem zero : l.Through M N d 0 := (mk [] .zero .zero (add_zero d)).congr (by simp)

theorem left {B} (p : IsMap N P i B) (h : l.Through M N j A) (e : i + j = d := by omega) : l.Through M P d (B * A) := by
  induction h with
  | mk u a b _ => exact (mk u (p.mul a rfl) b rfl).congr (Matrix.mul_assoc ..)
  | add _ _ p q => exact (p.add q).congr (Matrix.mul_add ..).symm

theorem right {B} (h : l.Through N P i B) (p : IsMap M N j A) (e : i + j = d := by omega) : l.Through M P d (B * A) := by
  induction h with
  | mk u a b _ => exact (mk u a (b.mul p rfl) rfl).congr (Matrix.mul_assoc ..).symm
  | add _ _ p q => exact (p.add q).congr (Matrix.add_mul ..).symm

theorem smul (c : ℂ) (h : l.Through M N d A) : l.Through M N d (c • A) := (h.left (IsMap.one.smul c) rfl).congr (by simp)

theorem submatrix {e : I ≃ J} {e' : I' ≃ J'} {A} (h : l.Through N N' d A) (p : Iso M N e) (q : Iso M' N' e') : l.Through M M' d (A.submatrix e' e) := by
  induction h with
  | mk u a b e => exact mk u (a.submatrix (.refl _) q) (b.submatrix p (.refl _)) e
  | add _ _ p q => exact p.add q

theorem iso {e : I ≃ J} (h : l.Soergel N) (p : Iso M N e) : l.Soergel M := (h.submatrix p p).congr (by simp)

theorem via {B} (h : l.Soergel N) (p : IsMap N P i B) (q : IsMap M N j A) (e : i + j = d := by omega) : l.Through M P d (B * A) :=
  ((h.left p rfl).right q rfl).congr (by simp)

theorem whisker (h : l.Through M N d A) (s) : l.Through (l.cons s M) (l.cons s N) d (whisker (flat s) A) := by
  induction h with
  | mk u a b e => exact (((l.soergel_word _).iso (l.iso_cons s u)).via (a.whisker l s) (b.whisker l s) e).congr (whisker_mul ..)
  | add _ _ p q => exact (p.add q).congr (map_add ..).symm

theorem cons (h : l.Soergel M) (s) : l.Soergel (l.cons s M) := (h.whisker s).congr (by ext; simp [one_apply, Prod.ext_iff, ite_and])

theorem kron_one {A} (h : l.Through M M' d A) (w) : l.Through (M.tensor (l.word w)) (M'.tensor (l.word w)) d (A ⊗ₖ 1) := by
  induction h with
  | mk u a b e => exact (((l.soergel_word _).iso (l.iso_append u w)).via (a.kron_one _) (b.kron_one _) e).congr (by simp [← mul_kronecker_mul])
  | add _ _ p q => exact (p.add q).congr (add_kronecker ..).symm

theorem append (h : l.Soergel M) (w) : l.Soergel (M.tensor (l.word w)) := (h.kron_one w).congr (by simp)

end Through

variable (l M A) in
structure Split (A : Matrix I I (Frac ι)) where
  X : Type
  [fin : Fintype X]
  u : X → List C.Node
  deg : X → ℤ
  α (k) : Matrix I (Sub (u k)) (Frac ι)
  β (k) : Matrix (Sub (u k)) I (Frac ι)
  left (k) : IsMap (l.word (u k)) M (deg k) (α k)
  right (k) : IsMap M (l.word (u k)) (-deg k) (β k)
  sum : ∑ k, α k * β k = A

attribute [instance] Split.fin

theorem Through.split {A} (h : l.Through M M 0 A) : Nonempty (l.Split M A) := by
  induction h with
  | mk u a b e => exact ⟨Unit, fun _ => u, _, _, _, fun _ => a, fun _ => b.cast, by simp⟩
  | add _ _ p q =>
    obtain ⟨⟨p⟩, ⟨q⟩⟩ := And.intro p q
    exact ⟨p.X ⊕ q.X, Sum.elim p.u q.u, Sum.elim p.deg q.deg, Sum.rec p.α q.α, Sum.rec p.β q.β, Sum.rec p.left q.left, Sum.rec p.right q.right,
      (Fintype.sum_sum_type _).trans congr($p.sum + $q.sum)⟩

variable (l) in
structure Tr (q : ℕ) (W : Mod C K) where
  tr {I : Type} [Fintype I] [DecidableEq I] (M : Mod C I) (d : ℤ) : Matrix (I × K) I (Frac ι) →ₗ[ℂ] ℂ
  cyclic {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {M : Mod C I} {N : Mod C J} {i j d ψ φ} : l.Soergel M → l.Soergel N →
    IsMap M N i ψ → IsMap N (M.tensor W) j φ → i + j = d → tr N d (ψ ⊗ₖ (1 : Matrix K K (Frac ι)) * φ) = (q : ℂ) ^ i * tr M d (φ * ψ)

theorem exists_extend {q : ℕ} (ne : q ≠ 0) (W : Mod C K) (t : ∀ u : List C.Node, ℤ → Matrix (Sub u × K) (Sub u) (Frac ι) →ₗ[ℂ] ℂ)
    (cyc : ∀ {u u' i j d ψ φ}, IsMap (l.word u) (l.word u') i ψ → IsMap (l.word u') ((l.word u).tensor W) j φ → i + j = d →
      t u' d (ψ ⊗ₖ (1 : Matrix K K (Frac ι)) * φ) = (q : ℂ) ^ i * t u d (φ * ψ)) :
    ∃ T : l.Tr q W, ∀ u d φ, IsMap (l.word u) ((l.word u).tensor W) d φ → T.tr (l.word u) d φ = t u d φ := by
  have ne : (q : ℂ) ≠ 0 := by simpa
  let T {I : Type} [Fintype I] [DecidableEq I] {M : Mod C I} (S : l.Split M 1) (d) : Matrix (I × K) I (Frac ι) →ₗ[ℂ] ℂ :=
    ⟨⟨fun φ => ∑ k, (q : ℂ) ^ S.deg k * t _ d (S.β k ⊗ₖ (1 : Matrix K K (Frac ι)) * φ * S.α k), by simp [Matrix.mul_add, Matrix.add_mul, mul_add, Finset.sum_add_distrib]⟩,
      by simp [Finset.mul_sum, mul_left_comm]⟩
  have key {I : Type} [Fintype I] [DecidableEq I] {M : Mod C I} (S : l.Split M 1) {u i j d ψ φ} (p : IsMap M (l.word u) i ψ) (h : IsMap (l.word u) (M.tensor W) j φ)
      (e : i + j = d) : t u d (ψ ⊗ₖ (1 : Matrix K K (Frac ι)) * φ) = (q : ℂ) ^ i * T S d (φ * ψ) := by
    have : ψ ⊗ₖ (1 : Matrix K K (Frac ι)) = ∑ k, (ψ * S.α k) ⊗ₖ (1 : Matrix K K (Frac ι)) * S.β k ⊗ₖ (1 : Matrix K K (Frac ι)) := by
      simp only [← mul_kronecker_mul, Matrix.mul_assoc, mul_one]
      ext; simp only [Matrix.sum_apply, kroneckerMap_apply, ← Finset.sum_mul]; rw [← Matrix.sum_apply, ← Matrix.mul_sum, S.sum, Matrix.mul_one]
    rw [this, Matrix.sum_mul, map_sum]
    refine (Finset.sum_congr rfl fun k _ => ?_).trans (Finset.mul_sum ..).symm
    rw [Matrix.mul_assoc, cyc (p.mul (S.left k) rfl) (((S.right k).kron_one W).mul h rfl) (by omega), zpow_add₀ ne]
    simp only [Matrix.mul_assoc, mul_assoc]
  classical
  refine ⟨⟨fun M d => if h : l.Soergel M then T h.split.some d else 0, fun {_ _ _ _ _ _ M N i j d ψ φ} m n p h e => ?_⟩, fun u d φ h => ?_⟩
  · simp only [m, n, dite_true]
    generalize n.split.some = S
    rw [show φ * ψ = ∑ k, φ * S.α k * (S.β k * ψ) by simp only [Matrix.mul_assoc φ, ← Matrix.mul_assoc (S.α _), ← Matrix.mul_sum, ← Matrix.sum_mul, S.sum, Matrix.one_mul],
      map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Matrix.mul_assoc, ← mul_kronecker_mul, mul_one, Matrix.mul_assoc, key m.split.some ((S.right k).mul p rfl) (h.mul (S.left k) rfl) (by omega),
      ← mul_assoc, ← zpow_add₀ ne, add_neg_cancel_left]
  · simpa [l.soergel_word u] using (key (l.soergel_word u).split.some .one h (zero_add d)).symm

end Level
end ArthurParameters.Satake
