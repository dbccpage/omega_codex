import Gln.GaussianModel.ArthurParameters.Satake.WordLattice

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Satake
open Matrix Cartan
open scoped Kronecker
variable {ι I J K I' J' K' : Type} [Fintype ι] [DecidableEq ι] {C : Cartan ι} [Fintype I] [Fintype J] [Fintype K] [Fintype I'] [Fintype J'] [Fintype K']
  {M : Obj C I} {N : Obj C J} {P : Obj C K} {M' : Obj C I'} {N' : Obj C J'} {i j d : ℤ} {r : Frac ι}

def Keeps (M : Obj C I) (N : Obj C J) (A : Matrix J I (Frac ι)) : Prop := ∀ y x, A y x ≠ 0 → N.ep y = M.ep x

theorem Keeps.swap {A} (h : Keeps M N A) (f : C.AffWeyl → Frac ι) (y x) : A y x * f (N.ep y) = A y x * f (M.ep x) := by
  by_cases z : A y x = 0
  exacts [by simp [z], by rw [h y x z]]

theorem Keeps.mul {A B} (p : Keeps N P B) (q : Keeps M N A) : Keeps M P (B * A) := fun z x ne =>
  let ⟨y, _, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  (p z y (left_ne_zero_of_mul h)).trans (q y x (right_ne_zero_of_mul h))

namespace IsHom
variable {A B : Matrix J I (Frac ι)}

theorem keeps (h : IsHom M N d A) : Keeps M N A := h.ep

theorem mem (h : IsHom M N d A) {v} (m : v ∈ M.L i) (e : i + d = j := by omega) : A *ᵥ v ∈ N.L j := e ▸ h.maps m

theorem cast (h : IsHom M N i A) (e : i = d := by omega) : IsHom M N d A := e ▸ h

theorem congr (h : IsHom M N i A) (f : A = B) (e : i = d := by omega) : IsHom M N d B := f ▸ e ▸ h

theorem zero : IsHom M N d 0 := ⟨by simp, by simp⟩

theorem add (p : IsHom M N d A) (q : IsHom M N d B) : IsHom M N d (A + B) :=
  ⟨fun y x ne => (em (A y x = 0)).elim (fun z => q.ep y x (by simpa [z] using ne)) (p.ep y x), fun m => add_mulVec A B _ ▸ add_mem (p.maps m) (q.maps m)⟩

theorem smul (c : ℂ) (p : IsHom M N d A) : IsHom M N d (c • A) :=
  ⟨fun y x ne => p.ep y x (right_ne_zero_of_smul (a := c) ne), fun m => smul_mulVec c A _ ▸ Submodule.smul_mem _ c (p.maps m)⟩

theorem left (h : r ∈ forms ι i) (p : IsHom M N j A) (e : i + j = d := by omega) : IsHom M N d (r • A) :=
  ⟨fun y x ne => p.ep y x (right_ne_zero_of_mul ne), fun m => smul_mulVec r A _ ▸ N.left h (p.maps m)⟩

variable (M N d) in
def _root_.ArthurParameters.Satake.homs : Submodule ℂ (Matrix J I (Frac ι)) := ⟨⟨⟨{A | IsHom M N d A}, add⟩, zero⟩, fun c _ => smul c⟩

theorem sub (p : IsHom M N d A) (q : IsHom M N d B) : IsHom M N d (A - B) := (homs M N d).sub_mem p q

theorem neg (p : IsHom M N d A) : IsHom M N d (-A) := (homs M N d).neg_mem p

theorem sum {X : Type} {S : Finset X} {A : X → Matrix J I (Frac ι)} (h : ∀ x ∈ S, IsHom M N d (A x)) : IsHom M N d (∑ x ∈ S, A x) := (homs M N d).sum_mem h

theorem mul {B} (p : IsHom N P i B) (q : IsHom M N j A) (e : i + j = d := by omega) : IsHom M P d (B * A) :=
  ⟨p.keeps.mul q.keeps, fun m => mulVec_mulVec _ B A ▸ p.mem (q.maps m)⟩

variable [DecidableEq I]

theorem diagonal {f : I → Frac ι} (h : ∀ {i v}, v ∈ M.L i → (fun x => f x * v x) ∈ M.L (i + d)) : IsHom M M d (diagonal f) :=
  ⟨fun y x ne => by rw [of_not_not (mt (diagonal_apply_ne f) ne)], fun m => Obj.congr (h m) (by simp [mulVec_diagonal])⟩

theorem one : IsHom M M 0 1 := diagonal (by simp)

theorem right (h : r ∈ forms ι d) : IsHom M M d (.diagonal fun x => M.ep x • r) := diagonal fun m => M.right h m

theorem pow {A} (h : IsHom M M d A) : ∀ n : ℕ, IsHom M M (n * d) (A ^ n)
  | 0 => by simpa using one
  | n + 1 => (pow h n).mul h (by push_cast; ring)

end IsHom

namespace Obj
variable {v : I → Frac ι} {v' : J → Frac ι}

theorem pair_mem (p : v ∈ M.L i) (q : v' ∈ N.L j) (e : i + j = d := by omega) : M.pair v v' ∈ (M.tensor N).L d :=
  Submodule.subset_span ⟨i, j, e, v, p, v', q, rfl⟩

theorem of_pair {V : Type} [AddCommGroup V] [Module ℂ V] (f : _ →ₗ[ℂ] V) (S : Submodule ℂ V) {z} (m : z ∈ (M.tensor N).L d)
    (h : ∀ {i j v v'}, i + j = d → v ∈ M.L i → v' ∈ N.L j → f (M.pair v v') ∈ S) : f z ∈ S :=
  (show (M.tensor N).L d ≤ S.comap f from Submodule.span_le.2 fun _ ⟨_, _, e, _, p, _, q, k⟩ => k ▸ h e p q) m

@[simp] theorem kron_apply (A : Matrix I' I (Frac ι)) (B : Matrix J' J (Frac ι)) (y x) : M.kron A B y x = A y.1 x.1 * M.ep x.1 • B y.2 x.2 := rfl

theorem kron_pair {A} (h : Keeps M M' A) (B : Matrix J' J (Frac ι)) (v v') : M.kron A B *ᵥ M.pair v v' = M'.pair (A *ᵥ v) (B *ᵥ v') := by
  ext y
  simp only [mulVec, dotProduct, pair, Fintype.sum_prod_type, Finset.smul_sum, Finset.sum_mul_sum, kron_apply, smul_mul']
  congr! 2 with a _ b
  linear_combination -v a * h.swap (fun w => w • B y.2 b * w • v' b) y.1 a

theorem kron_mul {A} (h : Keeps M M' A) (A' : Matrix K I' (Frac ι)) (B : Matrix J' J (Frac ι)) (B' : Matrix K' J' (Frac ι)) :
    M'.kron A' B' * M.kron A B = M.kron (A' * A) (B' * B) := by
  ext y x
  simp only [mul_apply, Fintype.sum_prod_type, Finset.smul_sum, Finset.sum_mul_sum, kron_apply, smul_mul']
  congr! 2 with a _ b
  linear_combination A' y.1 a * M.ep x.1 • B b x.2 * h.swap (· • B' y.2 b) a x.1

@[simp] theorem _root_.ArthurParameters.Satake.smul_one_apply [DecidableEq J] (w : C.AffWeyl) (a b) : w • (1 : Matrix J J (Frac ι)) a b = (1 : Matrix J J _) a b := by
  simp [one_apply]

theorem kron_one [DecidableEq J] (A : Matrix I' I (Frac ι)) : M.kron A (1 : Matrix J J _) = A ⊗ₖ 1 := by ext; simp

end Obj

theorem IsHom.kron {A B} (p : IsHom M M' i A) (q : IsHom N N' j B) (e : i + j = d := by omega) : IsHom (M.tensor N) (M'.tensor N') d (M.kron A B) where
  ep y x ne := by simp [p.ep _ _ (left_ne_zero_of_mul ne), q.ep _ _ (right_ne_zero_of_smul (right_ne_zero_of_mul ne))]
  maps m := Obj.of_pair ((M.kron A B).mulVecLin.restrictScalars ℂ) _ m fun _ a b =>
    Obj.congr (Obj.pair_mem (p.maps a) (q.maps b) rfl) (congrFun (Obj.kron_pair p.keeps B _ _).symm)

theorem IsHom.kron_one [DecidableEq J] {A} (p : IsHom M M' d A) (N : Obj C J) : IsHom (M.tensor N) (M'.tensor N) d (A ⊗ₖ 1) :=
  M.kron_one (J := J) A ▸ p.kron .one

theorem Obj.mem_free_tensor [DecidableEq I] {deg : I → ℤ} {v} : v ∈ ((Obj.free 1 deg).tensor N).L d ↔ ∀ a, (fun x => v (a, x)) ∈ N.L (d - deg a) := by
  refine ⟨fun m a => of_pair (LinearMap.funLeft ℂ _ (Prod.mk a)) _ m fun _ p q => congr (N.left' (mem_free.1 p a) q) (by simp [pair]), fun h => ?_⟩
  refine congr (i := d) (sum_mem (t := .univ) fun a _ => pair_mem (v := Pi.single a 1) (i := deg a) (mem_free.2 fun b => ?_) (h a)) (by simp [pair, Pi.single_apply])
  by_cases e : b = a <;> simp [e, one_mem_forms]

structure Same (M : Obj C I) (N : Obj C J) (e : I ≃ J) : Prop where
  ep (x) : N.ep (e x) = M.ep x
  mem {d v} : v ∈ N.L d ↔ (fun x => v (e x)) ∈ M.L d

namespace Same
variable {e f : I ≃ J} {e' : I' ≃ J'}

theorem refl (M : Obj C I) : Same M M (.refl I) := ⟨fun _ => rfl, .rfl⟩

theorem map (M : Obj C I) (e : I ≃ J) : Same M (M.map e) e := ⟨by simp, .rfl⟩

theorem symm (h : Same M N e) : Same N M e.symm := ⟨fun x => by simp [← h.ep], by simp [h.mem]⟩

theorem trans {f} (p : Same M N e) (q : Same N P f) : Same M P (e.trans f) := ⟨fun x => (q.ep _).trans (p.ep x), q.mem.trans p.mem⟩

theorem congr (h : Same M N e) (k : ∀ x, e x = f x) : Same M N f := Equiv.ext k ▸ h

theorem mem_tensor (p : Same M N e) (q : Same M' N' e') {v} (m : v ∈ (N.tensor N').L d) : (fun x => v (e x.1, e' x.2)) ∈ (M.tensor M').L d :=
  Obj.of_pair (LinearMap.funLeft ℂ _ (Prod.map e e')) _ m fun k a b => Obj.congr (Obj.pair_mem (p.mem.1 a) (q.mem.1 b) k) (by simp [Obj.pair, p.ep])

theorem tensor (p : Same M N e) (q : Same M' N' e') : Same (M.tensor M') (N.tensor N') (e.prodCongr e') :=
  ⟨by simp [p.ep, q.ep], p.mem_tensor q, fun m => by simpa using p.symm.mem_tensor q.symm m⟩

theorem unit [Unique I] (N : Obj C J) : Same ((Obj.free (I := I) 1 0).tensor N) N (.uniqueProd J I) := by
  classical exact ⟨by simp, by simp [Obj.mem_free_tensor]⟩

theorem assoc (M : Obj C I) (N : Obj C J) (P : Obj C K) : Same ((M.tensor N).tensor P) (M.tensor (N.tensor P)) (.prodAssoc ..) := by
  refine ⟨by simp [mul_assoc], fun m => ?_, fun m => ?_⟩
  · refine Obj.of_pair (LinearMap.funLeft ℂ _ (Equiv.prodAssoc I J K)) _ m fun {_ _ v _} _ a m => ?_
    exact Obj.of_pair (V := (I × J) × K → _) ⟨⟨fun z x => v x.1.1 * M.ep x.1.1 • z (x.1.2, x.2), by simp [funext_iff, mul_add]⟩, by simp [funext_iff]⟩ _ m
      fun _ b c => Obj.congr (Obj.pair_mem (Obj.pair_mem a b rfl) c rfl) (by simp [Obj.pair, mul_smul, mul_assoc])
  · refine Obj.of_pair (LinearMap.funLeft ℂ _ (Equiv.prodAssoc I J K).symm) _ m fun {_ _ _ v} _ m c => ?_
    exact Obj.of_pair (V := I × J × K → _) ⟨⟨fun z x => z (x.1, x.2.1) * (M.ep x.1 * N.ep x.2.1) • v x.2.2, by simp [funext_iff, add_mul]⟩, by simp [funext_iff]⟩ _ m
      fun _ a b => Obj.congr (Obj.pair_mem a (Obj.pair_mem b c rfl) rfl) fun x => by dsimp [Obj.pair]; rw [smul_mul', mul_smul, mul_assoc]

end Same

theorem IsHom.submatrix {e : I ≃ J} {e' : I' ≃ J'} {A} (h : IsHom N N' d A) (p : Same M N e) (q : Same M' N' e') : IsHom M M' d (A.submatrix e' e) where
  ep y x ne := by rw [← p.ep, ← q.ep, h.ep _ _ ne]
  maps m := by rw [submatrix_mulVec_equiv]; exact q.mem.1 (h.maps (p.symm.mem.1 m))

namespace Obj
variable (a : C.AffRoot) {v : I → Frac ι}

@[simps] def up : (I → Frac ι) →ₗ[ℂ] Bool × I → Frac ι := ⟨⟨fun v x => step a x.1 • v x.2, by simp [funext_iff]⟩, by simp [funext_iff]⟩

theorem up_mem (h : v ∈ M.L d) : up a v ∈ (M.cons a).L d := (mem_cons M).2 ⟨congr h (by simp), congr (i := d - 1) (zero_mem _) (by simp)⟩

variable {a} in
theorem exists_up {z} (h : z ∈ (M.cons a).L d) : ∃ v ∈ M.L d, ∃ v' ∈ M.L (d - 1), z = up a v + root a • up a v' := by
  obtain ⟨p, q⟩ := (mem_cons M).1 h
  have q := Submodule.smul_mem _ (2⁻¹ : ℂ) q
  refine ⟨_, sub_mem p (M.left (root_mem a) q), _, q, funext fun ⟨b, x⟩ => ?_⟩
  have := root_ne_zero a
  cases b <;> simp [smul_sub]
  simp only [Algebra.smul_def, map_inv₀, map_ofNat]; field_simp; ring

end Obj

theorem Same.cons {e : I ≃ J} (h : Same M N e) (a) : Same (M.cons a) (N.cons a) ((Equiv.refl _).prodCongr e) :=
  ⟨by simp [h.ep], and_congr h.mem h.mem⟩

open Obj in
theorem Same.cons_tensor (M : Obj C I) (N : Obj C J) (a) : Same ((M.cons a).tensor N) ((M.tensor N).cons a) (.prodAssoc ..) := by
  refine ⟨by simp [mul_assoc], fun m => ?_, fun m => ?_⟩
  · have key {d z} (m : z ∈ (M.tensor N).L d) := of_pair (LinearMap.funLeft ℂ _ (Equiv.prodAssoc Bool I J) ∘ₗ up a) (((M.cons a).tensor N).L d) m
      fun k p q => Obj.congr (pair_mem (up_mem a p) q k) (by simp [pair, mul_smul])
    obtain ⟨v, p, v', q, rfl⟩ := exists_up m
    exact add_mem (key p) (Obj.left _ (root_mem a) (key q))
  · refine of_pair (LinearMap.funLeft ℂ _ (Equiv.prodAssoc Bool I J).symm) _ m fun k m c => ?_
    obtain ⟨v, p, v', q, rfl⟩ := exists_up m
    exact Obj.congr (add_mem (up_mem a (pair_mem p c k)) (Obj.left _ (root_mem a) (up_mem a (pair_mem q c rfl)))) fun x => by simp [pair, mul_smul]; ring

theorem Same.word (a : C.Node → C.AffRoot) (s w) : Same ((wordOf a w).cons (a s)) (wordOf a (s :: w)) Sub.cons := .map ..

theorem Same.append (a : C.Node → C.AffRoot) : ∀ u w, Same ((wordOf a u).tensor (wordOf a w)) (wordOf a (u ++ w)) Sub.append
  | [], w => (Same.unit _).congr fun x => Sub.ext (show _ = x.1.1 ++ _ by rw [List.eq_nil_of_length_eq_zero x.1.2]; rfl)
  | s :: u, w => (((word a s u).symm.tensor (.refl _)).trans ((cons_tensor ..).trans (((append a u w).cons _).trans (word ..)))).congr fun ⟨x, y⟩ => by
    obtain ⟨x, rfl⟩ := Sub.cons.surjective x; rfl

@[simps] def whisker (a : C.AffRoot) : Matrix J I (Frac ι) →ₗ[ℂ] Matrix (Bool × J) (Bool × I) (Frac ι) where
  toFun A := of fun y x => if y.1 = x.1 then step a x.1 • A y.2 x.2 else 0
  map_add' _ _ := by ext; simp [ite_add_ite]
  map_smul' _ _ := by ext; simp

theorem whisker_mulVec (a : C.AffRoot) (A : Matrix J I (Frac ι)) (v y) : (whisker a A *ᵥ v) y = ∑ x, step a y.1 • A y.2 x * v (y.1, x) := by
  obtain ⟨_ | _, y⟩ := y <;> simp [mulVec, dotProduct, Fintype.sum_prod_type]

theorem whisker_up (a : C.AffRoot) (A : Matrix J I (Frac ι)) (v) : whisker a A *ᵥ Obj.up a v = Obj.up a (A *ᵥ v) := by
  ext y; rw [whisker_mulVec]; simp [mulVec, dotProduct, Finset.smul_sum]

theorem whisker_mul (a : C.AffRoot) (B : Matrix K J (Frac ι)) (A : Matrix J I (Frac ι)) : whisker a B * whisker a A = whisker a (B * A) := by
  ext ⟨_ | _, y⟩ ⟨_ | _, x⟩ <;> simp [mul_apply, Fintype.sum_prod_type, Finset.smul_sum]

theorem IsHom.of_up {a A} (k : Keeps (M.cons a) N A) (h : ∀ {i v}, v ∈ M.L i → A *ᵥ Obj.up a v ∈ N.L (i + d)) : IsHom (M.cons a) N d A :=
  ⟨k, fun m => by obtain ⟨v, p, v', q, rfl⟩ := Obj.exists_up m; rw [mulVec_add, mulVec_smul]; exact add_mem (h p) (N.left (root_mem a) (h q))⟩

theorem IsHom.whisker {A} (h : IsHom M N d A) (a) : IsHom (M.cons a) (N.cons a) d (whisker a A) :=
  .of_up (fun y x ne => by simp at ne; simp [ne.1, h.ep _ _ (right_ne_zero_of_smul ne.2)]) fun m => whisker_up a A _ ▸ Obj.up_mem a (h.maps m)

def adjoint (a : C.AffRoot) : Matrix J (Bool × I) (Frac ι) ≃ₗ[ℂ] Matrix (Bool × J) I (Frac ι) where
  toFun A := of fun y x => root a * step a y.1 • A y.2 (y.1, x)
  invFun A := of fun y x => step a x.1 • (A (x.1, y) x.2 / root a)
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp
  left_inv A := by ext y ⟨_ | _, x⟩ <;> simp
  right_inv A := by ext ⟨_ | _, y⟩ x <;> simp [mul_div_cancel₀]

@[simp] theorem adjoint_apply (a : C.AffRoot) (A : Matrix J (Bool × I) (Frac ι)) (y x) : adjoint a A y x = root a * step a y.1 • A y.2 (y.1, x) := rfl

theorem adjoint_mul (a : C.AffRoot) (B : Matrix K J (Frac ι)) (A : Matrix J (Bool × I) (Frac ι)) : adjoint a (B * A) = whisker a B * adjoint a A := by
  ext ⟨_ | _, y⟩ x <;> simp [mul_apply, Fintype.sum_prod_type, Finset.smul_sum, Finset.mul_sum, mul_left_comm]

@[simp] theorem step_mul_step (a : C.AffRoot) (b w) : step a b * (step a b * w) = w := by cases b <;> simp [← mul_assoc]

open Obj in
theorem isHom_adjoint {a A} : IsHom M (N.cons a) (d + 1) (adjoint a A) ↔ IsHom (M.cons a) N d A := by
  have e (v b y) : (adjoint a A *ᵥ v) (b, y) = root a * step a b • ∑ x, A y (b, x) * step a b • v x := by
    cases b <;> simp [mulVec, dotProduct, Finset.smul_sum, Finset.mul_sum, mul_assoc]
  have f (v) : diff a (adjoint a A *ᵥ v) = A *ᵥ up a v := by
    ext y; simp only [diff_apply, e]; simp [mulVec, dotProduct, Fintype.sum_prod_type, ← mul_add, add_comm]
  refine ⟨fun h => .of_up (fun y x ne => ?_) fun m => Obj.congr ((mem_cons N).1 (h.maps m)).2 (congrFun (f _)), fun h => ⟨fun y x ne => ?_, fun {i v} m => ?_⟩⟩
  · simp [← h.ep (x.1, y) x.2 (by simpa [smul_eq_zero_iff_eq] using ne)]
  · simp [h.ep _ _ (right_ne_zero_of_smul (right_ne_zero_of_mul ne))]
  · have : (fun x : Bool × I => bif x.1 then 0 else root a * v x.2) ∈ (M.cons a).L (i + 1) := (mem_cons M).2 ⟨M.left (root_mem a) m, Obj.congr m (by simp)⟩
    refine (mem_cons N).2 ⟨Obj.congr (h.maps this) fun y => ?_, f v ▸ h.mem (up_mem a m)⟩
    rw [e]; simp [mulVec, dotProduct, Fintype.sum_prod_type, Finset.mul_sum, mul_left_comm]

end ArthurParameters.Satake
