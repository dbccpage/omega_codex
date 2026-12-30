import Gln.GaussianModel.ArthurParameters.Satake.SoergelModules

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Satake
open Matrix Cartan
open scoped Kronecker
variable {ι I J K : Type} [Fintype ι] [DecidableEq ι] {C : Cartan ι} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] {i j d : ℤ} {r : Frac ι}
  {M : Mod C I} {l : Level C} {α : C.Root} {n φ : Matrix I I (Frac ι)} {deg : J → ℤ} {e : Matrix J J (Frac ι)}

instance : DecidableEq C.Weyl := Classical.decEq _

@[simp] theorem wt_ne_zero (α : C.Root) : wt α.wt ≠ 0 := root_zero α ▸ root_ne_zero _

@[simp] theorem fin_wt (w : C.Weyl) (μ) : fin w • wt μ = wt (w.wt μ) := by simp [smul_wt]

@[simp] theorem refl_wt_self (α : C.Root) : α.refl.wt α.wt = -α.wt := by simp [← Root.smul_wt]

@[simp] theorem fin_refl_refl {X : Type} [MulAction C.AffWeyl X] (α : C.Root) (x : X) : fin α.refl • fin α.refl • x = x := by simp [← mul_smul, ← map_mul]

theorem diff_mem (α : C.Root) (h : r ∈ forms ι d) : (r - fin α.refl • r) / wt α.wt ∈ forms ι (d - 1) := by simpa using diff_mem_forms ⟨α, 0⟩ h

@[simp] theorem act_mul (w : C.AffWeyl) (A : Matrix K J (Frac ι)) {X} (B : Matrix J X (Frac ι)) : w • (A * B) = w • A * w • B := by
  ext; simp [mul_apply, Finset.smul_sum]

@[simp] theorem act_mulVec (w : C.AffWeyl) (A : Matrix K J (Frac ι)) (v) : w • (A *ᵥ v) = (w • A) *ᵥ (w • v) := by ext; simp [mulVec, dotProduct, Finset.smul_sum]

@[simp] theorem act_one (w : C.AffWeyl) : w • (1 : Matrix J J (Frac ι)) = 1 := by ext; simp

@[simp] theorem act_smul (w : C.AffWeyl) (r : Frac ι) {X} (A : Matrix K X (Frac ι)) : w • r • A = (w • r) • w • A := by ext; simp

theorem Level.exists_ratio (l : Level C) (α : C.Root) : ∃ c : ℂ, c ≠ 0 ∧ l.κ α.co = c • wt α.wt := by
  obtain ⟨c, e⟩ := forms_zero (diff_mem α (l.mem α.co))
  rw [l.smul, ← Root.smul_co, div_eq_iff (by simp)] at e
  simp at e
  have : l.κ α.co = (c / 2) • wt α.wt := by linear_combination (norm := module) (2⁻¹ : ℂ) • e
  exact ⟨_, fun z => α.co_ne_zero (l.inj (by simp [this, z])), this⟩

@[simps toObj op] def Mod.central (C : Cartan ι) (deg : J → ℤ) (e : Matrix J J (Frac ι)) : Mod C J := ⟨.free 1 deg, e, fun _ _ _ => rfl⟩

theorem isHom_of_free {N : Obj C I} {A} (h : ∀ i, N.ep i = 1) : IsHom (.free 1 deg) N d A ↔ ∀ x, (A · x) ∈ N.L (deg x + d) :=
  ⟨fun p x => Obj.congr (p.maps (i := deg x) (v := Pi.single x 1) (Obj.mem_free.2 fun y => by by_cases e : y = x <;> simp [e, one_mem_forms])) (by simp),
    fun p => ⟨fun y _ _ => h y, fun {i _} m => Obj.congr (i := i + d) (sum_mem (t := .univ) fun x _ => N.left (Obj.mem_free.1 m x) (p x)) (by simp [mulVec, dotProduct, mul_comm])⟩⟩

theorem isHom_free {deg' : I → ℤ} {A} : IsHom (C := C) (.free 1 deg) (.free 1 deg') d A ↔ ∀ y x, A y x ∈ forms ι (deg x + d - deg' y) := by
  rw [isHom_of_free fun _ => rfl, forall_comm]; simp only [Obj.mem_free]

@[simp] theorem free_kron {X Y} (A : Matrix K J (Frac ι)) (B : Matrix X Y (Frac ι)) : (Obj.free (C := C) 1 deg).kron A B = A ⊗ₖ B := by ext; simp [Obj.kron]

theorem Obj.mem_tensor_free {M : Obj C I} {v} : v ∈ (M.tensor (.free 1 deg)).L d ↔ ∀ a, (fun x => v (x, a)) ∈ M.L (d - deg a) := by
  refine ⟨fun m a => of_pair (LinearMap.funLeft ℂ _ (·, a)) _ m fun _ p q => congr (M.right' (mem_free.1 q a) p) (by simp [pair, mul_comm]), fun h => ?_⟩
  refine congr (i := d) (sum_mem (t := .univ) fun a _ => pair_mem (v' := Pi.single a 1) (j := deg a) (h a) (mem_free.2 fun b => ?_)) (by simp [pair, Pi.single_apply])
  by_cases e : b = a <;> simp [e, one_mem_forms]

structure IsTurn (M : Mod C I) (α : C.Root) (n : Matrix I I (Frac ι)) : Prop where
  invol : n * fin α.refl • n = 1
  comm : M.op * n = n * fin α.refl • M.op
  diff {d v} : v ∈ M.L d → (wt α.wt)⁻¹ • (v - n *ᵥ (fin α.refl • v)) ∈ M.L (d - 1)

structure IsRefl (M : Mod C I) (α : C.Root) (n : Matrix I I (Frac ι)) : Prop extends IsTurn M α n where
  ep (y x) : n y x ≠ 0 → M.ep y = fin α.refl * M.ep x

def demazure (α : C.Root) (n φ : Matrix I I (Frac ι)) := (wt α.wt)⁻¹ • (φ - n * fin α.refl • φ * fin α.refl • n)

def blocks (A : J → K → Matrix I I (Frac ι)) : Matrix (J × I) (K × I) (Frac ι) := .of fun y x => A y.1 x.1 y.2 x.2

theorem blocks_mul {X} (A : K → J → Matrix I I (Frac ι)) (B : J → X → _) : blocks A * blocks B = blocks fun a c => ∑ b, A a b * B b c := by
  ext; simp [blocks, mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]

theorem blocks_mulVec (A : K → J → Matrix I I (Frac ι)) (v y) : (blocks A *ᵥ v) y = ∑ b, (A y.1 b *ᵥ fun x => v (b, x)) y.2 := Fintype.sum_prod_type _

theorem exists_dots (l : Level C) (M : Mod C I) (s : C.Node) :
    ∃ A B, IsMap (l.cons s M) M 0 A ∧ IsMap M (l.cons s M) 1 B ∧ ∀ φ : Matrix I I _, A * whisker (flat s) φ * B = wt s.aff.root.wt • φ := by
  refine ⟨.of fun y x => if x = (false, y) then 1 else 0, .of fun y x => if y = (false, x) then wt s.aff.root.wt else 0,
    ⟨⟨by simp +contextual, fun m => Obj.congr ((Obj.mem_cons _).1 m).1 (by simp [mulVec, dotProduct])⟩, ?_⟩,
    ⟨⟨by simp +contextual, fun m => (Obj.mem_cons _).2 ⟨Obj.congr (M.left' (wt_mem s.aff.root.wt) m) (by simp [mulVec, dotProduct]),
      Obj.congr m (by simp [mulVec, dotProduct, flat])⟩⟩, ?_⟩, fun φ => by ext; simp [mul_apply, Fintype.sum_prod_type, mul_comm]⟩
  · ext y ⟨_ | _, x⟩ <;> simp [mul_apply, Level.cons, diagonal_apply]
  · ext ⟨_ | _, y⟩ x <;> simp [mul_apply, Level.cons, diagonal_apply, mul_comm]

namespace IsRefl

theorem _root_.ArthurParameters.Satake.IsTurn.mem (h : IsTurn M α n) {v} (m : v ∈ M.L d) : n *ᵥ (fin α.refl • v) ∈ M.L d := by simpa using sub_mem m (M.left (wt_mem α.wt) (h.diff m))

theorem exists_split {s : C.Node} (h : IsRefl M s.aff.root n) (l : Level C) :
    let P := (Mod.central C (fun b : Bool => b.toNat) (.of fun y x => bif y then l.κ s.refl.shift * bif x then 1 else (wt s.aff.root.wt)⁻¹ else 0)).tensor M
    ∃ A B, IsMap (l.cons s M) P 0 A ∧ IsMap P (l.cons s M) 0 B ∧ A * B = 1 ∧ ∀ φ : Matrix I I _, A * whisker (flat s) φ * B =
      blocks fun y x => bif y then bif x then n * fin s.aff.root.refl • φ * fin s.aff.root.refl • n else -demazure s.aff.root n φ else bif x then 0 else φ := by
  intro P
  have a0 := wt_ne_zero s.aff.root
  have wh (φ : Matrix I I _) : whisker (flat s) φ = blocks fun y x => if y = x then step (flat s) x • φ else 0 := by ext y x; by_cases e : y.1 = x.1 <;> simp [blocks, e]
  let A := blocks fun y x => bif y then (wt s.aff.root.wt)⁻¹ • bif x then n else -1 else bif x then 0 else 1
  let B := blocks fun y x => bif y then (bif x then wt s.aff.root.wt else 1) • fin s.aff.root.refl • n else bif x then 0 else 1
  have one : A * B = 1 := by rw [blocks_mul]; ext ⟨_ | _, y⟩ ⟨_ | _, x⟩ <;> simp [blocks, h.invol, one_apply]
  have comm : P.op * A = A * (l.cons s M).op := by
    rw [show P.op = blocks fun y x => (bif y then l.κ s.refl.shift * bif x then 1 else (wt s.aff.root.wt)⁻¹ else 0) • 1 + if y = x then M.op else 0 by
        ext ⟨_ | _, y⟩ ⟨_ | _, x⟩ <;> simp [P, Mod.tensor_op, blocks],
      show (l.cons s M).op = blocks fun y x => if y = x then l.κ (step s.aff x).shift • 1 + step (flat s) x • M.op else 0 by
        ext ⟨_ | _, y⟩ ⟨_ | _, x⟩ <;> simp [Level.cons, blocks, diagonal_apply, one_apply], blocks_mul, blocks_mul]
    congr 1; funext y x; cases y <;> cases x <;> simp [Matrix.add_mul, Matrix.mul_add, h.comm, flat, -AffRoot.refl_shift] <;> module
  refine ⟨A, B, ⟨⟨?_, fun {i v} m => Obj.mem_free_tensor.2 ?_⟩, comm⟩, ⟨⟨?_, fun {i v} m => (Obj.mem_cons _).2 ?_⟩, ?_⟩, one, fun φ => ?_⟩
  · rintro ⟨_ | _, y⟩ ⟨_ | _, x⟩ <;> simp +contextual [A, P, blocks, one_apply, flat, h.ep y x]
  · obtain ⟨p, q⟩ := (Obj.mem_cons _).1 m
    rintro (_ | _)
    · exact Obj.congr p (by simp [A, blocks_mulVec]) (by simp)
    refine Obj.congr (neg_mem (add_mem q (h.diff (sub_mem p (M.left (wt_mem s.aff.root.wt) q))))) (fun x => ?_) (by simp)
    rw [show (fun x => v (false, x)) - wt s.aff.root.wt • Obj.diff (flat s) v = fin s.aff.root.refl • fun x => v (true, x) by ext; simp [flat, mul_div_cancel₀]]
    simp [A, blocks_mulVec, flat, neg_mulVec, smul_mulVec (wt _)⁻¹]; ring
  · rintro ⟨_ | _, y⟩ ⟨_ | _, x⟩ <;> simp +contextual [B, P, blocks, one_apply, flat, h.ep y x, smul_eq_zero_iff_eq, ← mul_assoc, ← map_mul]
  · have p : (fun x => v (false, x)) ∈ M.L i := by simpa using Obj.mem_free_tensor.1 m false
    refine ⟨Obj.congr p (by simp [B, blocks_mulVec]), Obj.congr (add_mem (h.diff p) (h.mem (Obj.mem_free_tensor.1 m true))) fun x => ?_⟩
    have (z : I → Frac ι) := congrFun (act_mulVec (fin s.aff.root.refl) (fin s.aff.root.refl • n) z) x
    simp only [Pi.smul_apply] at this
    simp [B, blocks_mulVec, flat, smul_mulVec (wt _), this]; field_simp; ring
  · simpa [← Matrix.mul_assoc, mul_eq_one_comm.1 one, Matrix.mul_assoc _ A B, one] using congr(B * $comm * B).symm
  · rw [wh, blocks_mul, blocks_mul]; congr 1; funext y x; cases y <;> cases x <;> simp [demazure, flat]; module

theorem exists_demazure {i} (h : IsRefl M (C.simple i) n) (l : Level C) : ∃ A B, IsMap (l.cons (.inl i) M) M (-1) A ∧ IsMap M (l.cons (.inl i) M) 0 B ∧
    ∀ φ : Matrix I I _, A * whisker (flat (.inl i : C.Node)) φ * B = demazure (C.simple i) n φ := by
  obtain ⟨A, B, p, q, -, e⟩ := exists_split (s := .inl i) h l
  refine ⟨_, _, .mul (i := -1) (B := .of fun y x => if x = (true, y) then -1 else 0) ⟨⟨by simp +contextual, fun m => ?_⟩, ?_⟩ p,
    q.mul (j := 0) (A := .of fun y x => if y = (false, x) then 1 else 0) ⟨⟨by simp +contextual, fun m => Obj.mem_free_tensor.2 ?_⟩, ?_⟩, fun φ => ?_⟩
  · exact Obj.congr (neg_mem (Obj.mem_free_tensor.1 m true)) (by simp [mulVec, dotProduct]) rfl
  · ext y ⟨_ | _, x⟩ <;> simp [mul_apply, Mod.tensor_op, Node.aff]
  · simpa [mulVec, dotProduct] using ⟨m, zero_mem _⟩
  · ext ⟨_ | _, y⟩ x <;> simp [mul_apply, Mod.tensor_op, Node.aff]
  · rw [Matrix.mul_assoc _ A, Matrix.mul_assoc, ← Matrix.mul_assoc _ B]
    have := e φ; generalize A * _ * B = X at this
    ext; simp [mul_apply, this, Node.aff, blocks]

theorem through {i} (h : IsRefl M (C.simple i) n) (p : l.Through M M d φ) : l.Through M M (d - 1) (demazure (C.simple i) n φ) :=
  let ⟨_, _, a, b, e⟩ := h.exists_demazure l
  (((p.whisker _).left a rfl).right b rfl).congr (e φ)

theorem tensor {n'} (p : IsTurn (.central C deg e) α n') (q : IsRefl M α n) : IsRefl ((Mod.central C deg e).tensor M) α (n' ⊗ₖ n) := by
  have act (A : Matrix J J (Frac ι)) (B : Matrix I I (Frac ι)) : fin α.refl • A ⊗ₖ B = (fin α.refl • A) ⊗ₖ (fin α.refl • B) := by ext; simp
  have k : e * n' = _ := p.comm
  refine ⟨⟨by simp [act, ← mul_kronecker_mul, p.invol, q.invol],
    by simp [Mod.tensor_op, act, mul_add, add_mul, ← mul_kronecker_mul, k, q.comm], fun {d v} m => ?_⟩, fun y x ne => by simpa using q.ep _ _ (right_ne_zero_of_mul ne)⟩
  refine Obj.of_pair ((wt α.wt)⁻¹ • (.id - (n' ⊗ₖ n).mulVecLin.restrictScalars ℂ ∘ₗ DistribSMul.toLinearMap ℂ _ (fin α.refl))) _ m fun {_ _ v z} _ a b => ?_
  refine Obj.congr (i := d - 1) (add_mem (Obj.pair_mem (p.diff a) b) (Obj.pair_mem (p.mem a) (q.diff b))) fun x => ?_
  have := congrFun (Obj.kron_pair (C := C) (M := .free 1 deg) (M' := .free 1 deg) (A := n') (fun _ _ _ => rfl) n (fin α.refl • v) (fin α.refl • z)) x
  rw [free_kron, show Obj.pair _ (_ • v) (_ • z) = fin α.refl • (Obj.free (C := C) 1 deg).pair v z by ext; simp [Obj.pair]] at this
  simp [this]; simp [Obj.pair]; ring

end IsRefl

variable (C) in
def classes (d : ℤ) : Submodule ℂ (C.Weyl → Frac ι) where
  carrier := {v | (∀ w, v w ∈ forms ι d) ∧ ∀ (α : C.Root) w, (v w - v (α.refl * w)) / wt α.wt ∈ forms ι (d - 1)}
  zero_mem' := by simp
  add_mem' p q := ⟨fun w => add_mem (p.1 w) (q.1 w), fun α w => by convert add_mem (p.2 α w) (q.2 α w) using 1; dsimp; ring⟩
  smul_mem' c _ p := ⟨fun w => Submodule.smul_mem _ c (p.1 w), fun α w => by simpa [← smul_sub, smul_div_assoc] using Submodule.smul_mem _ c (p.2 α w)⟩

variable {v z : C.Weyl → Frac ι}

theorem mul_mem_classes (p : v ∈ classes C i) (q : z ∈ classes C j) (e : i + j = d := by omega) : (fun w => v w * z w) ∈ classes C d :=
  ⟨fun w => mul_mem_forms (p.1 w) (q.1 w), fun α w => by
    convert add_mem (mul_mem_forms (d := d - 1) (p.2 α w) (q.1 w)) (mul_mem_forms (p.1 (α.refl * w)) (q.2 α w)) using 1; ring⟩

theorem const_mem_classes (h : r ∈ forms ι d) : (fun _ => r) ∈ classes C d := ⟨fun _ => h, by simp⟩

theorem inv_mem_classes (p : v ∈ classes C d) : (fun w => fin w • v w⁻¹) ∈ classes C d := ⟨fun w => smul_mem_forms _ (p.1 _), fun α w => by
  convert add_mem (smul_mem_forms (fin w) (p.2 (w⁻¹ • α) w⁻¹)) (diff_mem α (smul_mem_forms (fin w) (p.1 (w⁻¹ * α.refl)))) using 1
  simp [Root.refl_smul, mul_smul, smul_sub]; ring⟩

variable (C) in
@[simps ep op] def flag : Mod C C.Weyl := ⟨⟨fin, classes C, fun p q => mul_mem_classes (const_mem_classes p) q,
  fun p q => mul_mem_classes (inv_mem_classes (const_mem_classes p)) q⟩, 0, by simp [Keeps]⟩

theorem classes_zero (p : v ∈ classes C 0) : ∃ c : ℂ, ∀ w, v w = c • 1 := (forms_zero (p.1 1)).imp fun c e w => by
  induction w using Weyl.induction with
  | one => exact e
  | step i w ih => rw [← ih, eq_comm]; simpa [sub_eq_zero, -simple_wt] using forms_neg (p.2 (C.simple i) w)

theorem diff_mem_classes (α : C.Root) (p : v ∈ classes C d) : (fun w => (v w - fin α.refl • v (α.refl * w)) / wt α.wt) ∈ classes C (d - 1) := by
  have m (w) : (v w - fin α.refl • v (α.refl * w)) / wt α.wt ∈ forms ι (d - 1) := by convert add_mem (p.2 α w) (diff_mem α (p.1 (α.refl * w))) using 1; ring
  refine ⟨m, fun β w => ?_⟩
  have := wt_ne_zero α; have := wt_ne_zero β
  by_cases e : α = β ∨ α = -β
  · convert diff_mem β (m w) using 3; obtain rfl | rfl := e <;> simp [← mul_assoc, smul_sub] <;> ring
  have k := Set.mem_of_eq_of_mem (mul_div_cancel₀ _ this) (sub_mem (m w) (m (β.refl * w)))
  refine mem_forms_of_mul (mem_of_coprime (a := ⟨β, 0⟩) (wt_mem α.wt) (fun z h => e ?_) (by rw [root_zero]; exact mem_polys k) ?_) (wt_mem _) this k
  · exact (root_eq_smul ((root_zero α).trans h)).imp (congrArg AffRoot.root) (congrArg AffRoot.root)
  convert mem_polys (sub_mem (p.2 β w) (smul_mem_forms (fin α.refl) (p.2 (α.refl • β) (α.refl * w)))) using 1
  simp [Root.refl_smul, mul_assoc, ← mul_assoc α.refl α.refl, smul_sub, ← Weyl.mul_wt]; field_simp; ring

theorem isRefl_flag (α : C.Root) : IsRefl (flag C) α (.of fun y x => if α.refl * y = x then 1 else 0) where
  ep y x ne := by simp [← (ite_ne_right_iff.1 ne).1, ← map_mul, ← mul_assoc]
  invol := by ext; simp [mul_apply, ← mul_assoc, one_apply, -mul_ite]
  comm := by simp
  diff m := Obj.congr (M := (flag C).toObj) (diff_mem_classes α m) (by simp [mulVec, dotProduct, div_eq_inv_mul])

theorem prod_mem_forms (S : Finset C.Root) : ∏ α ∈ S, wt α.wt ∈ forms ι S.card := by
  simpa using SetLike.prod_mem_graded (forms ι) (fun _ => 1) (fun α : C.Root => wt α.wt) (F := S) fun α _ => wt_mem _

theorem Δ_ne_zero : Δ C ≠ 0 := by simp [Δ, Finset.prod_eq_zero_iff]

theorem Δ_div_mem (α : C.Root) : Δ C / wt α.wt ∈ forms ι ((positive C).card - 1) := by
  wlog h : α ∈ positive C
  · simpa [div_neg] using this (-α) (by simpa [positive] using h)
  simpa [Δ, ← Finset.mul_prod_erase _ _ h, ← Finset.card_erase_add_one h, -Finset.card_erase_of_mem] using prod_mem_forms ((positive C).erase α)

theorem soergel_flag (l : Level C) : l.Soergel (flag C) := by
  have key (k : ℕ) (le : k ≤ (positive C).card) : ∃ v w, l.Through (flag C) (flag C) ((positive C).card - k) (diagonal v) ∧ v w ≠ 0 ∧
      (fin w)⁻¹.length = k ∧ ∀ y, k < (fin y)⁻¹.length → v y = 0 := by
    induction k with
    | zero =>
      have m : (Pi.single 1 (Δ C) : C.Weyl → Frac ι) ∈ classes C (positive C).card := ⟨fun w => by rw [Pi.single_apply]; split_ifs; exacts [prod_mem_forms _, zero_mem _],
        fun α w => by simp only [Pi.single_apply]; split_ifs <;> simp [neg_div, Δ_div_mem]⟩
      refine ⟨Pi.single 1 (Δ C), 1, (Level.Through.mk [] (α := .of fun w _ => (Pi.single 1 (Δ C) : C.Weyl → _) w) (β := .of fun _ => Pi.single 1 1)
        ⟨⟨by simp +contextual [Pi.single_apply, wordOf], fun a => Obj.congr ((flag C).left' (word_forms a default) m) (by simp [mulVec, dotProduct, mul_comm])⟩, by simp [Level.word]⟩
        ⟨⟨by simp +contextual [Pi.single_apply, wordOf], fun a => Obj.mem_free.2 (by simpa [mulVec] using a.1 1)⟩, by simp [Level.word]⟩ (add_zero ((positive C).card : ℤ))).congr ?_,
        by simp [Δ_ne_zero], by simp, fun y lt => Pi.single_eq_of_ne (by rintro rfl; simp at lt) _⟩
      ext y x; by_cases e : y = 1 <;> simp [mul_apply, diagonal_apply, e, Pi.single_apply, eq_comm]
    | succ k ih =>
      obtain ⟨v, w, t, ne, rfl, z⟩ := ih (by omega)
      obtain ⟨i, p⟩ : ∃ i, (w⁻¹ • C.simple i).Pos := by
        by_contra! n
        have d : C.IsDominant (-w.co C.reg) := fun i => by simpa [Root.Pos, Weyl.wt_dot] using n i
        refine le.not_gt (Nat.lt_succ_of_le (Set.ncard_coe_finset _ ▸ Set.ncard_le_ncard_of_injOn (⟨·, 0⟩) (fun α m => ?_) (by simp [Set.InjOn]) (AffWeyl.finite_inversions _)))
        have p : α.Pos := by simpa [positive] using m
        simpa [AffWeyl.inversions, AffRoot.Pos, p] using show ¬(w⁻¹ • α).Pos by simpa [Root.Pos, Weyl.wt_dot] using d.nonneg p.mem_cone
      have up : (fin (C.s i * w))⁻¹.length = (fin w)⁻¹.length + 1 := by
        simpa [Node.aff, Node.refl, ← map_inv] using AffWeyl.length_up (w := (fin w)⁻¹) (s := .inl i) (by simpa [AffRoot.Pos, Node.aff])
      refine ⟨fun y => (v y - fin (C.s i) • v (C.s i * y)) / wt (C.simple i).wt, _, ((isRefl_flag _).through (i := i) t).congr ?_, ?_, up, fun y lt => ?_⟩
      · ext y x; by_cases e : y = x <;> simp [demazure, mul_apply, diagonal_apply, e, ← mul_assoc, div_eq_inv_mul, -mul_ite, smul_ite]
      · simpa [z (C.s i * w) (by omega), ← mul_assoc, smul_eq_zero_iff_eq, -simple_wt]
      · have := (Node.refl (.inl i : C.Node)).length_mul_le (fin (C.s i * y))
        rw [AffWeyl.length_node, Node.refl, Node.aff, refl_zero, ← map_mul, ← mul_assoc, Root.refl_mul_self, one_mul] at this
        simp only [AffWeyl.length_inv] at lt z
        simp [z y (by omega), z (C.s i * y) (by omega)]
  obtain ⟨v, w, t, ne, -⟩ := key _ le_rfl
  obtain ⟨c, e⟩ := classes_zero (t.map.1.mem (const_mem_classes one_mem_forms))
  simp only [mulVec_diagonal, mul_one] at e
  exact (t.smul c⁻¹).congr (by ext; simp [diagonal_apply, one_apply, e, show c ≠ 0 by simpa [e] using ne])

end ArthurParameters.Satake
