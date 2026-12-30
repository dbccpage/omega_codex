import Gln.GaussianModel.ArthurParameters.Satake.CentralModule

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Satake
open Matrix Cartan
open scoped Kronecker
variable {ι I J : Type} [Fintype ι] [DecidableEq ι] {C : Cartan ι} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] {i j d : ℤ} {r s : Frac ι}
  {u : List C.Node} {l : Level C} {M : Mod C I} {N : Mod C J} {b : Bool} {q : ℂ} {g : ι → ℂˣ}

theorem Near.origin (h : Near r s) (p : r ∈ forms ι 0) (k : s ∈ forms ι 0) : origin r = origin s := by
  obtain ⟨⟨a, rfl⟩, c, rfl⟩ := And.intro (forms_zero p) (forms_zero k)
  rw [(HasValue.one.smul a).unique (h.sp (HasValue.one.smul c))]

def view (b : Bool) (x : C.AffWeyl) : C.AffWeyl := bif b then x else 1

def Obj.turn (M : Obj C I) (b : Bool) (A : Matrix J I (Frac ι)) : Matrix J I (Frac ι) := of fun y x => (view b (M.ep x))⁻¹ • A y x

theorem Keeps.turn_mul {K} {M : Obj C I} {N : Obj C J} {A} (h : Keeps M N A) (B : Matrix K J (Frac ι)) : N.turn b B * M.turn b A = M.turn b (B * A) := by
  ext z x; simp only [Obj.turn, mul_apply, of_apply, Finset.smul_sum]; congr! 1 with y
  by_cases e : A y x = 0; simp [e]; simp [h y x e]

theorem Keeps.turn_mulVec {M : Obj C I} {N : Obj C J} {A} (h : Keeps M N A) (v y) :
    (A *ᵥ fun x => view b (M.ep x) • v x) y = view b (N.ep y) • (M.turn b A *ᵥ v) y := by
  simp only [Obj.turn, mulVec, dotProduct, of_apply, Finset.smul_sum]; congr! 1 with x
  by_cases e : A y x = 0; simp [e]; simp [h y x e]

@[simp] theorem Obj.turn_one (M : Obj C I) : M.turn b (1 : Matrix I I _) = 1 := by ext; simp [turn]

@[simps ep op] def Mod.side (M : Mod C I) (b : Bool) : Mod C I where
  ep := 1
  L d := (M.L d).comap (.pi fun x => DistribSMul.toLinearMap ℂ _ (view b (M.ep x)) ∘ₗ .proj x)
  left' p q := Submodule.mem_comap.2 (by cases b; exacts [Obj.congr (M.left' p q) (by simp [view]), Obj.congr (M.right' p q) (by simp [view])])
  right' p q := Submodule.mem_comap.2 (by cases b; exacts [Obj.congr (M.left' p q) (by simp [view]), Obj.congr (M.right' p q) (by simp [view])])
  op := M.turn b M.op
  keeps _ _ _ := rfl

theorem Mod.mem_side {v} : v ∈ (M.side b).L d ↔ (fun x => view b (M.ep x) • v x) ∈ M.L d := .rfl

theorem IsMap.side {A} (h : IsMap M N d A) (b) : IsMap (M.side b) (N.side b) d (M.turn b A) :=
  ⟨⟨fun _ _ _ => rfl, fun m => Mod.mem_side.2 (Obj.congr (h.1.maps (Mod.mem_side.1 m)) (h.1.keeps.turn_mulVec _))⟩, by simp [h.1.keeps.turn_mul, M.keeps.turn_mul, h.2]⟩

variable (l M) in
structure Frame (A : Matrix I I (Frac ι) := 1) where
  {X : Type}
  [fin : Fintype X]
  [dec : DecidableEq X]
  {deg : X → ℤ}
  {ν : X → ι → ℤ}
  {T : Matrix X X (Frac ι)}
  {U : Matrix I X (Frac ι)}
  {V : Matrix X I (Frac ι)}
  tri : l.Tri ν T
  left : IsMap (.central C deg T) M 0 U
  right : IsMap M (.central C deg T) 0 V
  mul : U * V = A

attribute [instance] Frame.fin Frame.dec

variable (q g) in
def weigh (deg : I → ℤ) (ν : I → ι → ℤ) (A : Matrix I I (Frac ι)) : ℂ := ∑ k, q ^ (deg k - ht (ν k)) * value g (ν k) * origin (A k k)

variable (q g) in
def Frame.chi (F : Frame l M) (A : Matrix I I (Frac ι)) : ℂ := weigh q g F.deg F.ν (F.V * A * F.U)

theorem Frame.cyclic (F : Frame l M) (G : Frame l N) (ne : q ≠ 0) {A B} (p : IsMap M N i A) (h : IsMap N M j B) : G.chi q g (A * B) = q ^ i * F.chi q g (B * A) := by
  have p : IsMap _ _ i _ := (G.right.mul p rfl).mul F.left
  have h : IsMap _ _ j _ := (F.right.mul h rfl).mul G.left
  rw [chi, chi, show G.V * (A * B) * G.U = G.V * A * F.U * (F.V * B * G.U) by simp only [Matrix.mul_assoc, ← Matrix.mul_assoc F.U, F.mul, Matrix.one_mul],
    show F.V * (B * A) * F.U = F.V * B * G.U * (G.V * A * F.U) by simp only [Matrix.mul_assoc, ← Matrix.mul_assoc G.U, G.mul, Matrix.one_mul]]
  generalize G.V * A * F.U = A at p; generalize F.V * B * G.U = B at h
  simp only [weigh, mul_apply, map_sum, Finset.mul_sum]; rw [Finset.sum_comm]; congr! 2 with x _ y
  rw [mul_comm (B x y), origin_mul (isHom_free.1 p.1 y x) (isHom_free.1 h.1 x y)]
  by_cases a : origin (A y x) = 0; · simp [a]
  by_cases b : B x y = 0; · simp [b]
  have := mt (origin_eq_zero (isHom_free.1 p.1 y x)) a
  rw [show G.ν y = F.ν x by have := F.tri.le G.tri p.2 (y := y) (x := x) fun z => a (by simp [z]); have := G.tri.le F.tri h.2 b; grind only,
    show G.deg y = i + F.deg x by omega, add_sub_assoc, zpow_add₀ ne]; ring

def semi : Half C where
  S b := b.root.Pos
  neg := by simp
  h x := -((AffRoot.exists_height C).choose * x.lin.wt 1 ⬝ᵥ x.shift + x.lin.wt 1 ⬝ᵥ C.reg)
  lt {x b} p k := by
    have k := ((AffRoot.exists_height C).choose_spec _).1 k
    have p : 0 < 1 ⬝ᵥ b.root.co := by simpa [dotProduct] using Fintype.sum_pos (lt_of_le_of_ne (Root.pos_iff_co.1 p) b.root.co_ne_zero.symm)
    simp [Root.refl_wt, -zsmul_eq_mul] at k ⊢; nlinarith [mul_pos p k]

def label (b : Bool) (x : C.AffWeyl) : ι → ℤ := -(view b x).lin⁻¹.co x.shift

theorem semi_le {x y : C.AffWeyl} (h : semi.ReflectionOrder x y) : label true y = label true x ∨ ht (label true x) < ht (label true y) := by
  induction h with
  | refl => simp
  | @tail y _ _ k ih =>
    obtain ⟨b, p, k, rfl⟩ := k
    have p : 0 < ht b.root.co := Fintype.sum_pos (lt_of_le_of_ne (Root.pos_iff_co.1 p) b.root.co_ne_zero.symm)
    rw [show label true (y * b.refl) = label true y + (y • b).level • b.root.co by simp [label, view, Root.refl_co, Weyl.wt_dot, -zsmul_eq_mul]; module]
    obtain k | ⟨k, -⟩ := k
    exacts [.inr (by rw [map_add, map_zsmul, smul_eq_mul]; have := mul_pos k p; grind only), by rwa [k, zero_smul, add_zero]]

variable (b u J) in
structure Base where
  deg : J → ℤ
  ν : J → ι → ℤ
  U : Matrix (Sub u) J (Frac ι)
  V : Matrix J (Sub u) (Frac ι)
  uv : U * V = 1
  vu : V * U = 1
  col (k) : (fun x => view b (walk u x.1) • U x k) ∈ (H u).L (deg k)
  row {d v} : (fun x : Sub u => view b (walk u x.1) • v x) ∈ (H u).L d → ∀ k, (V *ᵥ v) k ∈ forms ι (d - deg k)
  triU (x k) : U x k ≠ 0 → label b (walk u x.1) = ν k ∨ ht (ν k) < ht (label b (walk u x.1))
  triV (k x) : V k x ≠ 0 → ν k = label b (walk u x.1) ∨ ht (label b (walk u x.1)) < ht (ν k)

theorem Base.exists_frame (S : Base J u b) (l : Level C) : ∃ F : Frame l ((l.word u).side b), ∀ q g A B, IsHom (H u) (H u) 0 A → IsMap (l.word u) (l.word u) 0 B →
    Close A B → F.chi q g ((l.word u).turn b B) = weigh q g S.deg S.ν (S.V * (H u).turn b A * S.U) := by
  have flat (x : Sub u) : view b ((wordOf flat u).ep x) = fin (view b (walk u x.1)).lin := by cases b <;> simp [view, wordOf_endpoint, walk_flat]
  choose U p _ using fun x k => show Near (S.U x k) (S.U x k) by simpa using (Near.of_form (word_forms (S.col k) x)).act (x := (view b (walk u x.1))⁻¹) rfl
  choose V r using fun k x => show ∃ c, Sp (S.V k x) c by
    obtain ⟨r, c, p, ne, m⟩ := exists_single (a := Node.aff) x
    obtain ⟨z, -, q, -⟩ := specializesTo_form (S.row (v := Pi.single x ((view b (walk u x.1))⁻¹ • r)) (Obj.congr m (fun y => by by_cases e : y = x <;> simp [e]) rfl) k)
    have : r ≠ 0 := fun e => ne (p.unique (by rw [e]; exact .zero))
    exact ⟨_, by simpa [smul_eq_zero_iff_eq, this] using q.div (p.act (view b (walk u x.1))⁻¹) ((smul_ne_zero_iff_ne _).2 ne)⟩
  have one {X : Type} [DecidableEq X] (x y : X) : Sp ((1 : Matrix X X (Frac ι)) x y) ((1 : Matrix X X _) x y) := by rw [one_apply]; split_ifs; exacts [.one, .zero]
  have uv : of U * of V = 1 := Matrix.ext fun x y => HasValue.unique (r := (S.U * S.V) x y) (.sum _ fun _ _ => (p ..).mul (r ..)) (by rw [S.uv]; exact one x y)
  have vu : of V * of U = 1 := Matrix.ext fun x y => HasValue.unique (r := (S.V * S.U) x y) (.sum _ fun _ _ => (r ..).mul (p ..)) (by rw [S.vu]; exact one x y)
  have op : ((l.word u).side b).op = diagonal fun x => -l.κ (label b (walk u x.1)) := by
    ext x y; by_cases e : x = y <;> simp [Level.word, Obj.turn, e, flat, label, ← l.smul]
  have tri : l.Tri S.ν (of V * ((l.word u).side b).op * of U) := fun k j le => by
    trans (of V * of U) k j * -l.κ (S.ν j)
    swap; · simp [vu, one_apply, -mul_neg]
    rw [op, mul_apply, mul_apply, Finset.sum_mul]; congr! 1 with x
    by_cases a : S.V k x = 0; · simp [(r k x).unique (by rw [a]; exact .zero)]
    by_cases c : S.U x j = 0; · simp [(p x j).unique (by rw [c]; exact .zero)]
    rw [mul_diagonal, show label b (walk u x.1) = S.ν j by have := S.triU x j c; have := S.triV k x a; grind only]; ring
  let F : Frame l ((l.word u).side b) := {
    deg := S.deg, tri, mul := uv
    left := ⟨(isHom_of_free fun _ => rfl).2 fun k => Mod.mem_side.2 (flat_specializesTo ((add_zero (S.deg k)).symm ▸ S.col k) fun x => by simpa [flat] using (p x k).act _), by
      simp only [Mod.central_op, ← Matrix.mul_assoc, uv, Matrix.one_mul]⟩
    right := ⟨⟨fun _ _ _ => rfl, fun m => by
      simpa using flat_induction (N := .free (C := C) 1 S.deg) (d := 0) (.mk' (fun v => of V *ᵥ fun x => (view b ((l.word u).ep x))⁻¹ • v x) fun _ _ => by
        rw [← mulVec_add]; simp; rfl) (fun v => by simp [← mulVec_smul]; rfl) (fun i v m z h => Obj.mem_free.2 fun k => by
          obtain ⟨c, mem, sp, -⟩ := specializesTo_form (S.row (v := fun x => (view b (walk u x.1))⁻¹ • v x) (by simpa using m) k)
          rw [sp.unique (.sum _ fun x _ => (r k x).mul ((h x).act _))] at mem; simpa [flat, mulVec, dotProduct] using mem) (Mod.mem_side.1 m)⟩, by
      simp only [Mod.central_op, Matrix.mul_assoc, uv, Matrix.mul_one]⟩ }
  refine ⟨F, fun q g A B a h c => Finset.sum_congr rfl fun k _ => congrArg _ (Near.origin (.symm ?_) ?_ ?_)⟩
  · exact Close.mul (.mul (fun _ _ => .near_of_specializesTo (r ..)) fun _ _ => (c ..).act (by simp only [Level.word_toObj, flat]; simp [wordOf_endpoint])) (fun _ _ => .near_of_specializesTo (p ..)) k k
  · simpa using isHom_free.1 ((F.right.mul (h.side b) rfl).mul F.left rfl).1 k k
  rw [Matrix.mul_assoc, ← sub_self (S.deg k)]
  exact S.row (v := (H u).turn b A *ᵥ (S.U · k)) (Obj.congr (a.maps (S.col k)) fun x => by simpa only [wordOf_endpoint] using a.keeps.turn_mulVec _ x) k

theorem exists_base (u : List C.Node) : ∃ S : Base (Sub u) u true, ∀ x, S.deg x = semi.codim u x.1 ∧ S.ν x = (walk u x.1)⁻¹.shift := by
  obtain ⟨V, c, t⟩ := triangularCoordinates_word semi u
  obtain ⟨U, tu, vu, uv⟩ := c.exists_inv (p := fun k i => semi.ReflectionOrder ((H u).ep i) ((H u).ep k)) (fun _ => .refl) (fun p q => q.trans p) t
  simp only [wordOf_endpoint] at t tu
  exact ⟨⟨_, fun x => label true (walk u x.1), U, V, uv, vu, by simpa only [wordOf_endpoint, view, Bool.cond_true] using c.basis vu,
    fun m k => by convert c.mem.1 m k; ext; simp [Obj.rv, view, wordOf_endpoint], fun _ _ ne => semi_le (tu _ _ ne), fun _ _ ne => semi_le (t _ _ ne)⟩, fun _ => ⟨rfl, rfl⟩⟩

theorem Base.exists_dual (S : Base J u.reverse true) : ∃ S' : Base J u false, ∀ q ≠ 0, ∀ g A, Keeps (H u) (H u) A →
    weigh q g S.deg S.ν (S.V * (H u.reverse).turn true (dual A) * S.U) = q ^ u.length * weigh q⁻¹ g⁻¹ S'.deg S'.ν (S'.V * (H u).turn false A * S'.U) := by
  have col (k) : (fun x : Sub u => S.U x.reverse k) ∈ (H u).L (S.deg k) := mirror_mem.1 (Obj.congr (S.col k) (Sub.reverse.surjective.forall.2 (by simp [view])))
  refine ⟨⟨(u.length - S.deg ·), -S.ν, of fun x k => euler u x.1 * S.V k x.reverse, of fun k x => S.U x.reverse k / euler u x.1, ?_, ?_,
    fun k => mem_of_integral fun j v m => ?_, fun m k => ?_, fun x k ne => ?_, fun k x ne => ?_⟩, fun q ne g A keep => ?_⟩
  · ext x y; trans euler u x.1 / euler u y.1 * (S.U * S.V) y.reverse x.reverse
    exacts [by simp only [mul_apply, Finset.mul_sum, of_apply]; congr! 1; ring, by by_cases e : x = y <;> simp [S.uv, e, one_apply, eq_comm (a := y)]]
  · rw [← transpose_one, ← S.vu]; ext k j
    exact Fintype.sum_equiv Sub.reverse _ _ fun x => by have := euler_ne_zero u x.1; simp only [of_apply]; field_simp
  · convert S.row (v := fun x => v (Sub.reverse.symm x)) (mirror_mem.2 m) k using 2
    exacts [by ring, Fintype.sum_equiv Sub.reverse _ _ (by simp [view, mul_assoc])]
  · convert integral_mem (mul_mem_word (col k) m rfl) using 2
    exacts [by ring, Finset.sum_congr rfl (by simp [view, div_mul_eq_mul_div])]
  · simpa [label, view, eq_comm] using S.triV k x.reverse (right_ne_zero_of_mul ne)
  · simpa [label, view, eq_comm] using S.triU x.reverse k (div_ne_zero_iff.1 ne).1
  simp only [weigh, Finset.mul_sum, ← mul_assoc]; congr! 2 with k
  · rw [← zpow_natCast, _root_.inv_zpow', ← zpow_add₀ ne]; congr 1; exacts [by congr 1; simp; ring, by simp [value]]
  congr 1; simp only [mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  refine (Fintype.sum_equiv Sub.reverse _ _ fun x => Fintype.sum_equiv Sub.reverse _ _ fun y => ?_).symm
  by_cases z : A y x = 0; · simp [Obj.turn, flip, z]
  have e : walkOf Node.aff u y.1 = walkOf Node.aff u x.1 := by simpa [wordOf_endpoint] using keep y x z
  simp [Obj.turn, view, flip, wordOf_endpoint, euler, sign_eq, walk, e]; field_simp

theorem Level.Through.frame {A} (h : l.Through M M 0 A) (b) : Nonempty (Frame l (M.side b) (M.turn b A)) := by
  induction h with
  | @mk u i j α β p r e =>
    obtain ⟨F⟩ : Nonempty (Frame l ((l.word u).side b)) := by
      cases b; exacts [((exists_base _).choose.exists_dual.choose.exists_frame l).nonempty, ((exists_base u).choose.exists_frame l).nonempty]
    have shift (i j : ℤ) : IsMap (.central C (F.deg · + i) F.T) (.central C (F.deg · + j) F.T) (j - i) 1 :=
      ⟨isHom_free.2 fun y x => by by_cases e : y = x <;> simp [e, one_apply, one_mem_forms], by simp⟩
    exact ⟨{ deg := (F.deg · + i), tri := F.tri, left := ((p.side b).mul F.left rfl).mul (j := -i) (A := 1) (by simpa using shift i 0)
             right := .mul (i := i) (B := 1) (by simpa using shift 0 i) (F.right.mul (r.side b) rfl)
             mul := by simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc, ← Matrix.mul_assoc F.U, F.mul, r.1.keeps.turn_mul] }⟩
  | add _ _ p r =>
    obtain ⟨⟨F⟩, ⟨G⟩⟩ := And.intro p r
    exact ⟨{ deg := Sum.elim F.deg G.deg, ν := Sum.elim F.ν G.ν, T := fromBlocks F.T 0 0 G.T, U := fromCols F.U G.U, V := fromRows F.V G.V
             tri := by simpa [Level.Tri] using ⟨F.tri, G.tri⟩
             left := ⟨(isHom_of_free fun _ => rfl).2 (Sum.forall.2 ⟨(isHom_of_free fun _ => rfl).1 F.left.1, (isHom_of_free fun _ => rfl).1 G.left.1⟩), by
               rw [mul_fromCols, F.left.2, G.left.2]; simp [fromCols_mul_fromBlocks]⟩
             right := ⟨⟨fun _ _ _ => rfl, fun m => Obj.mem_free.2 (Sum.forall.2 ⟨Obj.mem_free.1 (F.right.1.maps m), Obj.mem_free.1 (G.right.1.maps m)⟩)⟩, by
               rw [fromRows_mul, ← F.right.2, ← G.right.2]; simp [fromBlocks_mul_fromRows]⟩
             mul := by rw [fromCols_mul_fromRows, F.mul, G.mul]; ext; simp [Obj.turn] }⟩

end ArthurParameters.Satake
