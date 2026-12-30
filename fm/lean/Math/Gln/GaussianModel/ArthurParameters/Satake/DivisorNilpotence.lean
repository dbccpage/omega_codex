import Gln.GaussianModel.ArthurParameters.Satake.AmpleWeights
import Gln.GaussianModel.ArthurParameters.Satake.Character
import Gln.GaussianModel.ArthurParameters.Satake.InvariantFunction

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Satake
open Matrix Cartan
open scoped Kronecker
variable {ι I J K m : Type} [Fintype ι] [DecidableEq ι] {C : Cartan ι} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] [Fintype m]
  [DecidableEq m] {l : Level C} {V : Rep C m} {b : Bool} {M : Mod C I} {N : Mod C J} {i j d : ℤ} {q k : ℕ} {g : ι → ℂˣ} {P : Matrix m m ℂ} {w D : List C.Node}

theorem IsSymbol.isMap {U : Rep C I} {W : Rep C J} {F} (h : IsSymbol l U W V d F) : IsMap (l.Z U) ((l.Z W).tensor (l.Z V)) d (of fun y x => F y.2 y.1 x) :=
  IsMap.submatrix (A := of fun y x => F y.2 y.1 x) ⟨isHom_free.2 fun y x => by simpa [sub_sub] using h.mem y.2 y.1 x, by
    ext y x; have := congr($(h.comm y.2) y.1 x)
    simp [l.op_tensor, both_apply, mul_apply, Matrix.sum_apply, Fintype.sum_prod_type, add_mul, Finset.sum_add_distrib] at this ⊢
    linear_combination this⟩ (.refl _) (l.iso_tensor ..)

theorem Level.Tr.exists_rep (T : l.Tr q M) {γ} (h : IsMap (l.Z V) M i γ) : ∃ t : RepTrace l V q, ∀ {n : Type} [Fintype n] [DecidableEq n] (W : Rep C n) (d A v),
    t.tr W d (v · • cst ι A) = T.tr (l.S W) (d + i) ((l.S W).ins (γ *ᵥ v) * along fun _ => cst ι A) := by
  let f {n n' : Type} : (m → Matrix n n' (Frac ι)) →ₗ[ℂ] Matrix ((C.Weyl × n) × I) (C.Weyl × n') (Frac ι) :=
    ⟨⟨fun F => of fun y x => if y.1.1 = x.1 then fin x.1 • ∑ k, γ y.2 k * F k y.1.2 x.2 else 0, fun _ _ => by ext; simp [mul_add, Finset.sum_add_distrib, ite_add_ite]⟩,
      fun _ _ => by ext; simp [← Finset.smul_sum]⟩
  refine ⟨⟨fun W d => T.tr (l.S W) (d + i) ∘ₗ f, fun {_ _ _ _ _ _ U W i' j ψ F} u w p s => ?_⟩, fun W d A v => congrArg (T.tr _ _) ?_⟩
  · have a : IsMap (l.S W) ((l.S U).tensor M) (j + i) (f F) := ((IsMap.one.kron ((IsMap.one.kron h rfl).mul s.isMap rfl) rfl).submatrix (.refl _) (.assoc ..)).congr (by
      ext; simp [f, mul_apply, one_apply, Fintype.sum_prod_type])
    convert T.cyclic (d := i' + j + i) u.soergel w.soergel (IsMap.one.kron (d := i') p) a (by omega) <;> refine congrArg (T.tr _ _) (Matrix.ext fun y x => ?_) <;>
      by_cases e : y.1.1 = x.1 <;> simp [f, mul_apply, one_apply, Fintype.sum_prod_type, e, Finset.smul_sum, Finset.mul_sum, Finset.sum_mul] <;>
      rw [Finset.sum_comm] <;> congr! 2 <;> ring
  · ext y x; by_cases e : y.1.1 = x.1 <;> simp [mul_apply, Obj.ins] <;> simp [f, along, e, mulVec, dotProduct, ← mul_assoc, ← Finset.sum_mul]

variable (l V b M) in
structure Action (Φ : Matrix m m (Frac ι) → Matrix I I (Frac ι)) : Prop where
  add (A B) : Φ (A + B) = Φ A + Φ B
  smul (r : Frac ι) (A) : Φ (r • A) = Φ A * diagonal fun x => view b (M.ep x) • r
  hom {d A} : IsHom (l.Z V).toObj (l.Z V).toObj d A → IsHom M.toObj M.toObj d (Φ A)
  comm (A) : M.op * Φ A + Φ (A * l.op V) = Φ A * M.op + Φ (l.op V * A)

namespace Action
variable {Φ : Matrix m m (Frac ι) → Matrix I I (Frac ι)}

theorem self : Action l V b (l.Z V) id := ⟨by simp, fun _ _ => by ext; simp [view, mul_comm], id, fun _ => add_comm ..⟩

theorem left (h : Action l V false M Φ) (keep : ∀ A, Keeps M.toObj M.toObj (Φ A)) (N : Mod C J) : Action l V false (M.tensor N) fun A => M.kron (Φ A) 1 :=
  ⟨fun _ _ => by ext; simp [h.add, add_mul], fun _ _ => by ext; simp [h.smul, view]; ring, fun a => (h.hom a).kron .one, fun A => by
    simp only [Mod.tensor_op, add_mul, mul_add, Obj.kron_mul (keep _), Obj.kron_mul M.keeps, Obj.kron_mul .one, mul_one, one_mul]
    ext y x; have := congr($(h.comm A) y.1 x.1); simp only [Matrix.add_apply, Obj.kron_apply] at this ⊢; linear_combination M.ep x.1 • (1 : Matrix J J (Frac ι)) y.2 x.2 * this⟩

theorem right (h : Action l V true M Φ) (N : Mod C J) : Action l V true (N.tensor M) fun A => N.kron 1 (Φ A) :=
  ⟨fun _ _ => by ext; simp [h.add, mul_add], fun _ _ => by ext; simp [h.smul, view, mul_smul, mul_assoc], fun a => IsHom.one.kron (h.hom a), fun A => by
    simp only [Mod.tensor_op, add_mul, mul_add, Obj.kron_mul N.keeps, Obj.kron_mul .one, mul_one, one_mul]
    ext y x; have := congr(N.ep x.1 • $(h.comm A) y.2 x.2); simp only [Matrix.add_apply, Obj.kron_apply, smul_add] at this ⊢
    linear_combination (1 : Matrix J J (Frac ι)) y.1 x.1 * this⟩

theorem conj (h : Action l V b M Φ) {α β} (p : IsMap N M i α) (r : IsMap M N j β) (e : i + j = 0 := by omega) : Action l V b N fun A => β * Φ A * α := by
  refine ⟨by simp [h.add, Matrix.mul_add, Matrix.add_mul], fun r A => ?_, fun a => (r.1.mul (h.hom a) rfl).mul p.1, fun A => ?_⟩
  · simp only [h.smul, Matrix.mul_assoc]; congr 2; ext y x; simpa [mul_comm] using p.1.keeps.swap (view b · • r) y x
  · have := congr(β * $(h.comm A) * α)
    simp only [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, ← r.2] at this; simpa only [Matrix.mul_assoc, p.2] using this

theorem iso (h : Action l V b M Φ) {e} (p : Iso N M e) : Action l V b N fun A => (Φ A).submatrix e e := by
  convert h.conj (IsMap.one.submatrix p (.refl _)) (IsMap.one.submatrix (.refl _) p); ext; simp [mul_apply, one_apply]

theorem exists_map (h : Action l V b M Φ) {v} (p : IsVec M d v) : ∃ γ, IsMap (l.Z V.square) M d γ ∧ ∀ A : Matrix m m _, (γ *ᵥ fun j => A j.1 j.2) = Φ A *ᵥ v := by
  let Θ : (m × m → Frac ι) →ₗ[Frac ι] I → Frac ι := ⟨⟨fun A => Φ (of A.curry) *ᵥ v, fun _ _ => by rw [← add_mulVec, ← h.add]; rfl⟩, fun r A => by
    refine congr($(h.smul r _) *ᵥ v).trans (.trans ?_ (mulVec_smul ..)); rw [← mulVec_mulVec]; congr 1; ext x
    by_cases z : v x = 0; simp [mulVec_diagonal, z]; simp [mulVec_diagonal, p.ep x z, view]⟩
  have hom (j : m × m) := h.hom (d := ht (V.square.wt j)) (A := of (Pi.single j 1 : m × m → Frac ι).curry) (isHom_free.2 fun a b => by
    change (Pi.single j 1 : m × m → Frac ι) (a, b) ∈ _; obtain rfl | e := eq_or_ne (a, b) j <;> simp [*, one_mem_forms])
  refine ⟨Θ.toMatrix', ⟨⟨fun y j ne => ?_, fun {i z} m => ?_⟩, ext_iff_mulVec.2 fun A => ?_⟩, fun A => Θ.toMatrix'_mulVec _⟩
  · obtain ⟨x, a, b⟩ := exists_ne_of_mulVec ne; exact ((hom j).ep y x a).trans (p.ep x b)
  · exact Obj.congr (i := i + d) (sum_mem (t := .univ) fun j _ => M.left (Obj.mem_free.1 m j) ((hom j).maps p.mem)) fun y =>
      (Finset.sum_apply ..).trans (Finset.sum_congr rfl fun _ _ => mul_comm ..)
  simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec]
  have := congr($(h.comm (of A.curry)) *ᵥ v)
  rw [show l.op V * of A.curry = of (l.op V.square *ᵥ A).curry + of A.curry * l.op V by
    ext; simp [l.op_tensor, l.op_dual, both_apply, mul_apply, mulVec, dotProduct, Fintype.sum_prod_type, add_mul, Finset.sum_add_distrib, mul_comm (A _)]] at this
  simpa [h.add, add_mulVec, ← mulVec_mulVec, p.op, Θ] using this

end Action

theorem OnCore.mul {v z} (h : OnCore w j v) (p : z ∈ (H w).L i) (e : i + j = d := by omega) : OnCore w d (z * v) :=
  ⟨mul_mem_word p h.mem, fun x ne => h.ep x (right_ne_zero_of_mul ne)⟩

theorem OnCore.exists_vec {v} (h : OnCore w d v) (l : Level C) : ∃ z, IsVec (l.word w) d z ∧ ∀ x, Near (v x) (z x) := by
  choose z p _ using fun x => Near.of_form (word_forms h.mem x)
  have e (x) (ne : z x ≠ 0) := h.ep x fun e => ne ((p x).unique (by rw [e]; exact .zero))
  exact ⟨z, ⟨flat_specializesTo h.mem p, fun x ne => by simp [wordOf_endpoint, walk_flat, e x ne], funext fun x => by
    by_cases k : z x = 0; simp [Level.word, mulVec_diagonal, k]; simp [Level.word, mulVec_diagonal, e x k]⟩, fun x => .near_of_specializesTo (p x)⟩

theorem IsHom.onCore {x} (h : IsHom (H D) (H D) 0 x) (e : w = D ++ D.reverse) : OnCore w D.length (correspondenceCycle x w) := ⟨(bend_mem_iff_isHom h.keeps e).2 h, h.keeps.walk_eq_one_of_correspondenceCycle_ne_zero e⟩

variable (l V P w k) in
def IsPower (d : ℤ) (v : Sub w → Frac ι) : Prop :=
  ∃ γ, IsMap (l.Z V.square) (l.word w) d γ ∧ ∀ x, Near (v x) ((γ *ᵥ fun j => (l.op V ^ k * cst ι P) j.1 j.2) x)

theorem IsPower.killed {v z} (h : IsPower l V (k + 1) P w i v) (good : l.Good V) (maps : V.Maps V P) (idem : P * P = P) (big : 1 < q) (len : V.LengthLe P q g k)
    (core : OnCore w (k + 1 + i) v) (mem : z ∈ (H w).L j) (e : k + 1 + (j + i) = d) : z * v ∈ killed q w d g := by
  obtain ⟨γ, p, near⟩ := h
  obtain ⟨z', m', n⟩ := exists_near (b := flat) (fun _ => by rfl) mem
  have p := IsMap.mul (P := l.word w) (i := j) ⟨.diagonal fun m => mul_mem_word m' m, by simp [Level.word, mul_comm]⟩ p rfl
  obtain ⟨_, _, _, W, A, good, a, ne, kill⟩ := exists_killer good maps idem len
  have s := (Symbol.ofMap (((l.isMap_op V).pow (k + 1)).mul (l.isMap_cst maps) rfl)).is
  refine ⟨core.mul mem, (good.acts big a).kills big ?_ (mul_ne_zero (by simpa using (l.poincare_pos (by simp; omega)).1.ne') ne) (core.mul mem)
    ⟨p.1.mem (v := fun j => (l.op V ^ (k + 1) * cst ι P) j.1 j.2) (Obj.mem_free.2 fun j => by simpa using s.mem j () ()) e,
      fun x ne => let ⟨j, ne, _⟩ := exists_ne_of_mulVec ne; p.1.ep x j ne, ?_⟩ (fun x => ?_) fun T => ?_⟩
  · simp only [trace, DualRep.torus, diag_apply, diagonal_mul, value, ← Units.val_zpow_eq_zpow_val]; fun_prop
  · rw [mulVec_mulVec, p.2, ← mulVec_mulVec]
    exact (congrArg _ (funext fun j => by simpa [Matrix.sum_apply, mulVec, dotProduct] using congr($(s.comm j) () ()))).trans (mulVec_zero _)
  · rw [← mulVec_mulVec, mulVec_diagonal]; exact (n x).mul (near x)
  · obtain ⟨t, eq⟩ := T.exists_rep p; rw [← e, ← eq, kill]

theorem killedBy {l} (S : Parts l) (good : S.Good V) (maps : V.Maps V P) (idem : P * P = P) (big : 1 < q) (len : V.LengthLe P q g k) {x} (hom : IsHom (H D) (H D) 0 x)
    (h : ∀ w, w = D ++ D.reverse → IsPower S.toLevel V (k + 1) P w D.length fun ε => S.κ (walk D ε.1).shift ^ (k + 1) * correspondenceCycle x w ε) :
    KilledBy l x q g (k + Fintype.card C.Weyl) := fun n le w e => by
  have core := hom.onCore e
  let c (y : C.AffWeyl) := y • weight S.p - weight S.p
  have mc (y) : c y ∈ forms ι 1 := sub_mem (smul_mem_forms _ (weight_mem _)) (weight_mem _)
  let Q (ε : Sub w) := S.Q (walk D ε.1).shift; let Y (ε : Sub w) := c (walk D ε.1)
  have take : w.take D.length = D := by simp [e]
  have mQ : Q ∈ (H w).L 1 := by simpa only [take] using cocycle_mem (l := (S.Q ·.shift)) S.mul (S.form ·.shift) w D.length
  have mY : Y ∈ (H w).L 1 := by simpa only [take] using cocycle_mem (l := c) (by simp [c, smul_sub, mul_smul]) mc w D.length
  have pow {v} (m : v ∈ (H w).L 1) (n : ℕ) : v ^ n ∈ (H w).L n := by
    induction n; exacts [Obj.congr (const_mem_word one_mem_forms w) (by simp), pow_succ v _ ▸ mul_mem_word ‹_› m]
  have step (T : Finset C.Weyl) : ∀ {j v}, OnCore w j v → T.card + j = D.length + n → (∀ ε, (walk D ε.1).lin ∉ T → Near (v ε) 0) → Y ^ T.card * v ∈ killed q w (D.length + n) g := by
    induction T using Finset.induction with
    | empty =>
      intro j v p e z
      simpa [δ_ne_zero] using OnCore.smul_mem (d := D.length + n) ⟨div_δ_mem p.mem (by simpa using z), fun x ne => p.ep x (right_ne_zero_of_mul ne)⟩ big g δ_mem one_ne_zero (by simpa using e)
    | insert y T no ih =>
      intro j v p e z
      rw [Finset.card_insert_of_notMem no] at e ⊢
      convert add_mem (ih (p.mul (sub_mem mY (const_mem_word (mc (fin y)) w)) rfl) (by omega) fun ε n => ?_)
        ((p.mul (pow mY T.card) rfl).smul_mem big g (mc (fin y)) one_ne_zero (by omega)) using 1
      · ext; simp; ring
      by_cases e : (walk D ε.1).lin = y
      · have r := Near.of_form (weight_mem S.p)
        simpa [Y, c] using ((r.act (x := walk D ε.1) (y := fin y) e).sub (r.act (x := fin y) rfl)).mul (.of_form (word_forms p.mem ε))
      · simpa using (Near.of_form (sub_mem (mc (walk D ε.1)) (mc (fin y)))).mul (z ε (by simp [e, n]))
  suffices (Q + Y) ^ n * correspondenceCycle x w ∈ killed q w (D.length + n) g by simp only [S.eq]; exact this.2
  rw [add_pow, Finset.sum_mul]; refine sum_mem fun i lt => ?_
  rw [Finset.mem_range] at lt; rw [mul_right_comm, ← nsmul_eq_mul']; refine nsmul_mem ?_ _
  obtain low | high := le_or_gt i k
  · convert step .univ (core.mul (mul_mem_word (pow mQ i) (pow mY (n - i - Fintype.card C.Weyl)) rfl) rfl) (by rw [Finset.card_univ]; omega) (by simp) using 1
    rw [← pow_sub_mul_pow Y (show Fintype.card C.Weyl ≤ n - i by omega), Finset.card_univ]; ring
  obtain ⟨γ, p, near⟩ := h w e
  convert IsPower.killed (d := D.length + n) ⟨γ, p, fun ε => (((S.near _).pow _).mul (.of_form (word_forms core.mem ε))).trans (near ε)⟩ good maps idem big len
    (core.mul (pow mQ (k + 1))) (mul_mem_word (pow mQ (i - (k + 1))) (pow mY (n - i)) rfl) (by omega) using 1
  rw [← pow_sub_mul_pow Q (show k + 1 ≤ i from high)]; ext; simp [Q]; ring
end ArthurParameters.Satake
