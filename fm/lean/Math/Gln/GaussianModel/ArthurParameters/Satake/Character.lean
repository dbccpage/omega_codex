import Gln.GaussianModel.ArthurParameters.Satake.TwistedTraceDescent
import Gln.GaussianModel.ArthurParameters.Satake.SemiInfiniteFiltration
import Gln.GaussianModel.ArthurParameters.Satake.QuasiMinuscule

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Satake
open Matrix Cartan
open scoped Kronecker
variable {ι I m n k : Type} [Fintype ι] [DecidableEq ι] {C : Cartan ι} [Fintype I] [DecidableEq I] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {d : ℤ}
  {l : Level C} {V : Rep C m} {M : Mod C I} {q : ℕ}

def along (f : C.Weyl → Matrix k n (Frac ι)) : Matrix (C.Weyl × k) (C.Weyl × n) (Frac ι) := of fun y x => if y.1 = x.1 then f x.1 y.2 x.2 else 0

theorem along_mul (f : C.Weyl → Matrix k n (Frac ι)) (g : C.Weyl → Matrix n m _) : along f * along g = along fun w => f w * g w := by
  ext; simp [along, mul_apply, Fintype.sum_prod_type]

@[simp] theorem along_one : along (fun _ : C.Weyl => (1 : Matrix m m _)) = 1 := by ext; simp [along, one_apply, Prod.ext_iff, ite_and]

theorem along_mulVec (f : C.Weyl → Matrix k n (Frac ι)) (v w a) : (along f *ᵥ v) (w, a) = ∑ b, f w a b * v (w, b) := by
  simp [along, mulVec, dotProduct, Fintype.sum_prod_type]

theorem Cyc.absorb (T : Cyc q l) (S : l.Soergel M) (i) {ρ : I → I} (inv : ρ.Involutive) (ep : ∀ x, M.ep (ρ x) = M.ep x * fin (C.s i))
    (op : ∀ y x, M.op (ρ y) x = M.op y (ρ x)) (diff : ∀ d, ∀ v ∈ M.L d, (fun x => (v x - v (ρ x)) / M.ep x • wt (C.A i)) ∈ M.L (d - 1))
    {a} (h : IsMap M M 0 a) (fix : ∀ y x, a (ρ y) x = a y (ρ x)) : T.tr (M.tensor (l.word [.inl i])) (a ⊗ₖ 1) = (1 + q) * T.tr M a := by
  let e : Bool ≃ Sub [(.inl i : C.Node)] := (Equiv.prodUnique ..).symm.trans Sub.cons
  have ne (x) : M.ep x • wt (C.A i) ≠ 0 := (smul_ne_zero_iff_ne _).2 (wt_ne_zero (C.simple i))
  have neg (x) : M.ep (ρ x) • wt (C.A i) = -(M.ep x • wt (C.A i)) := by simp [ep, mul_smul, ← simple_wt]
  let E : Mod C Bool := ⟨(wordOf flat _).map e.symm, 0, by simp [Keeps]⟩
  have iso : Iso E (l.word [.inl i]) e := ⟨(Same.map _ e.symm).symm, by rintro (_ | _) (_ | _) <;> simp [Level.word, E, e, Node.aff]⟩
  have eE (b) : E.ep b = bif b then fin (C.s i) else 1 := by cases b <;> simp [E, e, wordOf, flat, Node.aff]
  have mE {d v} : v ∈ E.L d ↔ v false ∈ forms ι d ∧ (v false - fin (C.s i) • v true) / wt (C.A i) ∈ forms ι (d - 1) := by
    simp [E, e, Obj.mem_map, wordOf, Obj.mem_cons, Obj.mem_free, flat, Node.aff]
  have oE : (M.tensor E).op = M.op ⊗ₖ 1 := by ext; simp [Mod.tensor_op, E]
  clear_value E e
  have iso := (Iso.refl M).tensor iso
  have swap {d v} (m : v ∈ M.L d) : (v <| ρ ·) ∈ M.L d := Obj.congr (sub_mem m (M.right (wt_mem (C.A i)) (diff _ _ m))) (by simp [mul_div_cancel₀, ne])
  have top : (fun b => bif b then wt (C.A i) else 0) ∈ E.L 1 := mE.2 (by simp [← simple_wt, one_mem_forms])
  let j₀ : Matrix (I × Bool) I (Frac ι) := of fun y x => if (bif y.2 then ρ y.1 else y.1) = x then 1 else 0
  let j₁ : Matrix (I × Bool) I (Frac ι) := of fun y x => if ρ y.1 = x then bif y.2 then M.ep y.1 • wt (C.A i) else 0 else 0
  let p₀ : Matrix I (I × Bool) (Frac ι) := of fun y x => bif x.2 then 0 else if y = x.1 then 1 else 0
  let p₁ : Matrix I (I × Bool) (Frac ι) := of fun y x => (M.ep y • wt (C.A i))⁻¹ * bif x.2 then if ρ y = x.1 then -1 else 0 else if y = x.1 then 1 else 0
  have flip (x y) : ρ x = y ↔ x = ρ y := inv.eq_iff
  have comm {a} (k : Keeps M.toObj M.toObj a) (fix : ∀ y x, a (ρ y) x = a y (ρ x)) : let A := a ⊗ₖ (1 : Matrix Bool Bool (Frac ι))
      A * j₀ = j₀ * a ∧ A * j₁ = j₁ * a ∧ a * p₀ = p₀ * A ∧ a * p₁ = p₁ * A := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext ⟨y, _ | _⟩ x <;> simp [j₀, mul_apply, Fintype.sum_prod_type, fix]; simp [flip]
    · ext ⟨y, _ | _⟩ x <;> simp [j₁, mul_apply, Fintype.sum_prod_type, fix]; simp [flip, ← k.swap (· • wt (C.A i)), mul_comm]
    · ext y ⟨x, _ | _⟩ <;> simp [p₀, mul_apply, Fintype.sum_prod_type]
    · ext y ⟨x, _ | _⟩ <;> simp [p₁, mul_apply, Fintype.sum_prod_type, fix] <;> simp [flip, ← k.swap fun w => (w • wt (C.A i))⁻¹, mul_comm]
  obtain ⟨c₁, c₂, c₃, c₄⟩ := oE ▸ comm M.keeps op
  have a₀ : IsMap M (M.tensor E) 0 j₀ := ⟨⟨by rintro ⟨y, _ | _⟩ <;> simp [j₀, eE, ep], fun m => Obj.congr (sub_mem (Obj.pair_mem (v' := 1) (j := 0) m (mE.2 (by simp [one_mem_forms])) rfl)
    (Obj.pair_mem (diff _ _ m) top)) (by rintro ⟨y, _ | _⟩ <;> simp [j₀, Obj.pair, mulVec, dotProduct, ne])⟩, c₁⟩
  have a₁ : IsMap M (M.tensor E) 1 j₁ := ⟨⟨by rintro ⟨y, _ | _⟩ <;> simp [j₁, eE, ep], fun m => Obj.congr (Obj.pair_mem (swap m) top rfl)
    (by rintro ⟨y, _ | _⟩ <;> simp [j₁, Obj.pair, mulVec, dotProduct, mul_comm])⟩, c₂⟩
  have b₀ : IsMap (M.tensor E) M 0 p₀ := ⟨⟨by rintro y ⟨x, _ | _⟩ <;> simp +contextual [p₀, eE], fun m => Obj.of_pair (p₀.mulVecLin.restrictScalars ℂ) _ m fun _ p r =>
    Obj.congr (M.right' (mE.1 r).1 p) (by simp [p₀, Obj.pair, mulVec, dotProduct, Fintype.sum_prod_type, mul_comm])⟩, c₃⟩
  have b₁ : IsMap (M.tensor E) M (-1) p₁ := ⟨⟨by simp [p₁, eE, ne, forall_and, ep, mul_assoc, ← map_mul], fun m => Obj.of_pair (p₁.mulVecLin.restrictScalars ℂ) _ m fun _ p r =>
    Obj.congr (add_mem (M.right' (mE.1 r).1 (diff _ _ p)) (M.right (mE.1 r).2 (swap p))) fun x => by
      simp [p₁, Obj.pair, mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_add_distrib, ep, mul_smul, smul_sub]; ring⟩, c₄⟩
  have S' := (S.append _).iso iso
  have := T.cyclic S' (S.append _) (IsMap.one.submatrix iso (.refl _)) ((h.kron_one _).submatrix (.refl _) iso) rfl
  have sum : a ⊗ₖ (1 : Matrix Bool Bool (Frac ι)) = j₀ * (a * p₀) + j₁ * (a * p₁) := by
    simp only [← Matrix.mul_assoc]; simp only [← (comm h.1.keeps fix).1, ← (comm h.1.keeps fix).2.1, Matrix.mul_assoc, ← mul_add]
    refine (mul_one _).symm.trans (congrArg _ ?_)
    ext ⟨y, _ | _⟩ ⟨x, _ | _⟩ <;> simp only [Matrix.add_apply, mul_apply, j₀, j₁, of_apply, ite_mul, zero_mul, Finset.sum_ite_eq] <;> simp [p₀, p₁, neg, ne, one_apply, inv _, ite_add_ite]
  have one : p₀ * j₀ = 1 ∧ p₁ * j₁ = 1 := by
    constructor <;> ext <;> simp [mul_apply, Fintype.sum_prod_type, p₀, p₁, Finset.sum_add_distrib] <;> simp [j₀, j₁, neg, ne, one_apply, inv _, apply_ite]
  trans T.tr (M.tensor E) (a ⊗ₖ 1)
  · rw [zpow_zero, one_mul] at this; convert this using 2 <;> rw [submatrix_mul_equiv] <;> ext <;> simp [one_apply]
  rw [sum, map_add, T.cyclic S S' a₀ (h.mul b₀ rfl) rfl, T.cyclic S S' a₁ (h.mul b₁ rfl) rfl]; simp [Matrix.mul_assoc, one, add_mul]

namespace Level

variable (l V) in
abbrev S : Mod C (C.Weyl × m) := (flag C).tensor (l.Z V)

theorem mem_S {v} : v ∈ (l.S V).L d ↔ ∀ a, (fun w => v (w, a)) ∈ classes C (d - ht (V.wt a)) := Obj.mem_tensor_free

theorem flag_kron (A : Matrix k n (Frac ι)) : (flag C).kron 1 A = along (fin · • A) := by ext; simp [along, one_apply, Obj.kron]

theorem S_op : (l.S V).op = along (fin · • l.op V) := by rw [← flag_kron]; ext; simp [Mod.tensor_op]

theorem isHom_along {f : C.Weyl → Matrix m m (Frac ι)} (h : ∀ a b, (f · a b) ∈ classes C (ht (V.wt b) + d - ht (V.wt a))) : IsHom (l.S V).toObj (l.S V).toObj d (along f) :=
  ⟨by simp +contextual [along], fun {i _} p => mem_S.2 fun a => by
    convert sum_mem (t := .univ) fun b _ => mul_mem_classes (d := i + d - ht (V.wt a)) (h a b) (mem_S.1 p b); simp [along_mulVec]⟩

variable (l) in
theorem isMap_along {A} (h : V.Maps V A) : IsMap (l.S V) (l.S V) 0 (along fun _ => cst ι A) := (IsMap.one.kron (l.isMap_cst h) rfl).congr (by simp [flag_kron])

theorem exists_along {A} (h : IsMap (l.S V) (l.S V) d A) (le : d ≤ 0) : ∃ B, V.Maps V B ∧ A = along (fun _ => cst ι B) ∧ (d < 0 → B = 0) := by
  obtain ⟨f, rfl⟩ : ∃ f, A = along f := ⟨fun w => of fun a b => A (w, a) (w, b), Matrix.ext fun ⟨v, a⟩ ⟨w, b⟩ => by
    by_cases e : v = w <;> simp [along, e]; exact by_contra fun ne => e (by simpa using congr($(h.1.ep _ _ ne).lin))⟩
  have m (a b) : (f · a b) ∈ classes C (ht (V.wt b) + d - ht (V.wt a)) := by
    simpa [along_mulVec] using mem_S.1 (h.1.maps (i := ht (V.wt b)) (v := fun x => if x.2 = b then 1 else 0) (mem_S.2 fun c =>
      const_mem_classes (r := if c = b then 1 else 0) (by by_cases e : c = b <;> simp [e, one_mem_forms]))) a
  have c := h.2; rw [S_op, along_mul, along_mul] at c
  have k (w) := exists_cst (l := l) (V := V) (A := (fin w)⁻¹ • f w) ⟨isHom_free.2 fun a b => smul_mem_forms _ ((m a b).1 w), MulAction.injective (fin w) <| by
    simp only [act_mul, smul_inv_smul]; ext a b; simpa [along] using congr($c (w, a) (w, b))⟩ le
  simp only [inv_smul_eq_iff, act_cst] at k; choose B p e z using k
  refine ⟨B 1, p 1, congrArg _ (funext fun w => ?_), z 1⟩
  obtain lt | rfl := le.lt_or_eq
  · simp [e, z _ lt]
  ext a b; by_cases k : V.wt a = V.wt b
  · obtain ⟨c, k⟩ := classes_zero (by simpa [k] using m a b); rw [← e, k, k]
  · simp [e, of_not_not (mt (p _).wt k)]

variable (l V) in
theorem isHom_twist : IsHom (l.S V).toObj (l.S V).toObj 0 (along (l.twist V)) ∧ IsHom (l.S V).toObj (l.S V).toObj 0 (along fun w => fin w • l.twist V w⁻¹) :=
  ⟨isHom_along (by simpa using l.twist_mem V), isHom_along fun a b => by simpa using inv_mem_classes (l.twist_mem V a b)⟩

variable (l V) in
theorem twist_comm (w) : fin w • l.op V * fin w • l.twist V w⁻¹ = fin w • l.twist V w⁻¹ * l.op V := by simpa using congr(fin w • $((l.isTwist V w⁻¹).comm))

variable (l) in
theorem exists_poincare : ∃ (p : ℝ → ℝ) (d : ℤ), (∀ q > 0, q ^ d ≤ p q) ∧ ∀ {m : Type} [Fintype m] [DecidableEq m] (V : Rep C m) (b), ∃ F : Frame l ((l.S V).side b),
    ∀ (q : ℝ) g A, V.Maps V A → F.chi q g ((l.S V).turn b (along fun _ => cst ι A)) = p q * (V.torus g * A).trace := by
  obtain ⟨F⟩ := (soergel_flag l).frame false
  rw [Obj.turn_one] at F
  have mem := isHom_free.1 (F.right.mul F.left (d := 0)).1
  have idem : (F.V * F.U).map origin * (F.V * F.U).map origin = (F.V * F.U).map origin := by
    nth_rw 3 [show F.V * F.U = F.V * F.U * (F.V * F.U) by rw [Matrix.mul_assoc, ← Matrix.mul_assoc F.U, F.mul, Matrix.one_mul]]
    generalize F.V * F.U = π at mem; ext; simp [mul_apply, origin_mul (mem ..) (mem ..)]
  choose r e _ using fun d => exists_block_trace idem (F.deg · = d) fun a b ne => by have := mt (origin_eq_zero (mem a b)) ne; omega
  have sum (q : ℂ) : ∑ k, q ^ F.deg k * origin ((F.V * F.U) k k) = ∑ d ∈ .image F.deg .univ, q ^ d * r d :=
    (Finset.sum_image' _ fun k _ => by rw [← e, Finset.mul_sum]; exact Finset.sum_congr rfl (by simp +contextual)).symm
  obtain ⟨d, md, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((sum 1).symm.trans_ne (by
    simp only [_root_.one_zpow, one_mul, ← map_sum]; change origin (F.V * F.U).trace ≠ 0; rw [trace_mul_comm, F.mul]; rw [trace_one, ← nsmul_one, map_nsmul]; simp))
  refine ⟨fun q => ∑ d ∈ .image F.deg .univ, q ^ d * r d, d, fun q pos => .trans (le_mul_of_one_le_right (by positivity) (by simpa [Nat.one_le_iff_ne_zero] using ne))
    (Finset.single_le_sum (f := fun d => q ^ d * r d) (fun _ _ => by positivity) md), fun {m} _ _ V b => ?_⟩
  let N := ((flag C).side false).tensor (l.Z V)
  have z : (flag C).turn false (0 : Matrix C.Weyl _ _) = 0 := by ext; simp [Obj.turn]
  have iso : Iso (.central C (fun x : F.X × m => F.deg x.1 + ht (V.wt x.2)) (1 ⊗ₖ l.op V)) ((Mod.central C F.deg 0).tensor (l.Z V)) (.refl _) :=
    ⟨⟨by simp, by simp [Obj.mem_free_tensor, Obj.mem_free, sub_sub]⟩, by simp [Mod.tensor_op]⟩
  have left : IsMap _ N 0 (F.U ⊗ₖ 1) := (IsMap.kron_one (M := .central C F.deg 0) ⟨F.left.1, by simp [z]⟩ _).submatrix iso (.refl _)
  have right : IsMap N _ 0 (F.V ⊗ₖ 1) := (IsMap.kron_one (M' := .central C F.deg 0) ⟨F.right.1, by simp [z]⟩ _).submatrix (.refl _) iso
  have mN {d v} : v ∈ N.L d ↔ v ∈ (l.S V).L d := by simp [N, Obj.mem_tensor_free, Mod.mem_side, view]
  have oN : N.op = along fun _ => l.op V := by ext; simp [N, Mod.tensor_op, z, along, one_apply]
  have turn (f : C.Weyl → Matrix m m _) : (l.S V).turn b (along f) = along fun w => (view b (fin w))⁻¹ • f w := by ext; simp [Obj.turn, along]
  obtain ⟨σ, τ, s, t, inv, conj⟩ : ∃ σ τ, IsMap ((l.S V).side b) N 0 σ ∧ IsMap N ((l.S V).side b) 0 τ ∧ σ * τ = 1 ∧
      ∀ A, V.Maps V A → σ * along (fun _ => cst ι A) = along (fun _ => cst ι A) * σ := by
    cases b
    · have mS {d v} : v ∈ ((l.S V).side false).L d ↔ v ∈ (l.S V).L d := by simp [Mod.mem_side, view]
      exact ⟨_, _, ⟨⟨by simp [N], fun m => mN.2 ((l.isHom_twist V).1.maps (mS.1 m))⟩, by rw [Mod.side_op, S_op, turn]; simp [oN, along_mul, view, (l.isTwist V _).comm]⟩,
        ⟨⟨by simp [N], fun m => mS.2 ((l.isHom_twist V).2.maps (mN.1 m))⟩, by rw [Mod.side_op, S_op, turn]; simp [oN, along_mul, view, twist_comm]⟩,
        by simp [along_mul, twist_inv], fun A h => by simp [along_mul, ((l.isTwist V _).natural h).eq]⟩
    let σ : Matrix (C.Weyl × m) _ (Frac ι) := of fun y x => if (y.1⁻¹, y.2) = x then 1 else 0
    have hσ (v y) : (σ *ᵥ v) y = v (y.1⁻¹, y.2) := by simp [σ, mulVec, dotProduct]
    have c (A : Matrix m m _) : σ * along (fun _ => A) = along (fun _ => A) * σ := ext_iff_mulVec.2 fun v => by ext ⟨_, _⟩; simp only [← mulVec_mulVec, hσ, along_mulVec]
    refine ⟨σ, σ, ⟨⟨by simp [N], fun m => mN.2 (mem_S.2 fun a => ?_)⟩, ?_⟩, ⟨⟨by simp [N], fun m => Mod.mem_side.2 (mem_S.2 fun a => ?_)⟩, ?_⟩,
      ext_iff_mulVec.2 fun v => by ext; simp [← mulVec_mulVec, hσ], fun A _ => c _⟩
    · simpa [hσ, view] using inv_mem_classes (mem_S.1 (Mod.mem_side.1 m) a)
    · rw [Mod.side_op, S_op, turn]; simp [oN, view, c]
    · simpa [hσ, view] using inv_mem_classes (mem_S.1 (mN.1 m) a)
    · rw [Mod.side_op, S_op, turn]; simp [oN, view, c]
  refine ⟨{ ν := fun x : F.X × m => V.wt x.2, left := t.mul left, right := right.mul s
            tri := fun y x le => by simp [l.tri V _ _ le, one_apply, Prod.ext_iff]; grind
            mul := by simp [Matrix.mul_assoc τ, ← Matrix.mul_assoc _ _ σ, ← mul_kronecker_mul, F.mul, mul_eq_one_comm.1 inv] }, fun q g A h => ?_⟩
  simp only [Frame.chi, turn, act_cst]
  rw [Matrix.mul_assoc _ σ, conj A h, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc σ, inv, show along _ = (1 : Matrix C.Weyl C.Weyl (Frac ι)) ⊗ₖ cst ι A by ext; simp [along, one_apply]]
  simp [← mul_kronecker_mul, weigh, ← sum, trace, DualRep.torus, Finset.sum_mul_sum, Fintype.sum_prod_type, origin_mul (mem ..) (const_mem_forms _ fun _ => rfl), mul_mul_mul_comm]

variable (l) in
def poincare : ℝ → ℝ := l.exists_poincare.choose

variable (l) in
theorem poincare_pos {q : ℝ} (pos : 0 < q) : 0 < l.poincare q ∧ 1 ≤ l.poincare q * l.poincare q⁻¹ := by
  obtain ⟨d, le, -⟩ := l.exists_poincare.choose_spec
  have p := (zpow_pos pos d).trans_le (le q pos)
  exact ⟨p, .trans (by simp [(zpow_pos pos d).ne']) (mul_le_mul (le q pos) (le q⁻¹ (by positivity)) (by positivity) p.le)⟩

variable (l V) in
theorem exists_frame (b) : ∃ F : Frame l ((l.S V).side b), ∀ (q : ℝ) g A, V.Maps V A → F.chi q g ((l.S V).turn b (along fun _ => cst ι A)) = l.poincare q * (V.torus g * A).trace :=
  l.exists_poincare.choose_spec.choose_spec.2 V b

variable (l V) in
abbrev S' : Mod C (C.Weyl × m) := ⟨(l.S V).toObj, along fun _ => l.op V, by simp +contextual [Keeps, along]⟩

variable (l V) in
theorem exists_swap : ∃ σ τ, IsMap (l.S V) (l.S' V) 0 σ ∧ IsMap (l.S' V) (l.S V) 0 τ ∧ σ * τ = 1 ∧
    ∀ A, V.Maps V A → σ * along (fun _ => cst ι A) = along (fun _ => cst ι A) * σ :=
  ⟨_, _, ⟨(l.isHom_twist V).1, by simp [S_op, along_mul, (l.isTwist V _).comm]⟩, ⟨(l.isHom_twist V).2, by simp [S_op, along_mul, twist_comm]⟩,
    by simp [along_mul, twist_inv], fun A h => by simp [along_mul, ((l.isTwist V _).natural h).eq]⟩

theorem Good.soergel' (h : l.Good V) : l.Soergel (l.S' V) := (h.out _ (fun α => ⟨_, isRefl_flag α⟩) (soergel_flag l)).iso (e := .prodComm ..)
  ⟨⟨by simp, by simp [Obj.mem_free_tensor, Obj.mem_tensor_free]⟩, by simp [Mod.tensor_op, along, one_apply]⟩

theorem Good.soergel (h : l.Good V) : l.Soergel (l.S V) := let ⟨_, _, s, t, e, _⟩ := l.exists_swap V; (h.soergel'.via t s rfl).congr (mul_eq_one_comm.1 e)

variable (l) in
theorem exists_planeWave_trace_eq_chi (ne : q ≠ 0) (g) : ∃ T : Cyc q l, (∀ u, T.tr (l.word u) 1 = (u.reverse.map (periodic q)).prod (shiftCharacter q g) 1) ∧
    ∀ {I : Type} [Fintype I] [DecidableEq I] {M : Mod C I} (F : Frame l (M.side true)) {a}, IsMap M M 0 a → T.tr M a = F.chi q g (M.turn true a) := by
  have ne : (q : ℂ) ≠ 0 := by simpa
  have ex {I : Type} [Fintype I] [DecidableEq I] (M : Mod C I) : ∃ t : _ →ₗ[ℂ] ℂ, ∀ (F : Frame l (M.side true)) {a}, IsMap M M 0 a → t a = F.chi q g (M.turn true a) := by
    obtain e | ⟨⟨G⟩⟩ := isEmpty_or_nonempty (Frame l (M.side true)); · simp
    obtain ⟨t, e⟩ := exists_linear ⊤ (G.chi q g <| M.turn true ·) fun c a b _ _ => by
      rw [show M.turn true (c • a + b) = c • M.turn true a + M.turn true b by ext; simp [Obj.turn]]
      simp [Frame.chi, weigh, Matrix.mul_add, Matrix.add_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm c]
    exact ⟨t, fun F a h => by simpa [e] using F.cyclic (g := g) G ne .one (h.side true)⟩
  choose t e using @ex
  have frame {I : Type} [Fintype I] [DecidableEq I] {M : Mod C I} (S : l.Soergel M) : Frame l (M.side true) := M.turn_one ▸ (S.frame true).some
  refine ⟨⟨t, fun m n a b _ => ?_⟩, fun u => ?_, e _⟩
  · rw [e _ (frame n) (a.mul b), e _ (frame m) (b.mul a), ← a.1.keeps.turn_mul, ← b.1.keeps.turn_mul]; exact Frame.cyclic _ _ ne (a.side _) (b.side _)
  obtain ⟨S, k⟩ := exists_base u
  obtain ⟨F, f⟩ := S.exists_frame l
  refine (e _ F .one).trans ((f _ _ 1 1 .one .one .one).trans (.trans (b := ∑ x : Sub u, (q : ℂ) ^ semi.codim u x.1 * shiftCharacter q g (walk u x.1)⁻¹) ?_ ?_))
  · have e (ν : ι → ℤ) (S : Finset ι) : (q : ℂ) ^ ∑ i ∈ S, ν i = ∏ i ∈ S, (q : ℂ) ^ ν i := by induction S using Finset.induction <;> simp [*, zpow_add₀ ne]
    simp [weigh, S.vu, k, shiftCharacter, value, ht, zpow_sub₀ ne, div_zpow, e, -AffWeyl.inv_shift, div_mul_eq_mul_div, mul_div_assoc]
  clear * - ne; generalize shiftCharacter q g = φ
  induction u generalizing φ with
  | nil => simp [Half.codim]
  | cons s u ih =>
    rw [List.reverse_cons, List.map_append, List.prod_append, Module.End.mul_apply, ← ih, Sub.sum_cons, ← Finset.sum_add_distrib]; congr! 1 with x
    have : semi.Low s (walk u x.1) ↔ ((walk u x.1)⁻¹ • s.aff).root.Pos := .rfl
    by_cases p : semi.Low s (walk u x.1) <;> simp [Half.codim, periodic, ← this, p, zpow_add_one₀ ne, -AffRoot.smul_root] <;> ring

theorem acts_of_absorb (S : l.Soergel M) (big : 1 < q) {A} (a : IsMap M M 0 A) (G : Frame l (M.side true))
    (absorb : ∀ (T : Cyc q l) (i), T.tr (M.tensor (l.word [.inl i])) (A ⊗ₖ 1) = (1 + q) * T.tr M A) : Acts q l M A fun g => G.chi q g (M.turn true A) := by
  let op {F : Type} [AddCommGroup F] [Module ℂ F] (B : C.Node → Module.End ℂ F) := Finsupp.linearCombination ℂ fun u : List C.Node => (u.reverse.map B).prod
  obtain ⟨c, hc⟩ := ((S.left a rfl).congr (mul_one _)).counts S big
  have step (L : List ι) : ∃ c', Counts q l M ((q : ℂ) ^ L.length • A) c' ∧
      ∀ (F : Type) [AddCommGroup F] [Module ℂ F] (B : C.Node → Module.End ℂ F), op B c' = (L.map fun i => B (.inl i) - 1).prod * op B c := by
    induction L with
    | nil => exact ⟨c, by simpa, by simp⟩
    | cons i L ih =>
    obtain ⟨c', p, e⟩ := ih
    refine ⟨c'.mapDomain (· ++ [.inl i]) - c', fun T => ?_, fun F _ _ B => ?_⟩
    · have := p ⟨fun M => T.tr (M.tensor (l.word [.inl i])) ∘ₗ ⟨⟨(· ⊗ₖ 1), fun _ _ => add_kronecker ..⟩, fun _ _ => smul_kronecker ..⟩, fun m n a b e => by
        simpa [← mul_kronecker_mul] using T.cyclic (m.append _) (n.append _) (a.kron_one (l.word [.inl i])) (b.kron_one _) e⟩
      have word (u) : T.tr ((l.word u).tensor (l.word [.inl i])) 1 = T.tr (l.word (u ++ [.inl i])) 1 := by
        simpa only [submatrix_mul_equiv, mul_one, submatrix_one_equiv, zpow_zero, one_mul] using T.cyclic (l.soergel_word _) ((l.soergel_word u).append [.inl i])
          (IsMap.one.submatrix (.refl _) (l.iso_append ..)) (IsMap.one.submatrix (l.iso_append ..) (.refl _)) rfl
      rw [map_sub, ← p T, Finsupp.linearCombination_mapDomain]
      simp only [map_smul] at this ⊢; simp [absorb, word] at this
      rw [Function.comp_def, ← this, List.length_cons, smul_eq_mul, smul_eq_mul]; ring
    · rw [List.map_cons, List.prod_cons, mul_assoc, ← e]; simp [op, sub_mul, Finsupp.linearCombination_mapDomain]; simp [Finsupp.linearCombination_apply, Finsupp.mul_sum]
  choose c' p e using step
  have ne : ∑ w : C.Weyl, (q : ℂ) ^ (reduced w).length ≠ 0 := by norm_cast; exact (Finset.sum_pos (fun _ _ => by positivity) Finset.univ_nonempty).ne'
  have count : Counts q l M A ((∑ w : C.Weyl, (q : ℂ) ^ (reduced w).length)⁻¹ • ∑ w : C.Weyl, c' (reduced w)) := fun T => by
    simp [← p _ T, ← Finset.sum_mul, ne]
  have app {F : Type} [AddCommGroup F] [Module ℂ F] (B c) (f : F) : op B c f = c.linearCombination ℂ fun u => (u.reverse.map B).prod f :=
    Finsupp.apply_linearCombination ℂ (LinearMap.applyₗ f) ..
  refine ⟨_, count, fun F _ _ B g f form => ?_⟩
  obtain ⟨T, word, chi⟩ := l.exists_planeWave_trace_eq_chi (q := q) (by omega) g
  have := (chi G a).symm.trans (count T)
  simp only [word] at this
  have one (c) : op (periodic q) c (shiftCharacter q g) (1 : C.AffWeyl) = c.linearCombination ℂ fun u => (u.reverse.map (periodic q)).prod (shiftCharacter q g) 1 := by
    rw [app]; exact Finsupp.apply_linearCombination ℂ (LinearMap.proj (1 : C.AffWeyl)) ..
  dsimp only; rw [← app, this, ← one]
  simp only [map_smul, map_sum, e, ← Finset.sum_mul, LinearMap.smul_apply, Pi.smul_apply, smul_assoc, Module.End.mul_apply, app]; congr 1
  change around B _ = around (periodic q) _ (1 : C.AffWeyl) • f
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, form.eigen, Finset.sum_apply, Finset.sum_smul, Pi.smul_apply, smul_assoc]

theorem _root_.ArthurParameters.Satake.Acts.swap {N : Mod C n} {i j A B z} (h : Acts q l N (A * B) z) (p : l.Soergel M) (r : l.Soergel N) (a : IsMap M N i A) (b : IsMap N M j B) (e : j + i = 0) :
    Acts q l M (B * A) fun g => (q : ℂ) ^ j * z g :=
  let ⟨c, count, eig⟩ := h; ⟨(q : ℂ) ^ j • c, fun T => by simp [T.cyclic r p b a e, count T], fun F _ _ B g f form => by rw [map_smul, eig F B g f form, mul_smul]⟩

theorem Good.acts (good : l.Good V) (big : 1 < q) {A} (h : V.Maps V A) : Acts q l (l.S V) (along fun _ => cst ι A) fun g => l.poincare q * (V.torus g * A).trace := by
  have S := good.soergel'
  obtain ⟨σ, τ, s, t, inv, comm⟩ := l.exists_swap V
  have e : σ * (along (fun _ => cst ι A) * τ) = along fun _ => cst ι A := by rw [← mul_assoc, comm A h, mul_assoc, inv, mul_one]
  have a : IsMap _ _ 0 _ := (s.mul ((l.isMap_along h).mul t rfl) rfl).congr e
  obtain ⟨F, val⟩ := l.exists_frame V true
  obtain ⟨G⟩ := S.frame true
  rw [Obj.turn_one] at G
  have b : IsMap _ _ 0 _ := (l.isMap_along h).mul t
  have e' : along (fun _ => cst ι A) * τ * σ = along fun _ => cst ι A := by rw [mul_assoc, mul_eq_one_comm.1 inv, mul_one]
  have := acts_of_absorb S big a G fun T i => T.absorb S i (ρ := fun x => (x.1 * C.s i, x.2)) (fun _ => by simp [mul_assoc]) (by simp) (by simp [along, ← eq_mul_inv_iff_mul_eq])
    (fun d v m => mem_S.2 fun b => by simpa [sub_right_comm, mul_smul, smul_sub] using inv_mem_classes (diff_mem_classes (C.simple i) (inv_mem_classes (mem_S.1 m b))))
    a (by simp [along, ← eq_mul_inv_iff_mul_eq])
  rw [← e] at this
  convert this.swap good.soergel S s b rfl using 1
  · exact e'.symm
  ext g
  rw [← b.1.keeps.turn_mul, F.cyclic G (by simp; omega) (s.side _) (b.side _), s.1.keeps.turn_mul, e', ← val q g A h]; simp

end Level
end ArthurParameters.Satake
