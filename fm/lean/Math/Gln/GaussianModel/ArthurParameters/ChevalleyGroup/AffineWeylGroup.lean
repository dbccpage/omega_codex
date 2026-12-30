import Gln.GaussianModel.ArthurParameters.ChevalleyGroup.RootSystem
import Mathlib.Data.Set.Finite.List

set_option backward.isDefEq.respectTransparency false
attribute [-simp] zsmul_eq_mul nsmul_eq_mul
noncomputable section
namespace ArthurParameters.Cartan
open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

@[ext] structure AffRoot (C : Cartan ι) where
  root : C.Root
  level : ℤ

@[ext] structure AffWeyl (C : Cartan ι) where
  shift : ι → ℤ
  lin : C.Weyl

variable {C : Cartan ι} (a b : C.AffRoot) (v w : C.AffWeyl)

namespace AffWeyl
instance instMul : Mul C.AffWeyl := ⟨fun v w => ⟨v.shift + v.lin.co w.shift, v.lin * w.lin⟩⟩
instance instOne : One C.AffWeyl := ⟨0, 1⟩
instance instInv : Inv C.AffWeyl := ⟨fun w => ⟨-w.lin⁻¹.co w.shift, w.lin⁻¹⟩⟩
@[simp] theorem mul_shift : (v * w).shift = v.shift + v.lin.co w.shift := rfl
@[simp] theorem mul_lin : (v * w).lin = v.lin * w.lin := rfl
@[simp] theorem one_shift : (1 : C.AffWeyl).shift = 0 := rfl
@[simp] theorem one_lin : (1 : C.AffWeyl).lin = 1 := rfl
@[simp] theorem inv_shift : w⁻¹.shift = -w.lin⁻¹.co w.shift := rfl
@[simp] theorem inv_lin : w⁻¹.lin = w.lin⁻¹ := rfl
instance instGroup : Group C.AffWeyl where
  mul_assoc _ _ _ := by ext1 <;> simp [add_assoc, mul_assoc]
  one_mul _ := by ext1 <;> simp
  mul_one _ := by ext1 <;> simp
  inv_mul_cancel _ := by ext1 <;> simp
end AffWeyl

namespace AffRoot
instance : SMul C.AffWeyl C.AffRoot := ⟨fun w a => ⟨w.lin • a.root, a.level + w.lin.wt a.root.wt ⬝ᵥ w.shift⟩⟩
instance instNeg : Neg C.AffRoot := ⟨fun a => ⟨-a.root, -a.level⟩⟩
@[simp] theorem smul_root : (w • a).root = w.lin • a.root := rfl
@[simp] theorem smul_level : (w • a).level = a.level + w.lin.wt a.root.wt ⬝ᵥ w.shift := rfl
@[simp] theorem neg_root : (-a).root = -a.root := rfl
@[simp] theorem neg_level : (-a).level = -a.level := rfl
instance : MulAction C.AffWeyl C.AffRoot where
  one_smul _ := by ext1 <;> simp
  mul_smul _ _ _ := by ext1 <;> simp [mul_smul]; ring
instance : InvolutiveNeg C.AffRoot where neg_neg _ := by ext1 <;> simp
@[simp] theorem smul_neg : w • -a = -(w • a) := by ext1 <;> simp [add_comm]

def refl : C.AffWeyl := ⟨a.level • a.root.co, a.root.refl⟩

@[simp] theorem refl_shift : a.refl.shift = a.level • a.root.co := rfl
@[simp] theorem refl_lin : a.refl.lin = a.root.refl := rfl
theorem refl_level : (a.refl • b).level = b.level - a.level * (b.root.wt ⬝ᵥ a.root.co) := by simp [Root.refl_wt]; ring
@[simp] theorem refl_self : a.refl • a = -a := AffRoot.ext rfl (by rw [refl_level]; simp; ring)
@[simp] theorem refl_mul_self : a.refl * a.refl = 1 := by ext1 <;> simp [Root.refl_co]; module
@[simp] theorem refl_inv : a.refl⁻¹ = a.refl := inv_eq_of_mul_eq_one_left a.refl_mul_self
@[simp] theorem refl_refl : a.refl • a.refl • b = b := by simp [smul_smul]
@[simp] theorem refl_neg : (-a).refl = a.refl := by ext1 <;> simp
theorem refl_smul : (w • a).refl = w * a.refl * w⁻¹ :=
  eq_mul_inv_of_mul_eq (AffWeyl.ext (by simp [Root.refl_co]; module) (by simp [Root.refl_smul]))

def Pos : Prop := 0 < a.level ∨ a.level = 0 ∧ a.root.Pos

variable {a} in
@[simp] theorem neg_pos : (-a).Pos ↔ ¬a.Pos := by by_cases h : a.root.Pos <;> simp [Pos, h] <;> omega

variable (C) in
theorem exists_height : ∃ M : ℤ, ∀ a : C.AffRoot, a.Pos ↔ 0 < M * a.level + a.root.wt ⬝ᵥ C.reg := by
  obtain ⟨M, h⟩ := Finite.exists_le fun α : C.Root => |α.wt ⬝ᵥ C.reg|
  have key (a : C.AffRoot) : a.Pos → 0 < (M + 1) * a.level + a.root.wt ⬝ᵥ C.reg := by
    have := abs_le.1 (h a.root)
    rintro (p | ⟨e, p⟩)
    · nlinarith
    · simpa [e, Root.Pos] using p
  refine ⟨M + 1, fun a => ⟨key a, fun p => by_contra fun q => ?_⟩⟩
  have := key _ (neg_pos.2 q)
  simp at this; omega
end AffRoot

def Root.IsHighest (θ : C.Root) : Prop := ∀ β : C.Root, β.wt - θ.wt ∈ C.cone → β = θ

theorem zsmul_mem_cone {μ} (h : μ ∈ C.cone) {k : ℤ} (p : 0 ≤ k) : k • μ ∈ C.cone := by
  lift k to ℕ using p
  exact natCast_zsmul μ k ▸ nsmul_mem h k

namespace Root
theorem exists_highest (α : C.Root) : ∃ θ : C.Root, θ.IsHighest ∧ θ.wt - α.wt ∈ C.cone := by
  obtain ⟨θ, m, h⟩ := Set.exists_max_image {θ : C.Root | θ.wt - α.wt ∈ C.cone} (·.wt ⬝ᵥ C.reg) (Set.toFinite _) ⟨α, by simp⟩
  refine ⟨θ, fun β p => wt_injective (by_contra fun ne => ?_), m⟩
  exact (h β (by simpa using add_mem p (show _ ∈ C.cone from m))).not_gt (by simpa using cone_pos C.A_reg_pos p (sub_ne_zero.2 ne))

variable {θ β : C.Root} (h : θ.IsHighest)
include h

theorem IsHighest.pos : θ.Pos := by_contra fun p =>
  θ.neg_ne (h _ (by simpa [sub_eq_add_neg] using add_mem (neg_pos.2 p).mem_cone (neg_pos.2 p).mem_cone))

theorem IsHighest.nonneg (p : β.Pos) : 0 ≤ β.wt ⬝ᵥ θ.co := not_lt.1 fun l => by
  have q : θ.wt ⬝ᵥ β.co < 0 := by simpa using pairing_pos (α := -β) (β := θ) (by simpa)
  have := h (β.refl • θ) (by simpa [refl_wt] using zsmul_mem_cone p.mem_cone (neg_nonneg.2 q.le))
  simpa [refl_wt, q.ne, β.wt_ne_zero] using congr(($this).wt)

theorem IsHighest.le_one (ne : β ≠ θ) : β.wt ⬝ᵥ θ.co ≤ 1 := not_lt.1 fun l => by
  have e : θ.wt ⬝ᵥ β.co = 1 := by have := pairing_pos (one_pos.trans l); have := mt (eq_of_two_le l) ne; omega
  have p : (β.refl • θ).Pos := by_contra fun q => ne (h β (by simpa [refl_wt, e] using (neg_pos.2 q).mem_cone))
  have := h (-(θ.refl • β)) (by
    convert add_mem p.mem_cone (zsmul_mem_cone h.pos.mem_cone (k := β.wt ⬝ᵥ θ.co - 2) (by omega)) using 1
    simp [refl_wt, e]; module)
  exact ne (by simpa using congr(θ.refl • $this))
end Root

variable (C) in
abbrev Node := ι ⊕ {θ : C.Root // θ.IsHighest}

instance : Fintype {θ : C.Root // θ.IsHighest} := .ofFinite _

namespace Node
variable (s : C.Node)

def aff : C.Node → C.AffRoot
  | .inl i => ⟨C.simple i, 0⟩
  | .inr θ => ⟨-θ.1, 1⟩

abbrev refl : C.AffWeyl := s.aff.refl

@[simp] theorem pos : s.aff.Pos := by cases s <;> simp [aff, AffRoot.Pos]

theorem smul_pos (a : C.AffRoot) (p : a.Pos) (ne : a ≠ s.aff) : (s.refl • a).Pos := by
  obtain ⟨β, l⟩ := a
  rw [AffRoot.Pos, AffRoot.refl_level]
  obtain i | ⟨θ, h⟩ := s
  · simp only [aff, zero_mul, sub_zero]
    exact p.imp_right fun p => ⟨p.1, p.2.smul fun e => ne (AffRoot.ext e p.1)⟩
  change 0 < l ∨ l = 0 ∧ β.Pos at p
  suffices 0 < l + β.wt ⬝ᵥ θ.co ∨ l + β.wt ⬝ᵥ θ.co = 0 ∧ (θ.refl • β).Pos by simpa [aff]
  obtain p | ⟨rfl, p⟩ := p
  · obtain rfl | e := eq_or_ne (-β) θ
    · have : l ≠ 1 := by simpa [aff] using ne
      simp [Root.neg_pos.1 h.pos]; omega
    have : -(β.wt ⬝ᵥ θ.co) ≤ 1 := by simpa using h.le_one e
    refine or_iff_not_imp_left.2 fun q => ⟨by omega, by_contra fun r => e (h _ ?_)⟩
    convert (Root.neg_pos.2 r).mem_cone using 1
    simp [Root.refl_wt, show β.wt ⬝ᵥ θ.co = -1 by omega]; abel
  · simpa using (h.nonneg p).lt_or_eq.imp_right fun e => And.intro e.symm (show (θ.refl • β).Pos by simpa [Root.Pos, Root.refl_wt, ← e] using p)
end Node

namespace AffWeyl
variable {w} in
theorem pos_of_nodes (h : ∀ s : C.Node, (w • s.aff).Pos) {a : C.AffRoot} (p : a.Pos) : (w • a).Pos := by
  obtain ⟨M, e⟩ := AffRoot.exists_height C
  obtain ⟨ν, e⟩ : ∃ ν, ∀ a : C.AffRoot, (w • a).Pos ↔ 0 < M * a.level + a.root.wt ⬝ᵥ ν :=
    ⟨w.lin⁻¹.co (M • w.shift + C.reg), fun a => by rw [e, ← Weyl.wt_dot]; simp [mul_add, add_assoc]⟩
  simp only [e] at h ⊢
  have d (i) : 0 < C.A i ⬝ᵥ ν := by simpa [Node.aff] using h (.inl i)
  obtain p | ⟨e, p⟩ := p
  · obtain ⟨θ, t, m⟩ := (-a.root).exists_highest
    have h₁ := h (.inr ⟨θ, t⟩)
    have h₂ := IsDominant.nonneg (fun i => (d i).le) m
    have h₃ := cone_pos d t.pos.mem_cone θ.wt_ne_zero
    simp [Node.aff] at h₁ h₂
    nlinarith
  · simpa [e] using cone_pos d p.mem_cone a.root.wt_ne_zero

def inversions : Set C.AffRoot := {a | a.Pos ∧ ¬(w • a).Pos}

theorem finite_inversions : w.inversions.Finite := by
  refine (Set.finite_iUnion fun α : C.Root => (Set.finite_Icc 0 (-(w.lin.wt α.wt ⬝ᵥ w.shift))).image (AffRoot.mk α)).subset fun a ⟨p, q⟩ => ?_
  have := mt Or.inl q
  rw [AffRoot.smul_level] at this
  exact Set.mem_iUnion.2 ⟨a.root, a.level, ⟨by unfold AffRoot.Pos at p; omega, by omega⟩, rfl⟩

def length : ℕ := w.inversions.ncard

@[simp] theorem length_one : (1 : C.AffWeyl).length = 0 := by simp [length, inversions]

@[simp] theorem length_inv : w⁻¹.length = w.length :=
  Eq.symm <| Set.ncard_congr (fun a _ => -(w • a)) (by simp +contextual [inversions]) (by simp) fun b h =>
    ⟨-(w⁻¹ • b), by simpa [inversions, and_comm] using h, by simp⟩

variable {w} {s : C.Node}

theorem inversions_up (p : (w • s.aff).Pos) : (w * s.refl).inversions = insert s.aff ((s.refl • ·) ⁻¹' w.inversions) := by
  ext a
  obtain rfl | ne := eq_or_ne a s.aff
  · simp [inversions, mul_smul, p]
  simp only [inversions, Set.mem_insert_iff, ne, false_or, mul_smul]
  exact and_congr_left fun q => ⟨fun r => s.smul_pos a r ne, fun r => by simpa using s.smul_pos _ r fun e => q (by simpa only [← e] using p)⟩

theorem length_up (p : (w • s.aff).Pos) : (w * s.refl).length = w.length + 1 := by
  rw [length, inversions_up p, Set.ncard_insert_of_notMem (by simp [inversions]) (w.finite_inversions.preimage (MulAction.injective _).injOn),
    Set.ncard_preimage_of_injective_subset_range (MulAction.injective _) fun a _ => MulAction.surjective _ a]
  rfl

theorem length_down (p : ¬(w • s.aff).Pos) : (w * s.refl).length + 1 = w.length := by
  rw [← length_up (s := s) (by simpa [mul_smul])]; simp [mul_assoc]

variable (w)
theorem exists_word : ∃ l : List C.Node, (l.map Node.refl).prod = w := by
  let H : Subgroup C.AffWeyl :=
    { carrier := {w | ∃ l : List C.Node, (l.map Node.refl).prod = w}
      one_mem' := ⟨[], rfl⟩
      mul_mem' := fun ⟨k, e⟩ ⟨l, f⟩ => ⟨k ++ l, by simp [e, f]⟩
      inv_mem' := fun ⟨l, e⟩ => ⟨l.reverse, by simp [← e, List.prod_inv_reverse, Function.comp_def]⟩ }
  have descent (w : C.AffWeyl) : ∀ a ∈ w.inversions, a.refl ∈ H := by
    induction e : w.length using Nat.strong_induction_on generalizing w with | _ k ih
    intro a ⟨p, q⟩
    obtain ⟨s, h⟩ := not_forall.1 fun h => q (pos_of_nodes h p)
    have m : s.refl ∈ H := ⟨[s], by simp⟩
    obtain rfl | ne := eq_or_ne a s.aff
    · exact m
    have := ih _ (by have := length_down h; omega) (w * s.refl) rfl _ ⟨s.smul_pos a p ne, by simpa [mul_smul]⟩
    rwa [AffRoot.refl_smul, mul_mem_cancel_right (inv_mem m), mul_mem_cancel_left m] at this
  have refl (a : C.AffRoot) : a.refl ∈ H := by
    by_cases p : a.Pos
    · exact descent a.refl a (by simpa [inversions])
    · simpa using descent a.refl (-a) (by simpa [inversions])
  have lin (w : C.Weyl) : ⟨0, w⟩ ∈ H := by
    induction w using Weyl.induction with
    | one => exact H.one_mem
    | step i w ih => convert mul_mem (refl ⟨C.simple i, 0⟩) ih using 1; ext1 <;> simp
  let T : AddSubgroup (ι → ℤ) :=
    { carrier := {ν | (⟨ν, 1⟩ : C.AffWeyl) ∈ H}
      zero_mem' := H.one_mem
      add_mem' := fun p q => by change _ ∈ H; convert H.mul_mem p q using 1; ext1 <;> simp
      neg_mem' := fun p => by change _ ∈ H; convert H.inv_mem p using 1; ext1 <;> simp }
  have single (i) : Pi.single i 1 ∈ T := by
    change _ ∈ H; convert mul_mem (refl ⟨C.simple i, 1⟩) (refl ⟨C.simple i, 0⟩) using 1; ext1 <;> simp
  have : w.shift ∈ T := by rw [pi_eq_sum_univ' w.shift]; exact sum_mem fun i _ => zsmul_mem (single i) _
  change w ∈ H; convert H.mul_mem this (lin w.lin) using 1; ext1 <;> simp

@[elab_as_elim] theorem induction {P : C.AffWeyl → Prop} (one : P 1)
    (step : ∀ w (s : C.Node), (w • s.aff).Pos → P w → P (w * s.refl)) (w) : P w := by
  obtain ⟨l, rfl⟩ := w.exists_word
  refine word_induction (s := Node.refl) (P := fun l => P (l.map Node.refl).prod) Node.smul_pos Node.pos one
    (fun l i p h => by simpa using step _ i p h) (fun l₁ j l₂ i e h => ?_) l
  have : j.aff.refl = _ := e ▸ AffRoot.refl_smul _ _
  simpa [show j.refl = _ from this, mul_assoc] using h

theorem exists_reduced : ∃ l : List C.Node, (l.map Node.refl).prod = w ∧ l.length = w.length := by
  induction w using induction with
  | one => exact ⟨[], by simp⟩
  | step w s p ih => obtain ⟨l, e, f⟩ := ih; exact ⟨l ++ [s], by simp [e], by simp [length_up p, f]⟩

variable {w} in
theorem exists_descent (ne : w ≠ 1) : ∃ s : C.Node, ¬(w • s.aff).Pos := by
  induction w using induction with
  | one => simp at ne
  | step w s p => exact ⟨s, by simpa [mul_smul]⟩

@[simp] theorem length_eq_zero : w.length = 0 ↔ w = 1 :=
  ⟨fun e => by_contra fun ne => by obtain ⟨s, h⟩ := exists_descent ne; have := length_down h; omega, by simp +contextual⟩

@[simp] theorem length_node (s : C.Node) : s.refl.length = 1 := by simpa using length_up (w := 1) (s := s) (by simp)

theorem length_mul_le : (v * w).length ≤ v.length + w.length := by
  induction w using induction with
  | one => simp
  | step w s p ih =>
    rw [length_up p, ← mul_assoc]
    by_cases q : ((v * w) • s.aff).Pos
    · have := length_up q; omega
    · have := length_down q; omega

theorem finite_length_le (k : ℕ) : {w : C.AffWeyl | w.length ≤ k}.Finite :=
  ((List.finite_length_le C.Node k).image fun l => (l.map Node.refl).prod).subset fun w h =>
    let ⟨l, e, f⟩ := w.exists_reduced; ⟨l, f.trans_le h, e⟩

end AffWeyl
end ArthurParameters.Cartan
