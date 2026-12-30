import Gln.GaussianModel.ArthurParameters.Ramified.HeckeRepresentation

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Ramified
open Cartan Soergel LaurentPolynomial Matrix Filter
open Satake (fin)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {C : Cartan ι} {s : C.Node} {z w : C.AffWeyl} {c : List C.Node →₀ ℤ} {m k : ℤ} {p : ℤ[T;T⁻¹]}
  {f : C.AffWeyl → ℤ[T;T⁻¹]}

@[simp] theorem fin_shift (w : C.Weyl) : (fin w).shift = 0 := rfl

def InCone (z : C.AffWeyl) : Prop := ∀ i, (z⁻¹ • Node.aff (.inl i : C.Node)).Pos

theorem InCone.pos (h : InCone z) {α : C.Root} (p : α.Pos) : (z⁻¹ • (⟨α, 0⟩ : C.AffRoot)).Pos := by
  obtain ⟨M, e⟩ := AffRoot.exists_height C
  have (y : C.AffWeyl) (α : C.Root) : (y • (⟨α, 0⟩ : C.AffRoot)).Pos ↔ 0 < α.wt ⬝ᵥ y.lin⁻¹.co (M • y.shift + C.reg) := by
    rw [e, ← Weyl.wt_dot, dotProduct_add, dotProduct_smul]; simp
  exact (this ..).2 (cone_pos (fun i => (this _ _).1 (h i)) p.mem_cone α.wt_ne_zero)

theorem InCone.cases (h : InCone z) (s : C.Node) :
    (∃ i, z • s.aff = Node.aff (.inl i)) ∨ (z • s.aff).level ≠ 0 ∧ InCone (z * s.refl) ∧ ((z • s.aff).Pos → ¬(z • s.aff).root.Pos) := by
  refine or_iff_not_imp_left.2 fun no => ?_
  have k : InCone (z * s.refl) := fun i => by simpa [mul_smul] using s.smul_pos _ (h i) fun e => no ⟨i, by simp [← e]⟩
  have e : z⁻¹ • (⟨(z • s.aff).root, 0⟩ : C.AffRoot) = ⟨s.aff.root, s.aff.level - (z • s.aff).level⟩ := by rw [inv_smul_eq_iff]; ext1 <;> simp
  have ne : (z • s.aff).level ≠ 0 := fun l => by
    rw [l, sub_zero] at e
    change _ = s.aff at e
    by_cases p : (z • s.aff).root.Pos
    · have := k.pos p; rw [_root_.mul_inv_rev, mul_smul, e] at this; simp at this
    have : (z⁻¹ • -(⟨(z • s.aff).root, 0⟩ : C.AffRoot)).Pos := h.pos (Root.neg_pos.2 p)
    rw [AffRoot.smul_neg, e] at this; simp at this
  refine ⟨ne, k, fun p r => ?_⟩
  replace p := p.resolve_right (ne ·.1)
  have := e ▸ h.pos r
  generalize (z • s.aff).level = l at p this
  obtain i | θ := s
  · simp [AffRoot.Pos, Node.aff] at this; omega
  · simp [AffRoot.Pos, Node.aff, θ.2.pos] at this; omega

theorem exists_direction (w : C.AffWeyl) : ∃ ω : C.Weyl, ∀ a ∈ w.inversions, ¬(ω • a.root).Pos := by
  obtain ⟨M, h⟩ := (eventually_all.2 fun α : C.Root => eventually_gt_atTop |α.wt ⬝ᵥ C.reg|).exists
  have neg (α : C.Root) (p : α.wt ⬝ᵥ w.shift < 0 ∨ α.wt ⬝ᵥ w.shift = 0 ∧ ¬α.Pos) : α.wt ⬝ᵥ (M • w.shift + C.reg) < 0 := by
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    obtain p | ⟨e, p⟩ := p
    exacts [by nlinarith [abs_lt.1 (h α)], by simpa [e, Root.Pos] using Root.neg_pos.2 p]
  obtain ⟨ω, e⟩ := IsRegular.exists_weyl (C := C) (ν := M • w.shift + C.reg) fun α z => by
    have a := neg α; have b := neg (-α)
    simp only [Root.neg_wt, neg_dotProduct, z, Root.neg_pos] at a b
    grind
  refine ⟨ω⁻¹ * w.lin, fun a ⟨p, n⟩ k => (e _ k).not_gt (neg _ ?_)⟩
  simp only [AffRoot.Pos, AffRoot.smul_level, AffRoot.smul_root, mul_smul, smul_inv_smul, Root.smul_wt] at p n ⊢
  grind

@[simp] theorem coeff_T_mul : (T m * p).coeff k = p.coeff (k - m) := by
  rw [T, AddMonoidAlgebra.coeff_single_mul_apply, one_mul, neg_add_eq_sub]

structure Low (f : C.AffWeyl → ℤ[T;T⁻¹]) (m : C.AffWeyl → ℤ) : Prop where
  skew (i) : onLeft (.inl i) f = 0
  coeff {z k : _} : InCone z → m z < k → (f z).coeff k = 0

theorem onRight_boundary {i} (h : onLeft (.inl i) f = 0) (e : z • s.aff = Node.aff (.inl i)) : onRight s f z = 0 := by
  have a : (z • s.aff).Pos := e ▸ Node.pos _
  simpa [onLeft_apply, onRight_apply, rise, Node.refl, ← e, AffRoot.refl_smul, a] using congrFun h z

theorem Low.step {ω : C.Weyl} (h : Low f fun z => m + (fin (ω * z.lin⁻¹)).length) (p : ¬(ω • s.aff.root).Pos) :
    Low (onRight s f - (T (-1) : ℤ[T;T⁻¹]) • f) fun z => m + (fin (ω * s.aff.root.refl * z.lin⁻¹)).length := by
  refine ⟨by simp [onLeft_onRight, h.skew], fun {z k} cone lt => ?_⟩
  have e : fin (ω * s.aff.root.refl * z.lin⁻¹) = fin (ω * z.lin⁻¹) * AffRoot.refl ⟨(z • s.aff).root, 0⟩ := by ext1 <;> simp [Root.refl_smul, mul_assoc, -map_mul]
  obtain ⟨i, b⟩ | ⟨-, next, up⟩ := cone.cases s
  · have := right_cases (.inl i) (fin (ω * z.lin⁻¹))
    rw [e, b] at lt
    change m + (_ * Node.refl (.inl i)).length < _ at lt
    simpa [onRight_boundary (h.skew i) b, -T_mul] using h.coeff (k := k + 1) cone (by omega)
  have pass := h.coeff (k := k) next (by simpa [-map_mul, mul_assoc] using lt)
  obtain ⟨q, r, -⟩ | ⟨-, r, -⟩ := right_cases s z
  · have := Satake.birkhoff.lt (x := fin (ω * z.lin⁻¹)) (b := -⟨(z • s.aff).root, 0⟩) (by simpa [Satake.birkhoff, AffRoot.Pos] using up q)
      (by simpa [AffRoot.Pos, mul_smul, -map_mul])
    rw [AffRoot.refl_neg, ← e] at this
    simp only [Satake.birkhoff] at this
    simp [onRight_apply, r, pass, -T_mul, h.coeff (k := k + 1) cone (by omega), h.coeff (k := k - 1) cone (by omega)]
  · simp [onRight_apply, r, pass]

variable (C) in
def longest : ℕ := Finset.univ.sup fun w : C.Weyl => (fin w).length

theorem Low.comb (h : Low f fun _ => m) (kl : IsKazhdanLusztigElement c w) : Low (comb onRight c f) fun _ => m + longest C := by
  obtain ⟨Φ, hecke⟩ := (exists_regular (C := C)).choose_spec.bar
  have ray (y : C.AffWeyl) : Low (Φ y f) fun _ => m + longest C := by
    obtain ⟨ω, p⟩ := exists_direction y
    replace h : Low f fun z => m + (fin (ω * z.lin⁻¹)).length := ⟨h.1, fun c _ => h.2 c (by omega)⟩
    induction y using AffWeyl.induction generalizing f ω with
    | one =>
      refine hecke.one ▸ ⟨h.1, fun c l => h.2 c (l.trans_le' ?_)⟩
      gcongr; exact Finset.le_sup (f := fun w : C.Weyl => (fin w).length) (Finset.mem_univ _)
    | step y s q ih =>
      rw [AffWeyl.inversions_up q] at p
      simpa [hecke.up q] using ih _ (fun a m => by simpa [mul_smul] using p (s.refl • a) (.inr (by simpa))) (h.step (p _ (.inl rfl)))
  rw [hecke.comb_eq]
  simp only [expand, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply]
  refine ⟨by simp [(ray _).skew], fun {z k} cone lt => ?_⟩
  rw [Finset.sum_apply, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun y _ => (AddMonoidAlgebra.coeff_mul_apply_left ..).trans (Finset.sum_eq_zero fun j m => mul_eq_zero_of_right _ ((ray y).coeff cone ?_))
  by_contra no
  classical
  have := (kl.lower y (-j) (by simpa [Finsupp.single_apply, apply_ite fun p : ℤ[T;T⁻¹] => p.coeff (-j), AddMonoidAlgebra.one_def, show j ≠ 0 by omega, -single_eq_C_mul_T] using m)).2
  omega

def skew (y : C.AffWeyl) : ℤ[T;T⁻¹] := if y.shift = 0 then (-T 1) ^ y.length else 0

theorem skew_eq (h : InCone z) (ne : z ≠ 1) : skew z = 0 := ite_eq_right fun e => ne <| AffWeyl.ext e <|
  inv_eq_one.1 (Weyl.eq_one_of_pos _ fun i => by simpa [AffRoot.Pos, Node.aff, e] using h i)

theorem low_skew : Low (C := C) skew fun _ => 0 := by
  refine ⟨fun i => funext fun y => ?_, fun {z k} c l => ?_⟩
  · have : (Node.refl (.inl i) * y).shift = 0 ↔ y.shift = 0 := by simp [Node.aff]
    simp only [onLeft_apply, skew, this, Pi.zero_apply]
    split_ifs; swap; simp
    obtain ⟨-, r, e⟩ | ⟨-, r, e⟩ := left_cases (.inl i) y
    · rw [r, e]; ring
    have one : (1 : ℤ[T;T⁻¹]) = T 1 * T (-1) := by rw [← T_add]; rfl
    rw [r, ← e]; linear_combination (-T 1) ^ (Node.refl (.inl i) * y).length * one
  obtain rfl | ne := eq_or_ne z 1
  · simp [skew, AddMonoidAlgebra.one_def, l.ne, -single_eq_C_mul_T]
  · simp [skew_eq c ne]

end ArthurParameters.Ramified
