import Gln.GaussianModel.ArthurParameters.Satake.IrreducibleSummand
import Gln.GaussianModel.ArthurParameters.Satake.FaithfulRepresentation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Satake
open Matrix Cartan
open Filter _root_.ArthurParameters.DualLieAlgebra
open scoped Kronecker Topology
attribute [local instance 100] LieRing.ofAssociativeRing
variable {ι m n : Type} [Fintype ι] [DecidableEq ι] {C : Cartan ι} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {V : Rep C m} {W : Rep C n}
  {P : Matrix m m ℂ} {Q : Matrix n n ℂ} {b : Bool} {q k : ℕ} {g : ι → ℂˣ}

variable (C) in
theorem nonempty_level : Nonempty (Level C) := by
  suffices ∃ κ : (ι → ℤ) →+ ι → ℤ, (∀ (w : C.Weyl) ν, w.wt (κ ν) = κ (w.co ν)) ∧ Function.Injective κ from
    let ⟨κ, p, r⟩ := this; ⟨wt.comp κ, by simp [wt_mem], by simp [p], by rw [AddMonoidHom.coe_comp]; exact wt_injective.comp r⟩
  refine ⟨.mk' (fun ν => ∑ α : C.Root, (α.wt ⬝ᵥ ν) • α.wt) (by simp [add_mul, Finset.sum_add_distrib]),
    fun w ν => (map_sum ..).trans (Fintype.sum_equiv (MulAction.toPerm w) _ _ (by simp [-zsmul_eq_mul])), ?_⟩
  exact (injective_iff_map_eq_zero _).2 fun ν z => mulVec_injective (C := C) <| funext fun i => by
    have := congr($z ⬝ᵥ ν)
    simp only [AddMonoidHom.mk'_apply, sum_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct, Finset.sum_mul_self_eq_zero_iff] at this
    simpa [mulVec] using this (C.simple i)

def half {X : Type} [Zero X] (b : Bool) (f : ι → X) : ι ⊕ ι → X := bif b then Sum.elim 0 f else Sum.elim f 0

theorem half_dot (b c) (μ ν : ι → ℤ) : half b μ ⬝ᵥ half c ν = if b = c then μ ⬝ᵥ ν else 0 := by cases b <;> cases c <;> simp [half]

def Halves (b : Bool) (α : C.Root) (γ : (C.times C).Root) : Prop := γ.wt = half b α.wt ∧ γ.co = half b α.co

theorem halves_simple (b) (i : ι) : Halves b (C.simple i) ((C.times C).simple (bif b then .inr i else .inl i)) := by
  constructor <;> cases b <;> ext (j | j) <;> simp [half, Pi.single_apply] <;> rfl

theorem Halves.refl {c} {α β : C.Root} {γ ζ} (p : Halves c α γ) (r : Halves b β ζ) : Halves b (if c = b then α.refl • β else β) (γ.refl • ζ) := by
  constructor <;> simp only [Root.smul_wt, Root.smul_co, Root.refl_wt, Root.refl_co, p.1, p.2, r.1, r.2, half_dot] <;> cases b <;> cases c <;> ext (j | j) <;>
    simp [half, Root.refl_wt, Root.refl_co]

theorem IsLong.halves {β : C.Root} (h : IsLong β) (b) : ∃ γ, IsLong γ ∧ Halves b β γ := by
  have down (γ) : ∃ b, ∃ α : C.Root, Halves b α γ := by
    induction γ using Root.induction with
    | simple i => obtain i | i := i; exacts [⟨_, _, halves_simple false i⟩, ⟨_, _, halves_simple true i⟩]
    | step i γ ih => obtain ⟨b, α, p⟩ := ih; obtain i | i := i; exacts [⟨_, _, (halves_simple false i).refl p⟩, ⟨_, _, (halves_simple true i).refl p⟩]
  obtain ⟨γ, p⟩ : ∃ γ, Halves b β γ := Root.induction (fun i => ⟨_, halves_simple b i⟩) (fun i _ ⟨_, p⟩ => ⟨_, by simpa using (halves_simple b i).refl p⟩) β
  refine ⟨γ, fun ζ le => ?_, p⟩
  obtain ⟨c, α, r⟩ := down ζ
  rw [r.1, p.2, half_dot] at le; split_ifs at le with e
  exacts [Root.wt_injective (by rw [r.1, p.1, e, h α le]), by omega]

namespace Rep

variable (V b) in
@[simps -fullyApplied] def factor : Rep (C.times C) m where
  wt a := half b (V.wt a)
  e := half b V.e
  f := half b V.f
  wt_e := by cases b <;> simp [half] <;> intro i x y ne <;> ext (j | j) <;> simp [V.wt_e i x y ne, Pi.single_apply]
  wt_f := by cases b <;> simp [half] <;> intro i x y ne <;> ext (j | j) <;> simp [V.wt_f i x y ne, Pi.single_apply]
  lie := by cases b <;> simp [half, V.lie, dotProduct, Cartan.times]
  adj := by cases b <;> simp [half, V.adj]

theorem IsSmall.factor (h : V.IsSmall) : (V.factor b).IsSmall := isSmall_iff.2 fun a => (isSmall_iff.1 h a).imp (fun e => by simp [e, half]) fun ⟨_, p, e⟩ =>
  (p.halves b).imp fun _ k => ⟨k.1, by simp [e, k.2.2]⟩

variable (V) in
def power (N : ℕ) : Rep C (Fin N → m) := ⟨V.pow (Fin N), fun i => by
  simp only [DualRep.pow_e, DualRep.pow_f, ← V.adj, conjTranspose, ← spread_transpose]; ext
  simp [spread_def, slot_def, Matrix.sum_apply, tens_single, apply_ite (starRingEnd ℂ)]⟩

theorem gen_power (N) : ∀ i, (V.power N).gen i = spread (Fin N) (V.gen i) := Sum.forall.2 ⟨fun _ => rfl, fun _ => rfl⟩

variable (V W) in
abbrev outer := (V.factor false).tensor (W.factor true)

theorem maps_outer {A} : (V.outer W).Maps (V.outer W) A ↔ (∀ i, Commute (V.gen i ⊗ₖ 1) A) ∧ ∀ i, Commute (1 ⊗ₖ W.gen i) A := by
  simp [Maps, gen, half, both, commute_iff_eq]; tauto

theorem IsMinimal.outer (p : V.IsMinimal P) (r : W.IsMinimal Q) : (V.outer W).IsMinimal (P ⊗ₖ Q) := by
  obtain ⟨a, a', ne⟩ : ∃ a b, P a b ≠ 0 := by simpa [← Matrix.ext_iff] using p.ne_zero
  have inj {X Y : Matrix n n ℂ} (e : P ⊗ₖ X = P ⊗ₖ Y) : X = Y := Matrix.ext fun x y => mul_left_cancel₀ ne congr($e (a, x) (a', y))
  refine ⟨maps_outer.2 (by simp [commute_iff_eq, ← mul_kronecker_mul, p.maps _, r.maps _]), by rw [← mul_kronecker_mul, p.idem, r.idem],
    fun z => r.ne_zero (inj (by simpa)), fun {A} h => ?_⟩
  rw [maps_outer] at h
  choose c e using fun x y => p.scalar (A := of fun a b => A (a, x) (b, y)) fun i => by
    ext a b; simpa [mul_apply, Fintype.sum_prod_type, one_apply] using congr($((h.1 i).eq) (a, x) (b, y))
  have e : P ⊗ₖ 1 * A * P ⊗ₖ 1 = P ⊗ₖ of c := by
    ext ⟨a, x⟩ ⟨b, y⟩; simpa [mul_apply, Fintype.sum_prod_type, one_apply, mul_comm (c x y)] using congr($(e x y) a b)
  obtain ⟨z, k⟩ := r.scalar (A := of c) fun i => inj <| by
    have k : Commute (1 ⊗ₖ W.gen i) (P ⊗ₖ 1) := by simp [commute_iff_eq, ← mul_kronecker_mul]
    simpa [e, ← mul_kronecker_mul] using ((k.mul_right (h.2 i)).mul_right k).eq
  have := congr(1 ⊗ₖ Q * $e * 1 ⊗ₖ Q)
  rw [← mul_assoc, ← mul_assoc, mul_assoc] at this
  exact ⟨z, by simpa [← mul_kronecker_mul, k, kronecker_smul] using this⟩

theorem torus_outer (g τ) : (V.outer W).torus (Sum.elim g τ) = V.torus g ⊗ₖ W.torus τ := by simp [DualRep.torus, diagonal_kronecker_diagonal, value, half]

theorem lengthLe_outer (big : 1 < q) (h : V.LengthLe P q g k) : (V.outer W).LengthLe (P ⊗ₖ Q) q (Sum.elim g 1) k := by
  rintro X ⟨mem, sol⟩
  obtain ⟨A, a, B, tr, rfl⟩ : ∃ A ∈ V.lieAlgebra, ∃ B : Matrix n n ℂ, B.trace = 0 ∧ X = both A B := by
    clear sol
    induction mem using LieSubalgebra.lieSpan_induction with
    | mem _ p =>
      have tr : ∀ i, (W.gen i).trace = 0 := Sum.forall.2 ⟨fun i => Finset.sum_eq_zero fun a _ => by_contra fun ne => by simpa using W.wt_e i a a ne,
        fun i => Finset.sum_eq_zero fun a _ => by_contra fun ne => by simpa using (W.wt_f i a a ne).symm⟩
      obtain ⟨i | i, rfl⟩ | ⟨i | i, rfl⟩ := p
      exacts [⟨_, gen_mem (.inl i), 0, by simp, rfl⟩, ⟨0, zero_mem _, _, tr (.inl i), rfl⟩, ⟨_, gen_mem (.inr i), 0, by simp, rfl⟩, ⟨0, zero_mem _, _, tr (.inr i), rfl⟩]
    | zero => exact ⟨0, zero_mem _, 0, by simp [both]⟩
    | add _ _ _ _ p r =>
      obtain ⟨⟨A, a, B, b, rfl⟩, A', a', B', b', rfl⟩ := And.intro p r
      exact ⟨_, add_mem a a', B + B', by simp [b, b'], by ext; simp [both]; ring⟩
    | smul c _ _ p => obtain ⟨A, a, B, b, rfl⟩ := p; exact ⟨_, V.lieAlgebra.smul_mem c a, c • B, by simp [b], by ext; simp [both]; ring⟩
    | lie _ _ _ _ p r =>
      obtain ⟨⟨A, a, B, b, rfl⟩, A', a', B', b', rfl⟩ := And.intro p r
      exact ⟨_, V.lieAlgebra.lie_mem a a', _, by rw [trace_sub, trace_mul_comm, sub_self], both_lie A A' B B'⟩
  obtain _ | _ := isEmpty_or_nonempty n; · exact Subsingleton.elim ..
  rw [torus_outer, show W.torus 1 = 1 by simp [DualRep.torus]] at sol
  simp only [both, mul_add, add_mul, ← mul_kronecker_mul, mul_one, one_mul] at sol
  have e : V.torus g * A = (q : ℂ) • (A * V.torus g) := Matrix.ext fun x y => by
    simpa [Finset.sum_add_distrib, ← Finset.mul_sum, show ∑ c, B c c = 0 from tr, mul_left_comm (q : ℂ)] using congr(∑ c, $sol (x, c) (y, c))
  have z : (1 : Matrix m m ℂ) ⊗ₖ B = 0 := Matrix.ext fun x y => mul_eq_zero_of_right _ <| by
    rw [e, smul_add, smul_kronecker, add_right_inj] at sol
    simpa [DualRep.torus] using congr($(eq_zero_of_zpow big one_ne_zero (sol.trans (by simp))) (x.1, x.2) (x.1, y.2))
  have pow (k : ℕ) : (A ⊗ₖ (1 : Matrix n n ℂ)) ^ k = (A ^ k) ⊗ₖ 1 := by clear * -; induction k <;> simp [pow_succ, ← mul_kronecker_mul, *]
  rw [both, z, add_zero, pow, ← mul_kronecker_mul, h A ⟨a, e⟩, zero_kronecker]

end Rep

theorem Level.Good.power {l : Level C} (h : l.Good V) : ∀ N, l.Good (V.power N)
  | 0 => l.good_of_small fun _ => .inl (by ext; simp [Rep.power])
  | N + 1 => (h.tensor (h.power N)).of_maps (Rep.maps_equiv (Fin.consEquiv _) fun i a b => by
      simp [Rep.gen_power, spread_def, slot_def, Matrix.sum_apply, tens_single, Fin.sum_univ_succ, both_apply, Fin.consEquiv, ← Fin.cons_update, ite_and])
      (by rw [conjTranspose_submatrix, submatrix_mul_equiv]; simp)

theorem Level.good_factor (l : Level (C.times C)) (h : V.IsSmall) (N) : l.Good ((V.power N).factor b) :=
  ((l.good_of_small (h.factor (b := b))).power N).of_maps (A := 1) (by cases b <;> simp [Rep.Maps, Rep.gen, Rep.power, half]) (by simp)

theorem isTuned (good : ∀ l : Level (C.times C), l.Good (V.factor false)) (min : V.IsMinimal P) (small : W.IsSmall) {i a} (pos : 0 < C.A i ⬝ᵥ W.wt a) : IsTuned V.toDualRep P := by
  let h (x) := C.A i ⬝ᵥ W.wt x
  obtain ⟨L, sum, k⟩ := (Rep.Maps.one (V := W)).exists_minimal (mul_one 1)
  obtain ⟨Q, mem, ne⟩ : ∃ Q ∈ L, Q a a ≠ 0 := by
    by_contra! z; simpa [sum] using (map_list_sum (entryAddMonoidHom ℂ a a) L).trans (List.sum_eq_zero (by simpa))
  have r := (k Q mem).1
  choose mass e z using fun d => exists_block_trace r.idem (h · = d) fun _ _ ne => by simp only [h, r.maps.wt ne]
  have sum (f : ℤ → ℂ) : ∑ x, f (h x) * Q x x = ∑ d ∈ .image h .univ, f d * mass d :=
    (Finset.sum_image' _ fun k _ => by rw [← e, Finset.mul_sum]; exact Finset.sum_congr rfl (by simp +contextual)).symm
  let τ (r : ℝ) (j) : ℂˣ := .mk0 (Complex.exp (r * .I)) (by simp) ^ C.A i j
  let t (r : ℝ) := ∑ d ∈ .image h .univ, Real.cos (d * r) * mass d
  have val (r μ) : value (τ r) μ = Complex.exp ((C.A i ⬝ᵥ μ : ℤ) * r * .I) := by
    simp [value, τ, ← Complex.exp_int_mul, ← Complex.exp_sum, dotProduct, Finset.sum_mul]; congr! 2; ring
  have tr (x) : (W.torus (τ x) * Q).trace = t x := by
    have := congr(origin $((nonempty_level C).some.sum_weights r.maps (C.s i) fun ν => value (τ x) ν • 1))
    simp only [map_sum, map_smul, origin_one, smul_eq_mul, mul_one, val, Weyl.dot_co, Root.refl_inv, ← simple_wt, refl_wt_self, neg_dotProduct] at this
    push_cast [t]; rw [← sum]
    simp [trace, DualRep.torus, val, Complex.cos, h, mul_comm _ (Q _ _), ← mul_div_assoc, mul_add, ← Finset.sum_div, Finset.sum_add_distrib] at this ⊢; simp [this]
  have pa : (0 : ℝ) < mass (h a) := by simpa [pos_iff_ne_zero] using mt (z _).1 fun k => ne (k a a rfl)
  refine ⟨_, _, _, _, _, τ, t, isCut (fun l => (good l).tensor (l.good_of_small small.factor)) (min.outer r),
    continuous_pi fun j => Units.isEmbedding_val₀.continuous_iff.2 (by simp [τ, Function.comp_def, ← Complex.exp_int_mul]; fun_prop), by simp [τ], by fun_prop,
    Finset.sum_pos' (by simp) ⟨h a, by simp, by simpa using pa⟩, ?_, fun g x => by simp [Rep.torus_outer, ← mul_kronecker_mul, trace_kronecker, tr, mul_comm], fun g x => ?_,
    fun q g k big len => by simpa [τ, ← Pi.one_def] using Rep.lengthLe_outer big len⟩
  · have pos : (0 : ℝ) < h a := Int.cast_pos.2 pos
    refine .filter_mono (Eventually.frequently (mem_of_superset (Ioo_mem_nhdsGT (div_pos Real.pi_pos pos)) fun x ⟨p, lt⟩ => ?_)) nhdsWithin_le_nhds
    refine ne_of_lt (α := ℝ) (Finset.sum_lt_sum (fun d _ => mul_le_mul_of_nonneg_right (by simpa using Real.cos_le_one _) (by simp)) ⟨h a, by simp, mul_lt_mul_of_pos_right ?_ pa⟩)
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by simp) ((lt_div_iff₀' pos).1 lt).le (mul_lt_mul_of_pos_left p pos)
  · rw [show (Sum.elim g (τ x))⁻¹ = Sum.elim g⁻¹ (τ (-x)) by ext (j | j) <;> simp [τ, Complex.exp_neg]]
    simp [Rep.torus_outer, ← mul_kronecker_mul, trace_kronecker, tr, mul_comm, t]

end ArthurParameters.Satake
