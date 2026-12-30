import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.ContinuousMap.Bounded.Normed

noncomputable section

namespace FormsAsCovers.Infinity.Patch

open Grand.Limit FormsAsCovers.Graph Set Filter Topology
open scoped BoundedContinuousFunction ContDiff

theorem exists_taylor {F : ℝ → ℝ} (h : ContDiff ℝ ∞ F) (B : ℝ) : ∃ K ≥ 0, ∀ a, |a| ≤ B → (|F a| ≤ K ∧ |deriv F a| ≤ K) ∧
    ∀ b, |b| ≤ B → |F b - F a - deriv F a * (b - a)| ≤ K * (b - a) ^ 2 := by
  obtain ⟨d, h'⟩ := contDiff_infty_iff_deriv.1 h
  obtain ⟨d', h''⟩ := contDiff_infty_iff_deriv.1 h'
  obtain ⟨K, pK, H⟩ := ((isCompact_Icc (a := -B) (b := B)).image
    ((h.continuous.prodMk h'.continuous).prodMk h''.continuous)).isBounded.exists_pos_norm_le
  simp only [forall_mem_image, norm_prod_le_iff] at H
  refine ⟨K, pK.le, fun a ha => ⟨(H (abs_le.1 ha)).1, fun b hb => ?_⟩⟩
  have sub := uIcc_subset_Icc (abs_le.1 ha) (abs_le.1 hb)
  have := (convex_uIcc a b).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => F t - deriv F a * t) (C := K * |b - a|)
    (fun t _ => ((d t).hasDerivAt.sub ((hasDerivAt_id t).const_mul _)).hasDerivWithinAt) (fun t m => ?_) left_mem_uIcc right_mem_uIcc
  · rw [mul_assoc, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul_abs_self] at this
    convert this using 2 <;> ring
  grw [mul_one, (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le (fun t _ => d' t) (fun t m => (H m).2) (abs_le.1 ha) (sub m),
    ← abs_sub_left_of_mem_uIcc m]; rfl

variable {P : Type} [Divisors P] (A : units P)

def fib (p : P) : ℝ := max (A.1 p) 0

theorem fib_nonneg (p) : 0 ≤ fib A p := le_max_right ..

theorem convex_fib : IsConvex (fib A) := (IsConvex.of_unit A.2).max .zero

variable {A} {f g : P → ℝ}

theorem convex_of_lines {H K : P → ℝ} (hz : Dominates K (fib A)) (hf : Dominates H fun p => fib A p * f p) {M : ℝ}
    (h : ∀ p, ∃ a b, |a| ≤ M ∧ |b| ≤ M ∧ a + b * f p = g p ∧ ∀ q, a + b * f q ≤ g q) :
    IsConvex fun p => M * (K p + H p) + fib A p * g p := by
  refine (IsOperation.convex (M := M) (u := ![fib A, fun p => fib A p * f p]) (w := fun p => fib A p * g p) (H := ![K, H])
    (fun p => ?_) (Fin.forall_fin_two.2 ⟨hz, hf⟩)).congr (by simp)
  obtain ⟨a, b, ha, hb, e, l⟩ := h p
  refine ⟨![a, b], Fin.forall_fin_two.2 ⟨ha, hb⟩, by simp [← e]; ring, fun q => ?_⟩
  simp; linarith [mul_le_mul_of_nonneg_left (l q) (fib_nonneg A q)]

theorem divisor_comp {B : ℝ} (bd : ∀ p, |f p| ≤ B) (hf : IsDivisor fun p => fib A p * f p) {F : ℝ → ℝ}
    (h : ContDiff ℝ ∞ F) : IsDivisor fun p => fib A p * F (f p) := by
  obtain ⟨H, hf⟩ := hf
  have key {G G' : ℝ → ℝ} (c : Continuous G) (c' : Continuous G') (l : ∀ p q, G (f p) + G' (f p) * (f q - f p) ≤ G (f q)) :
      IsDivisor fun p => fib A p * G (f p) := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := -B) (b := B)).exists_bound_of_continuousOn
      (f := fun t => (G t - G' t * t, G' t)) (by fun_prop)
    have := convex_of_lines (convex_fib A).dominates hf (g := fun p => G (f p)) fun p =>
      have m := norm_prod_le_iff.1 (hM _ (abs_le.1 (bd p)))
      ⟨_, _, m.1, m.2, by simp, fun q => by dsimp; linarith [l p q]⟩
    exact (this.isDivisor.sub (((convex_fib A).add hf.convex).isDivisor.const_mul M)).congr (by simp)
  obtain ⟨K, pK, T⟩ := exists_taylor h B
  have c := h.continuous
  have c' := h.continuous_deriv (by simp)
  refine ((key (G := fun t => F t + K * t ^ 2) (G' := fun t => deriv F t + 2 * K * t) (by fun_prop) (by fun_prop) fun p q => ?_).sub
    (key (G := fun t => K * t ^ 2) (G' := fun t => 2 * K * t) (by fun_prop) (by fun_prop) fun p q => ?_)).congr fun p => by ring
  · linarith [(abs_le.1 ((T _ (bd p)).2 _ (bd q))).1]
  · linarith [mul_nonneg pK (sq_nonneg (f q - f p))]

variable [TopologicalSpace P] (A)

def funs : Subalgebra ℝ (P →ᵇ ℝ) where
  carrier := {f | IsDivisor fun p => fib A p * f p}
  add_mem' a b := (IsDivisor.add a b).congr fun _ => (mul_add ..).symm
  algebraMap_mem' c := ((convex_fib A).isDivisor.const_mul c).congr fun _ => mul_comm ..
  mul_mem' {f g} a b := by
    have sq (f : P →ᵇ ℝ) h := divisor_comp (A := A) f.norm_coe_le_norm h (F := (· ^ 2)) (by fun_prop)
    exact ((((sq (f + g) ((IsDivisor.add a b).congr fun _ => (mul_add ..).symm)).sub (sq f a)).sub (sq g b)).const_mul 2⁻¹).congr
      fun p => by simp; ring

def Fn : Type := funs A

namespace Fn

instance instNormedCommRing : NormedCommRing (Fn A) := inferInstanceAs (NormedCommRing (funs A))
instance : NormedAlgebra ℝ (Fn A) := inferInstanceAs (NormedAlgebra ℝ (funs A))
instance : FunLike (Fn A) P ℝ := ⟨fun f => f.1, fun _ _ e => Subtype.ext (DFunLike.coe_injective e)⟩

variable {A} (f g : Fn A) (p : P) (c : ℝ)

abbrev C : ℝ →+* Fn A := algebraMap ℝ _

@[ext] theorem ext {f g : Fn A} (h : ∀ p, f p = g p) : f = g := DFunLike.ext _ _ h
@[simp] theorem add_apply : (f + g) p = f p + g p := rfl
@[simp] theorem sub_apply : (f - g) p = f p - g p := rfl
@[simp] theorem mul_apply : (f * g) p = f p * g p := rfl
@[simp] theorem neg_apply : (-f) p = -f p := rfl
@[simp] theorem zero_apply : (0 : Fn A) p = 0 := rfl
@[simp] theorem one_apply : (1 : Fn A) p = 1 := rfl
@[simp] theorem pow_apply (k : ℕ) : (f ^ k) p = f p ^ k := rfl
@[simp] theorem smul_apply : (c • f) p = c * f p := rfl
@[simp] theorem C_apply : (C c : Fn A) p = c := rfl
@[simp] theorem ofNat_apply (k : ℕ) [k.AtLeastTwo] : (ofNat(k) : Fn A) p = ofNat(k) := rfl

def ev (p : P) : Fn A →ₐ[ℝ] ℝ := ⟨⟨⟨⟨(· p), rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩, fun _ => rfl⟩

@[simp] theorem sum_apply {ι : Type} (s : Finset ι) (f : ι → Fn A) : (∑ i ∈ s, f i) p = ∑ i ∈ s, f i p := map_sum (ev p) ..

@[simp] theorem aeval_apply (q : Polynomial ℝ) : q.aeval f p = q.eval (f p) := (q.aeval_algHom_apply (ev p) f).symm

theorem divisor : IsDivisor fun p => fib A p * f p := f.2

theorem abs_le : |f p| ≤ ‖f‖ := f.1.norm_coe_le_norm p

theorem norm_le {f : Fn A} {c : ℝ} (h : ∀ p, |f p| ≤ c) : ‖f‖ ≤ c :=
  have := Divisors.nonempty P
  (BoundedContinuousFunction.norm_le_of_nonempty (f := f.1)).2 h

variable [DiscreteTopology P]

def mk (f : P → ℝ) (bd : ∃ B, ∀ p, |f p| ≤ B) (h : IsDivisor fun p => fib A p * f p) : Fn A :=
  ⟨.ofNormedAddCommGroupDiscrete f _ bd.choose_spec, h⟩

@[simp] theorem mk_apply (f : P → ℝ) (bd h) : mk (A := A) f bd h p = f p := rfl

def comp {F : ℝ → ℝ} (h : ContDiff ℝ ∞ F) : Fn A := mk (fun p => F (f p))
  ((exists_taylor h ‖f‖).imp fun _ k p => (k.2 _ (f.abs_le p)).1.1) (divisor_comp f.abs_le f.divisor h)

@[simp] theorem comp_apply {F : ℝ → ℝ} (h : ContDiff ℝ ∞ F) : f.comp h p = F (f p) := rfl

def pos : Fn A := mk (fun p => max (f p) 0) ⟨‖f‖, fun p => abs_max_le_max_abs_abs.trans (by simpa using f.abs_le p)⟩
  ((f.divisor.max .zero).congr fun p => by rw [mul_max_of_nonneg _ _ (fib_nonneg A p), mul_zero])

@[simp] theorem pos_apply : f.pos p = max (f p) 0 := rfl

theorem exists_fn_eq_clip_div_fib {D : P → ℝ} (h : IsDivisor D) {B : ℝ} (hB : 0 ≤ B) : ∃ f : Fn A, ∀ p, f p = clip B (D p / fib A p) := by
  refine ⟨mk _ ⟨B, fun p => abs_clip_le hB⟩ ((((convex_fib A).isDivisor.const_mul B).clip h).congr fun p => ?_), fun _ => rfl⟩
  obtain e | l := (fib_nonneg A p).eq_or_lt
  · simp [← e]
  · rw [clip, clip, mul_max_of_nonneg _ _ l.le, mul_min_of_nonneg _ _ l.le, mul_div_cancel₀ _ l.ne', mul_neg, mul_comm]

def PosOn (Λ : Fn A →ₗ[ℝ] ℝ) (S : Set P) : Prop := ∀ u : Fn A, (∀ p, 0 ≤ u p) → (∀ p, u p ≠ 0 → p ∈ S) → 0 ≤ Λ u

theorem posOn_of_cover {ι : Type} (s : Finset ι) (χ : ι → Fn A) {Λ : Fn A →ₗ[ℝ] ℝ} {S : Set P}
    (h : ∀ i ∈ s, PosOn Λ {p ∈ S | 0 < χ i p}) : PosOn Λ {p ∈ S | ∃ i ∈ s, 1 ≤ χ i p} := by
  induction s using Finset.cons_induction with
  | empty => exact fun u _ k => by rw [show u = 0 from ext (by simpa using k), map_zero]
  | cons i s m ih =>
    intro u pos k
    rw [Finset.forall_mem_cons] at h
    have l (p : P) : 0 ≤ ‖u‖ * max (χ i p) 0 := by positivity
    rw [← sub_add_cancel u (u - ‖u‖ • (χ i).pos).pos, map_add]
    refine add_nonneg (h.1 _ (fun p => by simp [pos, l]) fun p ne => ⟨(k p fun e => ne (by simp [e, l])).1,
      not_le.1 fun e => ne (by simp [e, pos])⟩) (ih h.2 _ (by simp) fun p ne => ?_)
    obtain ⟨a, j, mj, b⟩ := k p fun e => ne (by simp [e, l])
    refine ⟨a, j, (Finset.mem_cons.1 mj).resolve_left fun e => ne ?_, b⟩
    simpa using (le_of_abs_le (u.abs_le p)).trans (le_mul_of_one_le_right (norm_nonneg u) (le_max_of_le_left (e ▸ b)))

theorem posOn_of_local {ι : Type} [Fintype ι] (X : ι → Fn A) {Λ : Fn A →ₗ[ℝ] ℝ} {S : Set P}
    (h : ∀ c ∈ closure ((fun p i => X i p) '' S), ∃ δ > 0, PosOn Λ {p ∈ S | ∀ i, |X i p - c i| < δ}) : PosOn Λ S := by
  choose! δ pδ H using h
  have K : IsCompact (closure ((fun p i => X i p) '' S)) := (isCompact_Icc (a := fun i => -‖X i‖) (b := fun i => ‖X i‖)).closure_of_subset
    (image_subset_iff.2 fun p _ => ⟨fun i => (_root_.abs_le.1 ((X i).abs_le p)).1, fun i => le_of_abs_le ((X i).abs_le p)⟩)
  obtain ⟨s, sub, cover⟩ := K.elim_nhds_subcover (fun c => {v | 2 / δ c ^ 2 * ∑ i, (v i - c i) ^ 2 < 1}) fun c _ =>
    (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (by simp)
  refine fun u pos k => posOn_of_cover s (fun c => 2 - (2 / δ c ^ 2) • ∑ i, (X i - C (c i)) ^ 2) (S := S)
    (fun c m v pos k => H c (sub c m) v pos fun p ne => ⟨(k p ne).1, fun i => ?_⟩) u pos fun p ne => ⟨k p ne, ?_⟩
  · have d := pδ c (sub c m)
    have : 2 / δ c ^ 2 * ∑ i, (X i p - c i) ^ 2 < 2 := by simpa using (k p ne).2
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] at this
    refine abs_lt_of_sq_lt_sq ?_ d.le
    linarith [Finset.single_le_sum (fun i _ => sq_nonneg (X i p - c i)) (Finset.mem_univ i)]
  · obtain ⟨c, m, l⟩ := mem_iUnion₂.1 (cover (subset_closure ⟨p, k p ne, rfl⟩))
    exact ⟨c, m, by simp; linarith [l.out]⟩

end Fn

end FormsAsCovers.Infinity.Patch
