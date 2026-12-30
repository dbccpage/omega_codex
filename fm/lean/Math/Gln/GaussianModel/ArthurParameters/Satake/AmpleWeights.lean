import Gln.GaussianModel.ArthurParameters.Satake.DividedDifferences
import Mathlib.Algebra.Polynomial.Roots

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Satake
open Matrix Cartan
variable {ι m : Type} [Fintype ι] [DecidableEq ι] {C : Cartan ι} [Fintype m] {d : ℤ} {r : Frac ι} {l : C.AffWeyl → Frac ι}

theorem prod_simple {R : Type} [CommRing R] {f : C.Root → R} (odd : ∀ α, f (-α) = -f α) (i) : ∏ α ∈ positive C, f (C.s i • α) = -∏ α ∈ positive C, f α := by
  have m : C.simple i ∈ positive C := by simp [positive]
  have k (α) (h : α ∈ (positive C).erase (C.simple i)) : C.s i • α ∈ (positive C).erase (C.simple i) := by
    simp [positive] at h ⊢; exact ⟨fun e => by simp [eq_inv_smul_iff.2 e] at h, h.2.smul h.1⟩
  rw [← Finset.mul_prod_erase _ _ m, ← Finset.mul_prod_erase _ f m, Root.refl_self, odd, neg_mul, Finset.prod_nbij' _ _ k k (by simp) (by simp) fun _ _ => rfl]

def sgn (w : C.Weyl) : ℤ := ∏ α ∈ positive C, if (w • α).Pos then 1 else -1

theorem prod_smul (w : C.Weyl) : sgn w * sgn w = 1 ∧ ∀ {R : Type} [CommRing R] {f : C.Root → R}, (∀ α, f (-α) = -f α) →
    ∏ α ∈ positive C, f (w • α) = sgn w * ∏ α ∈ positive C, f α := by
  induction w using Weyl.pos_induction with
  | one => simp [show sgn (1 : C.Weyl) = 1 from Finset.prod_eq_one (by simp [positive])]
  | step w i _ ih =>
    have : sgn (w * C.s i) = -sgn w := by simp only [sgn, mul_smul]; exact prod_simple (f := fun α => if (w • α).Pos then 1 else -1) (by simp [apply_ite Neg.neg]) i
    exact ⟨by simp [this, ih.1], fun {_ _ f} odd => by simp [this, mul_smul, prod_simple (f := (f <| w • ·)) (by simp [odd]), ih.2 odd]⟩

theorem fin_Δ (w : C.Weyl) : fin w • Δ C = (sgn w : Frac ι) * Δ C := by
  simpa [Δ, Finset.smul_prod'] using (prod_smul w).2 (f := fun α => wt α.wt) (by simp)

theorem sgn_mul (v w : C.Weyl) : sgn (v * w) = sgn v * sgn w := Int.cast_injective (α := Frac ι) <| mul_right_cancel₀ (Δ_ne_zero (C := C)) <| by
  rw [← fin_Δ, map_mul, mul_smul]; simp [fin_Δ]; ring

@[simp] theorem sgn_one : sgn (1 : C.Weyl) = 1 := Finset.prod_eq_one (by simp [positive])

@[simp] theorem sgn_inv (w : C.Weyl) : sgn w⁻¹ = sgn w := left_inv_eq_right_inv (by simp [← sgn_mul]) (prod_smul w).1

@[simp] theorem sgn_refl (α : C.Root) : sgn α.refl = -1 := by
  obtain ⟨w, i, rfl⟩ := α.exists_simple
  rw [Root.refl_smul, sgn_mul, sgn_mul, mul_right_comm, sgn_inv, (prod_smul w).1, one_mul, ← sgn_one (C := C)]
  simp only [sgn, one_smul]; exact prod_simple (f := fun α => if α.Pos then 1 else -1) (by simp [apply_ite Neg.neg]) i

theorem sign_eq_sgn {u : List C.Node} (x : Sub u) : sign x.1 = sgn (walk u x.1).lin := by
  induction u, x using Sub.induction with
  | nil => simp [sign]
  | step s w b x ih => cases b <;> simp [sgn_mul, ← ih, sign, pow_succ]

theorem div_Δ_mem (h : r ∈ forms ι d) (skew : ∀ α : C.Root, fin α.refl • r = -r) : r / Δ C ∈ forms ι (d - (positive C).card) := by
  refine mem_forms_of_mul (s := Δ C) (j := d) ?_ (prod_mem_forms _) Δ_ne_zero (by rwa [mul_div_cancel₀ _ Δ_ne_zero])
  have key (S : Finset C.Root) (α) (pos : insert α S ⊆ positive C) (no : α ∉ S) {c} (p : wt α.wt * c ∈ polys ι) (q : (∏ β ∈ S, wt β.wt) * c ∈ polys ι) : c ∈ polys ι := by
    induction S using Finset.induction with
    | empty => simpa using q
    | insert β S n ih =>
      refine ih (by grind) (by grind) (mem_of_coprime (a := ⟨α, 0⟩) (wt_mem β.wt) (fun z e => ?_) ?_ (by simpa [n, mul_assoc] using q))
      · obtain rfl | rfl : β = α ∨ β = -α := (root_eq_smul ((root_zero β).trans e)).imp (congrArg AffRoot.root) (congrArg AffRoot.root)
        exacts [by simp at no, by simp +contextual [Finset.insert_subset_iff, positive] at pos; tauto]
      · rw [root_zero, mul_left_comm]; exact mul_mem (mem_polys (prod_mem_forms S)) p
  suffices ∀ S ⊆ positive C, r / ∏ β ∈ S, wt β.wt ∈ polys ι from this _ subset_rfl
  intro S pos
  induction S using Finset.induction with
  | empty => simpa using mem_polys h
  | insert α S no ih =>
    have : ∏ β ∈ S, wt β.wt ≠ 0 := by simp [Finset.prod_eq_zero_iff]
    have := wt_ne_zero α
    refine key S α pos no ?_ ?_ <;> rw [Finset.prod_insert no]
    · convert ih (by grind) using 1; field_simp
    · convert Subalgebra.smul_mem _ (mem_polys (diff_mem α h)) (2⁻¹ : ℂ) using 1; rw [skew, Algebra.smul_def, map_inv₀, map_ofNat]; field_simp; ring

theorem exists_degree {p : ι → ℝ} (neg : ∀ i, p i < 0) : ∃ ν, ∑ w : C.Weyl, sgn w * (∑ i, p i * w⁻¹.co ν i) ^ (positive C).card ≠ 0 := by
  by_contra! z
  let L (w : C.Weyl) : (ι → ℤ) →+ ℝ := .mk' (∑ i, p i * w⁻¹.co · i) (by simp [mul_add, Finset.sum_add_distrib])
  have key (S : Finset C.Root) (c : C.Weyl → ℝ) (z : ∀ ν, ∑ w, c w * L w ν ^ S.card = 0) : ∑ w, c w * ∏ α ∈ S, L w α.co = 0 := by
    clear_value L
    induction S using Finset.cons_induction generalizing c with
    | empty => simpa using z 0
    | cons α S no ih =>
      simp only [Finset.prod_cons, ← mul_assoc]; refine ih _ fun ν => ?_
      have : ∑ w, .C (c w) * (.C (L w ν) + .X * .C (L w α.co) : Polynomial ℝ) ^ (S.card + 1) = 0 := Polynomial.eq_zero_of_infinite_isRoot _ <|
        Set.infinite_of_injective_forall_mem Nat.cast_injective fun k => by
          have := z (ν + k • α.co); simp only [map_add, map_nsmul, Finset.card_cons] at this; simpa [Polynomial.eval_finsetSum, -Polynomial.X_mul_C] using this
      refine mul_left_cancel₀ (Nat.cast_add_one_ne_zero S.card) ?_
      have := congr((Polynomial.derivative $this).eval 0)
      simp [Polynomial.eval_finsetSum, Polynomial.derivative_pow] at this
      rw [mul_zero, ← this, Finset.mul_sum]; congr! 1; ring
  have e (w : C.Weyl) : ∏ α ∈ positive C, L w α.co = sgn w * ∏ α ∈ positive C, ∑ i, p i * α.co i := by simpa [L] using (prod_smul w⁻¹).2 (f := fun α => L 1 α.co) (by simp)
  obtain ⟨α, pos, e⟩ : ∃ α ∈ positive C, ∑ i, p i * α.co i = 0 := by simpa [e, ← mul_assoc, ← Int.cast_mul, (prod_smul _).1, Finset.prod_eq_zero_iff] using key _ _ z
  have pos := Root.pos_iff_co.1 (show α.Pos by simpa [positive] using pos)
  exact α.co_ne_zero (funext fun i => by
    simpa [(neg i).ne] using (Finset.sum_eq_zero_iff_of_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg (neg i).le (Int.cast_nonneg (pos i))).1 e i (Finset.mem_univ i))

def weight (p : ι → ℝ) : Frac ι := ∑ i, (p i : ℂ) • wt (Pi.single i 1)

theorem weight_mem (p : ι → ℝ) : weight p ∈ forms ι 1 := sum_mem fun _ _ => Submodule.smul_mem _ _ (wt_mem _)

theorem value_wt (ν μ : ι → ℤ) : HasValue (atCo ν 0) (wt μ) ((μ ⬝ᵥ ν : ℤ) : ℂ) := atCo_wtP ν μ 0 ▸ hasValue_frac _ _

theorem value_δ (ν : ι → ℤ) : HasValue (atCo ν 0) δ 0 := by simpa [δ] using hasValue_frac (atCo ν 0) (.X none)

variable (C) in
theorem exists_skew {p : ι → ℝ} (neg : ∀ i, p i < 0) : ∃ c : ℝ, c ≠ 0 ∧ ∀ n ≤ (positive C).card,
    ∑ w : C.Weyl, (sgn w : Frac ι) * (fin w • weight p) ^ n = if n = (positive C).card then (c : ℂ) • Δ C else 0 := by
  have mem (n : ℕ) := div_Δ_mem (C := C) (d := n) (sum_mem (t := .univ) fun (w : C.Weyl) _ => mul_mem_forms (int_mem (sgn w)) (pow_mem_forms (smul_mem_forms (fin w) (weight_mem p)) n))
    fun α => by rw [Finset.smul_sum, ← Finset.sum_neg_distrib]; exact Fintype.sum_equiv (.mulLeft α.refl) _ _ (by simp [sgn_mul, mul_smul])
  obtain ⟨c, e⟩ := forms_zero (sub_self ((positive C).card : ℤ) ▸ mem (positive C).card)
  rw [div_eq_iff Δ_ne_zero, smul_one_mul] at e
  have val (ν) : ((∑ w : C.Weyl, sgn w * (∑ i, p i * w⁻¹.co ν i) ^ (positive C).card : ℝ) : ℂ) = c * ∏ α ∈ positive C, (α.wt ⬝ᵥ ν : ℤ) := by
    have : ∑ w : C.Weyl, (sgn w : Pol ι) * (∑ i, (p i : ℂ) • wtP (w.wt (Pi.single i 1))) ^ (positive C).card = c • ∏ α ∈ positive C, wtP α.wt :=
      frac_injective (by simpa [frac_wtP, weight, Finset.smul_sum, Δ, -Complex.coe_smul] using e)
    simpa [Weyl.wt_dot, -Complex.coe_smul] using congr(atCo ν 0 $this)
  have ne : ∏ α ∈ positive C, α.wt ⬝ᵥ C.reg ≠ 0 := Finset.prod_ne_zero_iff.2 fun α _ => C.isRegular_reg α
  obtain ⟨c, rfl⟩ : ∃ r : ℝ, r = c := ⟨_ / (∏ α ∈ positive C, α.wt ⬝ᵥ C.reg : ℤ), (Complex.ofReal_div ..).trans (div_eq_of_eq_mul (by exact_mod_cast ne) (val C.reg))⟩
  obtain ⟨ν, deg⟩ := exists_degree (C := C) neg
  refine ⟨c, fun z => deg (Complex.ofReal_injective ((val ν).trans (by simp [z]))), fun n le => ?_⟩
  split_ifs with k
  exacts [k ▸ e, by simpa [Δ_ne_zero] using forms_neg (mem n)]

structure Parts (l : C.AffWeyl → Frac ι) extends Level C where
  p : ι → ℝ
  neg (i) : p i < 0
  Q : (ι → ℤ) → Frac ι
  eq (x) : l x = Q x.shift + (x • weight p - weight p)
  form (ν) : Q ν ∈ forms ι 1
  mul (x y : C.AffWeyl) : Q (x * y).shift = Q x.shift + x • Q y.shift
  near (ν) : Near (Q ν) (κ ν)

namespace IsAmple
variable (h : IsAmple l)
include h

theorem one : l 1 = 0 := by simpa using h.mul 1 1

theorem mem (x) : l x ∈ forms ι 1 := by
  induction x using AffWeyl.induction with
  | one => simp [h.one]
  | step x s _ ih => obtain ⟨c, -, e⟩ := h.node s; rw [h.mul, e]; exact add_mem ih (smul_mem_forms _ (Submodule.smul_mem _ _ (root_mem _)))

theorem pos (ν) (x : C.AffWeyl) (k : ∀ a ∈ x⁻¹.inversions, 0 < a.root.wt ⬝ᵥ ν) : ∃ r : ℝ, HasValue (atCo ν 0) (l x) (r : ℂ) ∧ 0 ≤ r ∧ (r = 0 → x = 1) := by
  induction x using AffWeyl.induction with
  | one => exact ⟨0, by simpa [h.one] using .zero⟩
  | step x s p ih =>
    obtain ⟨c, pos, e⟩ := h.node s
    obtain ⟨r, v, le, -⟩ := ih fun a ⟨q, n⟩ => k a ⟨q, by
      simpa [mul_smul] using s.smul_pos _ (AffRoot.neg_pos.2 n) fun e => by simp [← e, q] at p⟩
    have := mul_pos pos (Int.cast_pos.2 (k _ ⟨p, by simp [mul_smul]⟩))
    refine ⟨r + c * ((x • s.aff).root.wt ⬝ᵥ ν : ℤ), ?_, by linarith, fun _ => by linarith⟩
    rw [h.mul, e, smul_const_smul, smul_root]
    simpa [root, Int.cast_smul_eq_zsmul, -AffRoot.smul_level] using v.add (((value_wt ν (x • s.aff).root.wt).add ((value_δ ν).smul (x • s.aff).level)).smul c)

theorem parts : Nonempty (Parts l) := by
  choose c pos e using h.node
  let p (i) := -c (.inl i)
  let L (x) := l x - (x • weight p - weight p)
  have mul (x y) : L (x * y) = L x + x • L y := by simp only [L, h.mul, smul_sub, mul_smul]; ring
  have zero (w : C.Weyl) : L (fin w) = 0 := by
    induction w using Weyl.induction with
    | one => simp [L, h.one]
    | step i w ih =>
      rw [map_mul, mul, ih, smul_zero, add_zero, show fin (C.s i) = Node.refl (.inl i) by simp [Node.refl, Node.aff]]
      simp [L, e, weight, Finset.smul_sum, refl_wt, smul_sub, -Complex.coe_smul]; simp [Node.aff, Pi.single_apply, p, -Complex.coe_smul]
  have eq (x : C.AffWeyl) : L ⟨x.shift, 1⟩ = L x := by simpa [zero, show ⟨x.shift, 1⟩ * fin x.lin = x by ext1 <;> simp] using (mul ⟨x.shift, 1⟩ (fin x.lin)).symm
  have form (x) : L x ∈ forms ι 1 := sub_mem (h.mem x) (sub_mem (smul_mem_forms _ (weight_mem p)) (weight_mem p))
  choose κ mem sp div using fun ν => specializesTo_form (form ⟨ν, 1⟩)
  have law (x : C.AffWeyl) (ν) : κ (x * ⟨ν, 1⟩).shift = κ x.shift + fin x.lin • κ ν := (sp _).unique (by rw [eq, mul, ← eq x]; exact (sp _).add ((sp ν).act x))
  refine ⟨⟨.mk' κ fun μ ν => by simpa using law ⟨μ, 1⟩ ν, mem, fun w ν => by simpa [show κ 0 = 0 by simpa using law 1 0] using (law (fin w) ν).symm, (injective_iff_map_eq_zero _).2 fun ν (z : κ ν = 0) => ?_⟩,
    p, fun i => neg_neg_of_pos (pos _), (L ⟨·, 1⟩), fun x => by rw [eq]; simp [L], fun _ => form _, fun x y => by simp only [eq, mul], fun ν => .near_of_specializesTo (sp ν)⟩
  obtain ⟨r, v, -, one⟩ := h.pos ν ⟨ν, 1⟩ (by simp [AffWeyl.inversions, AffRoot.Pos]; grind)
  obtain ⟨c, -, k, m⟩ := specializesTo_form (h.mem ⟨ν, 1⟩)
  obtain ⟨_, -, q, -⟩ := specializesTo_form (weight_mem p)
  obtain rfl : c = 0 := k.unique (by simpa [L, z] using (sp ν).add ((q.act (⟨ν, 1⟩ : C.AffWeyl)).sub q))
  exact congr($(one (Complex.ofReal_eq_zero.1 (v.unique (by simpa [δ_ne_zero] using (value_δ ν).mul (hasValue_form _ m))))).shift)

end IsAmple

theorem Parts.moments (S : Parts l) : ∃ c : ℝ, c ≠ 0 ∧ ∀ (mass : m → ℂ) (ν : m → ι → ℤ),
    (∀ (w : C.Weyl) (f : _ → Frac ι), ∑ a, mass a • f (w.co (ν a)) = ∑ a, mass a • f (ν a)) → ∀ n ≤ (positive C).card,
      ∑ w : C.Weyl, ∑ a, mass a • ((sgn w : Frac ι) * l ⟨ν a, w⟩ ^ n) = if n = (positive C).card then (c * ∑ a, mass a) • Δ C else 0 := by
  obtain ⟨c, ne, skew⟩ := exists_skew C S.neg
  refine ⟨c, ne, fun mass ν sym n le => ?_⟩
  have one (ν) : ∑ w : C.Weyl, (sgn w : Frac ι) * l ⟨ν, w⟩ ^ n = (⟨ν, 1⟩ : C.AffWeyl) • if n = (positive C).card then (c : ℂ) • Δ C else 0 := by
    have e (w : C.Weyl) : l ⟨ν, w⟩ = (⟨ν, 1⟩ : C.AffWeyl) • fin w • weight S.p + (S.Q ν - weight S.p) := by
      rw [S.eq, ← mul_smul, show (⟨ν, 1⟩ * fin w : C.AffWeyl) = ⟨ν, w⟩ by ext1 <;> simp]; ring
    trans ∑ k ∈ .range (n + 1), (⟨ν, 1⟩ : C.AffWeyl) • (∑ w : C.Weyl, (sgn w : Frac ι) * (fin w • weight S.p) ^ k) * ((S.Q ν - weight S.p) ^ (n - k) * n.choose k)
    · simp only [e, add_pow, Finset.smul_sum, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]; simp [mul_assoc]
    rw [Finset.sum_range_succ, skew n le, Finset.sum_eq_zero fun k lt => by rw [Finset.mem_range] at lt; simp [skew k (by omega), (lt.trans_le le).ne]]; simp
  rw [Finset.sum_comm]; simp only [← Finset.smul_sum, one]; split_ifs; swap; · simp
  obtain ⟨z, e⟩ := forms_zero <| sub_self ((positive C).card : ℤ) ▸ div_Δ_mem (C := C) (r := ∑ a, mass a • (⟨ν a, 1⟩ : C.AffWeyl) • Δ C)
    (sum_mem fun a _ => Submodule.smul_mem _ _ (smul_mem_forms _ (prod_mem_forms _))) fun α => by
      have e (ν) : fin α.refl • (⟨ν, 1⟩ : C.AffWeyl) • Δ C = (⟨α.refl.co ν, 1⟩ : C.AffWeyl) • fin α.refl • Δ C := by simp only [← mul_smul]; congr 1; ext1 <;> simp
      simpa [Finset.smul_sum, e, fin_Δ] using sym α.refl fun ν => (⟨ν, 1⟩ : C.AffWeyl) • Δ C
  rw [div_eq_iff Δ_ne_zero, smul_one_mul] at e
  have sp : Sp (Δ C) (Δ C) := by simpa [Δ, frac_wtP] using hasValue_frac (frac.comp spP) (∏ α ∈ positive C, wtP α.wt)
  have := (sp.smul z).unique (e ▸ HasValue.sum _ fun a _ => (sp.act (⟨ν a, 1⟩ : C.AffWeyl)).smul (mass a))
  simp only [smul_const_smul, smul_comm (mass _) (c : ℂ), ← Finset.smul_sum, e, this]; simp [mul_smul, Finset.sum_smul, -Complex.coe_smul]

end ArthurParameters.Satake
