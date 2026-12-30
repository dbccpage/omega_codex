import Gln.GaussianModel.ArthurParameters.Trace.Defs
import Gln.GaussianModel.ArthurParameters.Trace.Limit.Stalk

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Limit
open Matrix Cartan Satake Trace Chow
variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Fintype I] {C : Cartan ι} {u w E : List C.Node}

theorem divisor_line (w : List C.Node) (j) : ∃ r ∈ forms ι 1, ∃ c : ℕ → ℂ, ∀ ε : Satake.Sub w, divisor w j ε.1 = r + ∑ i ∈ .range w.length, c i • line w ε.1 i := by
  induction w generalizing j with
  | nil => exact ⟨0, zero_mem _, by simp [divisor]⟩
  | cons s w h =>
    simp only [Sub.cons.surjective.forall, List.length_cons, Finset.sum_range_succ']
    obtain _ | j := j
    · exact ⟨_, root_mem s.aff, fun i => if i = 0 then -1 else 0, by simp [divisor, line]⟩
    obtain ⟨r, m, c, e⟩ := h j
    obtain ⟨z, f⟩ := forms_zero (diff_mem_forms s.aff m)
    have : s.refl • r = r - z • root s.aff := by rw [div_eq_iff (root_ne_zero _), smul_one_mul] at f; rw [← f, sub_sub_cancel]
    exact ⟨r, m, (·.casesOn (-z) c), by rintro ⟨_ | _, ε⟩ <;> simp [divisor, line, e, this, Finset.smul_sum]; ring⟩

theorem line_induction {P : ℕ → (Satake.Sub w → Frac ι) → Prop} {d : ℕ} {v} (m : v ∈ (H w).L d) (zero : ∀ d, P d 0) (one : P 0 1)
    (add : ∀ d v z, P d v → P d z → P d (v + z)) (smul : ∀ d v (c : ℂ), P d v → P d (c • v))
    (left : ∀ d v, ∀ r ∈ forms ι 1, P d v → P (d + 1) (r • v)) (mul : ∀ d v g, P d v → P (d + 1) fun ε => bundle ε g * v ε) : P d v := by
  let Q (d : ℤ) : Submodule ℂ (Satake.Sub w → Frac ι) := d.casesOn (fun d => ⟨⟨⟨{v | P d v}, add _ _ _⟩, zero d⟩, fun _ _ => smul _ _ _⟩) ⊥
  have up {d v} {a : Satake.Sub w → Frac ι} (h : ∀ d v, P d v → P (d + 1) (a * v)) (m : v ∈ Q d) : a * v ∈ Q (d + 1) := by
    obtain d | d := d
    exacts [h d v m, by simp [show v = 0 from m]]
  refine word_induction (P := fun d v => v ∈ Q d) m one (fun _ _ _ => add_mem) (fun i j r v f m => ?_) fun d j v m => ?_
  · refine forms_induction (P := fun i r => r • v ∈ Q (i + j)) f (by simp) (by simpa) (fun _ r s a b => add_smul r s v ▸ add_mem a b)
      (fun _ r c a => smul_assoc c r v ▸ Submodule.smul_mem _ c a) fun d r s _ f _ a => ?_
    rw [add_right_comm, mul_smul]; exact up (a := fun _ => s) (left · · s f) a
  obtain ⟨r, f, c, e⟩ := divisor_line w j
  convert add_mem (up (a := fun _ => r) (left · · r f) m) (sum_mem fun i (_ : i ∈ Finset.range w.length) =>
    Submodule.smul_mem _ (c i) (up (a := (bundle · (unit i))) (mul · · (unit i)) m)) using 1
  ext ε; simp only [e, add_mul, Finset.sum_mul, Pi.add_apply, Finset.sum_apply]
  congr! 2 with i l; simp [bundle, comb_unit _ (Finset.mem_range.1 l)]

abbrev Forgets (r : Frac ι) (c : ℂ) : Prop := HasValue (MvPolynomial.aeval 0) r c

theorem forgets_form {r : Frac ι} {d} (m : r ∈ forms ι d) (ne : d ≠ 0) : Forgets r 0 := by
  refine forms_induction (P := fun d r => d ≠ 0 → Forgets r 0) m (fun _ _ => .zero) (by simp) (fun _ _ _ a b n => by simpa using (a n).add (b n))
    (fun _ _ c a n => by simpa using (a n).smul c) (fun d r s m _ e _ _ => ?_) ne
  suffices Forgets s 0 by simpa using this.mul (hasValue_form _ m)
  obtain rfl | ⟨μ, rfl⟩ := e
  · convert hasValue_frac (ι := ι) (F := ℂ) (MvPolynomial.aeval 0) (.X none) <;> simp [δ]
  · convert hasValue_frac (F := ℂ) (MvPolynomial.aeval 0) (wtP μ) <;> simp [aeval_wtP, frac_wtP, -MvPolynomial.aeval_zero, -MvPolynomial.aeval_eq_eval]

theorem Forgets.act {r : Frac ι} {c} (y : C.AffWeyl) : Forgets r c → Forgets (y • r) c := fun ⟨n, d, ne, e, f⟩ =>
  have z (p : Pol ι) : MvPolynomial.aeval (0 : Option ι → ℂ) (affineWeylPolynomialAction₂ y p) = MvPolynomial.aeval 0 p := pol_ext (A := ℂ) (f := (MvPolynomial.aeval 0).comp (affineWeylPolynomialAction₂ y)) (by simp)
    (by simp [affineWeylPolynomialAction_wtP, aeval_wtP, -MvPolynomial.aeval_zero, -MvPolynomial.aeval_eq_eval]) p
  ⟨affineWeylPolynomialAction₂ y n, affineWeylPolynomialAction₂ y d, by rwa [z], by simp [← smul_frac, ← e], by rwa [z, z]⟩

structure Reduces (d : ℤ) (v : Satake.Sub w → Frac ι) (P : Chow.Sym (Fin w.length → ℤ)) : Prop where
  homog {A : Type} [CommRing A] [Algebra ℂ A] (e : _ →+ A) (c : ℂ) : Chow.Sym.lift (c • e) P = c ^ d • Chow.Sym.lift e P
  value {I : Type} [Fintype I] {μ : I → Frac ι} {e : I → Satake.Sub w} (f : _ →ₗ[ℂ] ℂ) :
    (∀ Q, Forgets (∑ i, μ i * Chow.Sym.lift (bundle (e i)) Q) (f Q)) → Forgets (∑ i, μ i * v (e i)) (f P)

theorem exists_reduces {d v} (m : v ∈ (H w).L d) : ∃ P, Reduces d v P := by
  have zero (d) : ∃ P, Reduces (w := w) d 0 P := ⟨0, by simp, fun _ _ => by simpa using .zero⟩
  obtain l | l := lt_or_ge d 0
  · exact (funext fun ε => forms_neg (word_forms m ε) l : v = 0) ▸ zero d
  lift d to ℕ using l
  refine line_induction (P := fun d v => ∃ P, Reduces d v P) m (zero ·) ⟨1, by simp, fun _ h => by simpa using h 1⟩ ?_ ?_ ?_ ?_
  · rintro d v z ⟨P, p⟩ ⟨Q, q⟩
    exact ⟨P + Q, fun e c => by simp [p.1, q.1], fun f h => by simpa [mul_add, Finset.sum_add_distrib] using (p.2 f h).add (q.2 f h)⟩
  · rintro d v c ⟨P, p⟩
    exact ⟨c • P, fun e _ => by simp [p.1, smul_comm c], fun f h => by simpa [Finset.smul_sum] using (p.2 f h).smul c⟩
  · rintro d v r m ⟨P, p⟩
    exact ⟨0, by simp, fun f h => by simpa [Finset.mul_sum, mul_left_comm] using (forgets_form m one_ne_zero).mul (p.2 f h)⟩
  rintro d v g ⟨P, p⟩
  refine ⟨c₁ g * P, fun e c => by rw [zpow_natCast]; simp [p.1, pow_succ, mul_smul], fun {_ _ μ e} f h => ?_⟩
  simpa [mul_assoc] using p.2 (μ := fun i => μ i * bundle (e i) g) (e := e) (f ∘ₗ .mulLeft ℂ (c₁ g)) fun Q => by simpa [mul_assoc] using h (c₁ g * Q)

theorem Reduces.pair {i j v z P Q} (p : Reduces (w := u) i v P) (q : Reduces (w := w) j z Q) {μ : I → Frac ι} {a : I → Satake.Sub u} {b : I → Satake.Sub w} (f : _ →ₗ[ℂ] _ →ₗ[ℂ] ℂ)
    (h : ∀ P Q, Forgets (∑ i, μ i * Chow.Sym.lift (bundle (a i)) P * Chow.Sym.lift (bundle (b i)) Q) (f P Q)) :
    Forgets (∑ i, μ i * v (a i) * z (b i)) (f P Q) := q.2 (f P) fun Q => by
  simp only [mul_right_comm _ (v _)]
  exact p.2 (f.flip Q) fun P => by simpa [mul_right_comm] using h P Q

theorem line_append (ε : Satake.Sub u) (l j) :
    line (u ++ w) (ε.1 ++ l) j = if j < u.length then line u ε.1 j else walk u ε.1 • line w l (j - u.length) := by
  induction u, ε using Sub.induction generalizing j with
  | nil => simp
  | step s u b ε h => cases j <;> simp [line, h, mul_smul]

theorem line_reverse (ε : Satake.Sub u) {i j} (e : i + j + 1 = u.length) : line u ε.1 i = -(walk u ε.1 • line u.reverse ε.1.reverse j) := by
  induction u, ε using Sub.induction generalizing i with
  | nil => simp at e
  | step s u b ε h =>
    have := line_append (w := [s]) ε.reverse [b] j
    simp only [Sub.moves_reverse, List.length_cons] at this e
    obtain _ | i := i
    · obtain rfl : j = u.length := by omega
      cases b <;> simp [this, line, mul_smul]
    · simp [this, line, h (i := i) (by omega), show j < u.length by omega, mul_smul]

def graded (q : ℕ) (y : C.AffWeyl) (a : Mat E E) : ℂ :=
  ∑ j, (q : ℂ) ^ (stalk E y).deg j * val (MvPolynomial.aeval 0) (integral E ((stalk E y).c j * a *ᵥ (stalk E y).P j))

theorem forgets_graded {μ ν : I → Frac ι} {a b : I → Satake.Sub E} {y} (hμ : ∀ i, μ i ≠ 0 → walk E (a i).1 = y) (hν : ∀ i, ν i ≠ 0 → walk E (b i).1 ≠ y)
    {x A : Mat E E} {q : ℕ} (ne : q ≠ 0) {d} (hA : IsHom (H E) (H E) d A) (tot : ∀ m n, ∀ v ∈ (H E).L m, ∀ z ∈ (H E).L n,
      Forgets (∑ i, (μ i + ν i) * v (a i) * z (b i)) ((q : ℂ)⁻¹ ^ n * val (MvPolynomial.aeval 0) (integral E (z * x *ᵥ v)))) :
    Forgets (∑ i, μ i * (A (a i) (b i) * euler E (b i).1)) (graded q y (x * A) / q ^ E.length) := by
  set S := stalk E y
  convert HasValue.sum .univ fun j _ => tot _ _ _ (hA.maps (S.P_mem j)) _ (S.c_mem j) using 1
  swap
  · rw [graded, Finset.sum_div]; congr! 1 with j
    rw [mulVec_mulVec, _root_.inv_zpow', neg_sub, zpow_sub₀ (mod_cast ne), zpow_natCast]; ring
  rw [Finset.sum_comm]; congr! 1 with i
  have keeps {ε ε'} (n : A ε ε' ≠ 0) : walk E ε.1 = walk E ε'.1 := by simpa only [wordOf_endpoint] using hA.1 _ _ n
  have (j : S.J) : ν i * (A *ᵥ S.P j) (a i) * S.c j (b i) = 0 :=
    by_contra fun n => hν i (left_ne_zero_of_mul (left_ne_zero_of_mul n)) (S.supp j _ (right_ne_zero_of_mul n))
  simp only [add_mul, this, add_zero]
  by_cases z : μ i = 0
  · simp [z]
  have (ε : Satake.Sub E) : A (a i) ε * ∑ j, S.P j ε * S.c j (b i) = if ε = b i then A (a i) ε * euler E ε.1 else 0 := by
    by_cases n : A (a i) ε = 0
    exacts [by simp [n], by simp [S.sum _ ((keeps n).symm.trans (hμ i z))]]
  simp only [mul_assoc, ← Finset.mul_sum, mulVec, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]; simp [← Finset.mul_sum, this]

end ArthurParameters.Limit
