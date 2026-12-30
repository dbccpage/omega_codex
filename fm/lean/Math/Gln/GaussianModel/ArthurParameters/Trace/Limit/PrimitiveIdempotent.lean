import Gln.GaussianModel.ArthurParameters.Trace.Limit.Stalk
import Gln.GaussianModel.ArthurParameters.Satake.PrimeRoots

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Limit
open Matrix Cartan Satake
variable {ι : Type} [Fintype ι] [DecidableEq ι] {C : Cartan ι} {φ : Pol ι →ₐ[ℂ] ℂ} {D w : List C.Node} {x A B : Mat D D} {d : ℤ}

variable (C φ) in
structure IsRegular : Prop where
  root (a : C.AffRoot) : φ (affineRootPolynomial a) ≠ 0
  one : ∃ r ∈ forms ι 1, HasValue φ r 1

theorem IsRegular.walls (h : IsRegular C φ) : ∀ (w : List C.Node) (l) (y : C.AffWeyl), ∃ c ≠ 0, HasValue φ (y • walls w l) c
  | s :: w, b :: l, y => have ⟨c, ne, v⟩ := h.walls w l (y * step s.aff b)
    ⟨_, mul_ne_zero (h.root (y • s.aff)) ne, by simpa [Satake.walls, frac_affineRootPolynomial, mul_smul] using (hasValue_frac φ (affineRootPolynomial (y • s.aff))).mul v⟩
  | [], _, _ | _ :: _, [], _ => ⟨1, one_ne_zero, by simpa [Satake.walls] using .one⟩

theorem IsRegular.entry (h : IsRegular C φ) (a : IsHom (H D) (H D) d A) (i j) : HasValue φ (A i j) (val φ (A i j)) := by
  obtain ⟨c, ne, v⟩ := h.walls D j.1 1
  have := (hasValue_form φ (word_forms ((bend_mem_iff_isHom a.keeps rfl).2 a) (.append (i, .reverse j)))).div v ne
  rw [bend_apply_append_reverse, one_smul, mul_div_cancel_right₀ _ (walls_ne_zero _ _)] at this
  exact this.eq ▸ this

def weigh (e : C.AffWeyl → ℂ) (A : Mat D D) : Mat D D := .of fun i j => e (walk D i.1) • A i j

theorem keeps_weigh (e) (k : Keeps (H D) (H D) A) : Keeps (H D) (H D) (weigh e A) := fun i j ne => k i j fun z => ne (by simp [weigh, z])

theorem walk_eq (k : Keeps (H D) (H D) A) {i j} (ne : A i j ≠ 0) : walk D i.1 = walk D j.1 := by simpa only [wordOf_endpoint] using k i j ne

theorem weigh_mul (e) (A B : Mat D D) : weigh e A * B = weigh e (A * B) := by ext; simp [weigh, mul_apply, Finset.smul_sum]

theorem mul_weigh (e) (k : Keeps (H D) (H D) A) : A * weigh e B = weigh e (A * B) := by
  ext i j; simp only [weigh, mul_apply, of_apply, Finset.smul_sum]; congr! 1 with l
  by_cases z : A i l = 0
  exacts [by simp [z], by simp [walk_eq k z]]

def weightedSupertrace (e : C.AffWeyl → ℂ) (A : Mat D D) : Frac ι := (weigh (fun y => (-1) ^ y.length * e y) A).trace

theorem weightedSupertrace_eq (e) (A : Mat D D) : weightedSupertrace e A = ∑ y, (sign y.1 : Frac ι) * weigh e A y y := by
  simp [weightedSupertrace, trace, weigh, sign_eq, Algebra.smul_def, mul_assoc]

variable (φ x) in
def Pairs (v : Satake.Sub w → Frac ι) (b : ℂ) : Prop := ∀ d ≤ 0, ∀ (ψ) (c : ℂ), IsHom (H D) (H D) d ψ → x * ψ * x = c • x → (d < 0 → c = 0) →
  HasValue φ (integral w (v * correspondenceCycle (Satake.flip ψ) w)) (b * c)

theorem pairs_weigh (p : IsPrimitive x) (hw : w = D ++ D.reverse) {e b} (v : HasValue φ (weightedSupertrace e x) b) : Pairs φ x (correspondenceCycle (weigh e x) w) b := by
  intro d _ ψ c h eq _
  rw [integral_bend_mul_bend_eq_supertrace (keeps_weigh e p.hom.keeps) _ hw, Satake.flip_flip, weigh_mul, ← weightedSupertrace_eq, mul_comm b]
  convert v.smul c using 1
  conv_lhs => rw [weightedSupertrace, ← p.idem, mul_assoc, ← mul_weigh _ p.hom.keeps, trace_mul_comm, weigh_mul, eq]
  simp [weightedSupertrace, trace, weigh, Finset.smul_sum, smul_comm c]

section
variable (h : IsRegular C φ) (hw : w = D ++ D.reverse) {v : Satake.Sub w → Frac ι} {u : Satake.Sub w → ℂ}
include h hw

theorem exists_lower (val : ∀ ε, HasValue φ (v ε) (u ε)) (n : ℤ)
    (z : ∀ d ψ, IsHom (H D) (H D) d ψ → d + n < D.length → HasValue φ (integral w (v * correspondenceCycle (Satake.flip ψ) w)) 0) :
    ∃ Z ∈ (H w).L n, ∀ ε, walk w ε.1 = 1 → HasValue φ (Z ε) (u ε) := by
  have S := stalk w 1
  have (j : S.J) : ∃ Z ∈ (H w).L n, ∀ ε, HasValue φ (Z ε - integral w (v * S.c j) * S.P j ε) 0 := by
    have P (ε) := hasValue_form φ (word_forms (S.P_mem j) ε)
    obtain l | l := lt_or_ge n (S.deg j)
    · obtain ⟨A, a, e⟩ := exists_isHom_correspondenceCycle_eq (d := D.length - S.deg j) hw (Obj.congr (S.c_mem j) (fun _ => rfl) (by simp [hw]; ring)) (S.supp j)
      exact ⟨0, zero_mem _, fun ε => by simpa [e] using HasValue.zero.sub ((z _ _ a.flip (by omega)).mul (P ε))⟩
    obtain ⟨m, e⟩ := Int.le.dest l
    obtain ⟨r, mem, one⟩ := h.one
    choose c ne hc using fun ε : Satake.Sub w => h.walls w ε.1 1
    obtain ⟨a, i⟩ : ∃ a, HasValue φ (integral w (v * S.c j)) a := ⟨_, .sum _ fun ε _ => ((val ε).mul (hasValue_form φ (word_forms (S.c_mem j) ε))).div
      (c := (sign ε.1 : ℂ) • c ε) (by simpa [euler, Algebra.smul_def] using (hc ε).smul (sign ε.1)) (by simp [sign, ne])⟩
    exact ⟨(a • r ^ m) • S.P j, Obj.left _ (Submodule.smul_mem _ a (pow_mem_forms mem m)) (S.P_mem j),
      fun ε => by simpa using (((one.pow m).smul a).mul (P ε)).sub (i.mul (P ε))⟩
  choose Z mem e using this
  refine ⟨∑ j, Z j, sum_mem fun j _ => mem j, fun ε c => ?_⟩
  simpa [S.expand v c] using (HasValue.sum .univ fun j _ => e j ε).add (val ε)

theorem exists_generator (p : IsPrimitive x) (val : ∀ ε, HasValue φ (v ε) (u ε)) {m} (one : Pairs φ x v m) (ne : m ≠ 0) :
    ∃ Y ∈ (H w).L D.length, ∀ (v u : _ → _) b, (∀ ε, HasValue φ (v ε) (u ε)) → Pairs φ x v b →
      ∃ Z ∈ (H w).L (D.length - 1), ∀ ε, walk w ε.1 = 1 → u ε = b * Satake.val φ (Y ε) + Satake.val φ (Z ε) := by
  obtain ⟨Y, mem, e⟩ := exists_lower h hw val D.length fun d ψ a l => by
    simpa using one d (by omega) ψ 0 a (by simpa using p.negative a (by omega)) fun _ => rfl
  refine ⟨m⁻¹ • Y, Submodule.smul_mem _ _ mem, fun v' u' b val' pair => ?_⟩
  obtain ⟨Z, mem, f⟩ := exists_lower h hw (v := v' - (b / m) • v) (fun ε => (val' ε).sub ((val ε).smul (b / m))) (D.length - 1) fun d ψ a l => by
    obtain ⟨c, e, z⟩ : ∃ c : ℂ, x * ψ * x = c • x ∧ (d < 0 → c = 0) := by
      obtain rfl | l : d = 0 ∨ d < 0 := by omega
      exacts [by simpa using p.scalar a, ⟨0, by simpa using p.negative a l⟩]
    convert (pair d (by omega) ψ c a e z).sub ((one d (by omega) ψ c a e z).smul (b / m)) using 1
    · rw [sub_mul, map_sub, smul_mul_assoc, LinearMap.map_smul_of_tower]
    · simp [field]
  exact ⟨Z, mem, fun ε c => by rw [(f ε c).eq, Pi.smul_apply, ((e ε c).smul m⁻¹).eq]; simp; ring⟩

theorem hasValue_bend_weigh (a : IsHom (H D) (H D) d A) (e ε) : HasValue φ (correspondenceCycle (weigh e A) w ε) (e (walk D ε.1) * val φ (correspondenceCycle A w ε)) := by
  have := h
  convert (hasValue_form φ (word_forms ((bend_mem_iff_isHom a.keeps hw).2 a) ε)).smul (e (walk D ε.1)) using 1
  subst hw
  obtain ⟨⟨i, j⟩, rfl⟩ := Sub.append.surjective ε
  simp [correspondenceCycle, weigh]

end

theorem exists_ranks (h : IsRegular C φ) (p : IsPrimitive x) : ∃ (S : Finset C.AffWeyl) (r : C.AffWeyl → ℝ), (∀ y, y ∈ S ↔ ∃ ε : Satake.Sub D, walk D ε.1 = y) ∧
    ∑ y ∈ S, |r y| ≤ Fintype.card (Satake.Sub D) ^ 2 ∧ ∀ e, HasValue φ (weightedSupertrace e x) (∑ y ∈ S, r y * e y) := by
  classical
  have v := h.entry p.hom
  have (y : C.AffWeyl) : ∃ n ≤ Fintype.card (Satake.Sub D), HasValue φ (weigh (Pi.single y 1) x).trace n := by
    let M : Matrix (Satake.Sub D) (Satake.Sub D) ℂ := .of fun i j => (Pi.single y 1 : _ → ℂ) (walk D i.1) • val φ (x i j)
    have hM (i j) : HasValue φ (weigh (Pi.single y 1) x i j) (M i j) := (v i j).smul _
    have idem : IsIdempotentElem M := Matrix.ext fun i j => (HasValue.sum _ fun l _ => (hM i l).mul (hM l j)).unique <| by
      convert hM i j using 1
      rw [← mul_apply, weigh_mul, mul_weigh _ p.hom.keeps, p.idem]; simp +contextual [weigh, Pi.single_apply]
    have t := (LinearMap.IsIdempotentElem.isProj_range _ (idem.map toLinAlgEquiv')).trace
    refine ⟨_, (toLinAlgEquiv' M).range.finrank_le.trans (by simp), ?_⟩
    rw [← (trace_toLin'_eq M).symm.trans t]; exact .sum _ fun i _ => hM i i
  choose n le hn using this
  refine ⟨Finset.univ.image fun ε : Satake.Sub D => walk D ε.1, fun y => (-1) ^ y.length * n y, by simp, ?_, fun e => ?_⟩
  · refine (Finset.sum_le_card_nsmul _ _ (Fintype.card (Satake.Sub D) : ℝ) fun y _ => by simp [le]).trans ?_
    rw [nsmul_eq_mul, sq]; gcongr; exact Finset.card_image_le
  convert HasValue.sum (Finset.univ.image fun ε : Satake.Sub D => walk D ε.1) fun y _ => (hn y).smul ((-1) ^ y.length * e y) using 1
  · simp only [weightedSupertrace, trace, Finset.smul_sum]; rw [Finset.sum_comm]; simp [weigh, Pi.single_apply]
  · simp [mul_right_comm]

theorem value_moment (h : IsRegular C φ) (a : IsHom (H D) (H D) d x) {l : C.AffWeyl → Frac ι} {e : _ → ℂ} (v : ∀ y, HasValue φ (l y) (e y)) {n m}
    (t : HasValue φ (weightedSupertrace (e ^ n) x) m) : HasValue φ (moment l x n) m := by
  have (ε : Satake.Sub D) := ((((v (walk D ε.1)).pow n).mul (h.entry a ε ε)).sub ((h.entry a ε ε).smul (e (walk D ε.1) ^ n))).smul (sign ε.1)
  convert (HasValue.sum .univ fun ε _ => this ε).add t using 1
  · simp [weightedSupertrace_eq, moment, weigh, Algebra.smul_def, mul_sub, mul_assoc]
  · simp

end ArthurParameters.Limit
