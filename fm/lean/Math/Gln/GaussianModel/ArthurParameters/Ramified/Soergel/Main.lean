import Gln.GaussianModel.ArthurParameters.Ramified.Soergel.Character

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Soergel
open Cartan Satake
variable {ι M : Type} [Fintype ι] [DecidableEq ι] {C : Cartan ι} [AddCommGroup M] [Module ℂ M] {c c' : List C.Node →₀ ℤ} {w : C.AffWeyl} {q : ℂ}
  {t : ∀ u : List C.Node, Mat u u → M}

def simple (w : C.AffWeyl) : Simple w := (std w).toSimple

theorem exists_pieces (u : List C.Node) : ∃ L : List (Piece simple u), (L.map fun p => p.a * p.b).sum = 1 := by
  suffices ∀ x m, Splits (1 : Mat u u) x m → ∃ L : List (Piece simple u), (L.map fun p => p.a * p.b).sum = x from this _ _ (splits_mult u)
  intro x m h
  induction h with
  | zero => exact ⟨[], rfl⟩
  | add _ _ p q => obtain ⟨⟨L, rfl⟩, K, rfl⟩ := And.intro p q; exact ⟨L ++ K, by simp⟩
  | @piece y _ a b p q e =>
    obtain ⟨d, h, _⟩ := p.deg
    have k := q.deg.hom (d := -d)
    exact ⟨[⟨y, d, a, b, h, k, p.right, q.left, e⟩], by simp⟩

theorem exists_isKazhdanLusztigElement (w : C.AffWeyl) : ∃ c, IsKazhdanLusztigElement c w := by
  obtain ⟨-, c, m, e⟩ := isTraceWordCombination_std w
  refine ⟨c, fun u h => (std w).red.length ▸ m h, fun y n ne => χ_std ?_⟩
  rw [e _ (isGraded_χ y), ← coeff_classOf, ← coeff_single, ← sub_ne_zero, ← map_sub]
  exact Int.cast_ne_zero.2 ne

theorem IsKazhdanLusztigElement.unique (h : IsKazhdanLusztigElement c w) (k : IsKazhdanLusztigElement c' w) : classOf c = classOf c' := coeff_ext fun _ _ => h.coeff_classOf.trans k.coeff_classOf.symm

theorem IsKazhdanLusztigElement.shifted (h : IsKazhdanLusztigElement c w) (t : ∀ u : List C.Node, Mat u u → ℤ → M)
    (add : ∀ {u a b}, IsHom (H u) (H u) 0 a → IsHom (H u) (H u) 0 b → ∀ n, t u (a + b) n = t u a n + t u b n)
    (cyclic : ∀ {u u' i a b}, IsHom (H u) (H u') i a → IsHom (H u') (H u) (-i) b → ∀ n, t u' (a * b) n = t u (b * a) (n - i)) (n : ℤ) :
    t _ (simple w).x n = c.sum fun u m => m • t u 1 (n - (w.length - u.length) / 2) := by
  simpa [(std w).red.length, simple, Std.toSimple] using h.value_eq (t := fun u a k => t u a (n - (w.length - u.length + k) / 2))
    ⟨fun p q _ => add p.hom q.hom _, fun ⟨_, p, _⟩ q _ => (cyclic p q.hom _).trans (congrArg _ (by omega))⟩ 0

theorem IsKazhdanLusztigElement.trace (h : IsKazhdanLusztigElement c w) (ne : q ≠ 0) (k : IsTwisted q t) :
    t _ (simple w).x = c.sum fun u n => (n * q ^ ((w.length - u.length : ℤ) / 2)) • t u 1 := by
  simpa [mul_smul, Int.cast_smul_eq_zsmul] using h.shifted (fun u a n => q ^ (-n) • t u a) (fun a b _ => by simp [k.add a b])
    (fun a b _ => by rw [k.cyclic a b, smul_smul, ← zpow_add₀ ne]; congr 2; ring) 0

theorem IsKazhdanLusztigElement.trace_dual (h : IsKazhdanLusztigElement c w) (ne : q ≠ 0) (k : IsTwisted q t) :
    t _ (dual (simple w).x) = c.sum fun u n => (n * q ^ ((w.length - u.length : ℤ) / 2)) • t u.reverse 1 := by
  have add {u : List C.Node} (a b : Mat u u) : Satake.dual (a + b) = Satake.dual a + Satake.dual b := by ext; simp [Satake.dual, Satake.flip]; ring
  have one {u : List C.Node} : Satake.dual (1 : Mat u u) = 1 := by ext; simp [Satake.dual, Matrix.one_apply]
  have := h.shifted (fun u a n => q ^ (n - u.length) • t _ (Satake.dual a)) (fun a b _ => by simp [add, k.add a.dual.cast b.dual.cast])
    (fun a b _ => by rw [dual_mul a.keeps b.keeps, k.cyclic b.dual a.dual.cast, ← dual_mul b.keeps a.keeps, smul_smul, ← zpow_add₀ ne]; congr 2; ring) w.length
  simp only [(simple w).length, sub_self, zpow_zero, one_smul, one] at this
  refine this.trans (Finsupp.sum_congr fun u m => ?_)
  have := h.parity u m
  rw [mul_smul, Int.cast_smul_eq_zsmul]; congr 3; omega

theorem IsKazhdanLusztigElement.graded (h : IsKazhdanLusztigElement c w) {t : ∀ u : List C.Node, Mat u u → ℤ → ℂ}
    (add : ∀ {u a b}, IsHom (H u) (H u) 0 a → IsHom (H u) (H u) 0 b → ∀ n, t u (a + b) n = t u a n + t u b n)
    (cyclic : ∀ {u u' i a b}, IsHom (H u) (H u') i a → IsHom (H u') (H u) (-i) b → ∀ n, t u' (a * b) n = t u (b * a) (n - i)) (n : ℤ) :
    t _ (simple w).x n = c.sum fun u m => m * t u 1 (n - (w.length - u.length) / 2) := by simpa using h.shifted t add cyclic n

theorem IsKazhdanLusztigElement.descent (h : IsKazhdanLusztigElement c w) {s : C.Node} (down : ¬(w⁻¹ • s.aff).Pos) :
    mulC s (classOf c) = (.T 1 + .T (-1) : LaurentPolynomial ℤ) • classOf c := coeff_ext fun y n => by
  have := (h.value_eq ((isGraded_χ y).wh s) n).symm.trans ((splits_down down).trace (isGraded_χ y) n)
  simp only [add_smul, map_add, coeff_T, h.coeff_classOf]
  simpa [value, classOf, Finsupp.linearCombination_apply, map_finsuppSum, χ_one, kazhdanLusztigWordProduct, add_comm, sub_eq_add_neg] using this.trans (map_add ..)

attribute [irreducible] simple

end ArthurParameters.Soergel
