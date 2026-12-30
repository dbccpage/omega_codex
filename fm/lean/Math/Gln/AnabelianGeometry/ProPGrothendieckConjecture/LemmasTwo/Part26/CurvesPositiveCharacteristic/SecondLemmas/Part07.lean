import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part17
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.Divisors.AdeleMultiplication

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open AbsoluteGrothendieck.ResiduesAndForms.C.Res (Place IsUnif)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv LL dm IsRiemannGenus)
open AbsoluteGrothendieck.ClassGroupPTorsion.C
variable {k : Type} [Field k] [IsAlgClosed k] {Y T : Fn k}
def poleDivisor₄ (a : Y.F) : Dv k Y.F := (-dv k a) ⊔ 0
theorem u2_P (a : Y.F) (V : Place k Y.F) : poleDivisor₄ a V = max (-ord V a) 0 := rfl
theorem u2_le1 (a : Y.F) (V : Place k Y.F) : poleDivisor₄ a V ≤ deg (poleDivisor₄ a) := by
  classical
  rw [← deg_single V (poleDivisor₄ a V)]
  refine deg_mono fun U => ?_
  rw [Finsupp.single_apply]; split_ifs with e
  exacts [e ▸ le_rfl, le_max_right _ _]
theorem u2_pos {d : Derivation k Y.F Y.F} {a : Y.F} (h : d a ≠ 0) : 1 ≤ deg (poleDivisor₄ a) := by
  by_contra o
  obtain ⟨c, rfl⟩ := const_of_regular (k := k) (f := a) fun V => by have := u2_le1 a V; rw [u2_P] at this; omega
  simp at h
theorem mem_riemannRochSpace_smul_poleDivisor_iff {y : Y.F} (y0 : y ≠ 0) (m : ℕ) (z : Y.F) : z ∈ RiemannRochSubmodule₅ ((m : ℤ) • poleDivisor₄ y) ↔ ∀ V : Place k Y.F, (y ∈ V.1 → z ∈ V.1) ∧ (y⁻¹ ∈ V.1 → z / y ^ m ∈ V.1) := by
  obtain rfl | z0 := eq_or_ne z 0
  · simp
  rw [mem_riemannRochSpace, or_iff_right z0]
  refine forall_congr' fun V => ?_
  simp only [mem_iff_ord, ord_inv, ord_div V z0 (pow_ne_zero m y0), ord_pow, Finsupp.smul_apply, u2_P, smul_eq_mul]
  rcases lt_trichotomy (ord V y) 0 with l | l | l
  · rw [max_eq_left (by omega), mul_neg]; omega
  · simp [l]
  · rw [max_eq_right (by omega)]; omega
theorem u2_big {y z : Y.F} (h : ∀ V : Place k Y.F, y ∈ V.1 → z ∈ V.1) {m : ℕ} (l : deg (poleDivisor₄ z) ≤ m) : z ∈ RiemannRochSubmodule₅ ((m : ℤ) • poleDivisor₄ y) := by
  refine (mem_riemannRochSpace _ _).2 (.inr fun V => ?_)
  have a := h V
  have b := u2_le1 z V
  simp only [mem_iff_ord, Finsupp.smul_apply, u2_P, smul_eq_mul] at a b ⊢
  rcases le_or_gt 0 (ord V y) with o | o
  · rw [max_eq_right (by omega)]; omega
  · have := le_max_left (-ord V z) 0
    rw [max_eq_left (by omega)]; nlinarith
theorem deg_poleDivisor_map_eq_degree_mul (pb : CurvePullbackStatement) (m : CurveMapWithPlaces k Y.F T.F) : m.dg ≠ 0 ∧ ∀ a, deg (poleDivisor₄ (m.ψ a)) = m.dg * deg (poleDivisor₄ a) := by
  choose u hu using fun V : Place k Y.F => exists_isUnif_thm V
  obtain ⟨-, a, b, c⟩ := (pb k Y T).2 m u hu
  refine ⟨a, fun x => ?_⟩
  obtain ⟨E, e, f⟩ := c (poleDivisor₄ x)
  rw [← f]
  refine congrArg deg (Finsupp.ext fun τ => ?_)
  rw [e, u2_P, u2_P, (b τ x).2, max_mul_of_nonneg _ _ (b τ x).1.le, neg_mul, zero_mul]
theorem u2_K (hs : HS) (rk : RiemannRochWithForms) (p : ℕ) [Fact p.Prime] [CharP k p] {d : Derivation k Y.F Y.F} {x : Y.F} (dx : d x = 1) {K : Dv k Y.F} (h : IsDivisorOfDualForm d K) {g : ℕ} (G : IsRiemannGenus k Y.F g) : deg K = 2 * g - 2 := by
  obtain ⟨t, ht⟩ := (hs p k Y d x dx).1
  have a := rk p k Y d x dx g t K G ht h 0
  have b := rk p k Y d x dx g t K G ht h K
  rw [sub_zero, riemannRochDim_zero, deg_zero] at a
  rw [sub_self, riemannRochDim_zero] at b
  omega
theorem riemannHurwitz_inequality_and_unramified_of_le (pb : CurvePullbackStatement) (m : CurveMapWithPlaces k Y.F T.F) {d : Derivation k Y.F Y.F} {d' : Derivation k T.F T.F} (c : ∀ a, d' (m.ψ a) = m.ψ (d a)) {K : Dv k Y.F} {K' : Dv k T.F} (h : IsDivisorOfDualForm d K) (h' : IsDivisorOfDualForm d' K') :
    m.dg * deg K ≤ deg K' ∧ (deg K' ≤ m.dg * deg K → ∀ τ a, IsUnif (m.π τ) a → IsUnif τ (m.ψ a)) := by
  choose u hu using fun V : Place k Y.F => exists_isUnif_thm V
  obtain ⟨-, -, b, f⟩ := (pb k Y T).2 m u hu
  obtain ⟨E, e, f⟩ := f K
  have q : ∀ τ, d' (m.ψ (u (m.π τ))) ≠ 0 ∧ E τ = -ord τ (d' (m.ψ (u (m.π τ)))) := fun τ => by
    rw [c, e, (b τ (d _)).2, (h _ _ (hu _)).2, neg_mul]
    exact ⟨by simpa using (h _ _ (hu _)).1, rfl⟩
  have l : E ≤ K' := fun τ => by
    have := (rk_reg h' τ ((mem_iff_ord _ _).2 (b τ 0).1.le)).resolve_left (q τ).1
    rw [(q τ).2]; omega
  rw [← f]
  refine ⟨deg_mono l, fun o τ a i => isUnif_of_ord _ ?_⟩
  obtain rfl := eq_of_le_of_deg l o
  rw [(b τ a).2, ord_unif _ i, one_mul]
  obtain ⟨w, j⟩ := exists_isUnif_thm τ
  obtain ⟨q1, q2⟩ := q τ
  have b1 := (b τ 0).1
  obtain ⟨z, hz⟩ : ∃ z, m.ψ (u (m.π τ)) = w * z := ⟨_, (mul_div_cancel₀ _ j.1).symm⟩
  have z0 : z ≠ 0 := by rintro rfl; simp [hz] at q1
  rw [hz] at q1 q2 b1 ⊢
  rw [ord_mul _ j.1 z0, ord_unif _ j] at b1 ⊢
  by_contra n
  rw [d'.leibniz, smul_eq_mul, smul_eq_mul] at q1 q2
  have := (ord_add_ge τ (n := 1 - E τ) (f := w * d' z) (g := z * d' w) (or_iff_not_imp_left.2 fun o => by
    have := (rk_reg h' τ ((mem_iff_ord _ z).2 (by omega))).resolve_left (right_ne_zero_of_mul o)
    rw [ord_mul _ j.1 (right_ne_zero_of_mul o), ord_unif _ j]; omega) (.inr (by rw [ord_mul _ z0 (h' _ _ j).1, (h' _ _ j).2]; omega))).resolve_left q1
  omega
theorem u2_num {n r f N M a b : ℤ} (h : ∀ᶠ m : ℕ in Filter.atTop, m * (n * N) + a ≤ r * (m * (f * M) + b)) (l : r * f ≤ n) (o : 0 ≤ r * f) (M1 : 1 ≤ M) (MN : M ≤ N) : r * f = n ∧ n * N = r * f * M := by
  obtain ⟨m, x, y⟩ := (h.and (Filter.eventually_gt_atTop (r * b - a).toNat)).exists
  have y' : r * b - a < m := by omega
  have : n * N ≤ r * f * M := by
    by_contra! c
    have : (m : ℤ) * 1 ≤ m * (n * N - r * f * M) := mul_le_mul_of_nonneg_left (by omega) (by positivity)
    nlinarith
  have e : n * M ≤ n * N := mul_le_mul_of_nonneg_left MN (o.trans l)
  have e' : r * f * M ≤ n * M := mul_le_mul_of_nonneg_right l (by omega)
  exact ⟨mul_right_cancel₀ (show M ≠ 0 by omega) (by omega), by omega⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
