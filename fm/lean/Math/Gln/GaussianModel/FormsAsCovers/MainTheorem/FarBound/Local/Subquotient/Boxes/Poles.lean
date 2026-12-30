import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.BezoutCones
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.LocalTests.HalfBallCover

noncomputable section
namespace FormsAsCovers.Summit.Far.Boxes
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit

variable {K F P : Type} [OpField K] [OpField F] [Consts K F] {S : Surface K F P} {f z y c A V : P → ℝ}

variable (S f z) in
structure IsPencil : Prop where
  mem : f ∈ S.cone ∧ z ∈ S.cone ∧ f - z ∈ S.cone
  nonneg : 0 ≤ f ∧ 0 ≤ z
  same : S.dot z = S.dot f
  null : S.dot f f = 0

variable (S f z y c A) in
structure Isolates : Prop where
  pencil : IsPencil S f z
  mem : A - f ∈ S.cone ∧ A + y ∈ S.cone ∧ A - y ∈ S.cone ∧ A - c ∈ S.cone
  le : f ≤ A
  zero ⦃p : P⦄ : 0 < y p → 0 < c p → 0 < z p → A p = 0 ∧ y p ≤ c p

abbrev boundaryTerm₂ (y c : P → ℝ) : P → ℝ := (y ⊓ c)⁻ + (y - y ⊓ c)

theorem boundaryTerm_nonneg : 0 ≤ boundaryTerm₂ y c := add_nonneg (negPart_nonneg _) (sub_nonneg.2 inf_le_left)

namespace Isolates
variable (h : Isolates S f z y c A)

include h in
theorem exists_cross : ∃ X : Cross S f, X.A = 4 • A + boundaryTerm₂ y c ∧ X.U = (y ⊓ c)⁺ ∧ X.z = z := by
  have ⟨⟨⟨mf, mz, unit⟩, ⟨f0, z0⟩, same, null⟩, ⟨rest, plus, minus, cut⟩, le, zero⟩ := h
  have mA : A ∈ S.cone := S.congr (add_mem rest mf)
  have low : A - y ⊓ c ∈ S.cone := sub_inf y c A ▸ S.sup_mem minus cut
  have neg : A + (y ⊓ c)⁻ ∈ S.cone := by rw [negPart_def, add_sup, add_zero]; exact S.sup_mem low mA
  have parts := eq_add_of_sub_eq (posPart_sub_negPart (y ⊓ c))
  have more : 2 • A + (y - y ⊓ c) ∈ S.cone := S.congr (add_mem low plus)
  have big : f ≤ 4 • A + boundaryTerm₂ y c := le_add_of_le_of_nonneg (le.trans (le_self_nsmul (f0.trans le) (by simp))) boundaryTerm_nonneg
  exact ⟨⟨⟨4 • A + boundaryTerm₂ y c, S.congr (add_mem mA (add_mem neg more)) (by unfold boundaryTerm₂; module), f0.trans big⟩, (y ⊓ c)⁺, z,
    ⟨S.congr (add_mem (add_mem mA plus) (add_mem neg neg)) (by simp only [parts, boundaryTerm₂]; module), S.congr (add_mem mA (add_mem low more)) (by simp only [parts, boundaryTerm₂]; module)⟩,
    ⟨S.congr (add_mem (add_mem mA mz) (add_mem neg more)) (by simp only [boundaryTerm₂]; module), S.congr (add_mem (add_mem rest unit) (add_mem neg more)) (by simp only [boundaryTerm₂]; module)⟩,
    le_antisymm (fun p => not_lt.1 fun pos => by
      obtain ⟨a, ⟨b, d⟩, e⟩ : 0 < (4 • A + boundaryTerm₂ y c) p ∧ (0 < y p ∧ 0 < c p) ∧ 0 < z p := by simpa using pos
      simp [boundaryTerm₂, zero b d e, b.le] at a) (le_inf (f0.trans big) (le_inf (posPart_nonneg _) z0)), ⟨mf, unit, f0, big⟩, same, null⟩, rfl, rfl, rfl⟩

def cross : Cross S f := h.exists_cross.choose

@[simp] theorem cross_A : h.cross.A = 4 • A + boundaryTerm₂ y c := h.exists_cross.choose_spec.1
@[simp] theorem cross_U : h.cross.U = (y ⊓ c)⁺ := h.exists_cross.choose_spec.2.1
theorem cross_z : h.cross.z = z := h.exists_cross.choose_spec.2.2

theorem le_cross : A ≤ h.cross.A := h.cross_A ▸ le_add_of_le_of_nonneg (le_self_nsmul (h.1.2.1.trans h.le) four_ne_zero) boundaryTerm_nonneg

end Isolates

open FormsAsCovers.Graph in
theorem exists_width [Meets 1 P] {graph w l} (B : Scales.Ball z V graph (Divisors.units P) w l) (cv : IsConvex z) (z0 : 0 ≤ z) : ∃ C, ∀ (n : ℕ) (U : P → ℝ), IsDivisor U → 0 ≤ U →
    (∀ p, 0 < z p → 0 < U p → 0 < B.wide p) → (∀ p, 0 < B.wide p → U p = (B.y n p)⁺) → Graph.deg (cl U * cl z) ∈ Set.Icc 0 C := by
  obtain ⟨M, mild⟩ := B.mild
  obtain ⟨le, u, unit, e⟩ := B.shape B.core (by simp)
  have concavity : IsConvex (-B.core) := by
    have k i := Divisors.unit_mem (neg_mem (unit i))
    simp only [e, neg_inf]; exact Divisors.sup_mem (Divisors.sup_mem (Divisors.sup_mem (k 0) (k 1)) (k 2)) (k 3)
  have neg : IsConvex B.core⁻ := Divisors.sup_mem concavity (Divisors.unit_mem (zero_mem _))
  have top : IsDivisor B.core⁺ := by convert neg.isDivisor.sub concavity.isDivisor using 1; exact (eq_add_of_sub_eq' (posPart_sub_negPart _)).trans (sub_neg_eq_add ..).symm
  have pos {D E : P → ℝ} (d : IsDivisor D) (p : 0 ≤ D) (c : IsConvex E) : 0 ≤ Graph.deg (cl D * cl E) := by simpa using Meets.nonneg (H := fun _ => E) d p fun _ => c
  refine ⟨Graph.deg (cl (|M| • z) * cl (z + -B.core)), fun n U div U0 on eq => ⟨pos div U0 cv, ?_⟩⟩
  have big : IsDivisor (|M| • z) := IsConvex.isDivisor (Divisors.smul_mem (abs_nonneg M) cv)
  have low : IsDivisor (U ⊓ |M| • z) := div.min big
  have first : cl (U - B.y n) * cl B.core⁺ = 0 := cl_mul_cl (div.sub (IsConvex.isDivisor (Divisors.unit_mem (B.unit n)))) top fun p => (lt_or_ge 0 (B.core p)).imp
    (fun h => have k := B.inside h; sub_eq_zero.2 ((eq p (k.1 ▸ h.trans_le (le p))).trans (posPart_eq_self.2 ((z0 p).trans (k.2 n))))) posPart_eq_zero.2
  have second : cl (U - U ⊓ |M| • z) * cl (z - B.core⁺) = 0 := cl_mul_cl (div.sub low) (cv.isDivisor.sub top) fun p => by
    have a := mild n p; have b := on p; have c := eq p; have d := le p; have e : 0 ≤ z p := z0 p
    have f := mul_le_mul_of_nonneg_right (le_abs_self M) e; have g := mul_nonneg (abs_nonneg M) e
    simp only [Pi.sub_apply, Pi.inf_apply, Pi.smul_apply, smul_eq_mul, posPart_def, Pi.sup_apply, Pi.zero_apply] at c ⊢; clear * - a b c d e f g; grind
  have x := pos low (le_inf U0 (smul_nonneg (abs_nonneg M) z0)) neg
  have y := pos (D := |M| • z - U ⊓ |M| • z) (big.sub low) (sub_nonneg.2 inf_le_right) (Divisors.add_mem cv concavity)
  have := congr(Graph.deg ($first + $second))
  simp only [eq_add_of_sub_eq (posPart_sub_negPart B.core), map_add, map_sub, map_neg, map_zero, show cl (B.y n) = 0 from Meets.cl_unit (B.unit n), mul_add, mul_sub, sub_mul, mul_neg,
    zero_mul] at this y ⊢
  linarith

end FormsAsCovers.Summit.Far.Boxes
