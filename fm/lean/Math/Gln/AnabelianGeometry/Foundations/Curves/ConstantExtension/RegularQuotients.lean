import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.EvaluationAlongEmbedding

namespace PadicSections.G.LtL_X1_C2g

open PadicSections.B PadicSections.G.LtL_X1_C2a

variable {κ F K L : Type} [Field κ] [Field F] [Field K] [Field L] [Algebra κ F] [Algebra κ K]
  [Algebra K L] [Algebra F L] (ι : F →ₐ[κ] K)

def IsRegularQuotient (y : L) : Prop := ∃ p q : MonoidAlgebra K F, cst ι q ≠ 0 ∧ y = ev p / ev q

variable (hE : PadicSections.V.IsConstantFieldExtension κ F K L)
  (hc : ∀ c, algebraMap F L (algebraMap κ F c) = algebraMap K L (algebraMap κ K c))
include hE hc

theorem ev_ne {q : MonoidAlgebra K F} (hq : cst ι q ≠ 0) : ev (L := L) q ≠ 0 :=
  fun h => hq (cst_of_ev hE hc ι q h)

omit hE hc in
theorem gs_of_ev_monoidAlgebra (p : MonoidAlgebra K F) : IsRegularQuotient ι (ev (L := L) p) :=
  ⟨p, 1, by rw [map_one]; exact one_ne_zero, by rw [map_one, div_one]⟩

omit hE hc in
theorem gs_algebraMap (c : K) : IsRegularQuotient ι (algebraMap K L c) := by
  have := gs_of_ev_monoidAlgebra (L := L) ι (MonoidAlgebra.single 1 c)
  rwa [ev_single, map_one, mul_one] at this

theorem isRegularQuotient_add {y y' : L} (hy : IsRegularQuotient ι y) (hy' : IsRegularQuotient ι y') : IsRegularQuotient ι (y + y') := by
  obtain ⟨p, q, hq, rfl⟩ := hy
  obtain ⟨p', q', hq', rfl⟩ := hy'
  refine ⟨p * q' + p' * q, q * q', by rw [map_mul]; exact mul_ne_zero hq hq', ?_⟩
  rw [div_add_div _ _ (ev_ne ι hE hc hq) (ev_ne ι hE hc hq'), map_add, map_mul, map_mul, map_mul]
  ring

omit hE hc in
theorem isRegularQuotient_mul {y y' : L} (hy : IsRegularQuotient ι y) (hy' : IsRegularQuotient ι y') : IsRegularQuotient ι (y * y') := by
  obtain ⟨p, q, hq, rfl⟩ := hy
  obtain ⟨p', q', hq', rfl⟩ := hy'
  refine ⟨p * p', q * q', by rw [map_mul]; exact mul_ne_zero hq hq', ?_⟩
  rw [div_mul_div_comm, map_mul, map_mul]

omit hE hc in
theorem gs_neg_of_gs {y : L} (hy : IsRegularQuotient ι y) : IsRegularQuotient ι (-y) := by
  obtain ⟨p, q, hq, rfl⟩ := hy
  exact ⟨-p, q, hq, by rw [map_neg, neg_div]⟩

omit hE hc in
theorem gs_div_ev_of_cst_ne_zero {y : L} (hy : IsRegularQuotient ι y) {q' : MonoidAlgebra K F} (hq' : cst ι q' ≠ 0) :
    IsRegularQuotient ι (y / ev q') := by
  obtain ⟨p, q, hq, rfl⟩ := hy
  refine ⟨p, q * q', by rw [map_mul]; exact mul_ne_zero hq hq', ?_⟩
  rw [div_div, map_mul]

theorem step_ev (t : L) (hs : ∀ z : F, ∃ g, IsRegularQuotient ι g ∧ algebraMap F L z - algebraMap K L (ι z) = t * g)
    (r : MonoidAlgebra K F) : ∃ g, IsRegularQuotient ι g ∧ ev r - algebraMap K L (cst ι r) = t * g := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, gs_of_ev_monoidAlgebra (L := L) ι 0 |>.imp fun _ h => by simpa using h, by simp⟩
  | add a b ha hb =>
    obtain ⟨g, hg, e⟩ := ha
    obtain ⟨g', hg', e'⟩ := hb
    refine ⟨g + g', isRegularQuotient_add ι hE hc hg hg', ?_⟩
    rw [map_add, map_add, map_add, mul_add, ← e, ← e']; ring
  | single z b =>
    obtain ⟨g, hg, e⟩ := hs z
    refine ⟨algebraMap K L b * g, isRegularQuotient_mul ι (gs_algebraMap ι b) hg, ?_⟩
    rw [ev_single, cst_single, map_mul, mul_left_comm, ← e]; ring

theorem step (t : L) (hs : ∀ z : F, ∃ g, IsRegularQuotient ι g ∧ algebraMap F L z - algebraMap K L (ι z) = t * g)
    {y : L} (hy : IsRegularQuotient ι y) : ∃ (c : K) (y' : L), IsRegularQuotient ι y' ∧ y = algebraMap K L c + t * y' := by
  obtain ⟨p, q, hq, rfl⟩ := hy
  set C : K → MonoidAlgebra K F := fun b => MonoidAlgebra.single 1 b
  have hC : ∀ b, ev (L := L) (C b) = algebraMap K L b := fun b => by
    simp only [C]; rw [ev_single, map_one, mul_one]
  have hCc : ∀ b, cst ι (C b) = b := fun b => by simp only [C]; rw [cst_single, map_one, mul_one]
  let r := p * C (cst ι q) - C (cst ι p) * q
  have hr : cst ι r = 0 := by simp only [r, map_sub, map_mul, hCc]; ring
  obtain ⟨g, hg, e⟩ := step_ev ι hE hc t hs r
  rw [hr, map_zero, sub_zero] at e
  refine ⟨cst ι p / cst ι q, g / ev (q * C (cst ι q)), gs_div_ev_of_cst_ne_zero ι hg (by rw [map_mul, hCc]; exact mul_ne_zero hq hq), ?_⟩
  have h1 := ev_ne ι hE hc hq
  have h2 : algebraMap K L (cst ι q) ≠ 0 := by simpa using hq
  have e2 : ev (L := L) r = ev p * algebraMap K L (cst ι q) - algebraMap K L (cst ι p) * ev q := by
    simp only [r, map_sub, map_mul, hC]
  rw [map_mul, hC, mul_div_assoc', ← e, e2, map_div₀]
  field_simp
  ring

end PadicSections.G.LtL_X1_C2g
