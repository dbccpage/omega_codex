import Gln.AbelianVarieties.MumfordTate.TateForms.Families.Jets.Defs

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LU
open MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l N : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}
section
variable {R S P Q β G : Type} [CommRing R] [CommRing S] [CommRing P] [CommRing Q] [Fintype β] [DecidableEq β] [Fintype G] [DecidableEq G]
  (y : R →+* S) (ev : R →+* P) (fr : β → S) (ind : ∀ p : β → R, ∑ i, y (p i) * fr i = 0 → p = 0)
  (loc : ∀ f, ∃ q, IsUnit (ev q) ∧ ∃ p : β → R, y q * f = ∑ i, y (p i) * fr i)
include ind loc
theorem exists_regular_representation_of_frame : ∃ (A : S →+* Matrix β β P) (u : β → P), (∀ p, A (y p) = ev p • 1) ∧ (∀ a, A (fr a) *ᵥ u = Pi.single a 1) ∧
    ∀ (γ : P →+* Q) (T : S →+* Q), (∀ p, T (y p) = γ (ev p)) → ∀ f a, T (f * fr a) = ∑ i, T (fr i) * γ (A f i a) := by
  classical
  choose q hq p hp using loc
  obtain ⟨co, hb⟩ : ∃ co : S → β → P, ∀ f i, ev (q f) * co f i = ev (p f i) :=
    ⟨fun f i => ↑(hq f).unit⁻¹ * ev (p f i), fun f i => by rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]⟩
  have key : ∀ f (q' : R) (p' : β → R), y q' * f = ∑ i, y (p' i) * fr i →
      ∀ i, ev q' * co f i = ev (p' i) := by
    intro f q' p' h i
    have e : ∑ i, y (q f * p' i - q' * p f i) * fr i =
        y (q f) * (∑ i, y (p' i) * fr i) - y q' * (∑ i, y (p f i) * fr i) := by
      simp only [map_sub, map_mul, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
    have h1 := congr_fun (ind _ (by rw [e, ← h, ← hp f]; ring)) i
    have h2 : ev (q f) * ev (p' i) = ev q' * ev (p f i) := by
      rw [← map_mul, ← map_mul]; exact congrArg ev (sub_eq_zero.mp h1)
    apply (hq f).mul_left_cancel
    linear_combination ev q' * hb f i - h2
  have co_fr : ∀ a i, co (fr a) i = (Pi.single a 1 : β → P) i := by
    intro a i
    have := key (fr a) 1 (Pi.single a 1) (by
      rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]; simp) i
    rw [map_one, one_mul] at this
    rw [this]
    rcases eq_or_ne i a with rfl | h <;> simp [*]
  have co_add : ∀ f g i, co (f + g) i = co f i + co g i := by
    intro f g i
    have h := key (f + g) (q f * q g) (fun i => q g * p f i + q f * p g i) (by
      simp only [map_add, map_mul, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ← hp]
      ring) i
    apply ((hq f).mul (hq g)).mul_left_cancel
    rw [← map_mul, h]
    simp only [map_add, map_mul]
    linear_combination -(ev (q g) * hb f i + ev (q f) * hb g i)
  have co_smul : ∀ r f i, co (y r * f) i = ev r * co f i := by
    intro r f i
    have h := key (y r * f) (q f) (fun i => r * p f i) (by
      simp only [map_mul, mul_assoc, ← Finset.mul_sum, ← hp]; ring) i
    apply (hq f).mul_left_cancel
    rw [h]
    simp only [map_mul]
    linear_combination -(ev r * hb f i)
  let coH : S →+ (β → P) := AddMonoidHom.mk' co (fun f g => funext (co_add f g))
  have co_mul : ∀ f g i, co (f * g) i = ∑ j, co (f * fr j) i * co g j := by
    intro f g i
    apply (hq g).mul_left_cancel
    have e : y (q g) * (f * g) = ∑ j, y (p g j) * (f * fr j) := by
      rw [mul_left_comm, hp, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have e2 : co (y (q g) * (f * g)) i = ∑ j, ev (p g j) * co (f * fr j) i := by
      have := congr_fun (map_sum coH (fun j => y (p g j) * (f * fr j)) Finset.univ) i
      simp only [coH, AddMonoidHom.mk'_apply, Finset.sum_apply] at this
      rw [e, this]
      exact Finset.sum_congr rfl fun j _ => co_smul _ _ _
    rw [← co_smul, e2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [← hb g j]; ring
  let A : S →+* Matrix β β P :=
    { toFun := fun f => Matrix.of fun i a => co (f * fr a) i
      map_one' := by
        ext i a
        simp only [one_mul, Matrix.of_apply, co_fr, Matrix.one_apply, Pi.single_apply]
      map_mul' := by
        intro f g
        ext i a
        simp only [Matrix.of_apply, Matrix.mul_apply]
        rw [mul_assoc, co_mul]
      map_zero' := by
        ext i a
        have := co_add 0 0 i
        simp only [add_zero] at this
        simp only [zero_mul, Matrix.of_apply, Matrix.zero_apply]
        linear_combination -this
      map_add' := by
        intro f g
        ext i a
        simp only [add_mul, Matrix.of_apply, Matrix.add_apply, co_add] }
  have hA : ∀ f i a, A f i a = co (f * fr a) i := fun _ _ _ => rfl
  refine ⟨A, co 1, fun r => ?_, fun a => ?_, fun γ T hT f a => ?_⟩
  · ext i a
    rw [hA, co_smul, co_fr, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Pi.single_apply]
  · ext i
    simp only [Matrix.mulVec, dotProduct, hA]
    rw [← co_mul, mul_one, co_fr]
  · have hu : IsUnit (γ (ev (q (f * fr a)))) := (hq _).map γ
    apply hu.mul_left_cancel
    have := congrArg T (hp (f * fr a))
    rw [map_mul, hT, map_sum] at this
    rw [this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, hT, hA, ← hb]
    simp only [map_mul]
    ring
end
end MumfordTateTateForms.LU
