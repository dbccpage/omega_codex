import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusOnUnits.PeriodOnPlaces

noncomputable section

namespace PadicSections
namespace G

open B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem coe_unitsMap_iterate (s : ConstantPreservingAut₃ k F) (m : ℕ) (g : Fˣ) :
    (((autUnitsMap s)^[m] g : Fˣ) : F) = (⇑s.σ)^[m] (g : F) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', autUnitsMap_val, ih]

theorem isDivOf_iterate_push (s : ConstantPreservingAut₃ k F) {f : F} {D : HDiv k F} (hD : IsDivOf k F f D) (m : ℕ) :
    IsDivOf k F ((⇑s.σ)^[m] f) ((HDiv.push s)^[m] D) := by
  induction m with
  | zero => exact hD
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact CutNOPushA_push s ih

theorem push_iterate_apply_push_iterate (s : ConstantPreservingAut₃ k F) (D : HDiv k F) (m : ℕ) (V : HPlace k F) :
    (HDiv.push s)^[m] D ((HPlace.push s)^[m] V) = D V := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', HDiv.push_apply, ih]

theorem exists_isDivOf_mul_inv_iterate_nsmul (s : ConstantPreservingAut₃ k F) (S' : Set (HPlace k F))
    (hS' : ∀ V, HPlace.push s V ∈ S' ↔ V ∈ S') {m : ℕ}
    (hm : ∀ V ∈ S', (HPlace.push s)^[m] V = V) {n : ℕ} {f : Fˣ} (hf : f ∈ twUSet k F S' n) :
    ∃ D1 : HDiv k F, IsDivOf k F ((f * ((autUnitsMap s)^[m] f)⁻¹ : Fˣ) : F) (n • D1) := by
  obtain ⟨D, hD, hDn⟩ := hf
  have hA : IsDivOf k F ((f * ((autUnitsMap s)^[m] f)⁻¹ : Fˣ) : F) (D + -((HDiv.push s)^[m] D)) := by
    rw [Units.val_mul, Units.val_inv_eq_inv_val, coe_unitsMap_iterate]
    exact CutNOPushA_mul hD (CutNOPushA_inv (isDivOf_iterate_push s hD m))
  set A := D + -((HDiv.push s)^[m] D) with hA_def
  have hdiv : ∀ V, (n : ℤ) ∣ A V := by
    intro V
    obtain ⟨V', rfl⟩ := (Function.Surjective.iterate
      (fun W => ⟨_, HPlace.push_inv s W⟩ : Function.Surjective (HPlace.push s)) m) V
    rw [hA_def, Finsupp.add_apply, Finsupp.neg_apply, push_iterate_apply_push_iterate]
    by_cases hV : V' ∈ S'
    · rw [hm V' hV]; simp
    · have hV2 : (HPlace.push s)^[m] V' ∉ S' := fun h => hV ((iterate_push_mem_iff s S' hS' m V').1 h)
      exact dvd_add (hDn _ hV2) (dvd_neg.2 (hDn _ hV))
  refine ⟨A.mapRange (fun z => z / (n : ℤ)) (Int.zero_ediv _), ?_⟩
  have e : n • A.mapRange (fun z => z / (n : ℤ)) (Int.zero_ediv _) = A := by
    ext V
    rw [Finsupp.smul_apply, Finsupp.mapRange_apply, nsmul_eq_mul]
    exact Int.mul_ediv_cancel' (hdiv V)
  rw [e]; exact hA
