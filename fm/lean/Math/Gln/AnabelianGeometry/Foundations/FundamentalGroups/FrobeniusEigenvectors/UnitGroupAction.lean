import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusEigenvectors.FunctionFieldStatements
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DivisorOfProduct
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree

noncomputable section

namespace PadicSections
namespace G

open B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def unitsDivisibleOff (S' : Set (HPlace k F)) (n : ℕ) : Subgroup Fˣ where
  carrier := twUSet k F S' n
  one_mem' := ⟨0, fun V t _ => by simp, fun V _ => by simp⟩
  mul_mem' := by
    rintro f g ⟨D, hD, hDn⟩ ⟨E, hE, hEn⟩
    refine ⟨D + E, ?_, fun V hV => ?_⟩
    · rw [Units.val_mul]; exact CutNOPushA_mul hD hE
    · rw [Finsupp.add_apply]; exact dvd_add (hDn V hV) (hEn V hV)
  inv_mem' := by
    rintro f ⟨D, hD, hDn⟩
    refine ⟨-D, ?_, fun V hV => ?_⟩
    · rw [Units.val_inv_eq_inv_val]; exact CutNOPushA_inv hD
    · rw [Finsupp.neg_apply]; exact (dvd_neg).2 (hDn V hV)

def autUnitsMap (s : ConstantPreservingAut₃ k F) : Fˣ →* Fˣ := Units.map s.σ.toRingHom.toMonoidHom

theorem autUnitsMap_val (s : ConstantPreservingAut₃ k F) (g : Fˣ) : ((autUnitsMap s g : Fˣ) : F) = s.σ g := rfl

def powMulInvAutUnits (s : ConstantPreservingAut₃ k F) (q : ℕ) : Fˣ →* Fˣ := powMonoidHom q * (autUnitsMap s)⁻¹

theorem powMulInvAutUnits_apply (s : ConstantPreservingAut₃ k F) (q : ℕ) (g : Fˣ) :
    powMulInvAutUnits s q g = g ^ q * (autUnitsMap s g)⁻¹ := rfl

def twistImageSupPowers (s : ConstantPreservingAut₃ k F) (q : ℕ) (S' : Set (HPlace k F)) (n : ℕ) : Subgroup Fˣ :=
  (unitsDivisibleOff S' n).map (powMulInvAutUnits s q) ⊔ (powMonoidHom n : Fˣ →* Fˣ).range

theorem pow_mem_unitsDivisibleOff [IsAlgClosed k] (hF : IsFunField k F) (S' : Set (HPlace k F)) (n : ℕ)
    (w : Fˣ) : w ^ n ∈ unitsDivisibleOff S' n := by
  obtain ⟨D, hD⟩ := PadicSections.K.exists_isDivOf_of_ne_zero₃ hF w.ne_zero
  refine ⟨n • D, ?_, fun V _ => ?_⟩
  · rw [Units.val_pow_eq_pow_val]; exact CutNOPushA_pow hD n
  · rw [Finsupp.smul_apply, nsmul_eq_mul]; exact dvd_mul_right _ _

theorem autUnitsMap_mem_unitsDivisibleOff (s : ConstantPreservingAut₃ k F) (S' : Set (HPlace k F))
    (hS' : ∀ V, HPlace.push s V ∈ S' ↔ V ∈ S') (n : ℕ) {f : Fˣ}
    (hf : f ∈ unitsDivisibleOff S' n) : autUnitsMap s f ∈ unitsDivisibleOff S' n := by
  obtain ⟨D, hD, hDn⟩ := hf
  refine ⟨HDiv.push s D, CutNOPushA_push s hD, fun V hV => ?_⟩
  obtain ⟨V', rfl⟩ : ∃ V', HPlace.push s V' = V := ⟨_, HPlace.push_inv s V⟩
  rw [HDiv.push_apply]
  exact hDn V' fun h => hV ((hS' V').2 h)

theorem twistImageSupPowers_pow (s : ConstantPreservingAut₃ k F) (q : ℕ) (S' : Set (HPlace k F)) (n : ℕ) (w : Fˣ) :
    w ^ n ∈ twistImageSupPowers s q S' n :=
  Subgroup.mem_sup_right ⟨w, rfl⟩

theorem twistImageSupPowers_T (s : ConstantPreservingAut₃ k F) (q : ℕ) (S' : Set (HPlace k F)) (n : ℕ) {g : Fˣ}
    (hg : g ∈ unitsDivisibleOff S' n) : powMulInvAutUnits s q g ∈ twistImageSupPowers s q S' n :=
  Subgroup.mem_sup_left ⟨g, hg, rfl⟩

end G
end PadicSections

end
