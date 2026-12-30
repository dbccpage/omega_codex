import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.QuadraticAndSpecializationDefs
import Gln.AnabelianGeometry.Foundations.Algebra.QuadraticFunctions.NormalForm
import Gln.AnabelianGeometry.Foundations.Algebra.QuadraticFunctions.DegreeTwoPolynomials

namespace PadicSections.G.SubgroupExtensionAndLift

open PadicSections.G.ThirdDifferenceOperator PadicSections.G.NormalForm₂ PadicSections.G.PolynomialMapDegreeDifferences PadicSections.G.ThetaVarieties MvPolynomial

variable {r : ℕ}

def DegreeTwoAnnihilator (r : ℕ) : AddSubgroup ((Fin r → ℤ) →₀ ℤ) where
  carrier := {ν | K2 ν}
  zero_mem' := by intro q _; simp
  add_mem' := by
    intro a b ha hb q hq
    rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _), ha q hq, hb q hq,
      add_zero]
  neg_mem' := by
    intro a ha q hq
    rw [Finsupp.sum_neg_index (fun _ => zero_mul _)]
    have h := ha q hq
    simp only [Finsupp.sum] at h ⊢
    simp only [neg_mul, Finset.sum_neg_distrib, h, neg_zero]

theorem mem_Nsub_iff_K2 {ν : (Fin r → ℤ) →₀ ℤ} : ν ∈ DegreeTwoAnnihilator r ↔ K2 ν := Iff.rfl

theorem d3_single_mem (x a b c : Fin r → ℤ) :
    d3 (fun v => Finsupp.single v (1 : ℤ)) x a b c ∈ DegreeTwoAnnihilator r := by
  rw [mem_Nsub_iff_K2]
  intro q hq
  have key : ∀ ν : (Fin r → ℤ) →₀ ℤ, (ν.sum fun v n => n * eval v q) =
      Finsupp.liftAddHom (fun v => AddMonoidHom.mulRight (eval v q)) ν := fun ν => by
    simp [Finsupp.liftAddHom_apply]
  rw [key]
  have h := T3_eval q hq x a b c
  simp only [d3] at h ⊢
  simpa only [map_add, map_sub, Finsupp.liftAddHom_apply_single, AddMonoidHom.mulRight_apply,
    one_mul] using h

theorem ext_exists {D : Type} [AddCommGroup D] [DivisibleBy D ℤ] (S : Set (Fin r → ℤ))
    (t : (Fin r → ℤ) → D)
    (ht : ∀ ν : (Fin r → ℤ) →₀ ℤ, K2 ν → ↑ν.support ⊆ S → (ν.sum fun v n => n • t v) = 0) :
    ∃ ψ : (Fin r → ℤ) → D, T3 ψ ∧ ∀ v ∈ S, ψ v = t v := by
  let MS : AddSubgroup ((Fin r → ℤ) →₀ ℤ) := (Finsupp.supported ℤ ℤ S).toAddSubgroup
  let g₀ : ((Fin r → ℤ) →₀ ℤ) →+ D := Finsupp.liftAddHom fun v => zmultiplesHom D (t v)
  let φ : MS →+ ((Fin r → ℤ) →₀ ℤ) ⧸ DegreeTwoAnnihilator r := (QuotientAddGroup.mk' (DegreeTwoAnnihilator r)).comp MS.subtype
  have hle : φ.ker ≤ (g₀.comp MS.subtype).ker := by
    intro x hx
    rw [AddMonoidHom.mem_ker] at hx ⊢
    have hN : (x : (Fin r → ℤ) →₀ ℤ) ∈ DegreeTwoAnnihilator r := (QuotientAddGroup.eq_zero_iff _).mp hx
    have hS : ↑(x : (Fin r → ℤ) →₀ ℤ).support ⊆ S := (Finsupp.mem_supported ℤ _).mp x.2
    have := ht x (mem_Nsub_iff_K2.mp hN) hS
    show g₀ (x : (Fin r → ℤ) →₀ ℤ) = 0
    rw [Finsupp.liftAddHom_apply]
    exact this
  obtain ⟨h, hh⟩ := (Module.Baer.of_divisible D).extension_property_addMonoidHom
    (QuotientAddGroup.kerLift φ) (QuotientAddGroup.kerLift_injective φ)
    (QuotientAddGroup.lift φ.ker (g₀.comp MS.subtype) hle)
  refine ⟨fun v => h (QuotientAddGroup.mk' (DegreeTwoAnnihilator r) (Finsupp.single v 1)), ?_, ?_⟩
  · intro x a b c
    have e : d3 (fun v => h (QuotientAddGroup.mk' (DegreeTwoAnnihilator r) (Finsupp.single v 1))) x a b c =
        (h.comp (QuotientAddGroup.mk' (DegreeTwoAnnihilator r))) (d3 (fun v => Finsupp.single v (1 : ℤ)) x a b c) := by
      simp only [d3, map_add, map_sub, AddMonoidHom.comp_apply]
    rw [e, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
      (QuotientAddGroup.eq_zero_iff _).mpr (d3_single_mem x a b c), map_zero]
  · intro v hv
    have hmem : Finsupp.single v (1 : ℤ) ∈ MS := by
      show Finsupp.single v (1 : ℤ) ∈ Finsupp.supported ℤ ℤ S
      rw [Finsupp.mem_supported]
      intro w hw
      rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.single_apply] at hw
      by_cases hvw : v = w
      · subst hvw; exact hv
      · simp [hvw] at hw
    have := DFunLike.congr_fun hh (QuotientAddGroup.mk (⟨_, hmem⟩ : MS))
    simpa [φ, g₀] using this

theorem lift_exists {A D : Type} [AddCommGroup A] [AddCommGroup D] (π : A →+ D)
    (hπ : Function.Surjective π) {ψ : (Fin r → ℤ) → D} (hψ : T3 ψ) :
    ∃ F : (Fin r → ℤ) → A, T3 F ∧ ∀ v, π (F v) = ψ v := by
  choose lf hlf using hπ
  refine ⟨QuadraticNormalForm (lf (ψ 0)) (fun i => lf (ψ (ee i) - ψ 0)) (fun i => lf (BB ψ (ee i) (ee i)))
    (fun j i => lf (BB ψ (ee j) (ee i))), thirdDifference_quadraticNormalForm _ _ _ _, fun v => ?_⟩
  rw [map_quadraticNormalForm, rep hψ v]
  simp only [hlf]

end PadicSections.G.SubgroupExtensionAndLift
