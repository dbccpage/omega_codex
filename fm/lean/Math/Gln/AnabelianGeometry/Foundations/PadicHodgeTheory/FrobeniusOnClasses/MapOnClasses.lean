import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusOnClasses.PrincipalUnits
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
section FrD
variable {r : ℕ} {O B K : Type} [NormedCommRing O] [NormedField B] [NormedCommRing K] {D : PolarGapData r O}
variable (φ : B →+* B) (q : ℕ) (C : PolarGapLaurentChart D B K) (hc : Continuous φ) (hn : ∀ c, ‖φ c‖ = ‖c‖ ^ q) (hq : 0 < q)
  (hι : ∀ p j n, φ (C.ι (D.a p j n)) = C.ι (D.a p j n))
include hc hn hq hι

def CoefficientwiseClassMap : C.toCe.Q →+ C.toCe.Q :=
  QuotientAddGroup.map _ _ (MonoidHom.toAdditive (Units.map (CoefficientwiseRingHom φ q C hc hn).toMonoidHom)) (by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro u ⟨hu, hAB⟩
    refine AddSubgroup.subset_closure ⟨(principalUnit_coefficientwiseRingHom φ q C hc hn hq hu).1, ?_⟩
    rcases hAB with h | h
    · exact Or.inl (coefficientwiseRingHom_mem_A φ q C hc hn hι h)
    · exact Or.inr (coefficientwiseRingHom_mem_B φ q C hc hn h))

omit hq hι in
theorem isUnit_coefficientwiseRingHom {u : K} (hu : IsUnit u) : IsUnit (CoefficientwiseRingHom φ q C hc hn u) := hu.map _

theorem coefficientwiseClassMap_cl {u : K} (hu : IsUnit u) :
    CoefficientwiseClassMap φ q C hc hn hq hι (C.toCe.cl u) = C.toCe.cl (CoefficientwiseRingHom φ q C hc hn u) := by
  unfold Ce.cl
  rw [dif_pos hu, dif_pos (hu.map _)]
  unfold CoefficientwiseClassMap
  rw [QuotientAddGroup.map_mk]
  congr 1
  exact Units.ext rfl

theorem coefficientwiseClassMap_mem_G (ρ : ℝ) {g : C.toCe.Q} (hg : g ∈ C.toCe.G ρ) : CoefficientwiseClassMap φ q C hc hn hq hι g ∈ C.toCe.G ρ := by
  have : C.toCe.G ρ ≤ (C.toCe.G ρ).comap (CoefficientwiseClassMap φ q C hc hn hq hι) := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨u, ⟨hu1, hρ⟩, rfl⟩
    show _ ∈ C.toCe.G ρ
    by_cases hU : IsUnit u
    · rw [coefficientwiseClassMap_cl φ q C hc hn hq hι hU]
      have h := principalUnit_coefficientwiseRingHom φ q C hc hn hq hu1
      exact AddSubgroup.subset_closure ⟨_, ⟨h.1, h.2.trans hρ⟩, rfl⟩
    · have h0 : C.toCe.cl u = 0 := by unfold Ce.cl; rw [dif_neg hU]
      rw [h0, map_zero]; exact (C.toCe.G ρ).zero_mem
  exact this hg
end FrD
end PadicSections.G.LocalCurveModels
