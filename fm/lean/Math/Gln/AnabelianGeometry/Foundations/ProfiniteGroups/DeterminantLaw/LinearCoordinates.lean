import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.DeterminantLaw.Statement
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.DeterminantLaw.TwoLetters

noncomputable section

namespace PadicSections
namespace G
namespace GenusOneDeterminantLaw
namespace DetL

theorem toZModPow_cont (l : ℕ) [Fact l.Prime] (b : ℕ) : Continuous (PadicInt.toZModPow (p := l) b) := by
  rw [continuous_discrete_rng]
  intro c
  rw [Metric.isOpen_iff]
  intro y hy
  refine ⟨(l : ℝ) ^ (-(b : ℤ)), zpow_pos (by exact_mod_cast (Fact.out : l.Prime).pos) _, fun z hz => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have hmem := (PadicInt.norm_le_pow_iff_mem_span_pow (z - y) b).1 hz.le
  rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero] at hmem
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hy ⊢
  rw [hmem, hy]

theorem detSLam_holds : HomFromLinearCoordinates := by
  intro l _ F _ _ _ _ _ _ x fi hS hP b lam hlam g
  let P := Multiplicative (Fin 2 → ZMod (l ^ b))
  let h : ZMod (l ^ b) × ZMod (l ^ b) → P := fun q =>
    Multiplicative.ofAdd (q.1 • Multiplicative.toAdd (lam (x 0)) + q.2 • Multiplicative.toAdd (lam (x 1)))
  let ρ : F →* P :=
    { toFun := fun g => h (PadicInt.toZModPow b (fi [0] g), PadicInt.toZModPow b (fi [1] g))
      map_one' := by simp [h, hP.2.2.1]
      map_mul' := fun g g' => by
        simp only [h, TwoLetterDeterminant.one_letter_coordinate_mul hP, map_add, add_smul]
        rw [← ofAdd_add]
        congr 1
        abel }
  have hρc : Continuous ρ :=
    (continuous_of_discreteTopology (f := h)).comp
      (((toZModPow_cont l b).comp (hP.1 _)).prodMk ((toZModPow_cont l b).comp (hP.1 _)))
  have heq : ∀ g, lam g = ρ g := by
    have hcl : IsClosed ((MonoidHom.eqLocus lam ρ : Subgroup F) : Set F) := isClosed_eq hlam hρc
    have hle : Subgroup.closure (Set.range x) ≤ MonoidHom.eqLocus lam ρ := by
      rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      change lam (x i) = h (PadicInt.toZModPow b (fi [0] (x i)), PadicInt.toZModPow b (fi [1] (x i)))
      rw [hP.2.2.2.1, hP.2.2.2.1]
      fin_cases i <;> simp [h]
    intro g
    have h1 : g ∈ closure ((Subgroup.closure (Set.range x) : Subgroup F) : Set F) := hS.2.1.1 g
    exact closure_minimal hle hcl h1
  rw [heq g, Fin.sum_univ_two]
  rfl

end DetL
end GenusOneDeterminantLaw
end G
end PadicSections
