import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SeparatingChart.AdjoinTranslate
import Gln.AnabelianGeometry.Foundations.Families.DefinableFunctions.RiemannRochSpaces
noncomputable section
open Classical IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
namespace ComponentReductionValues
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem gaussValuation_lt_one_of_red_eq_zero (M : GaussModel b F) (i : Fin M.n) {a : F} (ha : a ∈ M.V i) (h0 : M.red i a = 0) :
    (M.V i).valuation a < 1 := by
  by_contra hge
  push Not at hge
  have hv : (M.V i).valuation a = 1 := le_antisymm (((M.V i).valuation_le_one_iff a).2 ha) hge
  have hu : IsUnit (⟨a, ha⟩ : M.V i) := ((M.V i).valuation_eq_one_iff ⟨a, ha⟩).2 hv
  have := hu.map (M.R i)
  rw [← red_eq_residue_of_mem M i ha, h0] at this
  exact not_isUnit_zero this

theorem valuation_pow_add_eq_and_not_mem {L : Type} [Field L] (W : ValuationSubring L) {y z : L} {D n : ℕ} (hy : y ∉ W)
    (hz : W.valuation z ≤ W.valuation y ^ D) (hn : D < n) : W.valuation (y ^ n + z) = W.valuation y ^ n ∧ y ^ n + z ∉ W := by
  have hgt : 1 < W.valuation y := by rw [← not_le]; exact fun h' => hy ((W.valuation_le_one_iff _).1 h')
  have hlt : W.valuation z < W.valuation (y ^ n) := by
    rw [map_pow]; exact lt_of_le_of_lt hz (pow_lt_pow_right₀ hgt hn)
  have e := Valuation.map_add_eq_of_lt_left W.valuation hlt
  rw [map_pow] at e
  refine ⟨e, fun h => ?_⟩
  have := (W.valuation_le_one_iff _).2 h
  rw [e] at this
  exact absurd this (not_le.2 (one_lt_pow₀ hgt (by omega)))

theorem red_sum_and_sum_mem (M : GaussModel b F) (i : Fin M.n) {ι : Type} (T : Finset ι) (f : ι → F) (hf : ∀ j ∈ T, f j ∈ M.V i) :
    M.red i (∑ j ∈ T, f j) = ∑ j ∈ T, M.red i (f j) ∧ ∑ j ∈ T, f j ∈ M.V i := by
  induction T using Finset.induction_on with
  | empty => exact ⟨by simp [gaussModel_red_zero₃], zero_mem _⟩
  | insert a T ha ih =>
    obtain ⟨ih1, ih2⟩ := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hfa := hf a (Finset.mem_insert_self a T)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, gaussModel_red_add M i hfa ih2, ih1]
    exact ⟨rfl, add_mem hfa ih2⟩

theorem exists_place_isUnif_vanishing_on_finset (M : GaussModel b F) (i : Fin M.n) (y : M.Fb i) (hnc : ∀ c : κ, y ≠ algebraMap κ (M.Fb i) c)
    (T : Finset (HPlace κ (M.Fb i))) (hT : ∀ x ∈ T, y ∈ x.1) (m : ℕ) :
    ∃ (p : HPlace κ (M.Fb i)) (f : M.Fb i), y ∈ p.1 ∧ p ∉ T ∧ (∀ x : HPlace κ (M.Fb i), y ∈ x.1 → f ∈ x.1) ∧
      (∀ x ∈ T, ∀ π, IsUnif x π → x.1.valuation f ≤ x.1.valuation π ^ m) ∧ IsUnif p f := by
  haveI : IsAlgClosed κ := b.ok.1.2.1
  have hF := (M.rd i).1
  obtain ⟨-, hu, hdiv, -, hinf, -, -⟩ := PadicSections.V.CBaseT_base κ (M.Fb i) hF
  obtain ⟨a0, ha0⟩ : ∃ a0 : HPlace κ (M.Fb i), y ∉ a0.1 := by
    by_contra hno
    push Not at hno
    obtain ⟨c, hc⟩ := PadicSections.G.OnePlaceRiemannRochSpace.const_of_noPole (inferInstance) hF (f := y)
      (fun W => (W.1.valuation_le_one_iff y).2 (hno W))
    exact hnc c hc
  have hy0 : y ≠ 0 := fun h => hnc 0 (by rw [h, map_zero])
  obtain ⟨Dd, hDd⟩ := hdiv y hy0
  have hpole : ∀ x : HPlace κ (M.Fb i), y ∉ x.1 → x ∈ Dd.support := by
    intro x hx
    rw [Finsupp.mem_support_iff]
    intro h0
    obtain ⟨π, hπ⟩ := hu x
    apply hx
    apply (x.1.valuation_le_one_iff y).1
    rw [hDd x π hπ, h0, zpow_zero]
  haveI := hinf
  obtain ⟨p, hp⟩ := Infinite.exists_notMem_finset (T ∪ Dd.support)
  have hpT : p ∉ T := fun h => hp (Finset.mem_union_left _ h)
  have hpy : y ∈ p.1 := by
    by_contra h; exact hp (Finset.mem_union_right _ (hpole p h))
  have ha0T : a0 ∉ T := fun h => ha0 (hT a0 h)
  have hpa : p ≠ a0 := fun h => ha0 (h ▸ hpy)
  obtain ⟨f, hf1, hf2, hf3⟩ := exists_isUnif_single_pole_vanishing hF a0 p T hpT ha0T hpa m
  exact ⟨p, f, hpy, hpT, fun x hx => hf1 x (fun h => ha0 (h ▸ hx)), hf2, hf3⟩

end ComponentReductionValues
end PadicSections.G.LocalCurveModels
