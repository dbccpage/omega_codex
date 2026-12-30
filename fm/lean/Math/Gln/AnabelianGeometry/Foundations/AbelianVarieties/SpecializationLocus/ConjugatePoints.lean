import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SpecializationLocus.VanishingCriterion
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SpecializationLocus.ConjugateValues

noncomputable section

open Classical

namespace PadicSections.G.ConjugatePoints

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.LocusZeroForward PadicSections.G.SpecializationKernel PadicSections.G.LocusZeroBackward

theorem conjugate_points_statement_of_parts (hS0a : S0a) (hS0b : S0b) (hS0c : S0c) (hS0d : S0d) (hPs : ThetaFunctionFourthStatement) (hSp0 : RingHomExtendsToSpecialization) (hXs : PlaceDivisorTenthStatement) :
    Nod := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT x y hxy
  have hZ := lcZ hS0a hS0b hS0c hS0d hPs hSp0 p K k Ω hp hU h T hT
  have hself : ∀ z, ZarhinThetaJacobians.cl T z ∈ Lc k T z := fun z => (hZ z z).2 fun _ _ _ _ _ _ h => h
  have hxy' := (hZ x y).1 (by rw [← hxy]; exact hself y)
  have hyx := (hZ y x).1 (by rw [hxy]; exact hself x)
  have hL := closed_constants₂ hU
  have h0 : T.IsFixedOverSubfield (k0 K k Ω) (0 : T.M) := fun σ _ => smul_zero σ
  obtain ⟨m, hm, hpm⟩ := m_exists hp
  have hm2 : 2 ≤ m := by simp at hm; omega
  obtain ⟨N, ψ, hψ, hcov, hsep⟩ := hPs p K k Ω hp hU h T hT m hm hpm
  obtain ⟨j, hjy⟩ := hcov y
  have hjx : ψ j x ≠ 0 := fun h' => hjy (hxy' _ 0 _ (by nlinarith) h0 (hψ j) h')
  obtain ⟨σ, hσ0, hσ⟩ := PadicSections.G.FieldIsomorphismExtension.iso_ext hXs hp hU (fun i => ψ i x / ψ j x)
    (fun i => ψ i y / ψ j y) fun P =>
      ⟨ker_le hS0a hS0d hp hU hT hm2 hψ j hjx hjy hxy' P,
        ker_le hS0a hS0d hp hU hT hm2 hψ j hjy hjx hyx P⟩
  have hb := fun i => hS0b p K k Ω hp hU h T hT _ hL (m ^ 2) 0 (ψ i) (by nlinarith) h0 (hψ i)
  have hg : ∀ i, ψ i (σ • x) / ψ j (σ • x) = ψ i y / ψ j y := by
    intro i
    have e := (((hb i).2.2.2 (ψ j) (hψ j)).1 x hjx).2.2 σ hσ0
    simp only [Pi.div_apply] at e
    rw [e]
    exact hσ i
  have hjs : ψ j (σ • x) ≠ 0 := by
    intro h'
    have e := hg j
    rw [h', div_zero, div_self hjy] at e
    exact zero_ne_one e
  have hsub := hsep y (σ • x) (ψ j (σ • x) / ψ j y) (fun i => by
    have e := hg i
    rw [div_eq_div_iff hjs hjy] at e
    rw [div_mul_eq_mul_div, eq_div_iff hjy]
    linear_combination e)
  exact ⟨σ, hσ0, hsub⟩

end PadicSections.G.ConjugatePoints
