import Gln.ArtinConjecture.GaloisFields.Families.CyclicDescent.DescentStatements
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Filter
open scoped Classical
noncomputable section

namespace ArtinGaloisProofs.LargeCoefficientRing
open ArtinGalois.ReciprocityTheoremAssembly

theorem le_of_integerRing_le {B : ArtinGalois.Fam.Base} {E E' : IntermediateField ℚ_[B.p] (DworkFamily.St.Ql B.p)}
    (h : ArtinGalois.Fam.Oof B E ≤ ArtinGalois.Fam.Oof B E') : E ≤ E' := by
  intro x hx
  by_cases hv : (Valued.v : Valuation (DworkFamily.St.Ql B.p) NNReal) x ≤ 1
  · have : x ∈ ArtinGalois.Fam.Oof B E := by
      rw [ArtinGalois.Fam.Oof, Subring.mem_inf]; exact ⟨hx, hv⟩
    exact (Subring.mem_inf.1 (h this)).1
  · rw [not_le] at hv
    have hx0 : x ≠ 0 := by
      rintro rfl; simp at hv
    have hi : x⁻¹ ∈ ArtinGalois.Fam.Oof B E := by
      rw [ArtinGalois.Fam.Oof, Subring.mem_inf]
      refine ⟨E.inv_mem hx, ?_⟩
      change (Valued.v : Valuation (DworkFamily.St.Ql B.p) NNReal) x⁻¹ ≤ 1
      rw [map_inv₀]
      exact inv_le_one_of_one_le₀ hv.le
    have := (Subring.mem_inf.1 (h hi)).1
    have h2 : (x⁻¹)⁻¹ ∈ E' := E'.inv_mem this
    simpa using h2

theorem integerRing_mono {B : ArtinGalois.Fam.Base} {E E' : IntermediateField ℚ_[B.p] (DworkFamily.St.Ql B.p)} (h : E ≤ E') :
    ArtinGalois.Fam.Oof B E ≤ ArtinGalois.Fam.Oof B E' := by
  intro x hx
  rw [ArtinGalois.Fam.Oof, Subring.mem_inf] at hx ⊢
  exact ⟨h hx.1, hx.2⟩

variable [ArtinGalois.Fam.CanP]

theorem fin_le (hC : K_coord) (hF : FIn) {B : ArtinGalois.Fam.Base} (Δ : FamilySystemData B) (c : ArtinGalois.Fam.Coef B)
    (E : IntermediateField ℚ_[B.p] (DworkFamily.St.Ql B.p)) (hE : FiniteDimensional ℚ_[B.p] E) :
    ∃ c', Big Δ c' ∧ c.Ep ≤ c'.Ep ∧ E ≤ c'.Ep := by
  obtain ⟨-, -, -, h4⟩ := hC hF B
  obtain ⟨s, hs⟩ := (Module.finite_def.1 hE)
  obtain ⟨c', norms_le_uniformBound, hle, hT⟩ := h4 Δ c (s.image fun x : E => (x : DworkFamily.St.Ql B.p))
  refine ⟨c', norms_le_uniformBound, hle, ?_⟩
  intro x hx
  have hmem : (⟨x, hx⟩ : E) ∈ Submodule.span ℚ_[B.p] (s : Set E) := by rw [hs]; trivial
  have key : ∀ y : E, y ∈ Submodule.span ℚ_[B.p] (s : Set E) → (y : DworkFamily.St.Ql B.p) ∈ c'.Ep := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz => exact hT _ (Finset.mem_image_of_mem _ hz)
    | zero => exact c'.Ep.zero_mem
    | add a b _ _ ha hb => simpa using c'.Ep.add_mem ha hb
    | smul r a _ ha =>
      have : ((r • a : E) : DworkFamily.St.Ql B.p) = algebraMap ℚ_[B.p] (DworkFamily.St.Ql B.p) r * (a : DworkFamily.St.Ql B.p) := by
        rw [IntermediateField.coe_smul, Algebra.smul_def]
      rw [this]
      exact c'.Ep.mul_mem (c'.Ep.algebraMap_mem r) ha
  exact key _ hmem

end ArtinGaloisProofs.LargeCoefficientRing
