import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.OpenSubgroups.NormalCore
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceLevels.FrobeniusConjugation
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueNorm.InertiaConjugation

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open HE

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

theorem geometricProLKernelSet_constantExtCurve (l : ℕ) [Fact l.Prime] (X : Cv K) {a : ℕ} (ha : 1 ≤ a) (hX : FiniteDimensional K X.F)
    (hX' : FiniteDimensional K (constantExtField p X.F a)) :
    GeometricProLKernelSet p l (constantExtCurve p X a) = GeometricProLKernelSet p l X := by
  haveI : CompactSpace (HE.GK K) := absoluteGaloisCompact_holds K
  have hXo : IsOpen (X.G : Set (HE.GK K)) := IntermediateField.fixingSubgroup_isOpen X.F
  have hX'o : IsOpen ((constantExtCurve p X a).G : Set (HE.GK K)) :=
    IntermediateField.fixingSubgroup_isOpen (constantExtField p X.F a)
  ext g
  constructor
  · intro hg U hU hUX hUn hUi hUb
    have := hg (U ⊓ (constantExtCurve p X a).G) (hU.inter hX'o) inf_le_right
      (fun h hh u hu => ⟨hUn h (constantExtCurve_group_le p X a hh) u hu.1,
        ((constantExtCurve p X a).G).mul_mem (((constantExtCurve p X a).G).mul_mem hh hu.2) (((constantExtCurve p X a).G).inv_mem hh)⟩)
      (fun w hw i hi hin => ⟨hUi w hw i (constantExtCurve_group_le p X a hi) hin, hi⟩)
      (fun h hh => by
        rw [geometricPart_constantExtCurve p X ha] at hh
        obtain ⟨e, he⟩ := hUb h hh
        exact ⟨e, he, ((constantExtCurve p X a).G).pow_mem (mem_constantExtCurve_group p X ha hh.1 hh.2) _⟩)
    exact this.1
  · intro hg U hU hUX hUn hUi hUb
    have hc := hg (relativeNormalCore X.G U) (relativeNormalCore_open hXo hU) (fun x hx => hx.1)
      (fun h hh x hx => ⟨X.G.mul_mem (X.G.mul_mem hh hx.1) (X.G.inv_mem hh), fun k hk => by
        have := hx.2 (k * h) (X.G.mul_mem hk hh); convert this using 1; group⟩)
      (fun w hw i hi hin => ⟨hi, fun h hh => hUi (HE.act h w) ((gd_act_iff X hh w).2 hw) (h * i * h⁻¹)
        (inertia_mem_constantExtCurve_group p X ha (X.G.mul_mem (X.G.mul_mem hh hi) (X.G.inv_mem hh))
          (InertiaConjugationOpen.inert_conj h i w hin)) (InertiaConjugationOpen.inert_conj h i w hin)⟩)
      (fun b hb => by
        obtain ⟨e, he⟩ := exists_uniform_conj_pow_mem hXo hU l b (fun h hh => by
          have hb' : h * b * h⁻¹ ∈ HE.barPart (K := K) p (constantExtCurve p X a).G := by
            rw [geometricPart_constantExtCurve p X ha]
            refine ⟨X.G.mul_mem (X.G.mul_mem hh hb.1) (X.G.inv_mem hh), fun c hc => ?_⟩
            show h (b (h⁻¹ c)) = c
            rw [hb.2 _ (FrobeniusOnConstants.map_mem_kSet₂ p _ hc)]
            exact h.apply_symm_apply c
          obtain ⟨e, he⟩ := hUb _ hb'
          exact ⟨e, by rw [← conj_pow]; exact he⟩)
        exact ⟨e, X.G.pow_mem hb.1 _, he⟩)
    simpa using hc.2 1 X.G.one_mem

end AffineCurveCorrespondences
end G
end PadicSections
