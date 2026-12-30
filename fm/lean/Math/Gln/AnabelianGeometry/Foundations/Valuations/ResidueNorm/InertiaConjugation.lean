import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.AlgebraicClosure
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FixedRootCount.OpenSubgroupFiniteIndex

noncomputable section

namespace PadicSections
namespace G
namespace InertiaConjugationOpen

variable {K : Type} [Field K]

theorem inert_conj (g i : HE.GK K) (w : ValuationSubring (HE.Cl K)) (h : HE.InertAt i w) :
    HE.InertAt (g * i * g⁻¹) (HE.act g w) := by
  obtain ⟨h1, h2⟩ := h
  have hm : ∀ b, b ∈ HE.act g w ↔ g.symm b ∈ w := fun b => Iff.rfl
  refine ⟨fun a => ?_, fun a ha => ?_⟩
  · rw [hm, hm]
    simp only [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
    exact h1 _
  · have ha' : g.symm a ∈ w := (hm a).1 ha
    have := h2 _ ha'
    have e := comap_valuation_lt_one_iff_map (g.symm : HE.Cl K →+* HE.Cl K) w ((g * i * g⁻¹) a - a)
    change (HE.act g w).valuation _ < 1 ↔ _ at e
    rw [e]
    simpa [AlgEquiv.mul_apply, AlgEquiv.aut_inv] using this

theorem act_ne_top (g : HE.GK K) (w : ValuationSubring (HE.Cl K)) (hw : w ≠ ⊤) :
    HE.act g w ≠ ⊤ := by
  intro h
  apply hw
  ext a
  simp only [ValuationSubring.mem_top, iff_true]
  have : g a ∈ HE.act g w := by rw [h]; exact ValuationSubring.mem_top _
  change g.symm (g a) ∈ w at this
  simpa using this

theorem core_inert (H : Subgroup (HE.GK K))
    (hI : ∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → ∀ i, HE.InertAt i w → i ∈ H) :
    ∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → ∀ i, HE.InertAt i w → i ∈ H.normalCore := by
  intro w hw i hi b
  exact hI _ (act_ne_top b w hw) _ (inert_conj b i w hi)

theorem core_open (H : Subgroup (HE.GK K)) (hO : IsOpen (H : Set (HE.GK K))) :
    IsOpen (H.normalCore : Set (HE.GK K)) := by
  have : H.FiniteIndex := finiteIndex_of_isOpen_algEquiv H hO
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex _
    (H.normalCore_isClosed (Subgroup.isClosed_of_isOpen H hO))

theorem val_le_one_of_pow {F : Type} [Field F] (s : ValuationSubring F) (c : F) (n : ℕ)
    (hn : 2 ≤ n) (hc : c ^ n = c) : c ∈ s := by
  rw [← ValuationSubring.valuation_le_one_iff]
  by_contra h
  rw [not_le] at h
  have h2 : s.valuation c ^ n = s.valuation c := by rw [← map_pow, hc]
  have h3 : s.valuation c < s.valuation c ^ n := by
    calc s.valuation c = s.valuation c ^ 1 := (pow_one _).symm
      _ < s.valuation c ^ n := pow_lt_pow_right₀ h (by omega)
  rw [h2] at h3
  exact lt_irrefl _ h3

end InertiaConjugationOpen
end G
end PadicSections
