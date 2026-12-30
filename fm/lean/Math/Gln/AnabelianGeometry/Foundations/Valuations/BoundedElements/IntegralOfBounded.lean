import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.BoundedElements.StandardBoundingSet

noncomputable section

namespace PadicSections.G.IntegralOfValuationBound

open PadicSections.G.NorthcottReduction PadicSections.G.BoundedPolynomialFiniteness PadicSections.G.StandardBoundingSetNorthcott

theorem isIntegralElem_of_bounded (p d : ℕ) [Fact p.Prime] (k : Type) [Field k] [Algebra (MvRatFuncZMod p d) k] (E : ℕ)
    (y : k) (hy : ∀ w : ValuationSubring k, ∃ γ ∈ standardBoundingSet p d k E, w.valuation y ≤ w.valuation γ) :
    (mvPolynomialToExtensionField p d k).IsIntegralElem y := by
  classical
  set ι := mvPolynomialToExtensionField p d k
  let S : Subring k := Subring.closure (Set.range ι)
  have hmem : y ∈ (integralClosure S k).toSubring := by
    rw [← iInf_valuationSubring_superset]
    simp only [Subring.mem_iInf]
    rintro ⟨V, hV⟩
    obtain ⟨γ, hγ, hle⟩ := hy V
    have hγV : V.valuation γ ≤ 1 := by
      simp only [standardBoundingSet, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hγ
      rcases hγ with rfl | ⟨j, rfl⟩
      · simp
      · rw [map_pow]
        exact pow_le_one₀ zero_le ((V.valuation_le_one_iff _).mpr (hV ⟨MvPolynomial.X j, rfl⟩))
    exact (V.valuation_le_one_iff y).mp (hle.trans hγV)
  obtain ⟨P, hPm, hPy⟩ : IsIntegral S y := hmem
  have hSr : ∀ s : S, ∃ a, (s : k) = ι a := by
    intro s
    have : (s : k) ∈ ι.range := by
      have hS : S = ι.range := by
        simp only [S]; rw [← RingHom.coe_range, Subring.closure_eq]
      have h : (s : k) ∈ S := s.2
      exact (SetLike.ext_iff.mp hS (s : k)).mp h
    obtain ⟨a, ha⟩ := this
    exact ⟨a, ha.symm⟩
  let f : Ap p d →+* S := ι.codRestrict S (fun a => Subring.subset_closure ⟨a, rfl⟩)
  have hf : Function.Surjective f := by
    intro s
    obtain ⟨a, ha⟩ := hSr s
    exact ⟨a, Subtype.ext ha.symm⟩
  have hl : P ∈ Polynomial.lifts f := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n; exact hf _
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hPm
  refine ⟨q, hqm, ?_⟩
  have : (S.subtype).comp f = ι := by ext a <;> rfl
  rw [← this, ← Polynomial.eval₂_map, hq]
  exact hPy

end PadicSections.G.IntegralOfValuationBound
