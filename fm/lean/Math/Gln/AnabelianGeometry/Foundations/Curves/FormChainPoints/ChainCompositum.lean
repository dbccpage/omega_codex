import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FormChainPoints.CoefficientDecomposition

noncomputable section

open Classical

namespace PadicSections.G.ChainCompositum

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem ch : PadicSections.G.SubfieldChainPoints.ChainFormComparison := by
  intro p k Ω _ _ _ hp hU C hC L hL i j Fi Fj hij hi hj hle
  set M := Subfield.closure ((Fj : Set C.F) ∪ (iF C (Lpw p i L) : Set C.F)) with hM
  have hMle : M ≤ Fi := Subfield.closure_le.2 (Set.union_subset (fun x hx => hle hx) (fun x hx => hi.1 hx))
  refine le_antisymm hMle (fun f hf => ?_)
  have hFL : f ∈ C.FunctionSubfieldOver (k0 k k Ω) := by
    rw [← hi.2.1]
    exact Subfield.subset_closure (Or.inr hf)
  rw [← hj.2.1, Subfield.mem_closure_iff] at hFL
  obtain ⟨y, hy, z, hz, hyz⟩ := hFL
  have hsub : ∀ w ∈ Subring.closure ((algebraMap Ω C.F '' (k0 k k Ω : Set Ω)) ∪ (Fj : Set C.F)),
      w ∈ Submodule.span k (Fj : Set C.F) := by
    intro w hw
    have hle2 : Subring.closure ((algebraMap Ω C.F '' (k0 k k Ω : Set Ω)) ∪ (Fj : Set C.F)) ≤
        (Algebra.adjoin k (Fj : Set C.F)).toSubring := by
      refine Subring.closure_le.2 (Set.union_subset ?_ ?_)
      · rintro _ ⟨a, ha, rfl⟩
        obtain ⟨c, rfl⟩ := AlgHom.mem_fieldRange.1 ha
        show algebraMap Ω C.F (algebraMap k Ω c) ∈ Algebra.adjoin k (Fj : Set C.F)
        rw [← IsScalarTower.algebraMap_apply k Ω C.F c]
        exact Subalgebra.algebraMap_mem _ c
      · exact Algebra.subset_adjoin
    have h1 := hle2 hw
    have e : Submonoid.closure (Fj : Set C.F) = Fj.toSubmonoid := Submonoid.closure_eq Fj.toSubmonoid
    have h2 : w ∈ Subalgebra.toSubmodule (Algebra.adjoin k (Fj : Set C.F)) := h1
    rw [Algebra.adjoin_eq_span, e] at h2
    exact h2
  by_cases hz0 : z = 0
  · rw [hz0, div_zero] at hyz
    rw [← hyz]
    exact M.zero_mem
  obtain ⟨n1, c1, g1, hy1⟩ := Submodule.mem_span_set'.1 (hsub y hy)
  obtain ⟨n2, c2, g2, hz2⟩ := Submodule.mem_span_set'.1 (hsub z hz)
  let W : Submodule (Lpw p i L) k := Submodule.span (Lpw p i L) (Set.range c1 ∪ Set.range c2)
  haveI : FiniteDimensional (Lpw p i L) W :=
    FiniteDimensional.span_of_finite _ ((Set.finite_range c1).union (Set.finite_range c2))
  obtain ⟨A, hA, hyA⟩ := PadicSections.G.CoefficientDecomposition₃.decomp (Lpw p i L) W c1
    (fun a => Submodule.subset_span (Or.inl ⟨a, rfl⟩)) (fun a => (g1 a : C.F))
  obtain ⟨B, hB, hzB⟩ := PadicSections.G.CoefficientDecomposition₃.decomp (Lpw p i L) W c2
    (fun a => Submodule.subset_span (Or.inr ⟨a, rfl⟩)) (fun a => (g2 a : C.F))
  have hmemM : ∀ {n : ℕ} (ν : Fin n → k) (g : Fin n → C.F), (∀ a, ν a ∈ Lpw p i L) → (∀ a, g a ∈ Fj) →
      ∑ a, ν a • g a ∈ M := by
    intro n ν g hν hg
    refine M.sum_mem fun a _ => ?_
    rw [Algebra.smul_def]
    exact M.mul_mem (Subfield.subset_closure (Or.inr ⟨ν a, hν a, rfl⟩)) (Subfield.subset_closure (Or.inl (hg a)))
  have hAM : ∀ r, A r ∈ M := fun r => by
    obtain ⟨ν, hν, e⟩ := hA r
    rw [e]
    exact hmemM ν _ hν (fun a => (g1 a).2)
  have hBM : ∀ r, B r ∈ M := fun r => by
    obtain ⟨ν, hν, e⟩ := hB r
    rw [e]
    exact hmemM ν _ hν (fun a => (g2 a).2)
  have hlam : ∀ μ : Fin (Module.finrank (Lpw p i L) W) → k, (∀ r, μ r ∈ Lpw p i L) →
      ∑ r, μ r * (((Module.finBasis (Lpw p i L) W) r : W) : k) = 0 → ∀ r, μ r = 0 := by
    intro μ hμ hs r
    have hli := (Module.finBasis (Lpw p i L) W).linearIndependent
    have h1 : ∑ r, (⟨μ r, hμ r⟩ : Lpw p i L) • (Module.finBasis (Lpw p i L) W r) = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum, Submodule.coe_zero]
      refine (Finset.sum_congr rfl fun r _ => ?_).trans hs
      rfl
    exact congrArg Subtype.val (Fintype.linearIndependent_iff.1 hli _ h1 r)
  have hfz : f * z = y := by rw [← hyz, div_mul_cancel₀ _ hz0]
  have hx := PadicSections.G.SymmetricLinearIndependence.eq_zero_of_sum_smul_eq_zero_of_linearDisjoint (Lpw p i L) Fi (fun c hc => hi.1 ⟨c, hc, rfl⟩) hi.2.2.1
    (fun r => (((Module.finBasis (Lpw p i L) W) r : W) : k)) hlam (fun r => f * B r - A r)
    (fun r => Fi.sub_mem (Fi.mul_mem hf (hMle (hBM r))) (hMle (hAM r))) (by
      have hz' : ∑ r, (((Module.finBasis (Lpw p i L) W) r : W) : k) • B r = z := hzB.symm.trans hz2
      have hy' : ∑ r, (((Module.finBasis (Lpw p i L) W) r : W) : k) • A r = y := hyA.symm.trans hy1
      show ∑ r, (((Module.finBasis (Lpw p i L) W) r : W) : k) • (f * B r - A r) = 0
      have e2 : ∑ r, (((Module.finBasis (Lpw p i L) W) r : W) : k) • (f * B r - A r) =
          f * (∑ r, (((Module.finBasis (Lpw p i L) W) r : W) : k) • B r) -
            ∑ r, (((Module.finBasis (Lpw p i L) W) r : W) : k) • A r := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [smul_sub, mul_smul_comm]
      rw [e2, hz', hy', hfz, sub_self])
  have hex : ∃ r, B r ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    apply hz0
    rw [← hz2, hzB]
    simp [h]
  obtain ⟨r, hr⟩ := hex
  have hfe : f = A r / B r := by
    rw [eq_div_iff hr]
    exact sub_eq_zero.1 (hx r)
  rw [hfe]
  exact M.div_mem (hAM r) (hBM r)

end PadicSections.G.ChainCompositum
