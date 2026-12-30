import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.MittagLeffler02

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem exists_rational_approx_logDeriv (hRs : ResidueStatement) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (L : IntermediateField K Ω)
    (δ : C.F → C.F) (hδ : DerOn (C.FunctionSubfieldOver L) δ) (Z : C.Dv)
    (hKp : ∀ V : C.CurvePlace₂, V ≠ C.inf → ∀ f ∈ C.FunctionSubfieldOver L, f ∈ V.1 → ∀ t, B.IsUnif V t →
      V.1.valuation (δ f) ≤ V.1.valuation t ^ (-(Z V)))
    (X : C.Dv) (hX : X ∈ RationallySpannedDivisors C L) (hXZ : X + Z ∈ RationallySpannedDivisors C L) (γ : C.CurvePlace₂ → C.F) (hγ : IsLocalEquationFamilyOver C L X γ) :
    ∃ ψ ∈ C.FunctionSubfieldOver L, ∀ V : C.CurvePlace₂, V ≠ C.inf → ∀ t, B.IsUnif V t →
      V.1.valuation (δ (γ V) / γ V - ψ) ≤ V.1.valuation t ^ (-(Z V)) := by
  have : IsAlgClosed Ω := hU.2.2.1
  have hF := hC.1
  have hun : ∀ W : C.CurvePlace₂, ∃ t, B.IsUnif W t := fun W => (PadicSections.V.CBaseT_base Ω C.F hF).2.1 W
  obtain ⟨φ₀, hφ1, hφ2⟩ := exists_mittagLeffler_valuation_le hRs hp hU hC Δ Z X.support (fun V => δ (γ V) / γ V)
  have hφ : ∀ V, V ≠ C.inf → ∀ t, B.IsUnif V t →
      V.1.valuation (φ₀ - δ (γ V) / γ V) ≤ V.1.valuation t ^ (-(Z V)) := by
    intro V hV t ht
    by_cases hXV : V ∈ X.support
    · rw [Valuation.map_sub_swap]; exact hφ1 V hXV hV t ht
    · have hX0 : X V = 0 := by simpa [Finsupp.mem_support_iff] using hXV
      have hv1 : V.1.valuation (γ V) = 1 := by rw [(hγ V).2 t ht, hX0, zpow_zero]
      have hγV : γ V ∈ V.1 := (ValuationSubring.valuation_le_one_iff _ _).1 hv1.le
      have hη : V.1.valuation (δ (γ V) / γ V) ≤ V.1.valuation t ^ (-(Z V)) := by
        rw [map_div₀, hv1, div_one]; exact hKp V hV _ (hγ V).1 hγV t ht
      exact (Valuation.map_sub _ _ _).trans (max_le (hφ2 V hXV hV t ht) hη)
  set N : ℕ := 2 * C.g + (B.HDiv.deg X).natAbs with hN
  set A := X + C.nInf N
  have hdeg : B.HDiv.deg A = B.HDiv.deg X + N := by
    rw [PadicSections.G.Mv.PointDivisorDegreeEll.deg_add, PadicSections.G.Mv.PointDivisorDegreeEll.deg_nInf hU hC]
  have hA2 : 2 * (C.g : ℤ) ≤ B.HDiv.deg A := by rw [hdeg]; omega
  obtain ⟨n, s, hs, hsp⟩ := exists_spanning_family_riemannRochSpace hC L A (hX N)
  have hAV : ∀ V, V ≠ C.inf → A V = X V := by
    intro V hV
    have e : C.nInf (N : ℤ) V = 0 := by simp [Cv.nInf, Ne.symm hV]
    simp only [A, Finsupp.add_apply, e, add_zero]
  have hex : ∀ V, ∃ i, s i ∉ B.LSp (A - C.pnt V) := by
    intro V
    by_contra hc
    push Not at hc
    obtain ⟨f, -, hfA, hfA'⟩ := exists_mem_lSp_not_mem_lSp_sub_pnt hp hU hC L A hA2 (hX N) V
    exact hfA' (hsp _ hc hfA)
  obtain ⟨ν₀, hν₀⟩ := hex C.inf
  have hr0 : s ν₀ ≠ 0 := fun h0 => hν₀ (by rw [h0]; exact Submodule.zero_mem _)
  have hsv : ∀ i V, V ≠ C.inf → ∀ t, B.IsUnif V t →
      V.1.valuation (s i) ≤ V.1.valuation t ^ (-(X V)) := by
    intro i V hV t ht
    have := PadicSections.G.mem_riemannRochSpace_iff_inL₃.1 (hs i).1 V t ht
    rwa [hAV V hV] at this
  have hu : ∀ i V, V ≠ C.inf → ∀ t, B.IsUnif V t →
      V.1.valuation (δ (s i * γ V)) ≤ V.1.valuation t ^ (-(Z V)) := by
    intro i V hV t ht
    refine hKp V hV _ (Subfield.mul_mem _ (hs i).2 (hγ V).1) ?_ t ht
    refine (ValuationSubring.valuation_le_one_iff _ _).1 ?_
    rw [map_mul, (hγ V).2 t ht]
    calc V.1.valuation (s i) * V.1.valuation t ^ (X V)
        ≤ V.1.valuation t ^ (-(X V)) * V.1.valuation t ^ (X V) := by gcongr; exact hsv i V hV t ht
      _ = 1 := by rw [← zpow_add₀ (B.Voc_unif_ne_zero V ht), neg_add_cancel, zpow_zero]
  obtain ⟨v', hv'L, hv'⟩ := linearDescentOfScalar_of_linear_descent placeDivisorFirstStatement_holds p K k Ω hp hU C hC L (PolesBoundedOffInfinity C (X + Z)) n
    (fun i => δ (s i)) s ν₀ (-φ₀) (ovr_polesBoundedOffInfinity hF L (X + Z) hXZ)
    (fun i => (hδ (s i) (hs i).2 (s i) (hs i).2).1) (fun i => (hs i).2) hr0 (by
      intro i V hV t ht
      rw [neg_mul, sub_neg_eq_add, Finsupp.add_apply]
      exact (valuation_sub_logDeriv_le hδ ht (X V) (Z V) (hs i).2 (hγ V).1 ((hγ V).2 t ht) (hsv i V hV t ht)
        (hu i V hV t ht)).1 (hφ V hV t ht))
  refine ⟨-v', Subfield.neg_mem _ hv'L, fun V hV t ht => ?_⟩
  obtain ⟨i, hi⟩ := hex V
  obtain ⟨-, hse⟩ := valuation_eq_zpow_of_mem_lSp_of_not_mem hF (hs i).1 hi ht
  rw [hAV V hV] at hse
  have hb := hv' i V hV t ht
  rw [sub_eq_add_neg, ← neg_mul, Finsupp.add_apply] at hb
  have := (valuation_sub_logDeriv_le (φ := -v') hδ ht (X V) (Z V) (hs i).2 (hγ V).1 ((hγ V).2 t ht)
    (hsv i V hV t ht) (hu i V hV t ht)).2 hse hb
  rwa [Valuation.map_sub_swap] at this

end PadicSections.G.Mv
