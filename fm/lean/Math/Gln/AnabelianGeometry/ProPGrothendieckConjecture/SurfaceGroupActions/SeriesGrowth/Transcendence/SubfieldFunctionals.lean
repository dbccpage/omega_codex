import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SeriesGrowth.BoundedFamilies

noncomputable section
namespace ProPGrothendieck.SeriesGrowthTranscendence
open MvPolynomial

theorem eq_zero_of_forall_subfield_functional {C C' : Type} [Field C] [Field C'] (φ : C →+* C') (x : C')
    (H : ∀ L : C' →+ C, (∀ a y, L (φ a * y) = a * L y) → L x = 0) : x = 0 := by
  letI : Algebra C C' := φ.toAlgebra
  refine (Module.forall_dual_apply_eq_zero_iff C x).1 fun L => H L.toAddMonoidHom fun a y => ?_
  have : φ a * y = a • y := (Algebra.smul_def a y).symm
  rw [this]
  exact L.map_smul a y

section
variable {k k' C C' : Type} [Field k] [Field k'] [Field C] [Field C'] [Algebra k C] [Algebra k' C']

theorem aeval_comp_map_eq {σ : Type} (ψ : k →+* k') (φ : C →+* C') (z : σ → C)
    (H : ∀ x, φ (algebraMap k C x) = algebraMap k' C' (ψ x)) (f : MvPolynomial σ k) :
    aeval (φ ∘ z) (MvPolynomial.map ψ f) = φ (aeval z f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [H]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf => simp only [map_mul, hf, map_X, aeval_X, Function.comp]

theorem mkDerivation_map_map {σ : Type} (ψ : k →+* k') (V : σ → MvPolynomial σ k) (f : MvPolynomial σ k) :
    mkDerivation k' (fun j => MvPolynomial.map ψ (V j)) (MvPolynomial.map ψ f) =
      MvPolynomial.map ψ (mkDerivation k V f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.derivation_C]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf =>
    simp only [map_mul, map_X, Derivation.leibniz, hf, mkDerivation_X, smul_eq_mul, map_add]

theorem mkDerivation_iterate_map_map {σ : Type} (ψ : k →+* k') (V : σ → MvPolynomial σ k) (e : ℕ) (f : MvPolynomial σ k) :
    (mkDerivation k' (fun j => MvPolynomial.map ψ (V j)))^[e] (MvPolynomial.map ψ f) =
      MvPolynomial.map ψ ((mkDerivation k V)^[e] f) := by
  induction e generalizing f with
  | zero => rfl
  | succ e ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, mkDerivation_map_map, ih]

theorem linearIndependent_comp_ringHom_iff {ι J : Type} [Fintype ι] (φ : C →+* C') (v : ι → J → C) :
    LinearIndependent C' (fun e => φ ∘ v e) ↔ LinearIndependent C v := by
  rw [Fintype.linearIndependent_iff, Fintype.linearIndependent_iff]
  constructor
  · intro H g hg i
    apply φ.injective
    rw [map_zero]
    refine H (fun i => φ (g i)) (funext fun j => ?_) i
    have := congrArg φ (congrFun hg j)
    simpa [map_sum] using this
  · intro H g hg i
    refine eq_zero_of_forall_subfield_functional φ _ fun L hL => H (fun i => L (g i)) (funext fun j => ?_) i
    have := congrArg L (congrFun hg j)
    simp only [Finset.sum_apply, Pi.smul_apply, Function.comp, smul_eq_mul, map_sum, Pi.zero_apply,
      map_zero, mul_comm (g _), hL] at this
    simpa [mul_comm] using this
end

theorem parametrisedCurveBaseChange_holds : ParametrisedCurveBaseChange := by
  intro k k' C C' _ _ _ _ _ _ h c ψ φ z H
  classical
  have hj : ∀ e, (c.mp ψ).jt (φ ∘ z) e = φ ∘ c.jt z e := fun e => funext fun i => by
    simp only [AffineCurveWithVectorField.jt, Function.comp_apply]
    rw [mkDerivation_iterate_map_map, ← aeval_comp_map_eq ψ φ z H]
  refine ⟨hj, ?_, ?_, ?_⟩
  · simp only [AffineCurveWithVectorField.LiesOnAffineCurve, Finset.forall_mem_image, aeval_comp_map_eq ψ φ z H, map_eq_zero]
  · unfold AffineCurveWithVectorField.IsSmoothCurvePoint
    rw [hj]
    refine and_congr ?_ (and_congr ?_ ?_)
    · exact (MvPolynomial.map_injective ψ ψ.injective).eq_iff' (map_one _)
    · refine not_congr ⟨fun e => funext fun i => ?_, fun e => by rw [e]; exact funext fun i => map_zero φ⟩
      exact (map_eq_zero φ).1 (congrFun e i)
    · simp only [Finset.forall_mem_image, pderiv_map, aeval_comp_map_eq ψ φ z H]
      constructor
      · intro G w hw j
        apply φ.injective
        rw [map_mul]
        refine G (fun j => φ (w j)) (fun f hf => ?_) j
        have := congrArg φ (hw f hf)
        simpa [map_sum] using this
      · intro G w hw j
        rw [← sub_eq_zero]
        refine eq_zero_of_forall_subfield_functional φ _ fun L hL => ?_
        rw [map_sub, mul_comm, hL, mul_comm, sub_eq_zero]
        refine G (fun j => L (w j)) (fun f hf => ?_) j
        have := congrArg L (hw hf)
        simpa only [map_sum, hL, map_zero] using this
  · unfold AffineCurveWithVectorField.JetsLinearIndependent
    simp only [hj]
    exact linearIndependent_comp_ringHom_iff φ _

theorem descentToCountableSubfield_holds : DescentToCountableSubfield := by
  intro C _ h c
  classical
  refine ⟨(⋃ f ∈ c.P, (f.coeffs : Set C)) ∪ (⋃ j, ((c.V j).coeffs : Set C)) ∪ ⋃ i, ((c.y i).coeffs : Set C), ?_, ?_⟩
  · refine (Set.Countable.union ?_ ?_).union ?_
    · exact c.P.countable_toSet.biUnion fun f _ => f.coeffs.countable_toSet
    · exact Set.countable_iUnion fun j => (c.V j).coeffs.countable_toSet
    · exact Set.countable_iUnion fun j => (c.y j).coeffs.countable_toSet
  · intro k _ ψ hS
    simp only [Set.union_subset_iff, Set.iUnion_subset_iff, ← mem_range_map_iff_coeffs_subset] at hS
    obtain ⟨⟨h1, h2⟩, h3⟩ := hS
    choose V hV using h2
    choose y hy using h3
    refine ⟨⟨c.m, c.P.preimage (MvPolynomial.map ψ) (MvPolynomial.map_injective ψ ψ.injective).injOn, V, y⟩, ?_⟩
    obtain ⟨m, P, V', y'⟩ := c
    simp only [AffineCurveWithVectorField.mp, AffineCurveWithVectorField.mk.injEq, heq_eq_eq, true_and]
    refine ⟨?_, funext hV, funext hy⟩
    ext f
    simp only [Finset.mem_image, Finset.mem_preimage]
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact hg
    · intro hf
      obtain ⟨g, rfl⟩ := h1 f hf
      exact ⟨g, hf, rfl⟩
end ProPGrothendieck.SeriesGrowthTranscendence
