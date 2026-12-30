import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TwistedPolynomialFunctions.AlgebraicIndependence

namespace AbsoluteGrothendieck.UniformWeights.TwistedPolynomialFunctions
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.UniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem tw_eig_mono {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] {ρ : H0 →* MulAut F}
    {V : Subgroup F} {H H' : Subgroup (padicInertiaSubgroup p)} (h : H' ≤ H) {k : ℤ} {φ : V → ℂ_[p]}
    (hφ : isCyclotomicEigenHom p ρ V H k φ) : isCyclotomicEigenHom p ρ V H' k φ := ⟨hφ.1, fun σ hσ => hφ.2 σ (h hσ)⟩

theorem twistedPolynomialCoordinates_holds : Crd_Cut p := by
  intro H0 F _ _ ρ V hH0 hfin
  classical
  let E : Set (V → ℂ_[p]) := {φ | ∃ k : ℤ, k ≠ 0 ∧ φ ∈ HomsOfWeight₂ p ρ V k}
  let s : Set (ContinuousPadicComplexHoms p V) := {x | (x : V → ℂ_[p]) ∈ E}
  obtain ⟨b, hbs, hspan, hli⟩ := exists_linearIndependent ℂ_[p] s
  have : Finite b := hli.finite
  let e := Finite.equivFin b
  let φ : Fin (Nat.card b) → V → ℂ_[p] := fun i => ((e.symm i : b) : ContinuousPadicComplexHoms p V)
  have hφE : ∀ i, ∃ k : ℤ, k ≠ 0 ∧ ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧
      isCyclotomicEigenHom p ρ V H k (φ i) := fun i => hbs (e.symm i).2
  choose w hw0 Hs hHo hHle hEig using hφE
  have hhom : ∀ i u v, φ i (u * v) = φ i u + φ i v := fun i u v => ((e.symm i : b) : ContinuousPadicComplexHoms p V).2.2 u v
  have hliφ : LinearIndependent ℂ_[p] φ :=
    (hli.comp e.symm e.symm.injective).map' (ContinuousPadicComplexHoms p V).subtype (Submodule.ker_subtype _)
  have hadj : NonzeroWeightPolynomials p ρ V = Algebra.adjoin ℂ_[p] (Set.range φ) := by
    apply le_antisymm
    · apply Algebra.adjoin_le
      intro g hg
      have hg' := hg
      obtain ⟨k, -, H, -, -, hE⟩ := hg'
      let x : ContinuousPadicComplexHoms p V := ⟨g, hE.1⟩
      have hx : x ∈ Submodule.span ℂ_[p] b := by rw [hspan]; exact Submodule.subset_span hg
      have hx2 : (ContinuousPadicComplexHoms p V).subtype x ∈ Submodule.span ℂ_[p] ((ContinuousPadicComplexHoms p V).subtype '' b) := by
        rw [Submodule.span_image]; exact Submodule.mem_map_of_mem hx
      have hsub : (ContinuousPadicComplexHoms p V).subtype '' b ⊆ Set.range φ := by
        rintro _ ⟨y, hy, rfl⟩
        refine ⟨e ⟨y, hy⟩, ?_⟩
        show (((e.symm (e ⟨y, hy⟩)) : b) : ContinuousPadicComplexHoms p V).1 = y.1
        rw [Equiv.symm_apply_apply]
      have hx3 := Submodule.span_mono hsub hx2
      exact (Submodule.span_le (p := Subalgebra.toSubmodule (Algebra.adjoin ℂ_[p] (Set.range φ)))).mpr
        Algebra.subset_adjoin hx3
    · show Algebra.adjoin _ _ ≤ Algebra.adjoin _ _
      apply Algebra.adjoin_mono
      rintro _ ⟨i, rfl⟩
      exact hbs (e.symm i).2
  refine ⟨Nat.card b, φ, w, H0 ⊓ ⨅ i, Hs i, ?_, inf_le_left,
    fun i => ⟨hw0 i, tw_eig_mono p (inf_le_right.trans (iInf_le _ i)) (hEig i)⟩,
    fun P hP => tw_alg_indep φ hhom hliφ P hP, fun g => ?_⟩
  · rw [Subgroup.coe_inf, Subgroup.coe_iInf]
    exact hH0.inter (isOpen_iInter_of_finite fun i => hHo i)
  · rw [hadj, Algebra.adjoin_range_eq_range_aeval, AlgHom.mem_range]
    constructor
    · rintro ⟨P, rfl⟩; exact ⟨P, funext fun v => tw_eval_aeval φ P v⟩
    · rintro ⟨P, rfl⟩; exact ⟨P, funext fun v => tw_eval_aeval φ P v⟩

end
end AbsoluteGrothendieck.UniformWeights.TwistedPolynomialFunctions
