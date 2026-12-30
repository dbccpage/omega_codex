import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne

noncomputable section

open Classical IntermediateField

namespace PadicSections.G.Mv

namespace SeparableDegreeFinrank

theorem pi_pow (p : ℕ) : ∀ (n : ℕ) (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [IsPurelyInseparable K L] [ExpChar K p], Module.finrank K L = n → ∃ m : ℕ, n = p ^ m := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro K L _ _ _ _ _ _ hn
    by_cases hall : ∀ x : L, x ∈ (⊥ : IntermediateField K L)
    · refine ⟨0, ?_⟩
      have h1 : (⊥ : IntermediateField K L) = ⊤ := eq_top_iff.2 (fun x _ => hall x)
      rw [← hn, pow_zero]
      exact IntermediateField.bot_eq_top_iff_finrank_eq_one.1 h1
    · push Not at hall
      obtain ⟨x, hx⟩ := hall
      have hint : IsIntegral K x := IsIntegral.of_finite K x
      have h1 : Module.finrank K K⟮x⟯ = p ^ IsPurelyInseparable.elemExponent K x := by
        rw [IntermediateField.adjoin.finrank hint, IsPurelyInseparable.minpoly_natDegree_eq' K p x]
      have h2 : Module.finrank K K⟮x⟯ ≠ 1 := by
        intro h
        rw [IntermediateField.finrank_eq_one_iff, IntermediateField.adjoin_simple_eq_bot_iff] at h
        exact hx h
      have h3 := Module.finrank_mul_finrank K K⟮x⟯ L
      have hpos : 0 < Module.finrank K⟮x⟯ L := Module.finrank_pos
      have hp1 : 1 < Module.finrank K K⟮x⟯ := by
        have := (Module.finrank_pos : 0 < Module.finrank K K⟮x⟯)
        omega
      have hlt : Module.finrank K⟮x⟯ L < n := by
        rw [← hn, ← h3]
        exact lt_mul_left hpos hp1
      haveI : ExpChar K⟮x⟯ p := expChar_of_injective_algebraMap (algebraMap K K⟮x⟯).injective p
      haveI : IsPurelyInseparable K⟮x⟯ L := IsPurelyInseparable.tower_top K K⟮x⟯ L
      obtain ⟨m, hm⟩ := ih _ hlt K⟮x⟯ L rfl
      exact ⟨IsPurelyInseparable.elemExponent K x + m, by rw [← hn, ← h3, h1, hm, pow_add]⟩

theorem fd {k Z F : Type} [Field k] [Field Z] [Field F] [Algebra k Z] [Algebra k F] [IsAlgClosed k]
    [Algebra Z F] [IsScalarTower k Z F] (hZ : B.IsFunField k Z) (hF : B.IsFunField k F) :
    Algebra.IsAlgebraic Z F ∧ FiniteDimensional Z F := by
  obtain ⟨-, ⟨t, ht, -⟩, -⟩ := hZ
  have htF : Transcendental k (algebraMap Z F t) := (transcendental_algebraMap_iff (algebraMap Z F).injective).2 ht
  have halg := PadicSections.V.CPDeg1_alg hF htF
  have hR : IntermediateField.adjoin k {algebraMap Z F t} ≤ (⊥ : IntermediateField Z F).restrictScalars k :=
    IntermediateField.adjoin_le_iff.2 (fun x hx => by
      rw [Set.mem_singleton_iff] at hx; rw [hx]
      exact IntermediateField.algebraMap_mem _ t)
  let φ : IntermediateField.adjoin k {algebraMap Z F t} →+* Z :=
    (IntermediateField.botEquiv Z F).toRingEquiv.toRingHom.comp (IntermediateField.inclusion hR).toRingHom
  letI : Algebra (IntermediateField.adjoin k {algebraMap Z F t}) Z := φ.toAlgebra
  have hst : IsScalarTower (IntermediateField.adjoin k {algebraMap Z F t}) Z F := by
    have key : ∀ y : (⊥ : IntermediateField Z F), algebraMap Z F (IntermediateField.botEquiv Z F y) = y := by
      intro y
      conv_rhs => rw [← (IntermediateField.botEquiv Z F).symm_apply_apply y, IntermediateField.botEquiv_symm]
      rfl
    refine IsScalarTower.of_algebraMap_eq (fun r => ?_)
    exact (key (IntermediateField.inclusion hR r)).symm
  have hφi : Function.Injective φ := φ.injective
  have hZF : Algebra.IsAlgebraic Z F := ⟨fun x => (halg.isAlgebraic x).extendScalars hφi⟩
  refine ⟨hZF, ?_⟩
  obtain ⟨s, hs⟩ := hF.1
  have hfd : FiniteDimensional Z (IntermediateField.adjoin Z (s : Set F)) :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => (hZF.isAlgebraic x).isIntegral)
  have htop : IntermediateField.adjoin Z (s : Set F) = ⊤ := by
    rw [← IntermediateField.restrictScalars_eq_top_iff (K := k)]
    rw [eq_top_iff, ← hs]
    exact IntermediateField.adjoin_le_iff.2 (fun x hx => IntermediateField.subset_adjoin Z _ hx)
  rw [htop] at hfd
  exact (IntermediateField.topEquiv (F := Z) (E := F)).toLinearEquiv.finiteDimensional

theorem finrank_separableClosure_eq_finSepDegree {Z F : Type} [Field Z] [Field F] [Algebra Z F] [Algebra.IsAlgebraic Z F] :
    Module.finrank Z (separableClosure Z F) = Field.finSepDegree Z F := by
  have h := Field.finSepDegree_mul_finSepDegree_of_isAlgebraic Z (separableClosure Z F) F
  rw [Field.finSepDegree_eq_finrank_of_isSeparable Z (separableClosure Z F),
    IsPurelyInseparable.finSepDegree_eq_one (separableClosure Z F) F, mul_one] at h
  exact h

end SeparableDegreeFinrank

end PadicSections.G.Mv




