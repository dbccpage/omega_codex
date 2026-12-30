import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ResidueAction.Unramified
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.AlmostAllPlacesStatement

noncomputable section

namespace PadicSections
namespace V

open B K.InertiaActionGluing

def IsClosureValuationRingOfEmbedding {L : Type} [Field L] {q : ℕ} [Fact q.Prime]
    (j : AlgebraicClosure L →+* PadicAlgCl q) (O : ValuationSubring (AlgebraicClosure L)) :
    Prop :=
  ∀ a : AlgebraicClosure L, a ∈ O ↔ ‖j a‖ ≤ 1

def HasGeometricGoodReductionAt (L FL F : Type) [Field L] [Field FL] [Field F] [Algebra FL F]
    [Algebra (AlgebraicClosure L) F] {q : ℕ} [Fact q.Prime]
    (j : AlgebraicClosure L →+* PadicAlgCl q) : Prop :=
  ∃ O : ValuationSubring (AlgebraicClosure L), IsClosureValuationRingOfEmbedding j O ∧
    ∃ (Fb : Type) (_ : Field Fb) (_ : Algebra (IsLocalRing.ResidueField O) Fb)
      (G : GoodRed (AlgebraicClosure L) O F Fb), (∃ x : FL, G.NoDefectBy (algebraMap FL F x)) ∧
      IntermediateField.adjoin (IsLocalRing.ResidueField O)
          (G.red '' (Set.range (algebraMap FL F) ∩ (G.A : Set F))) = ⊤ ∧
      ∀ B : ValuationSubring F, (∀ c, algebraMap (AlgebraicClosure L) F c ∈ B ↔ c ∈ O) →
        (∀ f : FL, algebraMap FL F f ∈ B ↔ algebraMap FL F f ∈ G.A) → B = G.A

def GeometricGoodReductionAlmostAll : Prop :=
  ∀ (L FL F E : Type) [Field L] [NumberField L] [Field FL] [Field F] [Field E] [Algebra L FL]
    [Algebra (AlgebraicClosure L) F] [Algebra FL F] [Algebra F E], TowHyp L FL F E →
    (∃ V : B.HPlace L FL, V.deg = 1) →
    ∃ T : Finset ℕ, ∀ (q : ℕ) (_ : Fact q.Prime) (j : AlgebraicClosure L →+* PadicAlgCl q),
      q ∉ T → HasGeometricGoodReductionAt L FL F j

def GeometricTowerValuationRingExists : Prop :=
  ∀ (L FL F E : Type) [Field L] [NumberField L] [Field FL] [Field F] [Field E] [Algebra L FL]
    [Algebra (AlgebraicClosure L) F] [Algebra FL F] [Algebra F E], TowHyp L FL F E →
    ∀ p : ℕ, p.Prime → p ≠ 2 →
    ∀ (q : ℕ) (_ : Fact q.Prime) (j : AlgebraicClosure L →+* PadicAlgCl q), q ≠ p →
      HasGeometricGoodReductionAt L FL F j →
    ∃ U : ValuationSubring (TowerField₂ L F E p), TowResU_Stab U ∧ TowerGroupFaithfulOnResidues U ∧
      TowResU_Triv FL j U

def GeometricTowerUnramified : Prop :=
  ∀ (L FL F E : Type) [Field L] [NumberField L] [Field FL] [Field F] [Field E] [Algebra L FL]
    [Algebra (AlgebraicClosure L) F] [Algebra FL F] [Algebra F E], TowHyp L FL F E →
    ∀ p : ℕ, p.Prime → p ≠ 2 →
    ∀ (q : ℕ) (_ : Fact q.Prime) (j : AlgebraicClosure L →+* PadicAlgCl q), q ≠ p →
      HasGeometricGoodReductionAt L FL F j →
    ∀ V₀ W₀ s₀ pt W s α c, TowSt_Pts L FL F E p V₀ W₀ s₀ pt W s α c → TowResG_Unr α c j

def GeometricTowerResidueContact : Prop :=
  ∀ (L FL F E : Type) [Field L] [NumberField L] [Field FL] [Field F] [Field E] [Algebra L FL]
    [Algebra (AlgebraicClosure L) F] [Algebra FL F] [Algebra F E], TowHyp L FL F E →
    ∀ p : ℕ, p.Prime → p ≠ 2 →
    ∀ (q : ℕ) (_ : Fact q.Prime) (j : AlgebraicClosure L →+* PadicAlgCl q), q ≠ p →
      HasGeometricGoodReductionAt L FL F j →
    ∀ V₀ W₀ s₀ pt W s α c, TowSt_Pts L FL F E p V₀ W₀ s₀ pt W s α c → TowResG_Con α c pt j

theorem geometricTowerUnramified_of_valuationRing (h : GeometricTowerValuationRingExists) : GeometricTowerUnramified := by
  intro L FL F E _ _ _ _ _ _ _ _ _ hH p hp hp2 q hq j hqp hG V₀ W₀ s₀ pt W s α c hP g hg hpw
  obtain ⟨U, hS, hF, hT⟩ := h L FL F E hH p hp hp2 q hq j hqp hG
  obtain ⟨h1, h2, h3, h4, hα, hc⟩ := hP
  obtain ⟨hs0U, hs0⟩ := hT V₀ W₀ s₀ h1 h2 h3 g hg hpw
  have hsymm : ∀ m ∈ U, (s₀ g).symm m ∈ U ∧ U.valuation (m - (s₀ g).symm m) < 1 := by
    intro m hm
    have hr : (s₀ g).symm m ∈ U := (hs0U _).1 (by rw [RingEquiv.apply_symm_apply]; exact hm)
    refine ⟨hr, ?_⟩
    have := hs0 _ hr
    rwa [RingEquiv.apply_symm_apply] at this
  refine ⟨MulEquiv.ext fun φ => ?_, fun i => ?_⟩
  · have key : α g φ * φ⁻¹ = 1 := by
      apply hF
      intro m hm
      have hn : φ⁻¹ m ∈ U := (hS φ _).1 (by
        show φ (φ.symm m) ∈ U
        rw [AlgEquiv.apply_symm_apply]; exact hm)
      obtain ⟨hr, hsm⟩ := hsymm _ hn
      set r := (s₀ g).symm (φ⁻¹ m)
      have e1 : (α g φ * φ⁻¹) m = s₀ g (φ r) := by
        rw [AlgEquiv.mul_apply, hα]
      have hφr : φ r ∈ U := (hS φ r).2 hr
      have e2 : φ r - m = φ.toRingEquiv (r - φ⁻¹ m) := by
        rw [map_sub]
        show φ r - m = φ r - φ (φ.symm m)
        rw [AlgEquiv.apply_symm_apply]
      have hsm' : U.valuation (r - φ⁻¹ m) < 1 := by
        rw [Valuation.map_sub_swap]; exact hsm
      have h5 : U.valuation (φ r - m) < 1 := by
        rw [e2, small_map U φ.toRingEquiv (hS φ)]
        exact hsm'
      rw [e1]
      exact small_sub (hs0 _ hφr) h5
    rw [MulAut.one_apply]
    exact mul_inv_eq_one.mp key
  · obtain ⟨hi1, hi2, hi3⟩ := h4 i
    obtain ⟨-, hsi⟩ := hT (pt i) (W i) (s i) hi1 hi2 hi3 g hg hpw
    apply hF
    intro m hm
    obtain ⟨hr, hsm⟩ := hsymm m hm
    rw [hc i g m]
    have hsm' : U.valuation ((s₀ g).symm m - m) < 1 := by
      rw [Valuation.map_sub_swap]; exact hsm
    exact small_sub (hsi _ hr) hsm'


theorem towerResidueActionAlmostAll_of_geometric (hA : GeometricGoodReductionAlmostAll) (hU : GeometricTowerUnramified) (hC : GeometricTowerResidueContact) :
    TowerResidueActionAlmostAll := by
  intro L FL F E _ _ _ _ _ _ _ _ _ hH p hp hp2
  by_cases h1 : ∃ V : B.HPlace L FL, V.deg = 1
  · obtain ⟨T, hT⟩ := hA L FL F E hH h1
    refine ⟨insert p T, Finset.mem_insert_self _ _, fun S hS V₀ W₀ s₀ pt W s α c h => ?_⟩
    apply TowResG_res
    intro q hq j hqS
    have hqp : q ≠ p := by
      rintro rfl
      exact hqS (hS (Finset.mem_insert_self _ _))
    have hqT : q ∉ T := fun h' => hqS (hS (Finset.mem_insert_of_mem h'))
    have hG := hT q hq j hqT
    exact ⟨hU L FL F E hH p hp hp2 q hq j hqp hG V₀ W₀ s₀ pt W s α c h,
      hC L FL F E hH p hp hp2 q hq j hqp hG V₀ W₀ s₀ pt W s α c h⟩
  · exact ⟨{p}, Finset.mem_singleton_self _, fun S _ V₀ W₀ s₀ pt W s α c h =>
      (h1 ⟨V₀, h.1⟩).elim⟩

end V
end PadicSections
