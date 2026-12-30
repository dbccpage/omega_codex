import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ResidueAction.Statements
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.Specialization.FromGaussRing

noncomputable section

namespace PadicSections
namespace V

open B K.InertiaActionGluing

section
variable {L FL F E : Type} [Field L] [Field FL] [Field F] [Field E] [Algebra L FL]
  [Algebra (AlgebraicClosure L) F] [Algebra FL F] [Algebra F E] {p : ℕ}

def TowResU_Stab (U : ValuationSubring (TowerField₂ L F E p)) : Prop :=
  ∀ (φ : TowGrp L F E p) (a : TowerField₂ L F E p), φ a ∈ U ↔ a ∈ U

def TowerGroupFaithfulOnResidues (U : ValuationSubring (TowerField₂ L F E p)) : Prop :=
  ∀ φ : TowGrp L F E p, (∀ m ∈ U, U.valuation (φ m - m) < 1) → φ = 1

variable (FL) in
def TowResU_Triv {q : ℕ} [Fact q.Prime] (j : AlgebraicClosure L →+* PadicAlgCl q)
    (U : ValuationSubring (TowerField₂ L F E p)) : Prop :=
  ∀ (V : B.HPlace L FL) (W : ValuationSubring (TowerField₂ L F E p))
    (s : B.AbsGaloisGroup L →* (TowerField₂ L F E p ≃+* TowerField₂ L F E p)),
    V.deg = 1 → TowOver p V W → TowIsSec (FL := FL) p s W →
    ∀ g ∈ PlaceDecompositionGroup₃ j, ActsAsResiduePower 1 j g → (∀ a, s g a ∈ U ↔ a ∈ U) ∧ ActsTriviallyOnResidueField U (s g)

end

def TowerValuationRingExists : Prop :=
  ∀ (L FL F E : Type) [Field L] [NumberField L] [Field FL] [Field F] [Field E] [Algebra L FL]
    [Algebra (AlgebraicClosure L) F] [Algebra FL F] [Algebra F E], TowHyp L FL F E →
    ∀ p : ℕ, p.Prime → p ≠ 2 →
    ∀ (q : ℕ) (_ : Fact q.Prime) (j : AlgebraicClosure L →+* PadicAlgCl q), q ≠ p →
      TowRes_Good L FL j →
    ∃ U : ValuationSubring (TowerField₂ L F E p), TowResU_Stab U ∧ TowerGroupFaithfulOnResidues U ∧
      TowResU_Triv FL j U

theorem TowResU_unr (h : TowerValuationRingExists) : TowerInertiaActsTrivially := by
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

end V
end PadicSections
