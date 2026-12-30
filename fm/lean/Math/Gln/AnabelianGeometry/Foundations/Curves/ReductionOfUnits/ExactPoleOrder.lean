import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicStatements
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfUnits.FromSinglePole
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfUnits.SinglePoleStatements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.LevelVectors.LargeDegreeDimension

noncomputable section

namespace PadicSections
namespace G
namespace K

open PadicSections.K

open B V

theorem exists_red_notMem_riemannRochSpace_pred (hD : RCore0_DimRed.{0}) (hR : RiemannRochAlgClosed.{0})
    (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (hC : ClosedRk1G E O) (G : GoodRed E O F Fb) (hN : G.NoDefect)
    (V : HPlace E F) (hV : V.deg = 1) (W : HPlace (IsLocalRing.ResidueField O) Fb)
    (hW : W.deg = 1) (m : ℕ) (hm : 2 * G.genus ≤ (m : ℤ)) :
    ∃ χ : F, InL (Finsupp.single V (m : ℤ)) χ ∧ χ ∈ G.A ∧
      G.red χ ∉ LSp (Finsupp.single W ((m : ℤ) - 1)) := by
  have : IsAlgClosed E := hC.1
  have : IsAlgClosed (IsLocalRing.ResidueField O) := hC.2.2.2.1
  obtain ⟨hFin, hlow⟩ := G.genus_F.1 (Finsupp.single V (m : ℤ))
  rw [CPMove_deg_single, hV] at hlow
  obtain ⟨hBoundedConductorFiniteness, -⟩ := G.isGenus_reduction.1 (Finsupp.single W ((m : ℤ) - 1))
  have hup := finrank_LSp_of_large_degree CBaseT_base hR G.isFunField_reduction G.isGenus_reduction
    (Finsupp.single W ((m : ℤ) - 1)) (by rw [CPMove_deg_single, hW]; push_cast; omega)
  rw [CPMove_deg_single, hW] at hup
  have hdim := hD E O F Fb hC.1 G hN (LSp (Finsupp.single V (m : ℤ))) hFin
  by_contra hne
  push_neg at hne
  have hle : ReductionSpan G (LSp (Finsupp.single V (m : ℤ))) ≤
      LSp (Finsupp.single W ((m : ℤ) - 1)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨f, ⟨hf, hfA⟩, rfl⟩
    exact hne f ((CPMove_mem _ _).1 hf) hfA
  have hmono := Submodule.finrank_mono hle
  rw [hdim] at hmono
  push_cast at hlow hup
  omega

theorem exactPoleOrderExists_of_singlePoleBound (hD : RCore0_DimRed.{0}) (hR : RiemannRochAlgClosed.{0}) (hP : SinglePoleReductionBound) :
    RUnitS_ExistG := by
  classical
  intro E _ O F _ _ Fb _ _ hC G hN h V hV m hm
  have : IsAlgClosed E := hC.1
  have : IsAlgClosed (IsLocalRing.ResidueField O) := hC.2.2.2.1
  obtain ⟨W, hWd⟩ : ∃ W, W = G.redPt2 h V hV := ⟨_, rfl⟩
  have hW : W.deg = 1 := hWd ▸ (h V hV).1.choose_spec.2
  obtain ⟨χ, hχL, hχA, hχn⟩ := exists_red_notMem_riemannRochSpace_pred hD hR E O F Fb hC G hN V hV W hW m hm
  obtain ⟨-, hunif, -, -, -, -, -⟩ := CBaseT_base E F G.fun_F
  obtain ⟨-, -, hdivb, -, -, -, -⟩ := CBaseT_base (IsLocalRing.ResidueField O) Fb G.isFunField_reduction
  have hreg : ∀ V' : HPlace E F, V' ≠ V → χ ∈ V'.1 := by
    intro V' hV'
    obtain ⟨t, ht⟩ := hunif V'
    have hv := hχL V' t ht
    rw [Finsupp.single_apply, if_neg (Ne.symm hV'), neg_zero, zpow_zero] at hv
    exact (V'.1.valuation_le_one_iff χ).1 hv
  have hpole := hP E O F Fb hC G hN h V hV χ m hχA hreg hχL
  rw [← hWd] at hpole ⊢
  refine ⟨χ, hχA, hreg, hχL, ?_⟩
  have h0 : G.red χ ≠ 0 := fun h0 => hχn (h0 ▸ Submodule.zero_mem _)
  obtain ⟨D', hD'⟩ := hdivb _ h0
  have hnot : ¬ InL (Finsupp.single W ((m : ℤ) - 1)) (G.red χ) :=
    fun hi => hχn ((CPMove_mem _ _).2 hi)
  unfold InL at hnot
  push_neg at hnot
  obtain ⟨V', t', ht', hlt⟩ := hnot
  by_cases hVW : V' = W
  · rw [hVW] at ht' hlt
    have e1 := hpole W t' ht'
    rw [hD' W t' ht', Finsupp.single_eq_same, valuation_uniformizer_zpow_le_iff W ht'] at e1
    rw [hD' W t' ht', Finsupp.single_eq_same] at hlt
    have e2 : ¬ (-((m : ℤ) - 1) ≤ D' W) := fun hle =>
      (not_le.2 hlt) ((valuation_uniformizer_zpow_le_iff W ht' _ _).2 hle)
    have hDW : D' W = -(m : ℤ) := by omega
    intro t ht
    rw [hD' W t ht, hDW]
  · exfalso
    have e1 := hpole V' t' ht'
    rw [Finsupp.single_apply, if_neg (Ne.symm hVW)] at e1 hlt
    exact (not_le.2 hlt) e1

end K
end G
end PadicSections
