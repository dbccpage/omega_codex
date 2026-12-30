import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicStatements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.GoodReduction.DefectlessStatements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.FunctionFields.ReductionPrincipalDivisors

noncomputable section

namespace PadicSections
namespace G
namespace K

open PadicSections.K

open B V

def RUnitCut_SingleG : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1G E O → ∀ (G : GoodRed E O F Fb) (_ : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique)
    (V₀ : HPlace E F) (f : F) (D : HDiv E F), f ∈ G.A → G.A.valuation f = 1 →
    (∀ V : HPlace E F, V ≠ V₀ → f ∈ V.1) → IsDivOf E F f D →
    IsDivOf (IsLocalRing.ResidueField O) Fb (G.red f) (G.redDiv2 h D)

def RUnitCut_SplitG : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1G E O → ∀ (G : GoodRed E O F Fb) (V₀ : HPlace E F) (f : F), f ∈ G.A →
    G.A.valuation f = 1 →
    ∃ f₂ : F, f₂ ∈ G.A ∧ G.A.valuation f₂ = 1 ∧ (∀ V : HPlace E F, V ≠ V₀ → f₂ ∈ V.1) ∧
      ∀ V : HPlace E F, V ≠ V₀ → f * f₂ ∈ V.1

theorem reductionOfUnits_of_singlePole_of_splitting (hS : RUnitCut_SingleG) (hP : RUnitCut_SplitG) : Api_RedUnit5G.{0} := by
  intro E _ O F _ _ Fb _ _ hC _ G hN h f D hfA hf1 hfD _
  have : IsAlgClosed E := hC.1
  obtain ⟨-, -, hdiv, -, hinf, -, -⟩ := CBaseT_base E F G.fun_F
  obtain ⟨V₀⟩ : Nonempty (HPlace E F) := @Infinite.nonempty _ hinf
  obtain ⟨f₂, hf₂A, hf₂1, hf₂r, hff₂⟩ := hP E O F Fb hC G V₀ f hfA hf1
  have hf₂0 : f₂ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hf₂1
    exact zero_ne_one hf₂1
  obtain ⟨D₂, hD₂⟩ := hdiv f₂ hf₂0
  have hprodA : f * f₂ ∈ G.A := G.A.mul_mem _ _ hfA hf₂A
  have hprod1 : G.A.valuation (f * f₂) = 1 := by rw [map_mul, hf1, hf₂1, one_mul]
  have hprodD : IsDivOf E F (f * f₂) (D + D₂) := fun V t ht => by
    rw [map_mul, hfD V t ht, hD₂ V t ht, Finsupp.add_apply, zpow_add₀ (Voc_unif_ne_zero V ht)]
  have h1 := hS E O F Fb hC G hN h V₀ (f * f₂) (D + D₂) hprodA hprod1 hff₂ hprodD
  have h2 := hS E O F Fb hC G hN h V₀ f₂ D₂ hf₂A hf₂1 hf₂r hD₂
  have hred : G.red (f * f₂) = G.red f * G.red f₂ := by
    rw [Defs_red_mem G hprodA, Defs_red_mem G hfA, Defs_red_mem G hf₂A, ← map_mul]
    rfl
  intro W t ht
  have e1 := h1 W t ht
  have e2 := h2 W t ht
  rw [hred, map_mul, map_add, Finsupp.add_apply, zpow_add₀ (Voc_unif_ne_zero W ht), e2] at e1
  exact mul_right_cancel₀ (zpow_ne_zero _ (Voc_unif_ne_zero W ht)) e1

theorem reductionKeepsPrincipal_of_reductionOfUnits (hU : Api_RedUnit5G.{0}) : ReductionKeepsPrincipal.{0} := by
  intro E _ O F _ _ Fb _ _ hC hP G hN h hA D hD
  obtain ⟨f, hf0, hfD⟩ := hD
  obtain ⟨c, hc⟩ := G.val_surj f
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero, Valuation.zero_iff] at hc
    exact hf0 hc
  have hcv : G.A.valuation (algebraMap E F c) ≠ 0 := by
    rw [Ne, Valuation.zero_iff]
    exact (map_ne_zero _).2 hc0
  obtain ⟨u, hu_def⟩ : ∃ u : F, u = f / algebraMap E F c := ⟨_, rfl⟩
  have hu1 : G.A.valuation u = 1 := by
    rw [hu_def, map_div₀, hc, div_self hcv]
  have huA : u ∈ G.A := (G.A.valuation_le_one_iff u).1 hu1.le
  have huD : IsDivOf E F u D := hu_def ▸ isDivOf_div_const hfD hc0
  have hred := hU E O F Fb hC hP G hN h u D huA hu1 huD (fun V _ => hA V)
  refine ⟨G.red u, ?_, hred⟩
  rw [Defs_red_mem G huA]
  intro h0
  have hlt : G.A.valuation u < 1 := (G.res_eq_zero ⟨u, huA⟩).1 h0
  rw [hu1] at hlt
  exact lt_irrefl _ hlt

theorem reductionOfUnits_and_principal_of_singlePole (hS : RUnitCut_SingleG) (hP : RUnitCut_SplitG) :
    Api_RedUnit5G.{0} ∧ ReductionKeepsPrincipal.{0} :=
  ⟨reductionOfUnits_of_singlePole_of_splitting hS hP, reductionKeepsPrincipal_of_reductionOfUnits (reductionOfUnits_of_singlePole_of_splitting hS hP)⟩

end K
end G
end PadicSections
