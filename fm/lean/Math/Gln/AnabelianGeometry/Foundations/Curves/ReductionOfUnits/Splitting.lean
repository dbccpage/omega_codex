import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfUnits.FromSinglePole

noncomputable section

namespace PadicSections
namespace G
namespace K

open PadicSections.K

open B V

theorem valuation_zpow_le_one_of_isUnif {K L : Type} [Field K] [Field L] [Algebra K L] (V : HPlace K L)
    {t : L} (ht : IsUnif V t) {k : ℤ} (hk : 0 ≤ k) : V.1.valuation t ^ k ≤ 1 := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  rw [zpow_natCast]
  exact pow_le_one' ht.1.le m

theorem unitSplitting_holds : RUnitCut_SplitG := by
  intro E _ O F _ _ Fb _ _ hC G V₀ f hfA hf1
  have : IsAlgClosed E := hC.1
  obtain ⟨-, hunif, hdiv, -, -, hdeg, -⟩ := CBaseT_base E F G.fun_F
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [map_zero] at hf1
    exact zero_ne_one hf1
  obtain ⟨Df, hDf⟩ := hdiv f hf0
  let M : HDiv E F := Df.mapRange (fun z => min z 0) (by simp)
  let D : HDiv E F := Finsupp.single V₀ (G.genus - HDiv.deg M) + M
  have hdegD : HDiv.deg D = G.genus := by
    have h1 : HDiv.deg D =
        HDiv.deg (Finsupp.single V₀ (G.genus - HDiv.deg M) : HDiv E F) + HDiv.deg M :=
      map_add (degHom E F) _ _
    have h2 : HDiv.deg (Finsupp.single V₀ (G.genus - HDiv.deg M) : HDiv E F) =
        G.genus - HDiv.deg M := by
      unfold HDiv.deg
      rw [Finsupp.sum_single_index (by simp), hdeg V₀]
      simp
    rw [h1, h2]
    ring
  obtain ⟨hfin, hle⟩ := G.genus_F.1 D
  have hne : LSp D ≠ ⊥ := by
    intro hb
    have h0 : Module.finrank E (LSp D) = 0 := Submodule.finrank_eq_zero.2 hb
    rw [h0, hdegD] at hle
    omega
  obtain ⟨g0, hg0L, hg00⟩ : ∃ x ∈ {x : F | InL D x}, x ≠ 0 := by
    by_contra hcon
    exact hne (Submodule.span_eq_bot.2 fun x hx => by_contra fun h => hcon ⟨x, hx, h⟩)
  have hDV : ∀ V : HPlace E F, V ≠ V₀ → D V = min (Df V) 0 := by
    intro V hV
    simp [D, M, hV]
  have hreg : ∀ V : HPlace E F, V ≠ V₀ → g0 ∈ V.1 ∧ f * g0 ∈ V.1 := by
    intro V hV
    obtain ⟨t, ht⟩ := hunif V
    have hb : V.1.valuation g0 ≤ V.1.valuation t ^ (-(min (Df V) 0)) := by
      have := hg0L V t ht
      rwa [hDV V hV] at this
    refine ⟨(V.1.valuation_le_one_iff g0).1
      (hb.trans (valuation_zpow_le_one_of_isUnif V ht (by omega))), ?_⟩
    apply (V.1.valuation_le_one_iff _).1
    rw [map_mul, hDf V t ht]
    calc V.1.valuation t ^ Df V * V.1.valuation g0
        ≤ V.1.valuation t ^ Df V * V.1.valuation t ^ (-(min (Df V) 0)) := by gcongr
      _ = V.1.valuation t ^ (Df V + -(min (Df V) 0)) := (zpow_add₀ (Voc_unif_ne_zero V ht) _ _).symm
      _ ≤ 1 := valuation_zpow_le_one_of_isUnif V ht (by omega)
  obtain ⟨c, hc⟩ := G.val_surj g0
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero, Valuation.zero_iff] at hc
    exact hg00 hc
  have hcv : G.A.valuation (algebraMap E F c) ≠ 0 := by
    rw [Ne, Valuation.zero_iff]
    exact (map_ne_zero _).2 hc0
  have hf21 : G.A.valuation (g0 * algebraMap E F c⁻¹) = 1 := by
    rw [map_mul, map_inv₀ (algebraMap E F), map_inv₀ G.A.valuation, hc, mul_inv_cancel₀ hcv]
  refine ⟨g0 * algebraMap E F c⁻¹, (G.A.valuation_le_one_iff _).1 hf21.le, hf21,
    fun V hV => V.1.mul_mem _ _ (hreg V hV).1 (V.2.1 c⁻¹), fun V hV => ?_⟩
  rw [← mul_assoc]
  exact V.1.mul_mem _ _ (hreg V hV).2 (V.2.1 c⁻¹)

end K
end G
end PadicSections
