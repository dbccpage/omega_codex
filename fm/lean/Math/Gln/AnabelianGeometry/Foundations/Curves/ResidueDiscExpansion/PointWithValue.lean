import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscExpansion.Statements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G
namespace K



open PadicSections.B PadicSections.V

theorem red_sub_algebraMap_eq_of_valuation_lt_one {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F]
    {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (G : GoodRed E O F Fb) {t : F} (htA : t ∈ G.A) {ta : E} (hta : ta ∈ O)
    (hv : O.valuation ta < 1) (huA : t - algebraMap E F ta ∈ G.A) :
    G.red (t - algebraMap E F ta) = G.red t := by
  have hcA : algebraMap E F ta ∈ G.A := (G.int_iff ta).2 hta
  rw [Defs_red_mem G huA, Defs_red_mem G htA]
  have he : (⟨t - algebraMap E F ta, huA⟩ : G.A) = ⟨t, htA⟩ - ⟨algebraMap E F ta, hcA⟩ := rfl
  rw [he, map_sub, G.res_const ta hta]
  have hm : (⟨ta, hta⟩ : O) ∈ IsLocalRing.maximalIdeal O :=
    (ValuationSubring.valuation_lt_one_iff O _).2 hv
  rw [(IsLocalRing.residue_eq_zero_iff _).2 hm, map_zero, sub_zero]

theorem discPointsBijMaximalIdeal_of_unitReductionVanishing (hZ : DiscUnitReductionVanishing) : DiscPointsBijMaximalIdeal := by
  intro E _ O F _ _ Fb _ _ G W t hH ta hta hv
  obtain ⟨hE, hND, h, -, ht, htu⟩ := hH
  have : IsAlgClosed E := hE.1
  have hdeg : ∀ V : HPlace E F, V.deg = 1 := (CBaseT_base E F G.fun_F).2.2.2.2.2.1
  have htA : t ∈ G.A := ht.1
  have hcA : algebraMap E F ta ∈ G.A := (G.int_iff ta).2 hta
  have huA : t - algebraMap E F ta ∈ G.A := G.A.sub_mem htA hcA
  have hr := red_sub_algebraMap_eq_of_valuation_lt_one G htA hta hv huA
  have hred0 : G.red t ≠ 0 := fun h0 => by
    have := Voc_unif_ne_zero W htu
    rw [h0, map_zero] at this
    exact this rfl
  have huv : G.A.valuation (t - algebraMap E F ta) = 1 := by
    have hne : G.red (t - algebraMap E F ta) ≠ 0 := hr ▸ hred0
    rw [Defs_red_mem G huA] at hne
    have h1 : G.A.valuation (t - algebraMap E F ta) ≤ 1 := (G.A.valuation_le_one_iff _).2 huA
    rcases h1.lt_or_eq with h1 | h1
    · exact absurd ((G.res_eq_zero ⟨_, huA⟩).2 h1) hne
    · exact h1
  have hreg : ∀ V : HPlace E F, G.RedAt V W → t - algebraMap E F ta ∈ V.1 := fun V hV =>
    V.1.sub_mem (ht.2.2 V hV) (V.2.1 ta)
  obtain ⟨-, -, hz⟩ := hZ E O F Fb hE G hND h W _ huA huv hreg
  obtain ⟨V0, hV0W, hV0u, hyp320⟩ := hz (hr ▸ htu)
  exact ⟨⟨V0, hdeg V0, hV0W, hV0u.1⟩, fun V V' _ _ hV hV' h1 h2 =>
    (hyp320 V hV h1).trans (hyp320 V' hV' h2).symm⟩

end K
end G
end PadicSections
