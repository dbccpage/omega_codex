import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ResidueDisc.UniformizerOrderOne
import Gln.AnabelianGeometry.Foundations.Curves.RigidGeometry.ResidueDiscs.ReductionLift

noncomputable section

namespace PadicSections
namespace K

open PadicSections.B

variable {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F]
  {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

theorem goodRed_red_sub₄ (G : V.GoodRed E O F Fb) {a b : F} (ha : a ∈ G.A) (hb : b ∈ G.A) :
    G.red (a - b) = G.red a - G.red b := by
  rw [V.Defs_red_mem G ha, V.Defs_red_mem G hb, V.Defs_red_mem G (G.A.sub_mem ha hb), ← map_sub]
  rfl

theorem goodRed_red_const_eq_zero (G : V.GoodRed E O F Fb) {c : E} (hc : c ∈ O) (hlt : O.valuation c < 1) :
    G.red (algebraMap E F c) = 0 := by
  rw [V.Defs_red_mem G ((G.int_iff c).2 hc), G.res_const c hc]
  have : IsLocalRing.residue O ⟨c, hc⟩ = 0 :=
    (IsLocalRing.residue_eq_zero_iff _).2 ((ValuationSubring.valuation_lt_one_iff O _).2 hlt)
  rw [this, map_zero]

theorem goodRed_valuation_eq_one_of_red_ne_zero₂ (G : V.GoodRed E O F Fb) {u : F} (hu : u ∈ G.A) (h0 : G.red u ≠ 0) :
    G.A.valuation u = 1 := by
  refine le_antisymm ((G.A.valuation_le_one_iff _).2 hu) ?_
  by_contra hlt
  push Not at hlt
  apply h0
  rw [V.Defs_red_mem G hu]
  exact (G.res_eq_zero ⟨u, hu⟩).2 hlt

theorem exists_isUnif_sub_const_on_residueDisc (hZ : ResidueDiscUnitZeros) (hR : V.ClosedRk1 E O) (G : V.GoodRed E O F Fb)
    (hND : G.NoDefect) (hRP : G.DegreeOnePlaceReductionUnique) (hall : ∀ V : HPlace E F, V.deg = 1)
    (W : HPlace (IsLocalRing.ResidueField O) Fb) (t : F) (ex : G.discRing2 W →+* PowerSeries O)
    (hex : G.IsDiscExp2 W t ex) (htu : IsUnif W (G.red t)) (P : HPlace E F) (hP : G.RedAt P W)
    (τ : E) (hτ : P.1.valuation (t - algebraMap E F τ) < 1) :
    τ ∈ O ∧ O.valuation τ < 1 ∧ t - algebraMap E F τ ∈ G.A ∧
      G.A.valuation (t - algebraMap E F τ) = 1 ∧ G.red (t - algebraMap E F τ) = G.red t ∧
      IsUnif P (t - algebraMap E F τ) ∧
      ∀ V : HPlace E F, G.RedAt V W → V ≠ P → V.1.valuation (t - algebraMap E F τ) = 1 := by
  obtain ⟨⟨htD, -⟩, -, -, h4, -⟩ := hex
  obtain ⟨hτO, hτlt, -⟩ := h4 P (hall P) hP τ hτ
  have htA : t ∈ G.A := htD.1
  have hcA : algebraMap E F τ ∈ G.A := (G.int_iff τ).2 hτO
  have huA : t - algebraMap E F τ ∈ G.A := G.A.sub_mem htA hcA
  have hred : G.red (t - algebraMap E F τ) = G.red t := by
    rw [goodRed_red_sub₄ G htA hcA, goodRed_red_const_eq_zero G hτO hτlt, sub_zero]
  have ht0 : G.red t ≠ 0 := by
    intro h; apply Voc_unif_ne_zero W htu; rw [h, map_zero]
  have hv1 : G.A.valuation (t - algebraMap E F τ) = 1 := goodRed_valuation_eq_one_of_red_ne_zero₂ G huA (hred ▸ ht0)
  have hreg : ∀ V : HPlace E F, G.RedAt V W → t - algebraMap E F τ ∈ V.1 := fun V hV =>
    V.1.sub_mem (htD.2.2 V hV) (V.2.1 τ)
  obtain ⟨-, -, hU⟩ := hZ E O F Fb hR G hND hRP W _ huA hv1 hreg
  obtain ⟨V', hV'W, hunif, huniq⟩ := hU (hred ▸ htu)
  have hPV : P = V' := huniq P hP hτ
  subst hPV
  refine ⟨hτO, hτlt, huA, hv1, hred, hunif, fun V hV hne => ?_⟩
  refine le_antisymm ((V.1.valuation_le_one_iff _).2 (hreg V hV)) ?_
  by_contra hlt
  push Not at hlt
  exact hne (huniq V hV hlt)

end K
end PadicSections
