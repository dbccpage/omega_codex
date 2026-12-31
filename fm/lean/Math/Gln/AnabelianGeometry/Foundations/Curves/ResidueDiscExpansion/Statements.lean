import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicStatements

noncomputable section

namespace PadicSections
namespace G
namespace K



open PadicSections.B PadicSections.V

def DiscUnitReductionVanishing : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1G E O → ∀ (G : GoodRed E O F Fb), G.NoDefect → G.DegreeOnePlaceReductionUnique →
    ∀ (W : HPlace (IsLocalRing.ResidueField O) Fb) (u : F), u ∈ G.A → G.A.valuation u = 1 →
    (∀ V : HPlace E F, G.RedAt V W → u ∈ V.1) →
    G.red u ∈ W.1 ∧ ((∃ V : HPlace E F, G.RedAt V W ∧ V.1.valuation u < 1) →
      W.1.valuation (G.red u) < 1) ∧
    (IsUnif W (G.red u) → ∃ V : HPlace E F, G.RedAt V W ∧ IsUnif V u ∧
      ∀ V' : HPlace E F, G.RedAt V' W → V'.1.valuation u < 1 → V' = V)

def ConstantsMemDiscRing : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (G : GoodRed E O F Fb) (W : HPlace (IsLocalRing.ResidueField O) Fb) (c : O),
    algebraMap E F (c : E) ∈ G.discRing2 W

def DiscRingDivisionByParameter : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1G E O → ∀ (G : GoodRed E O F Fb), G.NoDefect → G.DegreeOnePlaceReductionUnique →
    ∀ (W : HPlace (IsLocalRing.ResidueField O) Fb), W.deg = 1 → ∀ t : F, t ∈ G.discRing2 W →
    IsUnif W (G.red t) → ∀ V0 : HPlace E F, G.RedAt V0 W → IsUnif V0 t →
    (∀ V' : HPlace E F, G.RedAt V' W → V'.1.valuation t < 1 → V' = V0) →
    ∀ f : F, f ∈ G.discRing2 W → ∃ c : O, V0.1.valuation (f - algebraMap E F (c : E)) < 1 ∧
      (f - algebraMap E F (c : E)) / t ∈ G.discRing2 W

def UniformizerExpansionIntegral : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (V : HPlace E F) (R : Subring F) (t : F) (ht : t ∈ R) (hc : ∀ c : O, algebraMap E F (c : E) ∈ R),
    (∀ f ∈ R, f ∈ V.1) → IsUnif V t →
    (∀ f ∈ R, ∃ c : O, V.1.valuation (f - algebraMap E F (c : E)) < 1 ∧
      (f - algebraMap E F (c : E)) / t ∈ R) →
    ∃ io : R →+* PowerSeries O, io ⟨t, ht⟩ = PowerSeries.X ∧
      (∀ c : O, io ⟨algebraMap E F (c : E), hc c⟩ = PowerSeries.C c) ∧
      ∀ (f : R) (n : ℕ), ∃ g : R, (f : F) = (∑ i ∈ Finset.range n,
        algebraMap E F ((PowerSeries.coeff i (io f) : O) : E) * t ^ i) + t ^ n * g

def IsDiscTaylorExpansion {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F]
    {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (G : GoodRed E O F Fb) (W : HPlace (IsLocalRing.ResidueField O) Fb) (t : F)
    (io : G.discRing2 W →+* PowerSeries O) : Prop :=
  (∃ ht : t ∈ G.discRing2 W, io ⟨t, ht⟩ = PowerSeries.X) ∧
  (∀ (c : O) (hc : algebraMap E F (c : E) ∈ G.discRing2 W),
      io ⟨algebraMap E F (c : E), hc⟩ = PowerSeries.C c) ∧
  ∀ (f : G.discRing2 W) (n : ℕ), ∃ g : G.discRing2 W, (f : F) = (∑ i ∈ Finset.range n,
        algebraMap E F ((PowerSeries.coeff i (io f) : O) : E) * t ^ i) + t ^ n * g

def ResidueDiscExpansionHypotheses {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F]
    {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (G : GoodRed E O F Fb) (W : HPlace (IsLocalRing.ResidueField O) Fb) (t : F) : Prop :=
  ClosedRk1G E O ∧ G.NoDefect ∧ G.DegreeOnePlaceReductionUnique ∧ W.deg = 1 ∧ t ∈ G.discRing2 W ∧ IsUnif W (G.red t)

def DiscExpansionIsometry : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (G : GoodRed E O F Fb) (W : HPlace (IsLocalRing.ResidueField O) Fb) (t : F)
    (io : G.discRing2 W →+* PowerSeries O), ResidueDiscExpansionHypotheses G W t → IsDiscTaylorExpansion G W t io →
    ∀ (f : G.discRing2 W) (c : O), c ≠ 0 →
      ((∃ b ∈ G.A, (f : F) = algebraMap E F (c : E) * b) ↔ ∃ q : PowerSeries O, io f = c • q)

def DiscExpansionReduction : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (G : GoodRed E O F Fb) (W : HPlace (IsLocalRing.ResidueField O) Fb) (t : F)
    (io : G.discRing2 W →+* PowerSeries O), ResidueDiscExpansionHypotheses G W t → IsDiscTaylorExpansion G W t io →
    ∀ f : G.discRing2 W, PadicSections.O.IsSer W (G.red t) (G.red f)
      (fun i => IsLocalRing.residue O (PowerSeries.coeff i (io f)))

def DiscExpansionValues : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (G : GoodRed E O F Fb) (W : HPlace (IsLocalRing.ResidueField O) Fb) (t : F)
    (io : G.discRing2 W →+* PowerSeries O), ResidueDiscExpansionHypotheses G W t → IsDiscTaylorExpansion G W t io →
    ∀ V : HPlace E F, V.deg = 1 → G.RedAt V W → ∀ ta : E,
    V.1.valuation (t - algebraMap E F ta) < 1 → ta ∈ O ∧ O.valuation ta < 1 ∧
      ∀ (f : G.discRing2 W) (c : E), V.1.valuation ((f : F) - algebraMap E F c) < 1 →
        ∀ n : ℕ, O.valuation (c - ∑ i ∈ Finset.range n,
          ((PowerSeries.coeff i (io f) : O) : E) * ta ^ i) ≤ O.valuation ta ^ n

def DiscPointsBijMaximalIdeal : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (G : GoodRed E O F Fb) (W : HPlace (IsLocalRing.ResidueField O) Fb) (t : F),
    ResidueDiscExpansionHypotheses G W t →
    ∀ ta : E, ta ∈ O → O.valuation ta < 1 →
    (∃ V : HPlace E F, V.deg = 1 ∧ G.RedAt V W ∧ V.1.valuation (t - algebraMap E F ta) < 1) ∧
    ∀ V V' : HPlace E F, V.deg = 1 → V'.deg = 1 → G.RedAt V W → G.RedAt V' W →
      V.1.valuation (t - algebraMap E F ta) < 1 → V'.1.valuation (t - algebraMap E F ta) < 1 →
        V = V'

theorem residueDiscExpansion_of_clauses (hRP : Api_RedPlace5G.{0}) (hZ : DiscUnitReductionVanishing) (hK : ConstantsMemDiscRing)
    (hQ : DiscRingDivisionByParameter) (hX : UniformizerExpansionIntegral) (h2 : DiscExpansionIsometry) (h3 : DiscExpansionReduction)
    (h4 : DiscExpansionValues) (h5 : DiscPointsBijMaximalIdeal) : Api_Disc5G.{0} := by
  intro E _ O F _ _ Fb _ _ hE hP G hND W hW t ht htu
  have h : G.DegreeOnePlaceReductionUnique := hRP E O F Fb hE hP G hND
  have htA : t ∈ G.A := ht.1
  have hred0 : G.red t ≠ 0 := fun h0 => by
    have := Voc_unif_ne_zero W htu
    rw [h0, map_zero] at this
    exact this rfl
  have htv : G.A.valuation t = 1 := by
    rw [PadicSections.V.Defs_red_mem G htA] at hred0
    have h1 : G.A.valuation t ≤ 1 := (G.A.valuation_le_one_iff _).2 htA
    rcases h1.lt_or_eq with h1 | h1
    · exact absurd ((G.res_eq_zero ⟨t, htA⟩).2 h1) hred0
    · exact h1
  obtain ⟨-, -, hz⟩ := hZ E O F Fb hE G hND h W t htA htv ht.2.2
  obtain ⟨V0, hV0W, hV0t, hV0u⟩ := hz htu
  have hQ' := hQ E O F Fb hE G hND h W hW t ht htu V0 hV0W hV0t hV0u
  obtain ⟨io, hio1, hio2, hio3⟩ := hX E O F V0 (G.discRing2 W) t ht (hK E O F Fb G W)
    (fun f hf => hf.2.2 V0 hV0W) hV0t hQ'
  have hg : IsDiscTaylorExpansion G W t io := ⟨⟨ht, hio1⟩, fun c hc => hio2 c, hio3⟩
  have hH : ResidueDiscExpansionHypotheses G W t := ⟨hE, hND, h, hW, ht, htu⟩
  exact ⟨io, ⟨⟨ht, hio1⟩, h2 E O F Fb G W t io hH hg, h3 E O F Fb G W t io hH hg,
    h4 E O F Fb G W t io hH hg, h5 E O F Fb G W t hH⟩, fun c hc => hio2 c⟩

end K
end G
end PadicSections
