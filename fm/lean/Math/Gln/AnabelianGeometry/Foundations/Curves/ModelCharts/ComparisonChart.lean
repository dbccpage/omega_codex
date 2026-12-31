import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReadingComparison.Statement
import Gln.AnabelianGeometry.Foundations.Curves.ChartReadings.Existence
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CorrespondenceLevels.Part01
import Gln.AnabelianGeometry.Foundations.Curves.ModelCharts.FinitePointsReduction
import Gln.AnabelianGeometry.Foundations.Curves.ModelCharts.LiftUniqueness
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
def ComparisonLevelNamedChart : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (k : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F) (a : κ) (ε : ℤˣ) (M : GaussModel b F) (k₁ : FinitePadicSubfield l)
    (r : ℕ) (E : Fin r → Type) [∀ ι, Field (E ι)] [∀ ι, Algebra Ω (E ι)] (p q : ∀ ι, F →ₐ[Ω] E ι) (cc : Fin r → ℤ) (a' : Pic Ω F →+ Pic Ω F) (i : Fin M.n) (v : PtL a (M.Fb i)) (c₀ : b.O)
    (c : Pt a) (M' : GaussModel b F) (x y : F) (xc yc : κ) (u : Fin r → ∀ i₀, PtL a (M.Fb i₀)) (x' y' : Fin r → Fin M.n → F) (m : ℕ) (p₀ : Fin r → Fin M.n → Pt (b.j c₀)) (δ : ℝ) (T₀ : Set M.SpecialFibrePlace),
  Ac b.j k τ → IsSupersingularParameter l ε a → k.1 ≤ k₁.1 → M.ActsWithinComponentClasses k₁ τ → b.r c₀ = a → (∀ ι, IsFunField Ω (E ι)) → (∀ (D : HDiv Ω F) (D' : ∀ ι, HDiv Ω (E ι)) (D'' : Fin r → HDiv Ω F), (∀ ι, ZarhinThetaJacobians.IsDivisorPullback₂ (p ι) D (D' ι) ∧ ZarhinThetaJacobians.IsDivisorPushforward (q ι) (D' ι) (D'' ι)) → a' (QuotientAddGroup.mk D) = QuotientAddGroup.mk (∑ ι, cc ι • D'' ι)) →
  δ < 1 → T₀.Finite → M.LiftsAffineCoordinates a i (v + ct a c) x y → M.ValuationRangeLe M' ∧ (∀ ι (U : ValuationSubring (E ι)), LiesOverGaussPoint₂ b (p ι M.t) U → U.comap (q ι).toRingHom ∈ Set.range M'.V) ∧ (∀ i', x ∈ M'.V i' ∧ y ∈ M'.V i') ∧ (∃ pc : Pt a, HasAffineCoordinates₂ pc xc yc) ∧ (∀ i', M'.V i' ≠ M.V i → M'.red i' x = algebraMap κ (M'.Fb i') xc ∧ M'.red i' y = algebraMap κ (M'.Fb i') yc) → (∀ ι i₀, M.LiftsAffineCoordinates a i₀ (u ι i₀) (x' ι i₀) (y' ι i₀)) → (∀ i₀ W, (⟨i₀, W⟩ : M.SpecialFibrePlace) ∉ T₀ → ∀ Q, M.PlaceReducesTo₂ Q ⟨i₀, W⟩ → ∀ ι D', ZarhinThetaJacobians.IsDivisorPullback₂ (p ι) (Finsupp.single Q 1) D' → ∃ pt : HPlace Ω (E ι) → Pt (b.j c₀), (∀ Q' ∈ D'.support, IsNearValues b Q' (q ι x) (q ι y) δ (pt Q')) ∧ IsNearValues b Q (x' ι i₀) (y' ι i₀) δ (l ^ m • (D'.sum fun Q' n => n • pt Q') + p₀ ι i₀)) →
  ∃ T : Set M.SpecialFibrePlace, T.Finite ∧ ∀ t h, (∀ w ∈ T, M.red w.1 t ∈ w.2.1) → (∀ w, (∀ Q, GaussModel.PlaceReducesTo₂ {M with t := t, ff := h} Q w ↔ M.PlaceReducesTo₂ Q w) ∧ (GaussModel.Gd {M with t := t, ff := h} w ↔ M.Gd w)) →
    ∃ k₀ : FinitePadicSubfield l, k₁.1 ≤ k₀.1 ∧ ∀ (k' : FinitePadicSubfield l) (ρ : ℝ) (f : ℕ) (R : Type) [NormedCommRing R] (P : HeightTwoPeriodRing k' ρ f R) (E' : El P b a ε), k₀.1 ≤ k'.1 → E'.la.1 = b.j c₀ →
      ∀ (rr : ℕ) (S : Sv P rr) (X : ModelInDiscsAtInfinity {M with t := t, ff := h} τ S.C), ∃ (t' : F) (h' : IsFunField Ω F ∧ Transcendental Ω t' ∧ Function.Injective M'.V ∧ ∀ U, LiesOverGaussPoint₂ b t' U ↔ ∃ i, M'.V i = U) (e : Fin M.n → Fin M'.n) (i' : Fin M'.n)
        (v' : PtL a (M'.Fb i')) (u' : Fin r → ∀ i₀, PtL a (M'.Fb (e i₀))) (pc : Pt a),
        (∀ w : M'.SpecialFibrePlace, ¬ M'.Gd w → M'.red w.1 t' ∈ w.2.1) ∧ (∀ w, (∀ Q, GaussModel.PlaceReducesTo₂ {M' with t := t', ff := h'} Q w ↔ M'.PlaceReducesTo₂ Q w) ∧ (GaussModel.Gd {M' with t := t', ff := h'} w ↔ M'.Gd w)) ∧
        ∀ (k'' : FinitePadicSubfield l) (ρ'' : ℝ) (f'' : ℕ) (R'' : Type) [NormedCommRing R''] (P'' : HeightTwoPeriodRing k'' ρ'' f'' R'') (E'' : El P'' b a ε) (rr' : ℕ) (S'' : Sv P'' rr')
          (X' : ModelInDiscsAtInfinity {M' with t := t', ff := h'} τ S''.C), E''.la.1 = b.j c₀ →
          ∃ Dsc : Set (Fin (rr' + 1)),
            (∀ s, ∃ s', M.V (X.w s).1 = GaussModel.V {M' with t := t', ff := h'} (X'.w s').1 ∧ ∀ Q, GaussModel.PlaceReducesTo₂ {M with t := t, ff := h} Q (X.w s) ↔ GaussModel.PlaceReducesTo₂ {M' with t := t', ff := h'} Q (X'.w s')) ∧
            (∀ j, ∃ j' ∈ Dsc, (X'.w j').1 = e (X.w j).1 ∧ ∀ z, ‖b.j z‖ < 1 → ∃ z', ‖b.j z'‖ < 1 ∧ X.Q j z = X'.Q j' z') ∧
            IsComparisonLevel M p q i c₀ x y xc yc pc x' y' T₀ {M' with t := t', ff := h'} E'' X' e i' Dsc ∧ (∀ ι i₀, GaussModel.LiftsAffineCoordinates {M' with t := t', ff := h'} a (e i₀) (u' ι i₀) (x' ι i₀) (y' ι i₀)) ∧
            GaussModel.LiftsAffineCoordinates {M' with t := t', ff := h'} a i' (v' + ct a c) x y

theorem primePowerMultiple_level (hD1 : D1) (hC1 : C1) (hG3 : G3) (hP4 : P4) {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
    {b : ConstantFieldWithResidueMap l Ω κ} {k : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} {a : κ} {ε : ℤˣ} (M' : GaussModel b F) (k₁ : FinitePadicSubfield l) (t' : F)
    (h' : IsFunField Ω F ∧ Transcendental Ω t' ∧ Function.Injective M'.V ∧ ∀ U, LiesOverGaussPoint₂ b t' U ↔ ∃ i, M'.V i = U) (c₀ : b.O)
    (hA : Ac b.j k τ) (hS : IsSupersingularParameter l ε a) (hc₀ : b.r c₀ = a) (hT : b.j c₀ ^ l ^ 2 = b.j c₀) (hk : k.1 ≤ k₁.1) (hl2 : l ≠ 2)
    (hbad : ∀ w : M'.SpecialFibrePlace, ¬ M'.Gd w → M'.red w.1 t' ∈ w.2.1)
    (hsame : ∀ w, (∀ Q, GaussModel.PlaceReducesTo₂ {M' with t := t', ff := h'} Q w ↔ M'.PlaceReducesTo₂ Q w) ∧ (GaussModel.Gd {M' with t := t', ff := h'} w ↔ M'.Gd w)) :
    ∃ (k'' : FinitePadicSubfield l) (ρ'' : ℝ) (f'' : ℕ) (R'' : Type) (_ : NormedCommRing R'') (P'' : HeightTwoPeriodRing k'' ρ'' f'' R'') (E'' : El P'' b a ε) (rr : ℕ)
      (S'' : Sv P'' rr), Nonempty (ModelInDiscsAtInfinity {M' with t := t', ff := h'} τ S''.C) ∧ E''.la.1 = b.j c₀ := by
  obtain ⟨k₀, -, H⟩ := chartHasReading_of hD1 hC1 l Ω κ F b k τ M' k₁ t' h' hA hk hbad hsame
  obtain ⟨kG, HG⟩ := hG3 l Ω κ b a ε hl2 hS
  have := k₀.2
  have := kG.2
  let k'' : FinitePadicSubfield l := ⟨k₀.1 ⊔ kG.1, inferInstance⟩
  obtain ⟨ϖ, f, hUf⟩ := exists_Uf_even_power k''
  obtain ⟨R, iR, ⟨P⟩⟩ := hP4 l f k'' ϖ hUf
  obtain ⟨rr, S, hX⟩ := H k'' _ f R P le_sup_left
  obtain ⟨E''⟩ := (HG k'' _ f R P).1 le_sup_right
  obtain ⟨c, hc1, hc2, h3⟩ := exists_integral_lift_la_pow_eq_self E''
  refine ⟨k'', _, f, R, iR, P, E'', rr, S, hX, ?_⟩
  rw [← hc1]
  exact frobeniusSqFixedLiftUnique_holds l Ω κ b c c₀ (hc2.trans hc₀.symm) (by rw [hc1]; exact h3) hT
theorem comparisonLevelExists_of_namedChart (hD1 : D1) (hC1 : C1) (hG3 : G3) (hP4 : P4) (hW : ComparisonLevelNamedChart) : ComparisonLevelExists := by
  intro l _ Ω κ F _ _ _ _ b k τ a ε M k₁ r E _ _ p q cc a' i v c₀ c M' x y xc yc u x' y' m p₀ δ T₀ hA hS hk hs hc₀ hff hrel hδ hT₀ hL hMod hL' hR
  obtain ⟨T, hT, H⟩ := hW l Ω κ F b k τ a ε M k₁ r E p q cc a' i v c₀ c M' x y xc yc u x' y' m p₀ δ T₀ hA hS hk hs hc₀ hff hrel hδ hT₀ hL hMod hL' hR
  refine ⟨T, hT, fun t h hav hsame => ?_⟩
  obtain ⟨k₀, hk₀, H2⟩ := H t h hav hsame
  refine ⟨k₀, hk₀, fun k' ρ f R _ P E' hk' hla rr S X => ?_⟩
  obtain ⟨t', h', e, i', v', u', pc, hbad, hsame', H3⟩ := H2 k' ρ f R P E' hk' hla rr S X
  have hTe : b.j c₀ ^ l ^ 2 = b.j c₀ := by
    obtain ⟨c', hc1, -, h3⟩ := exists_integral_lift_la_pow_eq_self E'
    rw [← hla]
    exact h3
  obtain ⟨k'', ρ'', f'', R'', iR, P'', E'', rr', S'', ⟨X'⟩, hla''⟩ :=
    primePowerMultiple_level hD1 hC1 hG3 hP4 M' k₁ t' h' c₀ hA hS hc₀ hTe hk E'.ok.1 hbad hsame'
  obtain ⟨Dsc, h1, h2, h3, h4, h5⟩ := H3 k'' ρ'' f'' R'' P'' E'' rr' S'' X' hla''
  exact ⟨_, k'', ρ'', f'', R'', iR, P'', E'', rr', S'', X', e, i', v', u', pc, Dsc, h1, h2, h3, h4, h5⟩
end PadicSections.G.LocalCurveModels
