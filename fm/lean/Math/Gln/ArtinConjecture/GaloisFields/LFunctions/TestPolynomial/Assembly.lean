import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.TestPolynomial
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_s12
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses ArtinGalois.AutomorphicHeckeAnalysis

theorem eq3_iff {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
    {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)
    {m : ℕ} (π : Fin m → Form k) (M : ℝ) (Ω : ConfigurationMeasure k) :
    InductionStepIdentity T Tw n gc π M Ω ↔ ∀ x, Lhs T Tw n gc π M Ω x = Rhs T Tw n gc π x := Iff.rfl

theorem fr_and {R : ℕ} {P Q : ∀ (k : Fld) [NumberField k] [IsCMField k] (k' L K : Fld) [NumberField K] [NumberField L]
    (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (Tw : Tower2 k) (n : ℕ), GeometricSideData Tw n →
    (η C O M₀ : ℝ) → Prop}
    (hP : Fr R P) (hQ : Fr R Q) : Fr R fun k _ _ k' L K _ _ hS T gc Tw n G η C O M₀ =>
      P k k' L K hS T gc Tw n G η C O M₀ ∧ Q k k' L K hS T gc Tw n G η C O M₀ := by
  intro k _ _ k' L K _ _ hS T gc hb η hη C
  obtain ⟨n₁, h₁⟩ := hP k k' L K hS T gc hb η hη C
  obtain ⟨n₂, h₂⟩ := hQ k k' L K hS T gc hb η hη C
  refine ⟨max n₁ n₂, fun n hn O => ?_⟩
  obtain ⟨M₁, h₁⟩ := h₁ n (le_of_max_le_left hn) O
  obtain ⟨M₂, h₂⟩ := h₂ n (le_of_max_le_right hn) O
  refine ⟨max M₁ M₂, fun M₀ hM => ?_⟩
  obtain ⟨g₁, h₁⟩ := h₁ M₀ (le_of_max_le_left hM)
  obtain ⟨g₂, h₂⟩ := h₂ M₀ (le_of_max_le_right hM)
  exact ⟨max g₁ g₂, fun Tw hN hg he G hs hL =>
    ⟨h₁ Tw hN (le_of_max_le_left hg) he G hs hL, h₂ Tw hN (le_of_max_le_right hg) he G hs hL⟩⟩

theorem fr_big (R m : ℕ) : Fr R fun k _ _ _ _ _ _ _ _ T gc Tw n G η C O M₀ => m ≤ n := by
  intro k _ _ k' L K _ _ hS T gc hb η hη C
  exact ⟨m, fun n hn O => ⟨0, fun M₀ _ => ⟨0, fun Tw _ _ _ G _ _ => hn⟩⟩⟩

theorem sum_three (n r : ℕ) (h : r + 1 ≤ n) (F : ℕ → ℂ) : ∑ r' ∈ Finset.Icc 1 n, F r' =
    ∑ r' ∈ Finset.Icc 1 r, F r' + F (r + 1) + ∑ r' ∈ Finset.Ioc (r + 1) n, F r' := by
  have e1 : Finset.Icc 1 n = Finset.Ioc 0 n := by ext; simp; omega
  have e2 : Finset.Icc 1 r = Finset.Ioc 0 r := by ext; simp; omega
  rw [e1, e2, ← Finset.sum_Ioc_consecutive F (Nat.zero_le (r + 1)) h, Finset.sum_Ioc_succ_top (Nat.zero_le r)]

theorem assemble (h0 : TestPolynomialLengthBound) (h5 : TestPolynomialHighRankTerms) (h1 : TestPolynomialSpectralLimit) (h2 : TestPolynomialRankZeroTerm) (h3 : TestPolynomialLowRankTerms) (h4 : TestPolynomialMainTerm) : ArtinGalois.BaseChangeLemmaOfInputs.TestPolynomialEstimate := by
  unfold ArtinGalois.BaseChangeLemmaOfInputs.TestPolynomialEstimate InductionStepIdentityOfRank
  intro A R r hr p8
  have H := fr_and (fr_and (fr_and (h0 A R r hr p8) (h1 A R r hr p8)) (fr_and (h2 A R r hr p8) (h3 A R r hr p8)))
    (fr_and (fr_and (h4 A R r hr p8) (h5 A R r hr p8)) (fr_big R (r + 1)))
  unfold E3
  intro k _ _ k' L K _ _ hS T gc hb η hη C
  obtain ⟨n₀, H⟩ := H k k' L K hS T gc hb η hη C
  refine ⟨n₀, fun n hn O => ?_⟩
  obtain ⟨M₁, H⟩ := H n hn O
  refine ⟨M₁, fun M₀ hM => ?_⟩
  obtain ⟨g₀, H⟩ := H M₀ hM
  refine ⟨g₀, fun Tw hN hg he G hs hL => ?_⟩
  obtain ⟨⟨⟨e0, e1⟩, e2, e3⟩, ⟨e4, e5⟩, norms_le_uniformBound⟩ := H Tw hN hg he G hs hL
  intro M Ω hM1 hM2 hL74 c
  refine (eq3_iff T Tw n gc c.2.1 M Ω).2 fun x => ?_
  have hne : (GrowingLevelFilter Tw).NeBot := by
    refine Filter.comap_neBot fun t ht => ?_
    obtain ⟨a, ha⟩ := Filter.mem_atTop_sets.1 ht
    obtain ⟨i, hi⟩ := he a
    exact ⟨i, ha _ hi⟩
  have hs1 := hs.1
  have key : ∀ i : (W0 T Tw n gc).Fam, (∑ τ : (W0 T Tw n gc).Mem i, G.m i τ *
      testPolynomial T Tw n gc i c.2.1 x (Ytr T Tw n gc r i) ((W0 T Tw n gc).ev i τ).2) =
      ((∫ g, testPolynomial T Tw n gc i c.2.1 x (Ytr T Tw n gc r i) g ∂(W0 T Tw n gc).μK) +
        ∑ r' ∈ Finset.Icc 1 r, G.E i r' (testPolynomial T Tw n gc i c.2.1 x (Ytr T Tw n gc r i))) +
        G.E i (r + 1) (testPolynomial T Tw n gc i c.2.1 x (Ytr T Tw n gc r i)) +
        ∑ r' ∈ Finset.Ioc (r + 1) n, G.E i r' (testPolynomial T Tw n gc i c.2.1 x (Ytr T Tw n gc r i)) := by
    intro i
    rw [hs1 i _ _ (e0 M Ω hM1 hM2 hL74 c x i), sum_three n r norms_le_uniformBound]
    ring
  have lim := (((e2 M Ω hM1 hM2 hL74 c x).add (e3 M Ω hM1 hM2 hL74 c x)).add (e4 M Ω hM1 hM2 hL74 c x)).add
    (e5 M Ω hM1 hM2 hL74 c x)
  simp only [zero_add, add_zero] at lim
  have lim2 := e1 M Ω hM1 hM2 hL74 c x
  exact (tendsto_nhds_unique' hne lim2 (lim.congr fun i => (key i).symm)).symm

end ArtinGaloisProofs.a12_s12
