import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.FamilyCount
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_s4
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

def SpectralDensitySuccRank (R r : ℕ) : Prop := Fr R fun k _ _ _ _ _ _ _ _ T gc Tw n G η C O M₀ =>
  ∀ M (Ω : ConfigurationMeasure k), M₀ < M → M < 2 * M₀ → EpsilonIntegralIdentity T gc G R (r + 1) η C O M Ω → ContinuationPolynomialGrowth T Tw n gc (r + 1) M (2 * M₀) Ω
def SpectralPropertySuccRank (R r : ℕ) : Prop := Fr R fun k _ _ _ _ _ _ _ _ T gc Tw n G η C O M₀ => ThirdConditionOfRank T gc G R (r + 1)
def WeightBoundSuccRank (R r : ℕ) : Prop := ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ C₂ C'₀ : ℝ, ∃ (C' : ℝ) (n₀ : ℕ), ∀ n ≥ n₀,
  ∃ g₀ : ℕ, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 → g₀ ≤ Tw.Gap → (∀ e₀, ∃ i : Fam Tw, e₀ ≤ i.1) →
    (∀ r' ∈ Finset.Icc 1 r, ConductorMomentBound T gc Tw n R r' C₂ C'₀) → ∀ r' ∈ Finset.Icc 1 (r + 1), ConductorMomentBound T gc Tw n R r' C₂ C'
def PbP (R r : ℕ) : Prop := Ana → r < R → P8 R r → E3 R (r + 1) → C3 R (r + 1) → AsaiGrowthBoundOfRank (r + 1) → SpectralDensitySuccRank R r
def WeightSizeSuccRank (R r : ℕ) : Prop := Ana → r < R → P8 R r → AsaiGrowthBoundOfRank (r + 1) → WeightBoundSuccRank R r
def PcP (R r : ℕ) : Prop := Ana → r < R → P8 R r → E3 R (r + 1) → C3 R (r + 1) → AsaiGrowthBoundOfRank (r + 1) →
  SpectralDensitySuccRank R r → WeightBoundSuccRank R r → SpectralPropertySuccRank R r

theorem assemble (hb : ∀ R r, PbP R r) (hB : ∀ R r, WeightSizeSuccRank R r) (hc : ∀ R r, PcP R r) : ArtinGalois.BaseChangeLemmaOfInputs.FamilyCountFourthClaim := by
  unfold ArtinGalois.BaseChangeLemmaOfInputs.FamilyCountFourthClaim
  intro A R r hr p e c a
  have pb := hb R r A hr p e c a
  have pB := hB R r A hr p a
  have pc := hc R r A hr p e c a pb pB
  intro k _ _ k' L K _ _ hS T gc hk
  refine ⟨a k k' L K hS T gc hk, ?_⟩
  intro η hη C C₂
  obtain ⟨C'₀, na, ha⟩ := (p k k' L K hS T gc hk).2 η hη C C₂
  obtain ⟨C', nb, hb'⟩ := pB k k' L K hS T gc hk C₂ C'₀
  obtain ⟨nc, hc'⟩ := pb k k' L K hS T gc hk η hη C
  obtain ⟨nd, hd⟩ := pc k k' L K hS T gc hk η hη C
  refine ⟨C', max (max na nb) (max nc nd), ?_⟩
  intro n hn O
  have hna : n ≥ na := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnb : n ≥ nb := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnc : n ≥ nc := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnd : n ≥ nd := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  obtain ⟨Ma, hMa⟩ := ha n hna O
  obtain ⟨gb, hgb⟩ := hb' n hnb
  obtain ⟨Mc, hMc⟩ := hc' n hnc O
  obtain ⟨Md, hMd⟩ := hd n hnd O
  refine ⟨max Ma (max Mc Md), ?_⟩
  intro M₀ hM₀
  obtain ⟨ga, hga⟩ := hMa M₀ (le_trans (le_max_left _ _) hM₀)
  obtain ⟨gc', hgc⟩ := hMc M₀ (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM₀)
  obtain ⟨gd, hgd⟩ := hMd M₀ (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM₀)
  refine ⟨max (max ga gb) (max gc' gd), ?_⟩
  intro Tw hN hg hfam G hsp hL
  have hga' : ga ≤ Tw.Gap := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hg
  have hgb' : gb ≤ Tw.Gap := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hg
  have hgc' : gc' ≤ Tw.Gap := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hg
  have hgd' : gd ≤ Tw.Gap := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hg
  have low := hga Tw hN hga' hfam G hsp hL
  have hB2 := hgb Tw hN hgb' hfam (fun r' hr' => (low r' hr').2.1)
  intro r' hr'
  rcases Finset.mem_Icc.1 hr' with ⟨h1, h2⟩
  rcases Nat.lt_or_ge r' (r + 1) with h3 | h3
  · have hr'' : r' ∈ Finset.Icc 1 r := Finset.mem_Icc.2 ⟨h1, by omega⟩
    exact ⟨(low r' hr'').1, hB2 r' hr', (low r' hr'').2.2⟩
  · have he : r' = r + 1 := by omega
    subst he
    exact ⟨hgd Tw hN hgd' hfam G hsp hL, hB2 (r + 1) hr', hgc Tw hN hgc' hfam G hsp hL⟩

end ArtinGaloisProofs.a12_s4
