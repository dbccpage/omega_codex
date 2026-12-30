import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.FamilyCount
import Gln.ArtinConjecture.GaloisFields.Statements.RelativeTraceFormula.WeylIntegration
import Gln.ArtinConjecture.GaloisFields.Statements.RelativeTraceFormula.FunctionalEquationWeights
import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.SystemExistence
import Gln.ArtinConjecture.GaloisFields.Assembly.PrimeRankTowers.SatakeShape
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TraceWeightEstimate
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW ArtinGalois.Pair ArtinGalois.InducedDatumApproximation

def MassLow {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
    {hS : Setting k k' L K} {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} (D : WeightMassData T Tw) : Prop :=
  ∀ ε > (0 : ℝ), ∃ c : ℝ, 0 < c ∧ ∀ i (t : Mem Tw i),
    c * Tw.T i.1 ^ (-((Tw.N * (Tw.N - 1) : ℕ) / 4 : ℝ) - ε) ≤ D.mass i t

def WeightEstimateFirstStep : Prop := ArtinGalois.BaseChangeLemmaOfInputs.WeylSU → ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic → ArtinGalois.PW.MemShape → ArtinGalois.PW.PlAx → ArtinGalois.PW.CompactGroupMomentBounds → ArtinGalois.PW.A4true →
  ArtinGalois.AutomorphicAnalyticInputs.Tree →
  ∀ (k : Fld) [NumberField k] [IsCMField k] (hS : Setting k k k k) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k k k hS), BaseField k →
  ∀ (Δ : Dat k) (ϑ β : ℝ) (A : ℕ), 0 < β → 8 * β ≤ ϑ → Bd ϑ Δ → (Summable fun p => ‖term Δ Δ (-(8 * β : ℝ)) p‖) → 1 ≤ A →
  ∀ A₀ : ℕ, ∃ A' : ℕ, A₀ ≤ A' ∧ 1 ≤ A' ∧ ∃ Cm : ℝ, ∀ C₁ C : ℝ, 1 ≤ C₁ → Cm ≤ C → 1 ≤ C → ∃ N₀ : ℕ, ∀ n : ℕ,
    N₀ ≤ 2 * n + 1 → ∃ g₀ : ℕ, ∀ (Tw : Tower2 k) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (D : WeightMassData T Tw), Tw.N = 2 * n + 1 →
      g₀ ≤ Tw.Gap → gc.C₀ = T.d * Module.finrank ℚ k → gc.d = T.d →
      (worldOfWeightMass T Tw n gc D).A5 ⟨A', C₁, C⟩ →
      ∃ (K : ℝ) (e₀ : ℕ), ∀ i : Fam Tw, e₀ ≤ i.1 → ∀ u : ℂ, u.re = -β →
        ∑ᶠ τ : Mem Tw i, D.mass i τ * ‖hp Tw.toTower Δ 0 (Tw.X i.1 ^ ((A : ℝ) / 2)) τ.1 u‖ ^ 2 ≤ K

def PowerSumAntiConcentration : Prop := ArtinGalois.BaseChangeLemmaOfInputs.WeylSU → ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic → ArtinGalois.PW.MemShape → ArtinGalois.PW.PlAx → ArtinGalois.PW.CompactGroupMomentBounds → ArtinGalois.PW.A4true →
  ArtinGalois.AutomorphicAnalyticInputs.Tree →
  ∀ (k : Fld) [NumberField k] [IsCMField k] (hS : Setting k k k k) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k k k hS), BaseField k →
  ∃ A₀ : ℕ, ∀ A' : ℕ, A₀ ≤ A' → 1 ≤ A' → ∃ Cm : ℝ, ∀ C₁ C : ℝ, 1 ≤ C₁ → Cm ≤ C → 1 ≤ C → ∃ N₀ : ℕ, ∀ n : ℕ,
    N₀ ≤ 2 * n + 1 → ∃ g₀ : ℕ, ∀ (Tw : Tower2 k) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (D : WeightMassData T Tw), Tw.N = 2 * n + 1 →
      g₀ ≤ Tw.Gap → gc.C₀ = T.d * Module.finrank ℚ k → gc.d = T.d →
      (worldOfWeightMass T Tw n gc D).A5 ⟨A', C₁, C⟩ →
      ∀ (s : Finset (PS Tw.toTower)) (b : PS Tw.toTower → ℂ) (M η : ℝ), (∀ p ∈ s, 0 < p.2 ∧ RamanujanSelberg.q p.1.1 ^ p.2 = M) →
      (∃ p ∈ s, b p ≠ 0) → 0 < η → ∃ c' : ℝ, 0 < c' ∧ ∃ e₀ : ℕ, ∀ i : Fam Tw, e₀ ≤ i.1 → ∀ z : ℂ,
        ∑ᶠ (τ : Mem Tw i) (_ : ‖∑ p ∈ s, b p * ps (τ.1 p.1) p.2 - z‖ ≤ c'), D.mass i τ ≤ η

def Cover : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ∀ (k : Fld) [NumberField k] [IsCMField k] (Tw : Tower2 k) (e : ℕ),
  ∀ t ∈ Tw.Floor e, SameFam Tw e t t
end ArtinGaloisProofs.TraceWeightEstimate


namespace ArtinGaloisProofs.TraceWeightEstimate
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW ArtinGalois.Pair ArtinGalois.InducedDatumApproximation ArtinGalois.AW ArtinGalois.AW.Places

def AxT : Prop := ArtinGalois.PW.MemShape → ArtinGalois.PW.PlAx → ArtinGalois.PW.CompactGroupMomentBounds → ArtinGalois.PW.A4true →
  ∀ (k : Fld) [NumberField k] [IsCMField k] (hS : Setting k k k k) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k k k hS), BaseField k →
  ∃ A₀ : ℕ, ∀ A : ℕ, A₀ ≤ A → ∃ Cm : ℝ, ∀ C₁ C : ℝ, 1 ≤ C₁ → Cm ≤ C → ∃ N₀ : ℕ,
    ∀ (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (D : WeightMassData T Tw), Tw.N = 2 * n + 1 → N₀ ≤ Tw.N →
      gc.C₀ = T.d * Module.finrank ℚ k → (worldOfWeightMass T Tw n gc D).A5 ⟨A, C₁, C⟩ → (worldOfWeightMass T Tw n gc D).Ax ⟨A, C₁, C⟩

def KuznetsovMeanEstimate : Prop := ∀ (c : Consts) (θ : ℝ), 0 < θ → ∃ N₀ : ℕ, ∀ (B : Base) (W : TowerWithFamilies B), N₀ ≤ W.N → W.Ax c →
  W.EventuallyWithUniformConstant fun i K => ∀ l : ℝ, 1 ≤ l → l ≤ W.X i ^ c.A → ∀ f ∈ W.LenK i l,
    ‖W.E i (fun z => f z.2) - ∫ g, f g ∂W.μK‖ ≤ K * l ^ θ * W.integralLpNorm 2 f

def TrMean : Prop := ArtinGalois.BaseChangeLemmaOfInputs.WeylSU → ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic → ∀ (n : ℕ) (sp : Prop) (m : ℕ), 1 ≤ m → 2 * m ≤ n →
  ∀ μ : MeasureTheory.Measure (grp n sp), MeasureTheory.IsProbabilityMeasure μ → μ.IsMulLeftInvariant →
    ∫ g, (g.val.val ^ m).trace ∂μ = if sp then 0 else (if Odd m then 1 else 0)

def E0W : Prop := ArtinGalois.BaseChangeLemmaOfInputs.WeylSU → ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic → ∀ (c : Consts) (B : Base) (W : TowerWithFamilies B), W.Ax c →
  ∀ (i : W.Fam) (a : B.P → ℂ), (Function.support a).Finite → (∀ p ∈ Function.support a, pl p ∉ W.S ∧ 2 * deg p ≤ W.n) →
    ∫ g, ‖∑ᶠ p, a p * W.x i p g‖ ^ 2 ∂W.μK ≤ (W.n * (W.N + 1) ^ 2 : ℝ) * ∑ᶠ p, ‖a p‖ ^ 2

def TraceAnticoncentration : Prop := ArtinGalois.BaseChangeLemmaOfInputs.WeylSU → ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic → ∀ c : Consts, ∃ N₀ : ℕ, ∀ (B : Base) (W : TowerWithFamilies B),
  N₀ ≤ W.N → W.Ax c → ∀ (s : Finset B.P) (b : B.P → ℂ), (∀ p ∈ s, pl p ∉ W.S) → (∀ p ∈ s, ∀ p' ∈ s, nm p = nm p') →
  (∃ p ∈ s, b p ≠ 0) → ∀ η : ℝ, 0 < η → ∃ c' : ℝ, 0 < c' ∧ W.EventuallyWithUniformConstant fun i _ => ∀ z : ℂ,
    ∑ τ, (if ‖∑ p ∈ s, b p * W.tracePowerAtPrime i p (W.ev i τ).2 - z‖ ≤ c' then W.mass i τ else 0) ≤ η
def PrimeSumMeanSquareBound : Prop := ArtinGalois.BaseChangeLemmaOfInputs.WeylSU → ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic → ∀ (c : Consts) (θ : ℝ), 0 < θ → ∃ N₀ : ℕ, ∀ (B : Base) (W : TowerWithFamilies B),
  N₀ ≤ W.N → W.Ax c → W.EventuallyWithUniformConstant fun i K => ∀ a : B.P → ℂ, (Function.support a).Finite →
    (∀ p ∈ Function.support a, pl p ∉ W.S ∧ 2 * (nm p : ℝ) ≤ W.X i ^ ((c.A : ℝ) / 2)) →
    ∑ τ, W.mass i τ * ‖∑ᶠ p, a p * W.x i p (W.ev i τ).2‖ ^ 2 ≤ K * ∑ᶠ p, ‖a p‖ ^ 2 * (nm p : ℝ) ^ θ
end ArtinGaloisProofs.TraceWeightEstimate

namespace ArtinGaloisProofs.TraceWeightEstimate
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW ArtinGalois.Pair ArtinGalois.InducedDatumApproximation

theorem T_pos {k : Fld} [NumberField k] [IsCMField k] (Tw : Tower2 k) (e : ℕ) : 0 < Tw.T e := by
  unfold ArtinGalois.FieldTowers.Tower.T
  refine Finset.prod_pos fun w _ => pow_pos ?_ e
  unfold RamanujanSelberg.q
  exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot))

theorem sum_dite {k : Fld} [NumberField k] [IsCMField k] {Tw : Tower2 k} (i : Fam Tw) (f : Mem Tw i → ℝ)
    (𝒢 : Finset Tw.Dat) :
    ∑ t ∈ 𝒢, (if h : t ∈ i.2.1 ∧ i.2.1.Finite then f ⟨t, h⟩ else 0) =
      ∑ᶠ τ : Mem Tw i, if τ.1 ∈ 𝒢 then f τ else 0 := by
  let _ : Fintype (Mem Tw i) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, ← Finset.sum_filter,
    ← Finset.sum_filter_add_sum_filter_not 𝒢 (fun t => t ∈ i.2.1 ∧ i.2.1.Finite),
    Finset.sum_eq_zero (s := 𝒢.filter (fun t => ¬ (t ∈ i.2.1 ∧ i.2.1.Finite)))
      (fun t ht => dif_neg (Finset.mem_filter.1 ht).2), add_zero]
  refine Finset.sum_bij' (fun t ht => (⟨t, (Finset.mem_filter.1 ht).2⟩ : Mem Tw i)) (fun τ _ => τ.1)
    ?_ ?_ ?_ ?_ ?_
  · intro t ht; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 ht).1⟩
  · intro τ hτ; exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hτ).2, τ.2⟩
  · intro t ht; rfl
  · intro τ hτ; rfl
  · intro t ht; rw [dif_pos (Finset.mem_filter.1 ht).2]

theorem exists_family_large_filter_card {k : Fld} [NumberField k] [IsCMField k] (hCv : ArtinGaloisProofs.TraceWeightEstimate.Cover) (hSubgroupTreeOfCharts : ArtinGalois.AutomorphicAnalyticInputs.Tree)
    (Tw : Tower2 k) (e : ℕ) (CF δ : ℝ)
    (hCF : (Tw.Floor e).Finite ∧ {i : Fam Tw | i.1 = e}.Finite ∧
      ({i : Fam Tw | i.1 = e}.ncard : ℝ) ≤ CF * Tw.T e ^ ((Tw.N : ℝ) / 2))
    (hδ : 0 < δ) (𝒢 : Finset Tw.Dat) (h𝒢 : (𝒢 : Set Tw.Dat) ⊆ Tw.Floor e) (hcard : δ * Vol Tw e ≤ 𝒢.card) :
    ∃ i : Fam Tw, i.1 = e ∧
      δ / max CF 1 * Tw.T e ^ (((Tw.N * (Tw.N - 1) : ℕ) : ℝ) / 4) ≤ ((𝒢.filter (· ∈ i.2.1)).card : ℝ) := by
  have hx := T_pos Tw e
  set x := Tw.T e with hxdef
  have hN1 : 1 ≤ Tw.N := Tw.prime.one_lt.le
  have hsplit : x ^ (((Tw.N * (Tw.N + 1) : ℕ) : ℝ) / 4) =
      x ^ (((Tw.N * (Tw.N - 1) : ℕ) : ℝ) / 4) * x ^ ((Tw.N : ℝ) / 2) := by
    rw [← Real.rpow_add hx]; congr 1; push_cast [Nat.cast_sub hN1]; ring
  have hVol : 0 < Vol Tw e := Real.rpow_pos_of_pos hx _
  have hG0 : (0 : ℝ) < 𝒢.card := lt_of_lt_of_le (mul_pos hδ hVol) hcard
  obtain ⟨t₀, ht₀⟩ : 𝒢.Nonempty := Finset.card_pos.1 (by exact_mod_cast hG0)
  set fs := hCF.2.1.toFinset with hfs
  let fam : ∀ t, t ∈ Tw.Floor e → Fam Tw := fun t ht =>
    ⟨e, ⟨{t' ∈ Tw.Floor e | SameFam Tw e t t'}, t, ht, rfl⟩⟩
  have hfam : ∀ t (ht : t ∈ Tw.Floor e), fam t ht ∈ fs ∧ t ∈ (fam t ht).2.1 := fun t ht =>
    ⟨by rw [hfs]; exact (Set.Finite.mem_toFinset _).2 rfl, ht, hCv hSubgroupTreeOfCharts k Tw e t ht⟩
  have hsub : 𝒢 ⊆ fs.biUnion (fun i => 𝒢.filter (· ∈ i.2.1)) := by
    intro t ht
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fam t (h𝒢 ht), (hfam t (h𝒢 ht)).1, ht, (hfam t (h𝒢 ht)).2⟩
  have hle : (𝒢.card : ℝ) ≤ ∑ i ∈ fs, ((𝒢.filter (· ∈ i.2.1)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hne : fs.Nonempty := ⟨_, (hfam t₀ (h𝒢 ht₀)).1⟩
  have hfc : (0 : ℝ) < fs.card := by exact_mod_cast hne.card_pos
  have hfcle : (fs.card : ℝ) ≤ max CF 1 * x ^ ((Tw.N : ℝ) / 2) := by
    have : (fs.card : ℝ) = ({i : Fam Tw | i.1 = e}.ncard : ℝ) := by
      rw [hfs]; exact_mod_cast (Set.ncard_eq_toFinset_card _ hCF.2.1).symm
    rw [this]
    exact hCF.2.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hx.le _))
  have key := Finset.exists_le_of_sum_le hne (f := fun _ => (𝒢.card : ℝ) / fs.card)
    (g := fun i : Fam Tw => ((𝒢.filter (fun x => x ∈ i.2.1)).card : ℝ)) (by
      rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hfc.ne']; exact hle)
  obtain ⟨i, hi, hic⟩ := key
  have hi' : i ∈ {i : Fam Tw | i.1 = e} := (Set.Finite.mem_toFinset _).1 (hfs ▸ hi)
  refine ⟨i, hi', le_trans ?_ hic⟩
  have hC1 : (0 : ℝ) < max CF 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  rw [le_div_iff₀ hfc]
  calc δ / max CF 1 * x ^ (((Tw.N * (Tw.N - 1) : ℕ) : ℝ) / 4) * fs.card
      ≤ δ / max CF 1 * x ^ (((Tw.N * (Tw.N - 1) : ℕ) : ℝ) / 4) * (max CF 1 * x ^ ((Tw.N : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hfcle (by positivity)
    _ = δ * Vol Tw e := by
        unfold ArtinGalois.InducedDatumApproximation.Vol; rw [← hxdef, hsplit]; field_simp
    _ ≤ 𝒢.card := hcard

theorem ncard_G {k : Fld} [NumberField k] [IsCMField k] {Tw : Tower2 k} (i : Fam Tw) (hfin : i.2.1.Finite)
    (𝒢 : Finset Tw.Dat) :
    ({τ : Mem Tw i | τ.1 ∈ 𝒢} : Set (Mem Tw i)).ncard = (𝒢.filter (fun x => x ∈ i.2.1)).card := by
  rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ (f := fun τ : Mem Tw i => τ.1)
    (fun a b h => Subtype.ext h)]
  congr 1
  ext t
  simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.coe_filter]
  constructor
  · rintro ⟨τ, hτ, rfl⟩; exact ⟨hτ, τ.2.1⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨t, h2, hfin⟩, h1, rfl⟩

theorem finsum_ite_le {k : Fld} [NumberField k] [IsCMField k] {Tw : Tower2 k} (i : Fam Tw) (f : Mem Tw i → ℝ)
    (hf : ∀ τ, 0 ≤ f τ) (P Q : Mem Tw i → Prop) [∀ τ, Decidable (P τ)] [∀ τ, Decidable (Q τ)]
    (hPQ : ∀ τ, P τ → Q τ) :
    (∑ᶠ τ : Mem Tw i, if P τ then f τ else 0) ≤ ∑ᶠ τ : Mem Tw i, if Q τ then f τ else 0 := by
  let _ : Fintype (Mem Tw i) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  refine Finset.sum_le_sum fun τ _ => ?_
  by_cases hp : P τ
  · rw [if_pos hp, if_pos (hPQ τ hp)]
  · rw [if_neg hp]; split_ifs <;> first | exact le_rfl | exact hf τ

set_option maxHeartbeats 800000 in
theorem weightEstimate_of_traceMean_estimates (hMS : ArtinGaloisProofs.TraceWeightEstimate.WeightEstimateFirstStep) (hAC : ArtinGaloisProofs.TraceWeightEstimate.PowerSumAntiConcentration) (hCv : ArtinGaloisProofs.TraceWeightEstimate.Cover) : ArtinGalois.BaseChangeLemmaOfInputs.JWtE := by
  intro hWU hWS hMSh hPl hA3 hA4 hSubgroupTreeOfCharts hTwEx hFC hK51
  intro k _ _ hb' Δ ϑ β A hβ hϑ hBd hSum hA
  obtain ⟨hbb, hS, ⟨T⟩⟩ := hTwEx k
  have hb := hbb hb'
  obtain ⟨A₀K, hK51'⟩ := hK51 k k k k hS T hb
  obtain ⟨A₀, hAC'⟩ := hAC hWU hWS hMSh hPl hA3 hA4 hSubgroupTreeOfCharts k hS T hb
  obtain ⟨A', hA'0, hA', CmM, hMS'⟩ :=
    hMS hWU hWS hMSh hPl hA3 hA4 hSubgroupTreeOfCharts k hS T hb Δ ϑ β A hβ hϑ hBd hSum hA (max A₀ A₀K)
  obtain ⟨CmA, hAC'⟩ := hAC' A' ((le_max_left _ _).trans hA'0) hA'
  obtain ⟨C₁, hC₁, C₀, hC₀, HK⟩ := hK51' A' ((le_max_right _ _).trans hA'0)
  have hCC : C₀ ≤ max C₀ (max CmM CmA) := le_max_left _ _
  obtain ⟨NK, HK⟩ := HK (max C₀ (max CmM CmA)) hCC
  obtain ⟨NM, HM⟩ := hMS' C₁ (max C₀ (max CmM CmA)) hC₁ ((le_max_left _ _).trans (le_max_right _ _))
    (hC₀.trans hCC)
  obtain ⟨NA, HA⟩ := hAC' C₁ (max C₀ (max CmM CmA)) hC₁ ((le_max_right _ _).trans (le_max_right _ _))
    (hC₀.trans hCC)
  refine ⟨max (max NK NM) (max NA 3), fun N hN => ?_⟩
  obtain ⟨gK, HK⟩ := HK (N / 2) (by omega)
  obtain ⟨gM, HM⟩ := HM (N / 2) (by omega)
  obtain ⟨gA, HA⟩ := HA (N / 2) (by omega)
  refine ⟨max gK (max gM gA), fun Tw hTN hg δ hδ => ?_⟩
  have hN2 : Tw.N = 2 * (N / 2) + 1 := by
    rcases Tw.prime.eq_two_or_odd' with h | ⟨r, hr⟩ <;> omega
  let gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants := ⟨T.d * Module.finrank ℚ k, T.d, fun _ => 0, ∅, 0, 0⟩
  obtain ⟨D, hA5, cL, eL, hcL, hL3⟩ := HK Tw gc hN2 (le_trans (le_max_left _ _) hg)
  obtain ⟨K, eM, hKM⟩ := HM Tw gc D hN2 (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hg) rfl rfl hA5
  obtain ⟨CF, hCF⟩ := hFC k hb Tw
  have hC1 : (0 : ℝ) < max CF 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨K, cL * (δ / max CF 1) ^ 2, by positivity, ?_⟩
  intro s b M η hs hb0 hη
  obtain ⟨c', hc', eA, hAC'⟩ := HA Tw gc D hN2 (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hg)
    rfl rfl hA5 s b M η hs hb0 hη
  refine ⟨c', hc', max eL (max eM eA), fun e he 𝒢 h𝒢 hcard => ?_⟩
  obtain ⟨i, hie, hi⟩ := exists_family_large_filter_card hCv hSubgroupTreeOfCharts Tw e CF δ (hCF e) hδ 𝒢 h𝒢 hcard
  subst hie
  have hfin : i.2.1.Finite := by
    obtain ⟨t, ht, hF⟩ := i.2.2
    rw [hF]; exact (hCF i.1).1.subset (fun x hx => hx.1)
  have hmass : ∀ τ : Mem Tw i, 0 ≤ D.mass i τ := fun τ => hA5.pos i τ
  have hsd := sum_dite i
  refine ⟨fun t => if h : t ∈ i.2.1 ∧ i.2.1.Finite then D.mass i ⟨t, h⟩ else 0, ?_, ?_, ?_, ?_⟩
  · intro t; dsimp only; split_ifs <;> first | exact le_rfl | exact hmass _
  · rw [hsd (fun τ => D.mass i τ) 𝒢]
    have hG : (∑ᶠ τ ∈ ({τ : Mem Tw i | τ.1 ∈ 𝒢} : Set (Mem Tw i)), D.mass i τ) =
        ∑ᶠ τ : Mem Tw i, if τ.1 ∈ 𝒢 then D.mass i τ else 0 := by
      refine finsum_congr fun τ => ?_
      exact finsum_eq_if
    rw [← hG]
    refine le_trans ?_ (hL3 i (le_trans (le_max_left _ _) he) _)
    rw [ncard_G i hfin 𝒢]
    have hx := T_pos Tw i.1
    have key : δ / max CF 1 ≤ ((𝒢.filter (fun x => x ∈ i.2.1)).card : ℝ) *
        Tw.T i.1 ^ (-((Tw.N * (Tw.N - 1) : ℕ) / 4 : ℝ)) := by
      have h1 : Tw.T i.1 ^ (((Tw.N * (Tw.N - 1) : ℕ) : ℝ) / 4) * Tw.T i.1 ^ (-((Tw.N * (Tw.N - 1) : ℕ) / 4 : ℝ)) = 1 := by
        rw [← Real.rpow_add hx]; simp
      have h2 := mul_le_mul_of_nonneg_right hi (Real.rpow_nonneg hx.le (-((Tw.N * (Tw.N - 1) : ℕ) / 4 : ℝ)))
      rw [mul_assoc, h1, mul_one] at h2
      exact h2
    have hd : 0 ≤ δ / max CF 1 := by positivity
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd key 2) hcL.le
  · intro u hu
    have e1 : ∑ t ∈ 𝒢, (if h : t ∈ i.2.1 ∧ i.2.1.Finite then D.mass i ⟨t, h⟩ else 0) *
          ‖hp Tw.toTower Δ 0 (Tw.X i.1 ^ ((A : ℝ) / 2)) t u‖ ^ 2 =
        ∑ t ∈ 𝒢, (if h : t ∈ i.2.1 ∧ i.2.1.Finite then D.mass i ⟨t, h⟩ *
          ‖hp Tw.toTower Δ 0 (Tw.X i.1 ^ ((A : ℝ) / 2)) t u‖ ^ 2 else 0) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs <;> simp
    rw [e1, hsd (fun τ => D.mass i τ * ‖hp Tw.toTower Δ 0 (Tw.X i.1 ^ ((A : ℝ) / 2)) τ.1 u‖ ^ 2) 𝒢]
    refine le_trans (finsum_ite_le i
      (fun τ => D.mass i τ * ‖hp Tw.toTower Δ 0 (Tw.X i.1 ^ ((A : ℝ) / 2)) τ.1 u‖ ^ 2)
      (fun τ => mul_nonneg (hmass τ) (sq_nonneg _)) (fun τ => τ.1 ∈ 𝒢) (fun _ => True)
      (fun _ _ => trivial)) ?_
    simp only [if_true]
    exact hKM i (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) he) u hu
  · intro z
    have h1 := hsd (fun τ => D.mass i τ) (𝒢.filter (fun a => ‖∑ p ∈ s, b p * ps (a p.1) p.2 - z‖ ≤ c'))
    have h2 := finsum_ite_le i (fun τ => D.mass i τ) hmass
      (fun τ => τ.1 ∈ 𝒢.filter (fun a => ‖∑ p ∈ s, b p * ps (a p.1) p.2 - z‖ ≤ c'))
      (fun τ => ‖∑ p ∈ s, b p * ps (τ.1 p.1) p.2 - z‖ ≤ c')
      (fun τ h => by simp only [Finset.mem_filter] at h; exact h.2)
    have h3 := hAC' i (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) he) z
    have h4 : (∑ᶠ τ : Mem Tw i, if ‖∑ p ∈ s, b p * ps (τ.1 p.1) p.2 - z‖ ≤ c' then D.mass i τ else 0) =
        ∑ᶠ (τ : Mem Tw i) (_ : ‖∑ p ∈ s, b p * ps (τ.1 p.1) p.2 - z‖ ≤ c'), D.mass i τ :=
      finsum_congr fun τ => finsum_eq_if.symm
    exact (le_of_eq h1).trans (h2.trans (h4.le.trans h3))
end ArtinGaloisProofs.TraceWeightEstimate
