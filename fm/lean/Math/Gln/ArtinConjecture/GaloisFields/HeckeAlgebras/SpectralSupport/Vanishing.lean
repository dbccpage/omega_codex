import Gln.ArtinConjecture.GaloisFields.Statements.SpectralTheory.SpectralComparison
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Filter Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SphericalL2SmallImpliesZero
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities

theorem l2_sub {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k))
    (w w₁ : RamanujanSelberg.G k r → ℂ) (hw : Z.L2 Sg w) (h1 : Z.L2 Sg w₁) : Z.L2 Sg (w - w₁) := by
  obtain ⟨c, a, s, m⟩ := hw
  obtain ⟨c1, a1, s1, m1⟩ := h1
  refine ⟨c.sub c1, fun b g => ?_, fun v hv x hx g => ?_, m.sub m1⟩
  · simp only [Pi.sub_apply]; rw [a b g, a1 b g]
  · simp only [Pi.sub_apply]; rw [s v hv x hx g, s1 v hv x hx g]

theorem zero_of_small (a W : ℝ) (ha : 0 ≤ a) (hW : 0 ≤ W) (h : ∀ e > (0:ℝ), a ≤ e * W) : a = 0 := by
  refine le_antisymm ?_ ha
  by_contra hne0
  have hne : 0 < a := lt_of_not_ge hne0
  have h0 := h (a / (2 * (W + 1))) (by positivity)
  have h1 : a / (2 * (W + 1)) * W < a := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

end ArtinGaloisProofs.SphericalL2SmallImpliesZero

namespace ArtinGalois.BaseChangeLemmaOfInputs
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities

theorem cStep1_holds : ArtinGalois.BaseChangeLemmaOfInputs.CStep1 := by
  unfold ArtinGalois.BaseChangeLemmaOfInputs.CStep1
  intro hKey hAF1 hXM hSp2 hAp0
  unfold Step1' ForallEmbeddedCMFieldData
  intro k _ _ r Z hr Sg w ν hc hinv hsph hmem hSp
  obtain ⟨E, hEdef⟩ : ∃ E : Set (Dat k), E = {x : Dat k | (∀ v ∈ Sg, x v = 0) ∧ ∃ S : RamanujanSelberg.RealIsobaricSum k,
      (∀ i, Sph (S.f i).φ) ∧ S.rank = r ∧ ∀ v ∉ Sg, ∃ a, IsobaricHasSatakeParameter S v a ∧ ∀ m, x v m = ps a m} := ⟨_, rfl⟩
  have hEm : MeasurableSet E := hEdef ▸ (hXM k r Sg).2
  obtain ⟨F, hFdef⟩ : ∃ F : Dat k → ℂ, F = Eᶜ.indicator (fun _ => (1 : ℂ)) := ⟨_, rfl⟩
  have hFm : Measurable F := hFdef ▸ measurable_const.indicator hEm.compl
  have hFb : ∀ x, ‖F x‖ ≤ 1 := by
    intro x; subst hFdef; by_cases hx : x ∈ Eᶜ
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx]
  have hBM : IsBoundedMeasurable₃ F := ⟨hFm, 1, hFb⟩
  have hw : Z.L2 Sg w := ⟨hc, hinv, hsph, hmem⟩
  have : IsFiniteMeasure ν := hSp.1
  have hvac : ∀ x, F x ≠ 0 → ∀ (f : RamanujanSelberg.G k r → ℂ), IsSmoothAutomorphicModerateGrowth f → IsHeckeEigenfunctionAt Sg x f → f ≠ 0 → False := by
    intro x hx f hf he hne
    obtain ⟨S, h1, h2, h3⟩ := hAF1 k r Z hr Sg x f hf he hne
    have hxE : x ∈ E := by rw [hEdef]; exact ⟨he.1, S, h1, h2, h3⟩
    exact hx (by simp [hFdef, hxE])
  have hint : ∫ x, F x ∂ν = ((ν.real Eᶜ : ℝ) : ℂ) := by
    rw [hFdef, integral_indicator hEm.compl, setIntegral_const]
    simp
  have hbound : ∀ e > (0:ℝ), ν.real Eᶜ ≤ e * (eLpNorm w 2 (Z.μ.restrict Z.D)).toReal := by
    intro e he
    obtain ⟨hRL2, hα⟩ := hAp0 k r Z hr Sg w hw
    obtain ⟨α, hαT, hαe⟩ := hα e he
    have hR : Z.L2 Sg (Z.R α w) := hRL2 α hαT
    have hD : Z.L2 Sg (w - Z.R α w) := ArtinGaloisProofs.SphericalL2SmallImpliesZero.l2_sub Z Sg w _ hw hR
    obtain ⟨⟨ν₁, d₁, h₁, -⟩, -, -, -, -⟩ := hSp2 k r Z hr Sg (Z.R α w) w hR hw
    obtain ⟨⟨νD, dD, hDs, hDb⟩, -, -, -, hlin⟩ := hSp2 k r Z hr Sg (w - Z.R α w) w hD hw
    have h3 := (hSp2 k r Z hr Sg w w hw hw).2.2.1 ν hSp
    have hK := hKey k r Z hr Sg 1 (fun _ => fun _ => 1) (fun _ => α) F hBM
      (fun _ => ⟨⟨measurable_const, 1, fun _ => by simp⟩, hαT⟩)
      (fun x hx f τ hf he hne _ => (hvac x hx f hf he hne).elim) w w (fun _ => ν₁) (fun _ => d₁) hw hw (fun _ => h₁)
    have hK' : ∫ x, F x * d₁ x ∂ν₁ = 0 := by simpa using hK
    have hsum : (1 : ℂ) • (w - Z.R α w) + Z.R α w = w := by funext g; simp
    have hL := hlin (Z.R α w) 1 νD dD ν₁ d₁ ν 1 hR hDs h₁ (by rw [hsum]; exact h3) F hBM
    have hL' : ∫ x, F x ∂ν = ∫ x, F x * dD x ∂νD := by simpa [hK'] using hL
    have : IsFiniteMeasure νD := hDs.1
    have hn : ‖∫ x, F x * dD x ∂νD‖ ≤ 1 * νD.real Set.univ :=
      norm_integral_le_of_norm_le_const (Eventually.of_forall fun x => by
        rw [norm_mul]; exact mul_le_one₀ (hFb x) (norm_nonneg _) (hDs.2.2.1 x))
    have hm : νD.real Set.univ ≤ e * (eLpNorm w 2 (Z.μ.restrict Z.D)).toReal := by
      have h4 : eLpNorm (w - Z.R α w) 2 (Z.μ.restrict Z.D) ≤ ENNReal.ofReal e := by
        rw [eLpNorm_sub_comm]; exact hαe
      have h5 : νD Set.univ ≤ ENNReal.ofReal e * eLpNorm w 2 (Z.μ.restrict Z.D) :=
        hDb.trans (by gcongr)
      calc νD.real Set.univ = (νD Set.univ).toReal := rfl
        _ ≤ (ENNReal.ofReal e * eLpNorm w 2 (Z.μ.restrict Z.D)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmem.eLpNorm_lt_top.ne) h5
        _ = e * (eLpNorm w 2 (Z.μ.restrict Z.D)).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal he.le]
    have hre : ν.real Eᶜ = ‖((ν.real Eᶜ : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg]
    rw [hre, ← hint, hL']
    linarith
  have h0 : ν.real Eᶜ = 0 :=
    ArtinGaloisProofs.SphericalL2SmallImpliesZero.zero_of_small _ _ measureReal_nonneg ENNReal.toReal_nonneg hbound
  have hnull : ν Eᶜ = 0 := by
    rcases (ENNReal.toReal_eq_zero_iff _).1 h0 with h | h
    · exact h
    · exact absurd h (measure_ne_top ν _)
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) hnull
  intro hxE
  rw [hEdef] at hxE
  exact hx hxE.2

end ArtinGalois.BaseChangeLemmaOfInputs
