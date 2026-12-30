import Gln.ArtinConjecture.GaloisFields.PadicGroups.SplitPlaceTestFunctions.Statement
import Gln.ArtinConjecture.GaloisFields.Statements.CompactMeans.Normalised
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.HeckeMeanIdentity
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.Sx ArtinGalois.AutomorphicHeckeAnalysis.SatM
open ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace (conjugateMaximalCompactTestFunction phiNu cocharacterDiagonal casselmanShalikaValue₂ FamHyp)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem locLen_one_le (q : ℕ) (hq : 1 ≤ q) (ν : (Bool × ℕ+) →₀ ℕ) : (1 : ℝ) ≤ (locLen q ν : ℝ) := by
  have : 1 ≤ locLen q ν := by
    unfold locLen Finsupp.prod
    exact Finset.one_le_prod' fun p _ => Nat.one_le_pow _ _ (Nat.one_le_pow _ _ hq)
  exact_mod_cast this

theorem unramifiedSplitLocalData_of_basicFunction (hO : KOmega) (hS : ArtinGalois.AutomorphicHeckeAnalysis.SatM.SatakeExpansionSymmetricMonomial) (hF : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace.UnramifiedWhittakerFamily) (hM : KMeanT) (hP : BasicFunctionHeckeProperties) : ArtinGalois.AutomorphicHeckeAnalysis.Sx.LocalOutsideSplitNormalisedClaim := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Sx.LocalOutsideSplitNormalisedClaim ArtinGalois.AutomorphicHeckeAnalysis.Sx.LocalOutsideSplitNormalised
  intro hB hSat hW n hn
  obtain ⟨O₁, hO₁⟩ := hS hSat n
  obtain ⟨O, hOP⟩ := hP n hn O₁
  refine ⟨O, ?_⟩
  intro F k _ _ _ _ _ G Q hD hDy sp hsp hμ hprob hinv
  obtain ⟨t₁, ht₁d, ht₁u, htψ, hfam⟩ := hF hB F k G Q hD hDy n
  obtain ⟨c, hc0, hc1, hmean⟩ := hM hB hW F k G Q hD hDy n sp hsp hμ hprob hinv t₁ ht₁d htψ
  obtain ⟨C, hC1, hCt, hphi⟩ := hOP F k G Q hD hDy t₁ ht₁d
  have hCC : C ≤ C * max 1 ‖c‖ := le_mul_of_one_le_right (by linarith) (le_max_left _ _)
  have hq : 1 ≤ Q.x.q := Nat.pos_of_ne_zero fun h => Q.w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  refine ⟨C * max 1 ‖c‖, t₁, ht₁d, fun hu => ?_, htψ, fun ζ => ?_⟩
  · obtain rfl := ht₁u hu
    refine ⟨?_, rfl⟩
    rw [hCt rfl, hc1 hu rfl]; simp
  obtain ⟨ω, hωu, hωϖ, hω1⟩ := hO Q.x Q.D ((ζ : ℂ) ^ (2 * n + 1))⁻¹ (by rw [norm_inv, norm_pow]; simp [Circle.norm_coe])
  obtain ⟨τ₁, τ₂, W₁, W₂, e, hyp, htemp, hwh, hdual, hunrp, hgm, hg1, hg2⟩ := hfam sp hsp ζ
  obtain ⟨hnorm1, hcorner, hinv2, hnu⟩ := hphi c ω hωu hω1
  have hks : ∀ ν : (Bool × ℕ+) →₀ ℕ, ∃ (J : ℕ) (cc : Fin J → ℂ)
      (l : Fin J → List (Bool × GL (Fin (2 * n + 1)) (Q.w.adicCompletion k))),
      HeckeListBounded Q.w (2 * n + 1) Q.D.ϖ (locLen Q.x.q ν) J cc l ((locLen Q.x.q ν : ℝ) ^ O₁) ∧
      (∀ a₁ a₂ : Fin (2 * n + 1) → ℂ, (∀ b, a₁ b ≠ 0) → (∀ b, a₂ b ≠ 0) →
        ∑ j, cc j * ((l j).map fun p => sphericalHeckeEigenvalue₂ Q.w (if p.1 then a₂ else a₁) p.2).prod = symMono sp a₁ a₂ ν) ∧
      (ν = 0 → ∀ s, phiNu Q n t₁ (conjugateMaximalCompactTestFunction Q n t₁ c ω) J cc l s = conjugateMaximalCompactTestFunction Q n t₁ c ω s) := by
    intro ν
    by_cases h0 : ν = 0
    · subst h0
      refine ⟨1, fun _ => 1, fun _ => [], ⟨?_, fun _ => 0, fun j => ⟨by simp, by simp [locLen]⟩⟩, ?_, ?_⟩
      · simp [locLen]
      · intro a₁ a₂ _ _; simp [symMono]
      · intro _ s; simp [phiNu]
    · obtain ⟨J, cc, l, hH, hid⟩ := hO₁ k Q.w Q.D.ϖ Q.D.unif sp ν
      exact ⟨J, cc, l, hH, hid, fun h => absurd h h0⟩
  choose J cc l hJ using hks
  have hΦ0 : phiNu Q n t₁ (conjugateMaximalCompactTestFunction Q n t₁ c ω) (J 0) (cc 0) (l 0) = conjugateMaximalCompactTestFunction Q n t₁ c ω := funext ((hJ 0).2.2 rfl)
  refine ⟨c, fun ν => phiNu Q n t₁ (conjugateMaximalCompactTestFunction Q n t₁ c ω) (J ν) (cc ν) (l ν), hc0, fun hu => hc1 hu (ht₁u hu),
    ⟨ω, hωu, hωϖ, fun s => by simp only [hΦ0]; rfl⟩, fun ν => ?_⟩
  obtain ⟨hH, hid, -⟩ := hJ ν
  obtain ⟨htest, ⟨V, hV, hVp⟩, B, a, y, hPB, hB', ha', hy'⟩ :=
    hnu (locLen Q.x.q ν) (J ν) (cc ν) (l ν) (locLen_one_le _ hq ν) hH
  obtain ⟨⟨Cf, hCf⟩, hint⟩ := hmean ζ W₁ W₂ e hyp ω hωu hωϖ ν (J ν) (cc ν) (l ν) hid
  have hLO : (0 : ℝ) ≤ (locLen Q.x.q ν : ℝ) ^ O := by positivity
  have hL0 : (0 : ℝ) ≤ (locLen Q.x.q ν : ℝ) := by positivity
  let E : SplitWhittakerFamily Q (2 * n) (phiNu Q n t₁ (conjugateMaximalCompactTestFunction Q n t₁ c ω) (J ν) (cc ν) (l ν)) :=
    { Ω := grp n sp
      top := inferInstance
      cpt := ArtinGaloisProofs.A6Grp.cpt n sp
      ms := inferInstance
      μ := hμ
      prob := hprob
      τ₁ := τ₁
      τ₂ := τ₂
      temp := fun a ε r h o => htemp a ε r h o
      W₁ := W₁
      W₂ := W₂
      wh := hwh
      one := hyp.2.2.1
      level := ⟨V, hV, fun o g h hh => by
        obtain ⟨hs, hK⟩ := hVp h hh
        have eh : t₁ * (t₁⁻¹ * h * t₁) * t₁⁻¹ = h := by group
        have h12 := hyp.2.1 o g _ hK
        rw [eh] at h12
        exact ⟨h12.1, h12.2, hs⟩⟩
      meas := hyp.2.2.2.2.2.2
      f := fun o => locMono n sp ζ ν o
      fb := ⟨Cf, hCf⟩
      integ := fun g₁ g₂ => (hint g₁ g₂).1
      mean := fun g₁ g₂ => (hint g₁ g₂).2
      gmeas := hgm }
  refine ⟨⟨ω, E, htest, Or.inl ⟨hg1, hg2⟩, hdual, id, measurable_id, Measure.map_id, fun o => ⟨rfl, hunrp o⟩⟩,
    ⟨B, a, y, hPB, ?_, ?_, fun r => ?_⟩, ?_, ?_, ?_, ⟨J ν, cc ν, l ν, hid, fun s => ?_⟩⟩
  · calc B ≤ C * ‖c‖ * (locLen Q.x.q ν : ℝ) ^ O := hB'
      _ ≤ C * max 1 ‖c‖ * (locLen Q.x.q ν : ℝ) ^ O :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)) hLO
  · exact ha'.trans (mul_le_mul_of_nonneg_right hCC hLO)
  · exact (hy' r).trans (mul_le_mul_of_nonneg_right hCC hL0)
  · intro hu h0 s hs
    subst h0
    show phiNu Q n t₁ (conjugateMaximalCompactTestFunction Q n t₁ c ω) (J 0) (cc 0) (l 0) s = 1
    rw [hΦ0]
    exact hnorm1 (ht₁u hu) (hc1 hu (ht₁u hu)) s hs
  · intro r hr
    show CornerLoc (phiNu Q n t₁ (conjugateMaximalCompactTestFunction Q n t₁ c ω) (J 0) (cc 0) (l 0)) r _
    rw [hΦ0]
    split_ifs with hu
    · exact hcorner r hr 0 (Or.inl (ht₁u hu))
    · exact hcorner r hr _ (Or.inr (Nat.ceil_mono hCC))
  · intro s x₁ x₂ h₁ h₂
    show phiNu Q n t₁ (conjugateMaximalCompactTestFunction Q n t₁ c ω) (J 0) (cc 0) (l 0) _ = phiNu Q n t₁ (conjugateMaximalCompactTestFunction Q n t₁ c ω) (J 0) (cc 0) (l 0) s
    rw [hΦ0]
    exact hinv2 s x₁ x₂ h₁ h₂
  · show phiNu Q n t₁ (conjugateMaximalCompactTestFunction Q n t₁ c ω) (J ν) (cc ν) (l ν) s = _
    simp only [hΦ0]
    rfl

end ArtinGalois.AutomorphicHeckeAnalysis.HeckeMeanIdentity
