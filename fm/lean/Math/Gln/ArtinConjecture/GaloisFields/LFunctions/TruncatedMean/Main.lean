import Gln.ArtinConjecture.GaloisFields.LFunctions.TruncatedMean.IntegralIdentity
import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.TestPolynomialContourShift
import Gln.ArtinConjecture.GaloisFields.LFunctions.LowRankTerms.PolydiscWeight
import Gln.ArtinConjecture.GaloisFields.LFunctions.ExponentialSeries.Monomials
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MeanCutContour
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.MatchedResidues ArtinGalois.AutomorphicHeckeAnalysis.Pl ArtinGalois.AutomorphicHeckeAnalysis.Pt

theorem consts_theta_le_th (R : ℕ) : (⟨R, 1, 1⟩ : Consts).ϑ ≤ th R := by
  unfold Consts.ϑ Consts.R th
  apply one_div_le_one_div_of_le (by positivity)
  push_cast
  nlinarith [(Nat.cast_nonneg R : (0 : ℝ) ≤ R)]

theorem wt_eq {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
    {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)
    (i : Fam Tw) {m : ℕ} (π : Fin m → Form k) (x u : Fin m → ℂ) :
    wt T Tw n gc i π x u = wtG (W0 T Tw n gc) π x (fun a => eps Tw i (π a)) u := by
  have h : (∏ a, ∏ b, if a ≠ b ∧ π a = π b then u a - u b else (1 : ℂ)) = EqualIndexDifferenceProduct π u := by
    unfold EqualIndexDifferenceProduct
    refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => ?_
    split_ifs <;> rfl
  unfold wt wtG bd
  rw [h]
  rfl

theorem testFunction_eq {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
    {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)
    (i : Fam Tw) {m : ℕ} (π : Fin m → Form k) (x : Fin m → ℂ) (Y : ℝ) :
    testPolynomial T Tw n gc i π x Y = fun g => ((2 * Real.pi : ℂ) ^ m)⁻¹ * ∫ t, wtG (W0 T Tw n gc) π x
      (fun a => eps Tw i (π a)) (line 2 t) *
        cut (QuadraticExpSeries fun p h => (W0 T Tw n gc).x i p h) (∑ a, sh ((W0 T Tw n gc).dat (π a)) (line 2 t a)) Y g := by
  funext g
  unfold testPolynomial
  congr 2
  funext t
  rw [wt_eq]
  rfl

theorem th_le_one (R : ℕ) : th R ≤ 1 := by
  unfold th
  rw [div_le_one (by positivity)]
  nlinarith [sq_nonneg (R : ℝ)]

end ArtinGaloisProofs.MeanCutContour

open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.MatchedResidues ArtinGalois.AutomorphicHeckeAnalysis.Pl ArtinGalois.AutomorphicHeckeAnalysis.Pt
  ArtinGaloisProofs.MeanCutContour in
theorem ArtinGalois.AutomorphicHeckeAnalysis.Pt.xMeanCut_holds : ArtinGalois.AutomorphicHeckeAnalysis.Pt.XMeanCut := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Pt.XMeanCut ArtinGalois.AutomorphicHeckeAnalysis.Pt.MeanCut
  intro hA hCoef R r hrR k _ _ k' L K _ _ hS T gc hb
  have hAx : (places k).HasBoundedNormMultiplicity := hA.pl k
  obtain ⟨hbar, hfin, hsm, -⟩ := ArtinGalois.MeanValueTheory.mono_holds (places k) hAx
  obtain ⟨hB41, hstar⟩ := hA.b41 k k' L K hS T gc hb
  obtain ⟨Kd0, hKd⟩ := hB41 R
  obtain ⟨nL, hL6⟩ := hA.l6 k k' L K hS T gc hb R
  obtain ⟨N₀, hA3⟩ := hA.a3 k k' L K hS T ⟨R, 1, 1⟩
  have htfe := hA.functionalEquation₃ k k' L K hS T gc hb
  have hth : 0 < th R := ArtinGaloisProofs.LowRankBound.th_pos R
  refine ⟨max (max nL N₀) R, fun n hn Tw hN => ?_⟩
  have hnL : nL ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnN : N₀ ≤ Tw.N := by
    have := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    omega
  have hnR : R ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨O, hL6'⟩ := hL6 n hnL
  obtain ⟨K₆, hK₆⟩ := hL6' Tw hN 0
  have hA3' := hA3 Tw n gc ⟨fun _ _ _ => 0, fun _ _ => 0⟩ hb hN hnN
  obtain ⟨hprob, -, -, -, hA3b⟩ := hA3'
  intro c x Bl hBl i Y hY m' π' hrk σ θ hθ0 hθR hθσ s hs
  set W := W0 T Tw n gc with hW
  have : ∀ v, IsProbabilityMeasure (W.hμ v) := hprob
  have : IsFiniteMeasure W.μK := by unfold TowerWithFamilies.μK; infer_instance
  set Kd : ℝ := max Kd0 0 with hKddef
  have hdat : ∀ π : Form k, (base T).rank π ≤ R → ∀ p, ‖(base T).dat π p‖ ≤ Kd * (nm p : ℝ) ^ (-th R) :=
    fun π hπ p => (hKd π p hπ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hnm : ∀ p : (places k).P, 1 ≤ nm p := fun p => by have := (hbar p).2.2.2; omega
  have hrk1 : ∀ a, (base T).rank (π' a) ≤ R := fun a =>
    le_trans (Finset.single_le_sum (f := fun a => (base T).rank (π' a)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ a)) hrk
  have hrks : ∀ a, (base T).rank (conjugateDualForm (π' a)) ≤ R := fun a => by rw [(hstar (π' a)).2.1]; exact hrk1 a
  have hrk2 : ∑ a, (base T).rank (conjugateDualForm (π' a)) ≤ 2 * R := by
    have : ∑ a, (base T).rank (conjugateDualForm (π' a)) = ∑ a, (base T).rank (π' a) :=
      Finset.sum_congr rfl fun a _ => (hstar (π' a)).2.1
    omega
  have hrkc : ∀ a, (base T).rank (c.2.1 a) ≤ R := fun a => by
    have h1 := Finset.single_le_sum (f := fun a => (base T).rank (c.2.1 a)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ a)
    have h2 := c.2.2
    omega
  have hex : ∀ (f : W.K → ℂ) (l : ℝ), 1 ≤ l → f ∈ W.LenK i l →
      ∃ G, IsMean W (th R) i f π' (fun a => (base T).star (π' a)) G := by
    intro f l hl hf
    obtain ⟨g, hg, -⟩ := hK₆ i l hl f hf m' m' π' (fun a => conjugateDualForm (π' a)) hrk hrk2
    exact ⟨g, hg⟩
  set M : ℝ := 2 * m' * Kd with hM
  obtain ⟨KA, hKA⟩ := hA3b M
  have hball : ∀ z : (Fin m' → ℂ) × (Fin m' → ℂ), Reg (th R) 0 z → ∀ p,
      ‖(∑ j, sh (W.dat ((base T).star (π' j))) (z.2 j) - ∑ a, sh (W.dat (π' a)) (z.1 a)) p‖ ≤
        M * (nm p : ℝ) ^ (-(⟨R, 1, 1⟩ : Consts).ϑ / 2) := by
    intro z hz p
    have hz1 : ∀ a, -(th R / 8) ≤ (z.1 a).re := fun a => by
      have := (abs_lt.1 (hz.1 a)).1; linarith
    have hz2 : ∀ j, -(th R / 8) ≤ (z.2 j).re := fun j => by have := hz.2 j; linarith
    have h1 := sum_sh_le W (fun j => (base T).star (π' j)) p (hnm p) (fun j => hdat _ (hrks j) p) z.2 hz2
    have h2 := sum_sh_le W π' p (hnm p) (fun a => hdat _ (hrk1 a) p) z.1 hz1
    have h1' : (1 : ℝ) ≤ nm p := by exact_mod_cast hnm p
    have he : (nm p : ℝ) ^ (-(th R + -(th R / 8))) ≤ (nm p : ℝ) ^ (-(⟨R, 1, 1⟩ : Consts).ϑ / 2) :=
      Real.rpow_le_rpow_of_exponent_le h1' (by linarith [consts_theta_le_th R])
    have hKd0 : 0 ≤ Kd := le_max_right _ _
    rw [Pi.sub_apply]
    calc _ ≤ ‖(∑ j, sh (W.dat ((base T).star (π' j))) (z.2 j)) p‖ + ‖(∑ a, sh (W.dat (π' a)) (z.1 a)) p‖ :=
          norm_sub_le _ _
      _ ≤ m' * (Kd * (nm p : ℝ) ^ (-(th R + -(th R / 8)))) + m' * (Kd * (nm p : ℝ) ^ (-(th R + -(th R / 8)))) :=
          add_le_add h1 h2
      _ ≤ m' * (Kd * (nm p : ℝ) ^ (-(⟨R, 1, 1⟩ : Consts).ϑ / 2)) +
            m' * (Kd * (nm p : ℝ) ^ (-(⟨R, 1, 1⟩ : Consts).ϑ / 2)) := by gcongr
      _ = _ := by rw [hM]; ring
  have hT : ∀ (f : W.K → ℂ) (l : ℝ), 1 ≤ l → f ∈ W.LenK i l → ∀ z : (Fin m' → ℂ) × (Fin m' → ℂ),
      Reg (th R) 0 z →
      Tendsto (fun t : ℕ => W.meanTr i f t
        (∑ j, sh (W.dat ((base T).star (π' j))) (z.2 j) - ∑ a, sh (W.dat (π' a)) (z.1 a))) atTop
        (𝓝 (W.placewiseMean i f (∑ j, sh (W.dat ((base T).star (π' j))) (z.2 j) - ∑ a, sh (W.dat (π' a)) (z.1 a)))) := by
    intro f l hl hf z hz
    exact (((hKA i).2 l hl f hf).1).tendsto_at (hball z hz)
  have hCv : Cv W c.2.1 (th R) Kd :=
    { th := hth
      constantNonneg := le_max_right _ _
      nm1 := hnm
      bar := fun p => (hbar p).2.1
      sm := hsm _ (by linarith)
      dat := fun a p => hdat _ (hrkc a) p }
  have hlt : ∀ a, (base T).rank (c.2.1 a) < Tw.N := fun a => by have := hrkc a; omega
  choose Ke hKe0 hKe using fun a => (htfe Tw n (c.2.1 a) hN (hlt a)).2 (max 2 Bl + 1)
  have hX : 1 ≤ Tw.X i.1 := one_le_pow₀ (ArtinGaloisProofs.LowRankBound.T_ge_one Tw.toTower i.1)
  have hlow : ∀ a (z : ℂ), 0 ≤ z.re → z.re ≤ max 2 Bl + 1 →
      (Ke a)⁻¹ * Tw.X i.1 ^ (-(((base T).rank (c.2.1 a) : ℝ) * (max 2 Bl + 1))) ≤ ‖eps Tw i (c.2.1 a) z‖ := by
    intro a z h0 h1
    have hz : |z.re| ≤ max 2 Bl + 1 := abs_le.2 ⟨by linarith [le_max_left 2 Bl], h1⟩
    refine le_trans ?_ ((hKe a i).2 z hz).1
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX ?_) (inv_nonneg.2 (hKe0 a).le)
    have : (0 : ℝ) ≤ (base T).rank (c.2.1 a) := Nat.cast_nonneg _
    nlinarith
  have hreg : Reg (th R) σ (s, -s) := by
    refine ⟨fun j => lt_of_le_of_lt (hs j) (by linarith), fun j => ?_⟩
    have := (abs_le.1 (hs j)).2
    simp only [Pi.neg_apply, neg_re]
    linarith
  have key := core W i c.2.1 π' hCv (th_le_one R) (fun v => le_trans (by norm_num) (hAx.1 v)) (fun L => (hfin L).2)
    (fun p => ⟨(hbar p).2.1, (hbar p).2.2.2⟩) (fun t => ⟨(hfin (t : ℝ)).1.toFinset, fun p => Set.Finite.mem_toFinset _⟩)
    x (fun a => eps Tw i (c.2.1 a)) (fun a => ((hKe a i).1)) Bl hBl
    (fun a => (Ke a)⁻¹ * Tw.X i.1 ^ (-(((base T).rank (c.2.1 a) : ℝ) * (max 2 Bl + 1))))
    (fun a => mul_pos (inv_pos.2 (hKe0 a)) (Real.rpow_pos_of_pos (by linarith) _)) hlow Y hY (th R)
    hex hT s (by linarith) hreg
  convert key using 12
  · rw [testFunction_eq T Tw n gc i c.2.1 x Y]
  · exact wt_eq T Tw n gc i c.2.1 x _
  · rfl
