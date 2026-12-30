import Gln.ArtinConjecture.GaloisFields.LFunctions.TruncationTail.TailConstant
import Gln.ArtinConjecture.GaloisFields.LFunctions.TruncationTail.LargeRank
import Gln.ArtinConjecture.GaloisFields.LFunctions.TruncationTail.Assembly
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
open NumberField Complex Filter Topology MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MeanTailBound
open ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.MatchedResidues ArtinGalois.AutomorphicHeckeAnalysis.Pl ArtinGalois.AutomorphicHeckeAnalysis.Pt ArtinGalois.AutomorphicHeckeAnalysis.TruncationTailPieces
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

theorem th_le_one (R : ℕ) : th R ≤ 1 := by
  unfold th; rw [div_le_one (by positivity)]; nlinarith [sq_nonneg (R : ℝ)]

theorem th_pos' (R : ℕ) : 0 < th R := by unfold th; positivity

theorem consts_theta_le_th_rank (R : ℕ) : (⟨R, 1, 1⟩ : Consts).ϑ ≤ th R := by
  unfold Consts.ϑ Consts.R th
  apply one_div_le_one_div_of_le (by positivity)
  push_cast
  nlinarith [sq_nonneg (R : ℝ), (Nat.cast_nonneg R : (0 : ℝ) ≤ R)]

theorem card_le_of_rank {ι : Type} (s : Finset ι) (f : ι → ℕ) (h : ∀ a, 1 ≤ f a) : s.card ≤ ∑ a ∈ s, f a := by
  calc s.card = ∑ a ∈ s, 1 := by simp
    _ ≤ ∑ a ∈ s, f a := Finset.sum_le_sum fun a _ => h a

theorem Cst_mono {B : Base} (hB : B.toPlaces.HasBoundedNormMultiplicity) (m m' R : ℕ) (hm : m' ≤ R) (K K₄ ϑ σ θ B₀ : ℝ) (hK : 0 ≤ K) (hK₄ : 0 ≤ K₄)
    (hϑ : 0 < ϑ) (hδ : 0 < B₀ - σ - θ - 1 + ϑ / 2) :
    Cst (B := B) m m' K K₄ ϑ σ θ B₀ ≤ Cst (B := B) m R K K₄ ϑ σ θ B₀ ∧ 0 ≤ Cst (B := B) m R K K₄ ϑ σ θ B₀ := by
  have hT := ArtinGalois.MeanValueTheory.basicEstimates_holds
  have hMo := hT.1.1 B.toPlaces hB
  have hN : Summable fun p : B.P => (nm p : ℝ) ^ (-1 - ϑ / 2) := by
    have := hMo.2.2.1 (1 + ϑ / 2) (by linarith)
    refine this.congr fun p => ?_
    congr 1; ring
  have hI0 : 0 ≤ ∫ t : ℝ, (1 + t ^ 2)⁻¹ := integral_nonneg fun t => by positivity
  have hKG := (norm_kernelEntireNumerator_le (B₀ + 2)).1
  have hS0 : 0 ≤ ∑' p : B.P, (nm p : ℝ) ^ (-1 - ϑ / 2) :=
    tsum_nonneg fun p => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have : (m' : ℝ) ≤ R := by exact_mod_cast hm
  constructor
  · simp only [Cst, tsum_mul_left]
    gcongr
  · unfold Cst; positivity

theorem pointwise_tail_bound_holds : TA := by
  unfold TA
  intro ha hc R r hr k _ _ k' L K _ _ hS T gc hk
  obtain ⟨n₁, hL6⟩ := ha.l6 k k' L K hS T gc hk R
  obtain ⟨N₀, hA3⟩ := w0_A3 ha.a3 T gc hk ⟨R, 1, 1⟩
  obtain ⟨hB41a, hB41b⟩ := ha.b41 k k' L K hS T gc hk
  obtain ⟨Kd, hKd⟩ := hB41a R
  obtain ⟨A₀, hA4⟩ := ha.a4 k k' L K hS T hk
  obtain ⟨C4, -, hC4⟩ := hA4 A₀ le_rfl
  have hPl : (base T).toPlaces.HasBoundedNormMultiplicity := ha.pl k
  refine ⟨max n₁ N₀, fun n hn Tw hN => ?_⟩
  obtain ⟨O, hO⟩ := hL6 n (le_of_max_le_left hn)
  have hW3 : (W0 T Tw n gc).A3 ⟨R, 1, 1⟩ := hA3 Tw n hN (by have := le_of_max_le_right hn; omega)
  have hrk1 : ∀ π : Form k, 1 ≤ (base T).rank π := fun π =>
    ((hC4 1 Tw n gc ⟨fun _ _ _ => 0, fun _ _ => 0⟩).rank π).1
  refine ⟨1, fun cc x σ θ B hθ0 hθ hθσ hB => ?_⟩
  obtain ⟨K₁, hK₁⟩ := hO Tw hN (σ + 1)
  set K₄ := K₁ * (W0 T Tw n gc).integralLpNorm 2 1 with hK₄
  set Kp := max Kd 0 with hKp
  refine ⟨Cst (B := base T) cc.1 R Kp K₄ (th R) σ θ B, fun i Y hY m' π' hπ' s hs t => ?_⟩
  have hT := ArtinGalois.MeanValueTheory.basicEstimates_holds
  set W := W0 T Tw n gc with hWdef
  set π : Fin cc.1 → Form k := cc.2.1 with hπdef
  have hrkπ : ∀ a, (base T).rank (π a) ≤ R := by
    intro a
    have h1 : (base T).rank (π a) ≤ ∑ b, (base T).rank (π b) :=
      Finset.single_le_sum (f := fun b => (base T).rank (π b)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    have h2 : ∑ b, (base T).rank (π b) = r + 1 := cc.2.2
    omega
  have hrkπ' : ∀ a, (base T).rank (π' a) ≤ R := by
    intro a
    have h1 : (base T).rank (π' a) ≤ ∑ b, (base T).rank (π' b) :=
      Finset.single_le_sum (f := fun b => (base T).rank (π' b)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    omega
  have hm' : m' ≤ R := by
    have := card_le_of_rank (Finset.univ : Finset (Fin m')) (fun a => (base T).rank (π' a)) (fun a => hrk1 _)
    simp only [Finset.card_univ, Fintype.card_fin] at this
    omega
  have hKp : 0 ≤ Kp := le_max_right _ _
  have hdat : ∀ (ρ : Form k), (base T).rank ρ ≤ R → ∀ p, ‖W.dat ρ p‖ ≤ Kp * (nm p : ℝ) ^ (-th R) := by
    intro ρ hρ p
    refine dat_le W ρ Kp (th R) (fun q => ?_) p
    exact (hKd ρ q hρ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hd : ∀ a p, ‖W.dat (π a) p‖ ≤ Kp * (nm p : ℝ) ^ (-th R) := fun a => hdat _ (hrkπ a)
  have hd' : ∀ a p, ‖W.dat (π' a) p‖ ≤ Kp * (nm p : ℝ) ^ (-th R) := fun a => hdat _ (hrkπ' a)
  have hd'' : ∀ a p, ‖W.dat ((base T).star (π' a)) p‖ ≤ Kp * (nm p : ℝ) ^ (-th R) := fun a => by
    refine hdat _ ?_
    show (base T).rank (conjugateDualForm (π' a)) ≤ R
    rw [(hB41b (π' a)).2.1]; exact hrkπ' a
  set ρ : Fin (m' + cc.1) → Form k := Fin.append (fun a => conjugateDualForm (π' a)) π with hρ
  have hrρ : ∑ j, (base T).rank (ρ j) ≤ 2 * R := by
    rw [hρ, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    have e : ∑ a, (base T).rank (conjugateDualForm (π' a)) = ∑ a, (base T).rank (π' a) :=
      Finset.sum_congr rfl fun a _ => (hB41b (π' a)).2.1
    have h2 : ∑ b, (base T).rank (π b) = r + 1 := cc.2.2
    rw [e]
    omega
  obtain ⟨g1, hg1, hg1b⟩ := hK₁ i 1 le_rfl 1 (one_mem_lengthFiltration W i) m' (m' + cc.1) π' ρ hπ' hrρ
  have hex1 : ∃ G, IsMean W (th R) i 1 π' ρ G := ⟨g1, hg1⟩
  set G1 := hex1.choose with hyp167
  have hG1 : IsMean W (th R) i 1 π' ρ G1 := hex1.choose_spec
  have hG1b : ∀ (σ' : ℝ) z, 0 ≤ σ' → σ' ≤ σ + 1 → Reg (th R) σ' z → ‖G1 z‖ ≤ K₄ := by
    intro σ' z h0 h1 hz
    rw [continuation_unique_on_region (th R) G1 g1 hG1.1 hg1.1 (fun z hz => (hG1.2 z hz).trans (hg1.2 z hz).symm) z ⟨σ', h0, hz⟩]
    have := hg1b σ' z h0 h1 hz
    rwa [Real.one_rpow, mul_one] at this
  set u : Fin cc.1 → ℂ := line B t with hu
  have hbS : ∀ p, pl p ∈ W.S → bdW W π u p = 0 := by
    intro p hp
    simp [bdW, sh, TowerWithFamilies.dat, off, hp]
  have hY0 : (0 : ℝ) < Y := by linarith
  have hf := ArtinGaloisProofs.A6Wick.cut_mem W i hT.1.1 hT.1.2.1 hT.1.2.2.1 hW3 hPl hY0 (bdW W π u) hbS
  have hl : 1 ≤ Real.exp 1 * Y := by
    have := Real.add_one_le_exp 1
    nlinarith
  have hr2 : ∑ a, (base T).rank (conjugateDualForm (π' a)) ≤ 2 * R := by
    have e : ∑ a, (base T).rank (conjugateDualForm (π' a)) = ∑ a, (base T).rank (π' a) :=
      Finset.sum_congr rfl fun a _ => (hB41b (π' a)).2.1
    rw [e]; omega
  obtain ⟨gcut, hgcut, -⟩ := hK₁ i (Real.exp 1 * Y) hl _ hf m' m' π' (fun a => conjugateDualForm (π' a)) hπ' hr2
  have hexc : ∃ G, IsMean W (th R) i (cut (QuadraticExpSeries fun p g => W.x i p g) (bdW W π u) Y) π'
      (fun a => (base T).star (π' a)) G := ⟨gcut, hgcut⟩
  have hcore := core W hW3 hPl i (th R) (th_pos' R) (th_le_one R) (consts_theta_le_th_rank R) π π' Kp hKp hd hd' hd'' σ θ B hθ0 hθ hθσ hB
    hY G1 hG1 K₄ hG1b s hs u (fun a => by simp [hu, line]) hexc.choose hexc.choose_spec
  have e1 : ContinuedCutSeriesMean T Tw n gc R i cc.2.1 π' s Y (line B t) = hexc.choose (s, -s) := by
    unfold ContinuedCutSeriesMean ContinuedMean
    exact dif_pos hexc
  have e2 : ContinuedDifferenceMean T Tw n gc R i 1 π' (Fin.append (fun a => conjugateDualForm (π' a)) cc.2.1) (s, Fin.append (-s) (line B t)) =
      G1 (s, Fin.append (-s) u) := by
    unfold ContinuedDifferenceMean
    exact dif_pos hex1
  have e3 : D (bd T Tw n gc cc.2.1 (line B t)) (ShiftedDualDifferenceSum T Tw n gc π' s) = D (bdW W π u) (JdW W π' s) := rfl
  rw [e1, e2, e3]
  have hδ : 0 < B - σ - θ - 1 + th R / 2 := by linarith [th_pos' R]
  have hK₄0 : 0 ≤ K₄ := by
    have hreg : Reg (th R) σ (s, Fin.append (-s) u) := by
      refine ⟨fun j => ?_, fun j => ?_⟩
      · exact lt_of_le_of_lt (hs j) (by linarith [th_pos' R])
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · simp only [Fin.append_left, Pi.neg_apply, neg_re]
          have := abs_le.1 (hs j); linarith [th_pos' R]
        · simp only [Fin.append_right, hu, line, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im]
          linarith [th_pos' R]
    exact (norm_nonneg _).trans (hG1b σ _ (le_trans hθ0 hθσ) (by linarith) hreg)
  obtain ⟨hmono, hpos⟩ := Cst_mono hPl cc.1 m' R hm' Kp K₄ (th R) σ θ B hKp hK₄0 (th_pos' R) hδ
  have hYa : Y ^ (-(B - σ - θ - 1 + th R / 2)) ≤ Y ^ (σ + θ + 1 - B) :=
    Real.rpow_le_rpow_of_exponent_le hY (by linarith [th_pos' R])
  have hYn : 0 ≤ Y ^ (-(B - σ - θ - 1 + th R / 2)) := Real.rpow_nonneg hY0.le _
  calc _ ≤ Cst (B := base T) cc.1 m' Kp K₄ (th R) σ θ B * Y ^ (-(B - σ - θ - 1 + th R / 2)) := hcore.2
    _ ≤ Cst (B := base T) cc.1 R Kp K₄ (th R) σ θ B * Y ^ (-(B - σ - θ - 1 + th R / 2)) := by gcongr
    _ ≤ Cst (B := base T) cc.1 R Kp K₄ (th R) σ θ B * Y ^ (σ + θ + 1 - B) := by gcongr

end ArtinGaloisProofs.MeanTailBound
