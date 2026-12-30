import Gln.ArtinConjecture.GaloisFields.LFunctions.TruncatedMean.WeightBound
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.MeanCutContour
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.AsaiFamilyMasses

variable {B : Base} (W : TowerWithFamilies B) (i : W.Fam)

theorem strip_open {m : ℕ} (lo hi : ℝ) : IsOpen {u : Fin m → ℂ | ∀ a, lo < (u a).re ∧ (u a).re < hi} := by
  have he : {u : Fin m → ℂ | ∀ a, lo < (u a).re ∧ (u a).re < hi} =
      ⋂ a, ({u : Fin m → ℂ | lo < (u a).re} ∩ {u | (u a).re < hi}) := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff]
  rw [he]
  exact isOpen_iInter_of_finite fun a =>
    (isOpen_lt continuous_const (continuous_re.comp (continuous_apply a))).inter
      (isOpen_lt (continuous_re.comp (continuous_apply a)) continuous_const)

theorem core {m m' : ℕ} (π : Fin m → B.Form) (π' : Fin m' → B.Form) {θ Kd : ℝ} (hC : Cv W π θ Kd)
    (hθ1 : θ ≤ 1) (hq : ∀ v, 1 ≤ B.q v) (hfinμ : ∀ L : ℝ, {μ : B.P →₀ ℕ | (len μ : ℝ) ≤ L}.Finite)
    [IsFiniteMeasure W.μK] (hp : ∀ p : B.P, nm (bar p) = nm p ∧ 2 ≤ nm p)
    (hFt : ∀ t : ℕ, ∃ F : Finset B.P, ∀ p : B.P, p ∈ F ↔ (nm p : ℝ) ≤ t)
    (x : Fin m → ℂ) (ep : Fin m → ℂ → ℂ) (hep : ∀ a, Differentiable ℂ (ep a)) (Bl : ℝ) (hB : 1 ≤ Bl)
    (c₀ : Fin m → ℝ) (hc₀ : ∀ a, 0 < c₀ a)
    (hlow : ∀ a (z : ℂ), 0 ≤ z.re → z.re ≤ max 2 Bl + 1 → c₀ a ≤ ‖ep a z‖)
    (Y : ℝ) (hY : 1 ≤ Y) (ϑ : ℝ)
    (hex : ∀ (f : W.K → ℂ) (l : ℝ), 1 ≤ l → f ∈ W.LenK i l →
      ∃ G, IsMean W ϑ i f π' (fun a => B.star (π' a)) G)
    (hT : ∀ (f : W.K → ℂ) (l : ℝ), 1 ≤ l → f ∈ W.LenK i l → ∀ z : (Fin m' → ℂ) × (Fin m' → ℂ), Reg ϑ 0 z →
      Tendsto (fun t : ℕ => W.meanTr i f t
        (∑ j, sh (W.dat (B.star (π' j))) (z.2 j) - ∑ a, sh (W.dat (π' a)) (z.1 a))) atTop
        (𝓝 (W.placewiseMean i f (∑ j, sh (W.dat (B.star (π' j))) (z.2 j) - ∑ a, sh (W.dat (π' a)) (z.1 a)))))
    (s : Fin m' → ℂ) {σ : ℝ} (hσ : 0 ≤ σ) (hreg : Reg ϑ σ (s, -s)) :
    ContinuedMean W ϑ i (fun g => ((2 * Real.pi : ℂ) ^ m)⁻¹ * ∫ t, wtG W π x ep (line 2 t) *
        cut (QuadraticExpSeries fun p h => W.x i p h) (∑ a, sh (W.dat (π a)) (line 2 t a)) Y g) π' s =
      ((2 * Real.pi : ℂ) ^ m)⁻¹ * ∫ t, wtG W π x ep (line Bl t) *
        ContinuedMean W ϑ i (fun g => cut (QuadraticExpSeries fun p h => W.x i p h) (∑ a, sh (W.dat (π a)) (line Bl t a)) Y g) π' s := by
  have hY0 : 0 < Y := by linarith
  set L : ℝ := Real.exp 1 * Y with hLdef
  have hL1 : 1 ≤ L := by
    have := Real.add_one_le_exp (1 : ℝ)
    nlinarith
  set Fs : Finset (B.P →₀ ℕ) := ((hfinμ L).toFinset).filter fun μ => ∀ p ∈ μ.support, pl p ∉ W.S with hFsdef
  have hFs : ∀ μ : B.P →₀ ℕ, (len μ : ℝ) < L → (∀ p ∈ μ.support, pl p ∉ W.S) → μ ∈ Fs := fun μ h1 h2 =>
    Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 h1.le, h2⟩
  set Φ : MvPowerSeries B.P (W.K → ℂ) := QuadraticExpSeries fun p h => W.x i p h with hΦ
  set φ : (B.P →₀ ℕ) → W.K → ℂ := fun μ => MvPowerSeries.coeff μ Φ with hφ
  set η : (B.P →₀ ℕ) → ℂ := fun μ => (η₀ (Real.log (len μ / Y)) : ℂ) with hη
  have hcut : ∀ u : Fin m → ℂ, (fun g => cut Φ (∑ a, sh (W.dat (π a)) (u a)) Y g) =
      ∑ μ ∈ Fs, (η μ * mono (∑ a, sh (W.dat (π a)) (u a)) μ) • φ μ := by
    intro u
    funext g
    rw [cut_expand W hq hY0 Fs hFs Φ _ (fun p hp => sum_sh_S W π u p hp)]
  have hφL : ∀ μ ∈ Fs, φ μ ∈ W.LenK i L := fun μ hμ => by
    have h1 := (Set.Finite.mem_toFinset _).1 (Finset.mem_filter.1 hμ).1
    exact lengthFiltration_mono₂ W i h1 (coeff_quadraticExpSeries_mem hq μ (Finset.mem_filter.1 hμ).2)
  have hφmb : ∀ μ ∈ Fs, Measurable (φ μ) ∧ ∃ M, ∀ g, ‖φ μ g‖ ≤ M := fun μ hμ => measurable_and_bounded_of_mem_lengthFiltration W i (hφL μ hμ)
  have hMC : ∀ c : (B.P →₀ ℕ) → ℂ, ContinuedMean W ϑ i (∑ μ ∈ Fs, c μ • φ μ) π' s =
      ∑ μ ∈ Fs, c μ * ContinuedMean W ϑ i (φ μ) π' s := by
    intro c
    refine continuedMean_sum_smul W i π' Fs c φ (fun μ hμ => hex _ L hL1 (hφL μ hμ)) (fun z hz => ?_) s hσ hreg
    exact compactMean_sum_smul W i hp hFt Fs c φ hφmb _ (fun μ hμ => hT _ L hL1 (hφL μ hμ) z hz)
      (hT _ L hL1 (Submodule.sum_mem _ fun μ hμ => Submodule.smul_mem _ _ (hφL μ hμ)) z hz)
  set κ : ℝ := max 2 Bl with hκ
  have hκ2 : 2 ≤ κ := le_max_left _ _
  have hκB : Bl ≤ κ := le_max_right _ _
  set U : Set (Fin m → ℂ) := {u | ∀ a, 1 - θ / 2 < (u a).re ∧ (u a).re < κ + 1} with hU
  have hUo : IsOpen U := strip_open _ _
  have hth := hC.th
  have hne : ∀ u ∈ U, ∀ a, ep a (u a) ≠ 0 := fun u hu a => by
    have h := hlow a (u a) (by linarith [(hu a).1]) (hu a).2.le
    exact norm_pos_iff.1 (lt_of_lt_of_le (hc₀ a) h)
  have hdiff : ∀ μ, DifferentiableOn ℂ (Psi W π x ep (η μ) μ) U := fun μ =>
    psi_diff hC x ep hep U (fun u hu a => (hu a).1) hne (η μ) μ
  have hbd : ∀ μ, ∃ A : ℝ, ∀ u : Fin m → ℂ, (∀ a, 1 ≤ (u a).re ∧ (u a).re ≤ κ) →
      ‖Psi W π x ep (η μ) μ u‖ ≤ A * ∏ a, (1 + |(u a).im|) ^ (-2 : ℝ) := by
    intro μ
    obtain ⟨A, hA⟩ := psi_le hC x ep (κ := κ) (by linarith) c₀ hc₀ (η μ) μ
    exact ⟨A, fun u hu => hA u (fun a => ⟨by linarith [(hu a).1], by linarith [(hu a).1], (hu a).2⟩)
      (fun a => hlow a (u a) (by linarith [(hu a).1]) (by linarith [(hu a).2]))⟩
  have hint : ∀ μ (κ₀ : ℝ), 1 ≤ κ₀ → κ₀ ≤ κ → Integrable fun t => Psi W π x ep (η μ) μ (line κ₀ t) := by
    intro μ κ₀ h1 h2
    obtain ⟨A, hA⟩ := hbd μ
    refine line_int _ U (fun t a => ?_) (hdiff μ).continuousOn (A := A) fun t => ?_
    · rw [line_re]; constructor <;> linarith
    · have := hA (line κ₀ t) fun a => by rw [line_re]; exact ⟨h1, h2⟩
      simpa only [line_im] using this
  have hshift : ∀ μ, ∫ t, Psi W π x ep (η μ) μ (line 2 t) = ∫ t, Psi W π x ep (η μ) μ (line Bl t) := by
    intro μ
    obtain ⟨A, hA⟩ := hbd μ
    rcases le_total 2 Bl with h | h
    · refine (shift _ h U hUo (fun u hu a => ⟨by linarith [(hu a).1], by linarith [(hu a).2]⟩) (hdiff μ)
        fun u hu => hA u fun a => ⟨by linarith [(hu a).1], by linarith [(hu a).2]⟩).symm
    · exact shift _ h U hUo (fun u hu a => ⟨by linarith [(hu a).1], by linarith [(hu a).2]⟩) (hdiff μ)
        fun u hu => hA u fun a => ⟨by linarith [(hu a).1], by linarith [(hu a).2]⟩
  have hpt : ∀ (t : Fin m → ℝ) (κ₀ : ℝ) (g : W.K), wtG W π x ep (line κ₀ t) *
      cut Φ (∑ a, sh (W.dat (π a)) (line κ₀ t a)) Y g =
      ∑ μ ∈ Fs, Psi W π x ep (η μ) μ (line κ₀ t) * φ μ g := by
    intro t κ₀ g
    have h := congrFun (hcut (line κ₀ t)) g
    rw [h, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, Psi]
    ring
  have htest : (fun g => ((2 * Real.pi : ℂ) ^ m)⁻¹ * ∫ t, wtG W π x ep (line 2 t) *
      cut Φ (∑ a, sh (W.dat (π a)) (line 2 t a)) Y g) =
      ∑ μ ∈ Fs, (((2 * Real.pi : ℂ) ^ m)⁻¹ * ∫ t, Psi W π x ep (η μ) μ (line 2 t)) • φ μ := by
    funext g
    simp_rw [hpt _ 2 g]
    rw [integral_finsetSum _ fun μ _ => (hint μ 2 (by norm_num) hκ2).mul_const _]
    rw [Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [integral_mul_const, Pi.smul_apply, smul_eq_mul]
    ring
  rw [htest, hMC]
  have hrhs : ∀ t : Fin m → ℝ, wtG W π x ep (line Bl t) *
      ContinuedMean W ϑ i (fun g => cut Φ (∑ a, sh (W.dat (π a)) (line Bl t a)) Y g) π' s =
      ∑ μ ∈ Fs, Psi W π x ep (η μ) μ (line Bl t) * ContinuedMean W ϑ i (φ μ) π' s := by
    intro t
    rw [hcut (line Bl t), hMC, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp only [Psi]
    ring
  simp_rw [hrhs]
  rw [integral_finsetSum _ fun μ _ => (hint μ Bl hB hκB).mul_const _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [integral_mul_const, hshift μ]
  ring

end ArtinGaloisProofs.MeanCutContour
