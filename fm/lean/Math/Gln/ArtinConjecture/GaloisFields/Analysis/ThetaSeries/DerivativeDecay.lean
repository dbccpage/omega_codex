import Gln.ArtinConjecture.GaloisFields.Analysis.ThetaSeries.IteratedDerivativeNorm
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K ArtinGalois.Z ArtinGalois.QuotientStokesForms
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.z6thd

theorem ite_eq_min {r : ℝ} (hr : 0 < r) (n : ℕ) : (if r ≤ 1 then r ^ n else (r ^ n)⁻¹) = min r r⁻¹ ^ n := by
  split_ifs with h
  · rw [min_eq_left (h.trans ((one_le_inv₀ hr).2 h))]
  · have : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ (not_le.mp h)
    rw [min_eq_right (by linarith), inv_pow]

theorem cst_nonneg (k : ℕ) : 0 ≤ cst k := by
  induction k with
  | zero => simp [cst]
  | succ j ih => simp only [cst]; positivity

theorem thD (h1a : T1a) (h1b : ThetaDecayAtZero) (hH : HolomorphicImpliesSmooth) : ArtinGalois.OmegaClosedThetaDecay.ThD := by
  intro J _ _ _ α hα
  have hopen : IsOpen (Dom J ×ˢ (Set.univ : Set (J → J → J → ℂ))) := ArtinGaloisProofs.ThetaSmoothness.dom_open.prod isOpen_univ
  have hholo : ContDiffOn ℂ ∞ (fun z : (J → J → ℂ) × (J → J → J → ℂ) => theta α z.1 z.2)
      (Dom J ×ˢ Set.univ) := hH _ _ _ hopen (h1a J α hα).1
  refine ⟨hholo.restrict_scalars ℝ, ?_⟩
  intro C hC hCc k M b
  obtain ⟨δ0, hδ0, hsubδ⟩ := hCc.exists_cthickening_subset_open ArtinGaloisProofs.ThetaSmoothness.dom_open hC
  set δ := min δ0 1 with hδdef
  have hδ : 0 < δ := lt_min hδ0 one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hC'sub : Metric.cthickening δ C ⊆ Dom J := (Metric.cthickening_mono (min_le_left _ _) C).trans hsubδ
  have hC'c : IsCompact (Metric.cthickening δ C) := hCc.cthickening
  obtain ⟨K, hK0, hK⟩ := ArtinGaloisProofs.ThetaSmoothness.theta_bound h1a h1b hα hC'sub hC'c (M + k)
  set B : ℝ := |b| + 1 with hB
  have hB0 : 0 < B := by positivity
  refine ⟨cst k * (K * (1 + B) ^ Fintype.card J) / δ ^ k, fun H hH A hA r hr => ?_⟩
  set q := min r 1 with hq
  have hq0 : 0 < q := lt_min hr one_pos
  set m := min r r⁻¹ with hm
  have hm0 : 0 ≤ m := le_min hr.le (inv_pos.2 hr).le
  have hmq : m ≤ q := by
    refine le_min (min_le_left _ _) ?_
    rcases le_or_gt r 1 with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (inv_lt_one_of_one_lt₀ h).le
  set ρ := δ * q with hρdef
  have hρ : 0 < ρ := mul_pos hδ hq0
  have hρ1 : ρ ≤ 1 := by
    have : δ * q ≤ 1 * 1 := mul_le_mul hδ1 (min_le_right _ _) hq0.le zero_le_one
    linarith
  set S : ℝ := K * (1 + B) ^ Fintype.card J * m ^ (M + k) with hSdef
  have hball : ∀ z ∈ Metric.closedBall ((r • H, A) : (J → J → ℂ) × (J → J → J → ℂ)) ρ,
      z ∈ Dom J ×ˢ (Set.univ : Set (J → J → J → ℂ)) ∧ ‖theta α z.1 z.2‖ ≤ S := by
    intro z hz
    rw [Metric.mem_closedBall, Prod.dist_eq] at hz
    have hz1 : dist z.1 (r • H) ≤ ρ := (le_max_left _ _).trans hz
    have hz2 : dist z.2 A ≤ ρ := (le_max_right _ _).trans hz
    set H2 := r⁻¹ • z.1 with hH2
    have hzH : z.1 = r • H2 := by rw [hH2, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    have hdist : dist H2 H ≤ δ := by
      have e : H2 - H = r⁻¹ • (z.1 - r • H) := by
        rw [hH2, smul_sub, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
      rw [dist_eq_norm, e, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr), ← dist_eq_norm]
      calc r⁻¹ * dist z.1 (r • H) ≤ r⁻¹ * ρ := by gcongr
        _ ≤ δ := by
          rw [inv_mul_le_iff₀ hr]
          have := mul_le_mul_of_nonneg_left (min_le_left r 1) hδ.le
          linarith
    have hH2C : H2 ∈ Metric.cthickening δ C := Metric.mem_cthickening_of_dist_le H2 H δ C hH hdist
    have hz2n : ‖z.2‖ ≤ B := by
      have h1 := norm_le_insert' z.2 A
      rw [← dist_eq_norm] at h1
      have h2 : ‖A‖ ≤ |b| := hA.trans (le_abs_self b)
      linarith
    refine ⟨⟨?_, trivial⟩, ?_⟩
    · rw [hzH]; exact ArtinGaloisProofs.ThetaSmoothness.dom_smul (hC'sub hH2C) hr
    · rw [hzH]
      have := hK H2 hH2C z.2 r hr
      rw [ite_eq_min hr] at this
      refine this.trans ?_
      rw [hSdef]
      gcongr
  have hp : ((r • H, A) : (J → J → ℂ) × (J → J → J → ℂ)) ∈ Dom J ×ˢ (Set.univ : Set (J → J → J → ℂ)) :=
    ⟨ArtinGaloisProofs.ThetaSmoothness.dom_smul (hC hH) hr, trivial⟩
  have hcd : ContDiffAt ℂ k (fun z : (J → J → ℂ) × (J → J → J → ℂ) => theta α z.1 z.2) (r • H, A) :=
    (hholo.contDiffAt (hopen.mem_nhds hp)).of_le (by exact_mod_cast le_top)
  rw [norm_real_iter k hcd]
  have hmain := iter_le k hopen hholo hρ (fun z hz => (hball z hz).1) (fun z hz => (hball z hz).2)
  have hcst : 0 ≤ cst k := cst_nonneg k
  refine hmain.trans ?_
  have hmk : m ^ k / q ^ k ≤ 1 := div_le_one_of_le₀ (pow_le_pow_left₀ hm0 hmq k) (by positivity)
  calc cst k * S / ρ ^ k = cst k * (K * (1 + B) ^ Fintype.card J) / δ ^ k * m ^ M * (m ^ k / q ^ k) := by
        rw [hSdef, hρdef, mul_pow, pow_add]; field_simp
    _ ≤ cst k * (K * (1 + B) ^ Fintype.card J) / δ ^ k * m ^ M * 1 := by gcongr
    _ = _ := mul_one _

end ArtinGaloisProofs.z6thd
