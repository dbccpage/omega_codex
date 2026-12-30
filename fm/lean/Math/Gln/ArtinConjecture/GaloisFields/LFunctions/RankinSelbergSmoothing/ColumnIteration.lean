import Gln.ArtinConjecture.GaloisFields.LFunctions.LatticeAverages.IteratedIdentity
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Matrix Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.ColumnSmoothingIdentity
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.WhittakerUnipotentIntegral₂ ArtinGaloisProofs.a5x_iter
variable {x : LocalCorrespondence.LF} {n r : ℕ}

set_option maxHeartbeats 800000 in
theorem whittakerUnipotentIntegral_iterate_columns (hA : WhittakerOrbitalStep) (hwh : WhittakerAverageMemModel) (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (n r : ℕ) (hrn : r < n)
    (V₀ : Set (Matrix (Fin n) (Fin n) x.K)) (hV : V₀ ∈ 𝓝 1) : ∃ L₀ : ℕ, ∀ (σ : LocalCorrespondence.Irr x n), ∀ W ∈ σ.Wh D.ψ,
    (∀ g h : x.G n, h.val ∈ V₀ → W (g * h) = W g) → ∀ (lv : ℕ → ℕ), L₀ ≤ lv 0 →
    (∀ i, lv i + L₀ ≤ lv (i + 1)) → ∀ a : x.G r,
    WhittakerUnipotentIntegral D n r r (fun g => LocalCorrespondence.ev W (g.val * upperLeftBlockEmbed n a.val)) =
      ((‖a.val.det‖ : ℝ) : ℂ) ^ (n - r - 1) *
        WhittakerUnipotentIntegral D n r (n - 1) (fun g => LocalCorrespondence.ev (iteratedColumnAverage D n r lv W) (g.val * upperLeftBlockEmbed n a.val)) := by
  obtain ⟨η, hη, hηV⟩ := nhds_ball hV
  obtain ⟨ρ, hρ, hψ1, hψ2⟩ := level D
  set δ : ℝ := min (min η ρ) (1 / 2) with hδdef
  have hδ : 0 < δ := lt_min (lt_min hη hρ) one_half_pos
  have hδ1 : δ < 1 := (min_le_right _ _).trans_lt one_half_lt_one
  have hδη : δ ≤ η := (min_le_left _ _).trans (min_le_left _ _)
  have hq1 : 1 < (x.q : ℝ) := SymplecticTransfer.one_lt_residueCard₇ x.v
  obtain ⟨L₀, hL₀⟩ := pow_unbounded_of_one_lt (ρ / δ) hq1
  refine ⟨L₀, fun σ W hW hinv lv h0 hstep a => ?_⟩
  let e : ℕ → ℕ := fun i => if i = 0 then 0 else lv (i - 1)
  let Fi : ℕ → x.G n → ℂ := fun i =>
    (List.range i).foldl (fun Ψ i => columnAverage D n r (r + 1 + i) (lv i) Ψ) W
  have hFsucc : ∀ i, Fi (i + 1) = columnAverage D n r (r + 1 + i) (lv i) (Fi i) := fun i => by
    simp [Fi, List.range_succ]
  have hFW : ∀ i, Fi i ∈ σ.Wh D.ψ := fun i => by
    induction i with
    | zero => exact hW
    | succ i ih => rw [hFsucc]; exact (hwh x D n σ _ ih).1 _ _ _
  have he : ∀ i, e i + L₀ ≤ lv i := fun i => by
    induction i with
    | zero => simp only [e, if_true]; omega
    | succ i ih =>
      simp only [e, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      exact hstep i
  have hP1 : (1 : ℝ) ≤ 1 := le_rfl
  have hinvI : ∀ i, i < n - r → Inv r (r + i) δ 1 ((x.q : ℝ) ^ e i) (Fi i) := by
    intro i hi
    induction i with
    | zero =>
      intro g h hh
      exact hinv g h (hηV _ fun i j => ((hh i j).2.2.2.2).trans hδη)
    | succ i ih =>
      rw [hFsucc, show e (i + 1) = lv i from rfl, show r + (i + 1) = r + 1 + i by omega]
      exact col_inv D (c₀ := r + i) (by omega) (by omega) (by omega) hδ hδ1 hP1
        (one_le_pow₀ hq1.le) (pow_le_pow_right₀ hq1.le (le_trans (by omega) (he i))) (ih (by omega))
  have hstep' : ∀ i, r + i + 1 < n →
      WhittakerUnipotentIntegral D n r (r + i) (fun g => LocalCorrespondence.ev (Fi i) (g.val * upperLeftBlockEmbed n a.val)) = ((‖a.val.det‖ : ℝ) : ℂ) *
        WhittakerUnipotentIntegral D n r (r + (i + 1)) (fun g => LocalCorrespondence.ev (Fi (i + 1)) (g.val * upperLeftBlockEmbed n a.val)) := by
    intro i hi
    have h1 : ρ / (x.q : ℝ) ^ lv i ≤ δ / ((x.q : ℝ) ^ e i * 1) := by
      rw [mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
      calc ρ * (x.q : ℝ) ^ e i ≤ δ * (x.q : ℝ) ^ L₀ * (x.q : ℝ) ^ e i := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [mul_comm δ]; exact ((div_lt_iff₀ hδ).1 hL₀).le
        _ ≤ δ * (x.q : ℝ) ^ lv i := by
            rw [mul_assoc, ← pow_add]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq1.le (by linarith [he i])) hδ.le
    rw [whittakerUnipotentIntegral_succ_column hA D hρ hψ1 hψ2 (hFW i) hi hδ.le hP1 (one_le_pow₀ hq1.le) (hinvI i (by omega)) h1 a, hFsucc,
      show r + (i + 1) = r + i + 1 by omega, show r + 1 + i = r + i + 1 by omega]
  have htel : ∀ i, r + i < n → WhittakerUnipotentIntegral D n r r (fun g => LocalCorrespondence.ev W (g.val * upperLeftBlockEmbed n a.val)) =
      ((‖a.val.det‖ : ℝ) : ℂ) ^ i * WhittakerUnipotentIntegral D n r (r + i) (fun g => LocalCorrespondence.ev (Fi i) (g.val * upperLeftBlockEmbed n a.val)) := by
    intro i hi
    induction i with
    | zero => simp [Fi]
    | succ i ih => rw [ih (by omega), hstep' i (by omega), pow_succ, mul_assoc]
  obtain ⟨k, rfl⟩ : ∃ k, n = r + k + 1 := ⟨n - r - 1, by omega⟩
  rw [htel k (by omega), show r + k + 1 - r - 1 = k by omega, show r + k + 1 - 1 = r + k by omega]
  simp only [iteratedColumnAverage, Fi, show r + k + 1 - r - 1 = k by omega]

end ArtinGaloisProofs.ColumnSmoothingIdentity
