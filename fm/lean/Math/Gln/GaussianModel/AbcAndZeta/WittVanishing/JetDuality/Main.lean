import Gln.GaussianModel.AbcAndZeta.WittVanishing.JetDuality.Annihilator
import Gln.GaussianModel.AbcAndZeta.WittVanishing.JetDuality.WittAction.BlockSplitting
import Gln.GaussianModel.AbcAndZeta.WittVanishing.DigitHeight.DigitUniformTuple
import Gln.GaussianModel.AbcAndZeta.WittVanishing.JetDuality.Cell
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open Function NumberField DigitHeight DigitWeight ModP WittJet Discrete EuclideanCone
open PadicInt (toZModPow zmod_cast_comp_toZModPow)
open scoped NNReal

open LocalComparison CatZeroCone MetricLattice in
theorem ModP.SpectralMeasure.exists_le_relVal_highSpan {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
    {W : GaussianModel K} [W.IsModP p] (S : SpectralMeasure W p) {γ : Profile} {ι : Type}
    [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} [Nonempty (WittIndex dep)] {P : Margins}
    {E : SampleSpace → WittIndex dep ⊕ WittIndex dep → ZMod (p ^ P.n)} (hE : Uniform E)
    (H : DistributionModel p dep W.M P)
    (x_eq : ∀ β z, H.x β (.ofPadicInt p K z) = S.filtration _ (.onLowDigits (blockDepth dep β) γ)
      fun ω => E ω (.inl β) + toZModPow _ z * E ω (.inr β))
    (y_eq : ∀ β, H.y β = S.filtration _ (.onAllDigits γ) (E · (.inr β)))
    (digit : S.HasStandardDigit γ P.σ) :
    ∃ c : _ ⊕ _ → Fin (P.ρ ^ 2), letI a (α) := gridLevel P.ρ (c α) * (10 * P.Δ)
      ∀ k ≤ P.Δ / 8, ∀ k' ≤ P.Δ / 8, P.relLowerBound ≤ relVal
        ((H.translate (-a ∘ .inl) (-a ∘ .inr)).distributionsAt .univ 0 0)
        (H.translate (fun β => k - a (.inl β)) fun β => k' - a (.inr β)).highSpan := by
  have hP := H.isAdmissible
  let ζ (β) := S.filtration P.n (.onLowDigits (blockDepth dep β) γ)
  let x (β) := ζ β (E · (.inl β))
  let y (β) := S.filtration _ (.onAllDigits γ) (E · (.inr β))
  let l (β) := ζ β fun ω => E ω (.inl β) + p ^ (β.2 : ℕ) * E ω (.inr β)
  have x_zero (β) : H.x β 0 = x β := by simpa using x_eq β 0
  have x_last (β) : H.x β (lastPoint p β) = l β := by simpa using! x_eq β (p ^ (β.2 : ℕ))
  obtain ⟨c, cell⟩ := S.exists_cell_probability_ge hE hP H.depth_le H.card_le digit
  let a (α) := gridLevel P.ρ (c α) * (10 * P.Δ)
  let V := ⨅ α, (Sum.elim x y α).step (a α)
  let J := ⨆ β, (l β).step (a (.inl β) - P.N) ⊔
    (x β ∔ y β).step (a (.inl β) + a (.inr β) + P.Δ / 8)
  let block (β) := pair (E · (.inl β)) (E · (.inr β))
  have reads {β a D} (hD : Uniform D) (known : D.FactorsThrough (block β)) :
      DependsOnVar (S.filtration P.n a D) (block β) := (CenteredFamily.dependsOnVar _ hD).mono known
  have hx (β) : DependsOnVar (x β) _ := reads (hE.apply _) (factorsThrough_pair_left ..)
  have hy (β) : DependsOnVar (y β) _ := reads (hE.apply _) (factorsThrough_pair_right ..)
  have hl (β) : DependsOnVar (l β) (block β) :=
    reads ((hE.blocks.apply β).shear _).fst fun _ _ eq => congr(($eq).1 + _ * ($eq).2)
  have distrib := calc J ⊓ V
    _ ≤ (⨅ β, (x β).step (a (.inl β))) ⊓ J :=
      le_inf (inf_le_of_right_le (iInf_mono' fun β => ⟨.inl β, le_rfl⟩)) inf_le_left
    _ ≤ ⨆ β, (x β ∔ l β).step (a (.inl β) + (a (.inl β) - P.N)) ⊔
        (x β ∔ y β).step (a (.inl β) + a (.inr β) + P.Δ / 8) :=
      iInf_step_inf_iSup_step_le hE.blocks hx hl (fun β => (hx β).coneAdd (hy β))
        (fun β => S.inner_coneAdd_pow_mul γ (H.depth_le β) (hE.blocks.apply β)) ..
  let Y := ⨆ β, (y β).step (p ^ (P.a + 1) / 2)
  have rare : relVal Y ⊥ ≤ P.relLowerBound := hP.relVal_iSup_step_le H.card_le fun β => by
    simp [y, ← digit.norm_eq, ← inner_self, S.inner_filtration]
  have large := calc 2 * P.relLowerBound
    _ ≤ relVal V (J ⊓ V) := cell.trans (relVal_mono le_rfl distrib)
    _ = relVal V J := relVal_inf_eq_of_le le_rfl _
    _ ≤ relVal V (Y ⊔ J) + relVal (Y ⊔ J) J := relVal_triangle ..
    _ ≤ relVal V (Y ⊔ J) + P.relLowerBound := by
      grw [relVal_sup_eq_of_le le_rfl, relVal_mono (le_refl Y) (bot_le (a := J)), rare]
  refine ⟨c, fun k hk k' hk' => ?_⟩
  set X := H.translate (fun β => k - a (.inl β)) fun β => k' - a (.inr β)
  have corner : (H.translate (-a ∘ .inl) (-a ∘ .inr)).distributionsAt .univ 0 0 = V := by
    simp [V, DistributionModel.distributionsAt, DistributionModel.window, x_zero, y_eq, y,
      RealFiltration.step_translate, iInf_sum, Finset.inf_univ_eq_iInf, inf_comm]
  have span : X.highSpan ≤ Y ⊔ J := by
    have Δ_pos := hP.one_le_Δ
    have y_le (β) : p ^ (P.a + 1) / 2 ≤ p ^ (P.a + 1) - (k' - a (.inr β)) := by
      have a_le := calc |a (.inr β)|
        _ ≤ P.ρ ^ 2 / 2 ^ 31 * (10 * P.Δ) := by
            grw [abs_mul, abs_gridLevel_le, abs_of_pos (by positivity)]
        _ = P.ρ * P.N := by
            simp only [Margins.N, Margins.Δ]
            field
      linarith [hP.mul_add_le_pow_div_two, hP.margin_le_N, H.ten_mul_delta_le_margin, neg_le_of_abs_le a_le]
    simp only [DistributionModel.highSpan, DistributionModel.highPart,
      DistributionModel.total, X, DistributionModel.translate, x_zero, x_last, y_eq,
      RealFiltration.translate_coneAdd_translate, RealFiltration.step_translate]
    rw [← iSup_sup_eq]
    exact iSup_mono fun β => sup_le_sup ((y β).antitone_step (y_le β)) <|
      sup_le_sup ((l β).antitone_step (by linarith)) ((x β ∔ y β).antitone_step (by linarith))
  rw [corner]
  linarith [relVal_mono (le_refl V) span]

theorem ModP.SpectralMeasure.piFiltration_eq_coneSum_smul {K : Type} [Field K] {p : ℕ}
    [Fact p.Prime] {W : GaussianModel K} [W.IsModP p] (S : SpectralMeasure W p) (γ : Profile)
    {m : ℕ} {σ B : Type} [Fintype σ] [DecidableEq σ] [Fintype B] [DecidableEq B]
    {d : B → ℕ} {E : SampleSpace → σ → ZMod (p ^ m)} (hE : Uniform E) (hd : ∀ β, d β ≤ m)
    (i : B ↪ σ) {a : B → ℝ≥0} {A : σ → DigitProfile} (zero : ∀ α ∉ Set.range i, A α = 0)
    (eq : ∀ β, A (i β) = a β • .onLowDigits (d β) γ) :
    S.piFiltration m A E = coneSum .univ fun β =>
      a β • S.filtration (d β) (.onAllDigits γ) (reduction p (d β) ∘ (E · (i β))) := by
  rw [← i.extend_comp_zero zero, piFiltration_extend _ i _ hE,
    piFiltration_eq_coneSum _ _ _ (E := (E · ∘ i)) (hE.subfamily i.injective)]
  refine coneSum_congr fun β _ => ?_
  rw [comp_apply, eq, filtration_smul, CenteredFamily.nnreal_smul_apply]
  exact congrArg _ (filtration_onLowDigits_apply _ (hd β) _ (hE.apply (i β)))

theorem ModP.SpectralMeasure.HasStandardDigit.smul {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
    {W : GaussianModel K} [W.IsModP p] {S : SpectralMeasure W p} {γ : Profile} {σ : ℝ}
    (h : S.HasStandardDigit γ σ) {q : ℝ≥0} (ne : q ≠ 0) : S.HasStandardDigit (q • γ) (q * σ) where
  norm_eq := show ‖S.filtration 1 (q • .onAllDigits γ)‖ = _ by
    simp [filtration_smul, EuclideanCone.norm_smul, h.norm_eq]
  le_relVal Z := by
    have level : -(q * σ / 2 ^ 27) / q = -(σ / 2 ^ 27) := by field
    rw [← smul_filtration_onAllDigits, RealFiltration.step_smul ne, level]
    exact h.le_relVal Z

namespace FiltrationCone

open SpectralMeasure LocalComparison FastGrowingBounds MetricLattice

section Blocks

variable {F : Type} [Field F] [NumberField F] (S : FiltrationCone F) (k : Stage F) {n : ℕ}
    {B : Type}
  [Fintype B] [DecidableEq B] {d : B → ℕ} {E : SampleSpace → B ⊕ B → ZMod (k.2.p ^ k.1)}

theorem digitFiltrationModP_ofBlocks_zero_right (n_le : n ≤ k.1) (hd : ∀ β, d β ≤ n)
    (hE : Uniform E)
    (a : B → ℝ≥0) : S.digitFiltrationModP k (ofBlocks n d a 0 ·) E = coneSum .univ fun β =>
      a β • (S.spectralMeasure k).filtration (d β) (.onAllDigits bandProfile)
        (reduction _ (d β) ∘ (E · (.inl β))) :=
  (S.spectralMeasure k).piFiltration_eq_coneSum_smul bandProfile hE (fun β => (hd β).trans n_le) .inl
    (zero := by simp) (eq := fun β => by simp [coe_low (hd β)])

theorem digitFiltrationModP_ofBlocks_zero_left (n_le : n ≤ k.1) (hE : Uniform E) (b : B → ℝ≥0) :
    S.digitFiltrationModP k (ofBlocks n d 0 b ·) E = coneSum .univ fun β =>
      b β • (S.spectralMeasure k).filtration n (.onAllDigits bandProfile)
        (reduction _ n ∘ (E · (.inr β))) :=
  (S.spectralMeasure k).piFiltration_eq_coneSum_smul bandProfile hE (fun _ => n_le) .inr
    (zero := by simp) (eq := fun _ => by simp [coe_low])

end Blocks

theorem exists_jetDuality {F : Type} [Field F] [NumberField F] (S : FiltrationCone F) (k : Stage F)
    {P : Margins} (hP : P.IsAdmissible k.2.p) (σ_eq : P.σ = k.2.p ^ P.a * dyadicScale k.1)
    (n_le : P.n ≤ k.1) (standard : (S.spectralMeasure k).HasStandardDigit bandProfile 1)
    {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
    (card_eq : Fintype.card (WittIndex dep) = P.b) (dep_le : ∀ l, dep l ≤ P.n)
    {E : SampleSpace → WittIndex dep ⊕ WittIndex dep → ZMod (k.2.p ^ k.1)} (hE : Uniform E)
    (z : ι → ℤ_[k.2.p]) :
    let ζ (w : ι → ℤ_[k.2.p]) (a b) := S.digitFiltrationModP k (ofBlocks P.n (blockDepth dep) a b ·)
      (shear (toZModPow k.1 <| w ·.1) ∘ E)
    ∃ c : _ ⊕ _ → Fin (P.ρ ^ 2), letI a (α) := gridLevel P.ρ (c α)
      Nonempty (WittVanishing.JetDuality k.2.p dep (P.ρ / 2 ^ 31) P.b (10 * P.Δ)
        ⟨fun w β => ζ w (Pi.single β 1) 0, ζ 0 0, a ∘ .inl, a ∘ .inr, P.ρ / 2⟩ z
        (P.relLowerBound / (40 * P.ρ))) := by
  intro ζ
  let D := S.spectralMeasure k
  let σ : ℝ≥0 := k.2.p ^ P.a * D.scale
  replace σ_eq : P.σ = σ := by simp [σ_eq, σ, D]
  have ne_zero : σ ≠ 0 := by simpa [σ_eq] using hP.σ_pos.ne'
  have depth_le (β : WittIndex dep) : blockDepth dep β ≤ P.n :=
    (blockDepth_le β).trans (dep_le β.1)
  let G (w : ι → ℤ_[k.2.p]) := shear (toZModPow k.1 <| w ·.1) ∘ E
  have uniform (w) : Uniform fun ω α => reduction k.2.p P.n (G w ω α) :=
    (hE.comp_linearEquiv _).comp (.piMap fun _ => isBalanced_reduction n_le)
  have full (μ) : (D.scale • bandProfile) μ = 0 ∨ ((D.scale • bandProfile) μ : ℝ) = D.scale * μ := by
    by_cases mem : μ ∈ Set.Ioc 2⁻¹ (3 / 2) <;>
      simp [← NNReal.coe_eq_zero, band_eq_indicator_Ioc, mem, -Set.mem_Ioc]
  obtain ⟨H, x_eq, y_eq⟩ := D.exists_distributionModel (uniform z) full hP card_eq.le depth_le
  simp only [smul_smul] at x_eq y_eq
  have scaled : D.HasStandardDigit (σ • bandProfile) P.σ := by simpa [σ_eq] using standard.smul ne_zero
  have : Nonempty (WittIndex dep) := Fintype.card_pos_iff.1 (hP.b_pos.trans_eq card_eq.symm)
  obtain ⟨c, large⟩ := D.exists_le_relVal_highSpan (uniform z) H x_eq y_eq scaled
  let digits (d w α) := D.filtration d (.onAllDigits bandProfile) (reduction _ d ∘ (G w · α))
  have ζ_left (w a) : ζ w a 0 = coneSum .univ fun β => a β • digits (blockDepth dep β) w (.inl β) :=
    S.digitFiltrationModP_ofBlocks_zero_right k n_le depth_le (hE.comp_linearEquiv _) a
  have ζ_right (b) : ζ 0 0 b = coneSum .univ fun β => b β • digits P.n 0 (.inr β) :=
    S.digitFiltrationModP_ofBlocks_zero_left k n_le (hE.comp_linearEquiv _) b
  have slide (w β ω) : reduction _ P.n (G z ω (.inl β)) + toZModPow _ (w β.1 - z β.1) *
      reduction _ P.n (G z ω (.inr β)) = reduction k.2.p P.n (G w ω (.inl β)) := by
    simp [G, ← zmod_cast_comp_toZModPow _ _ n_le, reduction_eq_castHom n_le, sub_mul,
      -ZMod.castHom_apply]
  have x_scaled (w : ι → _) (β) := calc H.x β (.ofPadicInt _ _ (w β.1 - z β.1))
    _ = D.filtration P.n (.onLowDigits (blockDepth dep β) (σ • bandProfile))
        fun ω => reduction _ P.n (G w ω (.inl β)) := by simp only [x_eq, slide, σ, D]
    _ = σ • digits (blockDepth dep β) w (.inl β) := by
        rw [D.filtration_onLowDigits_apply (depth_le β) _ ((uniform w).apply (.inl β))]
        simp only [digits, smul_filtration_onAllDigits, comp_def, reduction_reduction (depth_le β)]
    _ = σ • ζ w (Pi.single β 1) 0 := by rw [ζ_left, coneSum_single_smul]
  have y_scaled (β) := calc H.y β
    _ = D.filtration P.n (.onAllDigits (σ • bandProfile)) fun ω => reduction _ P.n (E ω (.inr β)) := y_eq β
    _ = σ • digits P.n 0 (.inr β) := (D.smul_filtration_onAllDigits σ _).symm
    _ = σ • ζ 0 0 (Pi.single β 1) := by rw [ζ_right, coneSum_single_smul]
  have sum (b) : ζ 0 0 b = coneSum .univ fun β => b β • ζ 0 0 (Pi.single β 1) := by
    simp only [ζ_right, coneSum_single_smul]
  refine ⟨c, ⟨H.jetDuality card_eq rfl (fun w β l => ?x_step) (fun β l => ?y_step) sum ?corner⟩⟩
  case x_step => rw [x_scaled, RealFiltration.step_smul ne_zero, σ_eq]
  case y_step => rw [y_scaled, RealFiltration.step_smul ne_zero, σ_eq]
  case corner => simpa using! large

end FiltrationCone

