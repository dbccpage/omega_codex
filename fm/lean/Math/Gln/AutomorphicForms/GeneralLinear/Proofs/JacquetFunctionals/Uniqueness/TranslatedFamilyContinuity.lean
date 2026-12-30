import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Uniqueness.Convolution
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.CellBounds.Main
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Estimates.TaylorBound

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UniquenessOpenCellFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem derivBound_mono_bound {m N : ℕ} {f : GL (Fin m) 𝕜 → ℂ} {B B' : ℝ} (h : PBk N f B) (hB : B ≤ B') : PBk N f B' := fun w hw x hx => (h w hw x hx).trans hB

theorem PBk_of_PBk_succ {m N : ℕ} {f : GL (Fin m) 𝕜 → ℂ} {B : ℝ} (h : PBk (N + 1) f B) : PBk N f B := fun w hw x hx => h w (hw.trans (Nat.le_succ _)) x hx

theorem derivBound_smul {m N : ℕ} {f : GL (Fin m) 𝕜 → ℂ} {B : ℝ} (h : PBk N f B) (c : ℂ) : PBk N (c • f) (‖c‖ * B) := fun w hw x hx => by
  rw [JacquetTaylorDividedDifference.wordDeriv_smul, Pi.smul_apply, norm_smul]
  exact mul_le_mul_of_nonneg_left (h w hw x hx) (norm_nonneg _)

theorem derivBound_add (k1b : LieDerivativeRules) (k1d : InducedSpaceStability) {m N : ℕ} {M : List CharacterEntry} {f f' : GL (Fin m) 𝕜 → ℂ} {B B' : ℝ} (hf : f ∈ NormalisedPrincipalSeries M) (hf' : f' ∈ NormalisedPrincipalSeries M) (h : PBk N f B) (h' : PBk N f' B') :
    PBk N (f + f') (B + B') := fun w hw x hx => by
  have := CellWordDerivatives.wordDeriv_smul_add k1b k1d hf hf' 1 w
  rw [one_smul, one_smul] at this
  rw [this, Pi.add_apply]
  exact (norm_add_le _ _).trans (add_le_add (h w hw x hx) (h' w hw x hx))

theorem smul_mem_inducedSpace (k1d : InducedSpaceStability) {m : ℕ} {M : List CharacterEntry} {f : GL (Fin m) 𝕜 → ℂ} (hf : f ∈ NormalisedPrincipalSeries M) (c : ℂ) : c • f ∈ NormalisedPrincipalSeries M := by
  have := (k1d 𝕜 m M f f hf hf).1 (c - 1)
  have e : (c - 1) • f + f = c • f := by rw [sub_smul, one_smul, sub_add_cancel]
  rwa [e] at this

theorem inducedSpace_sub_mem (k1d : InducedSpaceStability) {m : ℕ} {M : List CharacterEntry} {f f' : GL (Fin m) 𝕜 → ℂ} (hf : f ∈ NormalisedPrincipalSeries M) (hf' : f' ∈ NormalisedPrincipalSeries M) : f - f' ∈ NormalisedPrincipalSeries M := by
  have := (k1d 𝕜 m M f' f hf' hf).1 (-1)
  have e : (-1 : ℂ) • f' + f = f - f' := by rw [neg_smul, one_smul]; abel
  rwa [e] at this

theorem translate_right_mem_inducedSpace (k1d : InducedSpaceStability) {m : ℕ} {M : List CharacterEntry} {f : GL (Fin m) 𝕜 → ℂ} (hf : f ∈ NormalisedPrincipalSeries M) (g : GL (Fin m) 𝕜) : (fun x => f (x * g)) ∈ NormalisedPrincipalSeries M :=
  (k1d 𝕜 m M f f hf hf).2.2.2.2 g

theorem nr_self (m : ℕ) (L : List CharacterEntry) : IsNearExponentList m L 0 L := fun i _ => ⟨rfl, by simp⟩

theorem ur_mul_ur_eq_ur_add (x y : Fin n → 𝕜) : ur x * ur y = ur (x + y) := (JacquetUnipotentRow.main 𝕜 n).2.1 x y

theorem unipotentRow_zero₂ : ur (0 : Fin n → 𝕜) = 1 := by
  have := ur_mul_ur_eq_ur_add (0 : Fin n → 𝕜) 0
  rw [add_zero] at this
  exact mul_eq_left.mp this

theorem norm_firstRow_entry_le (x : Fin n → 𝕜) (a b : Fin (n + 1)) : ‖(if a = 0 then Fin.cases (motive := fun _ => 𝕜) 0 x b else 0 : 𝕜)‖ ≤ ‖x‖ := by
  split_ifs
  · induction b using Fin.cases with
    | zero => simp
    | succ b => exact norm_le_pi_norm x b
  · simp

theorem uni_ur (x : Fin n → 𝕜) : Uni (ur x) := by
  intro a b hab
  rw [(JacquetUnipotentRow.main 𝕜 n).1]
  by_cases ha : a = 0
  · have : b = 0 := le_antisymm (ha ▸ hab) (Fin.zero_le _)
    subst ha; subst this; simp
  · simp [ha]

theorem Bn_one_add_norm_ur (x : Fin n → 𝕜) : HasEntriesBoundedBy (1 + ‖x‖) (ur x) := by
  have h : ∀ (x : Fin n → 𝕜) a b, ‖(ur x).val a b‖ ≤ 1 + ‖x‖ := by
    intro x a b
    rw [(JacquetUnipotentRow.main 𝕜 n).1]
    refine (norm_add_le _ _).trans (add_le_add ?_ (norm_firstRow_entry_le x a b))
    split_ifs <;> simp
  intro a b
  refine ⟨h x a b, ?_⟩
  have : (ur x).inv = (ur (-x)).val := by rw [← (JacquetUnipotentRow.main 𝕜 n).2.2.1]; rfl
  rw [this]
  simpa using h (-x) a b

theorem norm_ur_sub_one_apply_le (x : Fin n → 𝕜) (a b : Fin (n + 1)) : ‖((ur x).val - 1) a b‖ ≤ ‖x‖ := by
  rw [Matrix.sub_apply, (JacquetUnipotentRow.main 𝕜 n).1, Matrix.one_apply, add_sub_cancel_left]
  exact norm_firstRow_entry_le x a b

theorem trc (k1d : InducedSpaceStability) (k3 : SmoothNormPolynomialGrowth) (k4 : SmoothNormTranslationLipschitz) {L : List CharacterEntry} {f : GL (Fin (n + 1)) 𝕜 → ℂ} (hf : f ∈ NormalisedPrincipalSeries L) (N : ℕ) (y₀ : Fin n → 𝕜) {ε : ℝ} (e0 : 0 < ε) :
    ∀ᶠ y in 𝓝 y₀, PBk N (fun x => f (x * ur y) - f (x * ur y₀)) ε := by
  obtain ⟨A, δ, d0, h4⟩ := k4 𝕜 (n + 1) L 0 N
  obtain ⟨_, _, h3⟩ := k3 𝕜 (n + 1) L 0 (N + 1)
  obtain ⟨B, hB⟩ := (h3 L (nr_self _ L) _ (translate_right_mem_inducedSpace k1d hf (ur y₀))).1
  have t1 : Tendsto (fun y : Fin n → 𝕜 => ‖y - y₀‖) (𝓝 y₀) (𝓝 0) := by
    have : Continuous fun y : Fin n → 𝕜 => ‖y - y₀‖ := by fun_prop
    simpa using this.tendsto y₀
  have t2 : Tendsto (fun y : Fin n → 𝕜 => A * ‖y - y₀‖ * B) (𝓝 y₀) (𝓝 0) := by
    simpa using (t1.const_mul A).mul_const B
  filter_upwards [t1.eventually (gt_mem_nhds d0), t2.eventually (gt_mem_nhds e0)] with y h1 h2
  have := h4 L (nr_self _ L) _ (translate_right_mem_inducedSpace k1d hf (ur y₀)) B (ur (y - y₀)) ‖y - y₀‖ (norm_nonneg _) h1.le (norm_ur_sub_one_apply_le _) hB
  refine derivBound_mono_bound ?_ h2.le
  have e : ∀ x : GL (Fin (n + 1)) 𝕜, x * ur (y - y₀) * ur y₀ = x * ur y := fun x => by rw [mul_assoc, ur_mul_ur_eq_ur_add, sub_add_cancel]
  simpa only [e] using this

theorem continuous_translate_family_derivNorm (k1b : LieDerivativeRules) (k1d : InducedSpaceStability) (k3 : SmoothNormPolynomialGrowth) (k4 : SmoothNormTranslationLipschitz) {L : List CharacterEntry} (N : ℕ) (G : (Fin n → 𝕜) → GL (Fin (n + 1)) 𝕜 → ℂ) (hG : ∀ y, G y ∈ NormalisedPrincipalSeries L)
    (hc : ∀ y₀ (ε : ℝ), 0 < ε → ∀ᶠ y in 𝓝 y₀, PBk N (G y - G y₀) ε) (κ : (Fin n → 𝕜) → Fin n → 𝕜) (hκ : Continuous κ) (y₀ : Fin n → 𝕜) (ε : ℝ) (e0 : 0 < ε) :
    ∀ᶠ y in 𝓝 y₀, PBk N ((fun x => G y (x * ur (κ y))) - fun x => G y₀ (x * ur (κ y₀))) ε := by
  obtain ⟨A, r, h3⟩ := k3 𝕜 (n + 1) L 0 N
  set C : ℝ := 2 + ‖κ y₀‖ with hC
  have C0 : 0 < C := by positivity
  have D0 : 0 < (|A| + 1) * C ^ r := by positivity
  have t1 : ∀ᶠ y in 𝓝 y₀, ‖κ y‖ < 1 + ‖κ y₀‖ := (hκ.norm.tendsto y₀).eventually (gt_mem_nhds (by linarith))
  filter_upwards [t1, hc y₀ (ε / 2 / ((|A| + 1) * C ^ r)) (by positivity), (hκ.tendsto y₀).eventually (trc k1d k3 k4 (hG y₀) N (κ y₀) (half_pos e0))] with y h1 h2 h4
  have a1 := (h3 L (nr_self _ L) _ (inducedSpace_sub_mem k1d (hG y) (hG y₀))).2 _ (ur (κ y)) (1 + ‖κ y‖) (by linarith [norm_nonneg (κ y)]) (Bn_one_add_norm_ur _) h2
  have a2 : A * (1 + ‖κ y‖) ^ r * (ε / 2 / ((|A| + 1) * C ^ r)) ≤ ε / 2 := by
    have b1 : A * (1 + ‖κ y‖) ^ r ≤ (|A| + 1) * C ^ r := by
      refine mul_le_mul ((le_abs_self A).trans (by linarith)) (pow_le_pow_left₀ (by positivity) (by rw [hC]; linarith) r) (by positivity) (by positivity)
    calc _ ≤ (|A| + 1) * C ^ r * (ε / 2 / ((|A| + 1) * C ^ r)) := mul_le_mul_of_nonneg_right b1 (by positivity)
      _ = ε / 2 := by field_simp
  have a3 := derivBound_add k1b k1d (translate_right_mem_inducedSpace k1d (inducedSpace_sub_mem k1d (hG y) (hG y₀)) (ur (κ y))) (inducedSpace_sub_mem k1d (translate_right_mem_inducedSpace k1d (hG y₀) (ur (κ y))) (translate_right_mem_inducedSpace k1d (hG y₀) (ur (κ y₀)))) (derivBound_mono_bound a1 a2) h4
  rw [add_halves] at a3
  convert a3 using 1
  funext x
  simp only [Pi.sub_apply, Pi.add_apply]
  ring

end GeneralLinearForms.Proofs₂.UniquenessOpenCellFormula
