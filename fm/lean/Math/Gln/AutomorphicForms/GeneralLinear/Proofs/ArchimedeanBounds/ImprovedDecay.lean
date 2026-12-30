import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanBounds.ImprovedDecayLemmas

open Filter Complex RamanujanSelberg Matrix MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanBounds_gain
open GeneralLinearForms.RankinSelbergDefinitions hiding IsSmoothVector₃
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.AdaptedFunctions GeneralLinearForms.Proofs₂.MatrixDerivatives GeneralLinearForms.Proofs₂.FirstRowExpansion GeneralLinearForms.Proofs₂.RealCapelliEigenvalues GeneralLinearForms.Proofs₂.ArchimedeanBounds_res GeneralLinearForms.Proofs₂.CapelliProducts GeneralLinearForms.Proofs₂.ArchimedeanHaarMeasure

variable {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}

def ImprovedUniformBound (ν : Measure (GL (Fin (m + 1)) 𝕜)) (l : List ℂ) (Ω : Set (GL (Fin (m + 1)) 𝕜)) (F : (GL (Fin (m + 1)) 𝕜 → ℂ) → (Fin m → 𝕜ˣ) → GL (Fin (m + 1)) 𝕜 → ℝ) : Prop :=
  ∃ (C : ℝ) (Ω' : Set (GL (Fin (m + 1)) 𝕜)), 0 ≤ C ∧ IsCompact Ω' ∧ 1 ∈ Ω' ∧ ∀ w, IsWeakWhittakerFunction ν l w → ∀ t B, (∀ o ∈ Ω', ‖w (up m.le_succ (dg t) * o)‖ ≤ B) → ∀ x ∈ Ω, F w t x ≤ C * B

variable {ν : Measure (GL (Fin (m + 1)) 𝕜)} {l : List ℂ} {Ω : Set (GL (Fin (m + 1)) 𝕜)} {F F' : (GL (Fin (m + 1)) 𝕜 → ℂ) → (Fin m → 𝕜ˣ) → GL (Fin (m + 1)) 𝕜 → ℝ}

theorem ImprovedUniformBound.add (h : ImprovedUniformBound ν l Ω F) (h' : ImprovedUniformBound ν l Ω F') : ImprovedUniformBound ν l Ω fun w t x => F w t x + F' w t x := by
  obtain ⟨C, K, a1, a2, a3, a4⟩ := h
  obtain ⟨C', K', b1, b2, -, b4⟩ := h'
  refine ⟨C + C', K ∪ K', add_nonneg a1 b1, a2.union b2, Or.inl a3, fun w hw t B hB x hx => ?_⟩
  rw [add_mul]
  exact add_le_add (a4 w hw t B (fun o ho => hB o (Or.inl ho)) x hx) (b4 w hw t B (fun o ho => hB o (Or.inr ho)) x hx)

theorem ImprovedUniformBound.mul (h : ImprovedUniformBound ν l Ω F) {c : ℝ} (hc : 0 ≤ c) : ImprovedUniformBound ν l Ω fun w t x => c * F w t x := by
  obtain ⟨C, K, a1, a2, a3, a4⟩ := h
  exact ⟨c * C, K, mul_nonneg hc a1, a2, a3, fun w hw t B hB x hx => by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (a4 w hw t B hB x hx) hc⟩

theorem ImprovedUniformBound.mono (h : ImprovedUniformBound ν l Ω F) (h' : ∀ w, IsWeakWhittakerFunction ν l w → ∀ t x, F' w t x ≤ F w t x) : ImprovedUniformBound ν l Ω F' := by
  obtain ⟨C, K, a1, a2, a3, a4⟩ := h
  exact ⟨C, K, a1, a2, a3, fun w hw t B hB x hx => (h' w hw t x).trans (a4 w hw t B hB x hx)⟩

theorem ImprovedUniformBound.sum {ι : Type} (s : Finset ι) {G : ι → (GL (Fin (m + 1)) 𝕜 → ℂ) → (Fin m → 𝕜ˣ) → GL (Fin (m + 1)) 𝕜 → ℝ} (h : ∀ i, ImprovedUniformBound ν l Ω (G i)) :
    ImprovedUniformBound ν l Ω fun w t x => ∑ i ∈ s, G i w t x := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, {1}, le_rfl, isCompact_singleton, rfl, by simp⟩
  | insert a s ha ih => simpa only [Finset.sum_insert ha] using (h a).add ih

theorem ImprovedUniformBound.all {ι : Type} [Fintype ι] {G : ι → (GL (Fin (m + 1)) 𝕜 → ℂ) → (Fin m → 𝕜ˣ) → GL (Fin (m + 1)) 𝕜 → ℝ} (h : ∀ i, ImprovedUniformBound ν l Ω (G i)) (h0 : ∀ i w t x, 0 ≤ G i w t x) :
    ∃ (C : ℝ) (Ω' : Set (GL (Fin (m + 1)) 𝕜)), 0 ≤ C ∧ IsCompact Ω' ∧ 1 ∈ Ω' ∧ ∀ w, IsWeakWhittakerFunction ν l w → ∀ t B, (∀ o ∈ Ω', ‖w (up m.le_succ (dg t) * o)‖ ≤ B) → ∀ x ∈ Ω, ∀ i, G i w t x ≤ C * B := by
  obtain ⟨C, K, a1, a2, a3, a4⟩ := ImprovedUniformBound.sum Finset.univ h
  exact ⟨C, K, a1, a2, a3, fun w hw t B hB x hx i => (Finset.single_le_sum (fun i _ => h0 i w t x) (Finset.mem_univ i)).trans (a4 w hw t B hB x hx)⟩

theorem whittakerType_convolution_rightTranslate {α w : GL (Fin (m + 1)) 𝕜 → ℂ} (h : TyN ek w) (x : GL (Fin (m + 1)) 𝕜) : TyN ek fun y => AdaptedFunctions.cj ν (J 𝕜 _) α w (y * x) := by
  intro y g hy
  simp only [AdaptedFunctions.cj, MonoidHom.id_apply, mul_assoc, h y _ hy, ← integral_const_mul]
  congr 1; funext z; ring

def WordConvolutionNorm (ν : Measure (GL (Fin (m + 1)) 𝕜)) (α : GL (Fin (m + 1)) 𝕜 → ℂ) (L : List (Fin (m + 1) × Fin (m + 1))) (w : GL (Fin (m + 1)) 𝕜 → ℂ) (t : Fin m → 𝕜ˣ) (x : GL (Fin (m + 1)) 𝕜) : ℝ :=
  ‖AdaptedFunctions.wd L (fun y => AdaptedFunctions.cj ν (J 𝕜 _) α w (y * x)) (up m.le_succ (dg t))‖

theorem bd1 (hd : ArchimedeanBounds.St_der) (hν : IsBiInvariantHaarMeasure ν) {α} (hα : IsTestFunction₂ α) (hΩ : IsCompact Ω) (L) : ImprovedUniformBound ν l Ω (WordConvolutionNorm ν α L) := by
  obtain ⟨C, K, h1, h2⟩ := (hd 𝕜 _ ν α hν hα).2 L Ω hΩ
  refine ⟨|C|, insert 1 K, abs_nonneg _, h1.insert 1, Or.inl rfl, fun w hw t B hB x hx => ?_⟩
  exact (h2 w _ B hw.1 (fun o ho => hB o (Or.inr ho)) x hx).trans
    (mul_le_mul_of_nonneg_right (le_abs_self C) ((norm_nonneg _).trans (hB 1 (Or.inl rfl))))

theorem bd2 (hd : ArchimedeanBounds.St_der) (hν : IsBiInvariantHaarMeasure ν) {α} (hα : IsTestFunction₂ α) (hΩ : IsCompact Ω) (N : ℕ) (L) (i : Fin m) :
    ImprovedUniformBound ν l Ω fun w t x => WordConvolutionNorm ν α L w t x * (1 + ‖(rt t i).val‖) ^ N := by
  refine (((bd1 hd hν hα hΩ L).add (bd1 hd hν hα hΩ (List.replicate N (i.castSucc, i.succ) ++ L))).mul (c := 2 ^ (N - 1)) (by positivity)).mono fun w hw t x => ?_
  have h1 := rep_le (whittakerType_convolution_rightTranslate (ν := ν) (α := α) hw.2.1 x) i t L N
  have h2 := add_pow_le zero_le_one (norm_nonneg (rt t i).val) N
  have h3 : 0 ≤ WordConvolutionNorm ν α L w t x := norm_nonneg _
  refine (mul_le_mul_of_nonneg_left h2 h3).trans ?_
  rw [mul_left_comm, one_pow, mul_add, mul_one]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl h1) (by positivity)

theorem continuous_blockEmbed_mul : Continuous fun p : GL (Fin m) 𝕜 × GL (Fin (m + 1)) 𝕜 => up m.le_succ p.1 * p.2 :=
  Continuous.mul (f := fun p : GL (Fin m) 𝕜 × GL (Fin (m + 1)) 𝕜 => up m.le_succ p.1) (cont_up.comp' continuous_fst) continuous_snd

theorem main : ArchimedeanModels.CapelliCommutesWithRightTranslation → ArchimedeanRankinSelberg.IwasawaDecompositionBounds₂ → ArchimedeanBounds.St_res → ArchimedeanBounds.St_der → ArchimedeanBounds.WeakInfinitesimalCharacterTranslates → ArchimedeanBounds.St_gain := by
  intro hK hI hR hd hW 𝕜 _ m ν α l N Ω hν hα hΩ
  borelize 𝕜
  choose s c hs hc using hR 𝕜 m l
  have hΩ₁ := ((hI 𝕜 m).1.prod hΩ).image continuous_blockEmbed_mul
  have b := bd2 (l := l) hd hν hα hΩ₁ N
  have n0 : ∀ L (i : Fin m) w t x, 0 ≤ WordConvolutionNorm ν α L w t x * (1 + ‖(rt t i).val‖) ^ N := fun L i w t x =>
    mul_nonneg (norm_nonneg _) (pow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) _)
  have n1 : ∀ (κ i : Fin m) w t x, 0 ≤ ∑ p ∈ s κ, ‖c κ p‖ * (WordConvolutionNorm ν α (p.1 :: p.2) w t x * (1 + ‖(rt t i).val‖) ^ N) := fun κ i w t x =>
    Finset.sum_nonneg fun p _ => mul_nonneg (norm_nonneg _) (n0 _ _ _ _ _)
  have n2 : ∀ (κ i : Fin m) w t x, 0 ≤ ∑ p ∈ s κ, ‖c κ p‖ * (2 * Real.pi * (WordConvolutionNorm ν α p.2 w t x * (1 + ‖(rt t i).val‖) ^ N)) := fun κ i w t x =>
    Finset.sum_nonneg fun p _ => mul_nonneg (norm_nonneg _) (mul_nonneg Real.two_pi_pos.le (n0 _ _ _ _ _))
  obtain ⟨C, K, a1, a2, a3, a4⟩ := ImprovedUniformBound.all (fun q : Fin m × Fin m => (b [] q.1).add ((ImprovedUniformBound.sum (s q.2) fun p =>
    (b (p.1 :: p.2) q.1).mul (norm_nonneg (c q.2 p))).add (ImprovedUniformBound.sum (s q.2) fun p => ((b p.2 q.1).mul Real.two_pi_pos.le).mul (norm_nonneg (c q.2 p)))))
    fun q w t x => add_nonneg (n0 _ _ _ _ _) (add_nonneg (n1 _ _ _ _ _) (n2 _ _ _ _ _))
  refine ⟨C, K, a2, fun w hw x hx f hf => ?_⟩
  have hi : InfAt (J 𝕜 _) (AdaptedFunctions.cj ν (J 𝕜 _) α w) l :=
    (((hW 𝕜 _ ν _ (J 𝕜 _) w l hν).2 hw.2.2).2 fun g => hw.1.comp (continuous_const_mul g)).2.1 α hα
  have hs' : MatrixDerivatives.Sm f := by
    have := JacquetRestrictionProperties.smooth_comp_mul_upperBlock (smoothGL_mul_right hi.2.1 x) 1
    simpa only [one_mul, hf] using this
  refine ⟨hs', hf ▸ whittakerType_comp_blockEmbed (whittakerType_convolution_rightTranslate hw.2.1 x), fun t o B ho hB i κ => ?_⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 1 a3)
  obtain ⟨x', hx'⟩ : ∃ x', x' = up m.le_succ o * x := ⟨_, rfl⟩
  have h3 := a4 w hw t B hB x' ⟨(o, x), ⟨ho, hx⟩, hx'.symm⟩ (i, κ)
  have p0 := n0 [] i w t x'
  have p1 := n1 κ i w t x'
  have p2 := n2 κ i w t x'
  have p3 := fun L => n0 L i w t x'
  have hρ : 0 ≤ (1 + ‖(rt t i).val‖) ^ N := pow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) _
  dsimp only at h3
  generalize (1 + ‖(rt t i).val‖) ^ N = ρ at h3 p0 p1 p2 p3 hρ ⊢
  have e0 : ‖f (dg t * o)‖ = WordConvolutionNorm ν α [] w t x' := by rw [hf]; simp only [WordConvolutionNorm, AdaptedFunctions.wd, List.foldr_nil, map_mul, mul_assoc, hx']
  refine ⟨by rw [e0]; linarith, ?_⟩
  have e1 : caps (l.map fun z => -z - 1 / 2) f (dg t * o) = ∑ p ∈ s κ, c κ p * AdaptedFunctions.wd (p.1 :: p.2) (fun y => AdaptedFunctions.cj ν (J 𝕜 _) α w (y * x')) (up m.le_succ (dg t)) := by
    rw [← hc κ _ ⟨hi.1, smoothGL_mul_right hi.2.1 x', fun u y => by rw [hK 𝕜 _ _ u y x' hi.2.1, hi.2.2]⟩, ← congrFun (capelliProduct_rightTranslate hK _ hs' o), hf]
    simp only [map_mul, mul_assoc, hx']
  have q1 : ‖caps (l.map fun z => -z - 1 / 2) f (dg t * o)‖ * ρ ≤ ∑ p ∈ s κ, ‖c κ p‖ * (WordConvolutionNorm ν α (p.1 :: p.2) w t x' * ρ) := by
    rw [e1]
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) hρ).trans (le_of_eq ?_)
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => by rw [norm_mul, mul_assoc]; rfl
  have q2 : ∑ p ∈ s κ, ‖c κ p‖ * (WordConvolutionNorm ν α (p.1 :: p.2) w t x' * ρ) ≤ (∑ p ∈ s κ, ‖c κ p‖ * (2 * Real.pi * (WordConvolutionNorm ν α p.2 w t x' * ρ))) * ‖(rt t κ).val‖ := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun p hp => ?_
    have e : WordConvolutionNorm ν α (p.1 :: p.2) w t x' = _ * WordConvolutionNorm ν α p.2 w t x' := norm_dE_up_dg_eq (tyN_wd (whittakerType_convolution_rightTranslate hw.2.1 x') p.2) κ (hs κ p hp).1 (hs κ p hp).2 t
    rw [e]
    split_ifs
    · exact le_of_eq (by ring)
    · rw [zero_mul, zero_mul, mul_zero]
      exact mul_nonneg (mul_nonneg (norm_nonneg _) (mul_nonneg Real.two_pi_pos.le (p3 _))) (norm_nonneg _)
  rw [mul_min_of_nonneg _ _ (mul_nonneg a1 hB0), mul_one]
  exact le_min (by linarith) (q1.trans (q2.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))))

end GeneralLinearForms.Proofs₂.ArchimedeanBounds_gain
