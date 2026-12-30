import Gln.ArtinConjecture.GaloisFields.LFunctions.IntegrandExpansion.WeightIntegrability
import Gln.ArtinConjecture.GaloisFields.LFunctions.IntegrandExpansion.TermDifference
import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.IntegrandFactors
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.GroupExpansionBounds
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds
variable {B : Base}

theorem pw (K C : ℝ) : ∃ n : ℕ, ∃ T₀ : ℝ, ∀ T ≥ T₀, K * T ^ C ≤ T ^ n := by
  refine ⟨⌈C⌉₊ + 1, max 1 K, fun T hT => ?_⟩
  have h1 : 1 ≤ T := (le_max_left _ _).trans hT
  have h2 : T ^ C ≤ T ^ ⌈C⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil C)
  have h3 : K ≤ T := (le_max_right _ _).trans hT
  calc K * T ^ C ≤ T * T ^ C := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg (zero_le_one.trans h1) _)
    _ ≤ T * T ^ ⌈C⌉₊ := mul_le_mul_of_nonneg_left h2 (zero_le_one.trans h1)
    _ = T ^ (⌈C⌉₊ + 1) := by ring

theorem aux_eq_it (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (e₂ : ℝ) : ∀ (k : ℕ) (Φ : List (Grp B) → ℂ),
    aux W c i e₂ k Φ = it W i (W.nu c i (W.ι i)) (wA W i e₂) k Φ := by
  intro k
  induction k with
  | zero => intro Φ; rfl
  | succ k ih => intro Φ; simp only [aux, it, ih, wA, al]

theorem aux_eq_it_nuP (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (e₂ : ℝ) (M : Set B.Form) : ∀ (k : ℕ) (Φ : List (Grp B) → ℂ),
    MeanValueIntermediateSteps.aux' W c i e₂ M k Φ = it W i (nuP W c i M) (wA W i e₂) k Φ := by
  intro k
  induction k with
  | zero => intro Φ; rfl
  | succ k ih => intro Φ; simp only [MeanValueIntermediateSteps.aux', it, ih, wA, al, nuP]

set_option maxHeartbeats 800000 in
theorem main_diff {W : TowerWithFamilies B} {c : Consts} {i : W.Fam} {r : ℕ} {a₀ : B.P → ℂ} {med : List (B.P → ℂ)}
    {lg : Fin r → B.P → ℂ} {L M₀ M' N ε e₂ M₁ : ℝ} {M : Set B.Form} {J : ℕ} (X : Ctx W c i (med ++ List.ofFn lg) a₀ L M₀)
    (hm : MeanValueSeriesProperties.Mean) (hB : B.toPlaces.HasBoundedNormMultiplicity) (h3 : W.A3 c) (hO : IsOp W c i (W.nu c i (W.ι i)) M₁)
    (hO' : IsOp W c i (nuP W c i M) M') (hM' : 0 ≤ M') (hw : Integrable (wA W i e₂))
    (hN : ‖(2 * Real.pi : ℂ)⁻¹‖ * (∫ θ, ‖wA W i e₂ θ‖) * M₁ ≤ N) (hN' : ‖(2 * Real.pi : ℂ)⁻¹‖ * (∫ θ, ‖wA W i e₂ θ‖) * M' ≤ N)
    (hA : ‖(2 * Real.pi : ℂ)⁻¹‖ * (∫ θ, ‖wA W i e₂ θ‖) ≤ N)
    (hN1 : 1 ≤ N) (hε : 0 ≤ ε) (hK : PreservesConfigurationForm W c i (W.nu c i (W.ι i)) (nuP W c i M) ε)
    (hr : r ≤ 2 * c.A) (hJ : med.length + r ≤ J) :
    ‖main W c i e₂ (· ≤ c.R) a₀ med lg - MeanValueIntermediateSteps.main' W c i e₂ M a₀ med lg‖ ≤
      2 ^ (2 * c.A) * ((1 + M' * (2 * c.A : ℕ)) * (ε * (N ^ (2 * c.A) * bH c L J))) := by
  have hN0 : 0 ≤ N := zero_le_one.trans hN1
  have hL := X.L1
  unfold main MeanValueIntermediateSteps.main'
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _
    ((1 + M' * (2 * c.A : ℕ)) * (ε * (N ^ (2 * c.A) * bH c L J))) fun s _ => ?_).trans ?_)
  · rw [← mul_sub, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    simp only [aux_eq_it, aux_eq_it_nuP]
    have hs : s.card ≤ r := by simpa using Finset.card_le_univ s
    have key := term_diff X hm hB h3 (la := (s.sort).map lg) (lo := med ++ ((sᶜ).sort).map lg) (fun a ha => ?_) (fun a ha => ?_)
      hO hO' hw hN hN' hA hN0 hε hK s.card
    rotate_left
    · obtain ⟨k, -, rfl⟩ := List.mem_map.1 ha
      exact List.mem_append_right _ (List.mem_ofFn.2 ⟨k, rfl⟩)
    · rcases List.mem_append.1 ha with h | h
      · exact List.mem_append_left _ h
      · obtain ⟨k, -, rfl⟩ := List.mem_map.1 h
        exact List.mem_append_right _ (List.mem_ofFn.2 ⟨k, rfl⟩)
    simp only [RankTruncatedIntegrand] at key
    refine le_trans (le_trans (le_of_eq ?_) key) ?_
    · congr!
    have hR1 : (1 : ℝ) ≤ ((c.R : ℝ) + 1) * L := one_le_mul_of_one_le_of_one_le (by simp) hL
    have hb : bH c L (((s.sort).map lg).length + (med ++ ((sᶜ).sort).map lg).length) ≤ bH c L J := by
      refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR1 ?_) (by positivity)
      simp only [List.length_append, List.length_map, Finset.length_sort, Finset.card_compl, Fintype.card_fin]
      omega
    have hb' := termBound_nonneg (c := c) hL (((s.sort).map lg).length + (med ++ ((sᶜ).sort).map lg).length)
    have h1 : ε * (N ^ s.card * bH c L (((s.sort).map lg).length + (med ++ ((sᶜ).sort).map lg).length)) ≤
        ε * (N ^ (2 * c.A) * bH c L J) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_right₀ hN1 (hs.trans hr)) hb hb' (by positivity)) hε
    have h2 : (s.card : ℝ) ≤ (2 * c.A : ℕ) := Nat.cast_le.2 (hs.trans hr)
    rw [one_add_mul, mul_assoc M']
    exact add_le_add h1 (mul_le_mul_of_nonneg_left (mul_le_mul h2 h1 (by positivity) (Nat.cast_nonneg _)) hM')
  · rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ ?_
    · simp only [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
      push_cast
      exact pow_le_pow_right₀ (by norm_num) hr
    · have := termBound_nonneg (c := c) hL J
      positivity

theorem ctx_of_legs (hT : MeanValueTheory.BasicEstimatesConjunction) (fabs : FactorConvergenceClaims.InteractionAbsolutelyConvergent) (fleg : FactorConvergenceClaims.LegSizeBounds) (c : Consts) (e₁ : ℝ) {W : TowerWithFamilies B} (ax : W.Ax c)
    (he : e₁ ≤ W.N) (nB : ℕ) : ∃ T₀ M₀ : ℝ, ∀ i, T₀ ≤ W.T i → (∀ π, W.Pool c i π → 1 ≤ B.rank π) →
      ∀ a₀ n r (med : Fin n → B.P → ℂ) (lg : Fin r → B.P → ℂ), LabelledConfigurationBounds.Legs W c i nB e₁ a₀ (List.ofFn med) lg →
        Ctx W c i (List.ofFn med ++ List.ofFn lg) a₀ (W.T i ^ 2) M₀ := by
  obtain ⟨Ka, Ta, -, ha⟩ := (fabs hT B c W ax).2 1 one_pos
  obtain ⟨hl, M₀, hball⟩ := fleg hT B c W ax nB
  obtain ⟨Kl, Tl, -, hl⟩ := hl 1 one_pos
  obtain ⟨Kc, hC⟩ := ax.a3.l32 M₀
  obtain ⟨Ts, hTs⟩ := ArtinGaloisProofs.LoneResidue.exists_small_of_large_parameter W c
  refine ⟨max (max Ka Ta) (max (max Kl Tl) (max Kc Ts)), M₀, fun i hi hrk a₀ n r med lg hlegs => ?_⟩
  simp only [max_le_iff] at hi
  obtain ⟨⟨hKa, hTa⟩, ⟨hKl, hTl⟩, hKc, hTsi⟩ := hi
  have hs := hTs i hTsi
  have h1 : 1 ≤ W.T i := by linarith [ax.T1 i]
  have hι := hs.ι0
  have hX : 1 ≤ W.X i := one_le_pow₀ h1
  have hA : (1 : ℝ) ≤ c.A := Nat.one_le_cast.2 ax.A1.1
  have hX2 : W.X i ^ (1 / 2 : ℝ) ≤ W.X i ^ c.A := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have hXe : W.T i ^ e₁ ≤ W.X i ^ c.A := by
    rw [show W.X i ^ c.A = W.T i ^ ((W.N * c.A : ℕ) : ℝ) by rw [Real.rpow_natCast, pow_mul]; rfl]
    refine Real.rpow_le_rpow_of_exponent_le h1 (he.trans ?_)
    exact_mod_cast Nat.le_mul_of_pos_right _ ax.A1.1
  have hzero : ∀ a ∈ a₀ :: (List.ofFn med ++ List.ofFn lg), Tame W c i nB a ∧ ∀ p, W.X i ^ c.A < nm p → a p = 0 := by
    intro a ha
    obtain ⟨-, -, h0, hm, hg⟩ := hlegs
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨h0.1, fun p hp => h0.2 p (hXe.trans_lt hp)⟩
    rcases List.mem_append.1 ha with h | h
    · exact ⟨(hm a h).1, fun p hp => by_contra fun hne => absurd (((hm a h).2 p hne).2.trans hX2) (not_le.2 hp)⟩
    · obtain ⟨k, rfl⟩ := List.mem_ofFn.1 h
      exact ⟨(hg k).1, fun p hp => by_contra fun hne => absurd ((hg k).2 p hne).2 (not_le.2 hp)⟩
  have hsmall : ∀ K ≤ W.T i, K * W.T i ^ (1 : ℝ) ≤ W.T i ^ 2 := fun K hK => by
    rw [Real.rpow_one, pow_two]; exact mul_le_mul_of_nonneg_right hK (by linarith)
  obtain ⟨o₀, hΓ, hint, -⟩ := hT.1.2.2.2.2.2.2 B c W ax i
  have hy : c.y = c.ϑ / 20 := rfl
  refine ⟨one_le_pow₀ h1, hι, fun p => ⟨?_, ((hT.1.1 B.toPlaces ax.pl).1 p).2.1⟩, ⟨o₀, hΓ, hint⟩, hrk,
    (fabs hT B c W ax).1 i, fun γ ξ ξ₁ x x₁ h h' hh => (ha i hTa γ ξ ξ₁ x x₁ h h' hh).2.trans (hsmall _ hKa),
    fun a h => ?_, fun a h α ξ hξ hα => ?_, fun m ξ α hm h => hball i m ξ α a₀ hm (hzero a₀ (by simp)).1 fun k =>
      ⟨2 * W.ι i, (h k).1, by linarith [(h k).2, hs.ιy]⟩, fun a h => ?_⟩
  · have := ((hT.1.1 B.toPlaces ax.pl).1 p).2.2.2
    omega
  · exact ((hT.1.1 B.toPlaces ax.pl).2.1 (W.X i ^ c.A)).1.subset fun p hp => not_lt.1 fun hlt => hp ((hzero a h).2 p hlt)
  · obtain ⟨h1', h2'⟩ := (hl i hTl a (hzero a h).1 (hzero a h).2 α ξ (2 * W.ι i) hξ).1 (by linarith)
    exact ⟨h1'.trans (hsmall _ hKl), h2'.trans (hsmall _ hKl)⟩
  · exact ((hC i).1 a h).trans (hKc.trans (le_self_pow₀ h1 two_ne_zero))

end ArtinGaloisProofs.GroupExpansionBounds
