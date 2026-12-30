import Gln.ArtinConjecture.GaloisFields.LFunctions.ForestBound.KernelEstimates
set_option autoImplicit false
open MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.A6Rest
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds

theorem fam_bound {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (e₁ : ℝ) (M : Set B.Form) (a₀ : B.P → ℂ)
    (nB : ℕ) {m r n : ℕ} (med : Fin n → B.P → ℂ) (lg : Fin r → B.P → ℂ) (d : Dg m r n)
    (hT : ArtinGalois.MeanValueTheory.BasicEstimatesConjunction) (hFR : ArtinGalois.FactorConvergenceClaims.IntegrandFactorsEntire) (hW : W.Ax c) (hvd : d.Valid) (hR : d.Rest) (hm : m ≤ c.R)
    (hLegs : Legs W c i nB e₁ a₀ (List.ofFn med) lg)
    (hbar : ∀ p : B.P, bar (bar p) = p ∧ nm (bar p) = nm p ∧ 2 ≤ nm p)
    (hfinY : ∀ Y : ℝ, {p : B.P | (nm p : ℝ) ≤ Y}.Finite)
    (hT1 : 1 < W.T i) (hϑ : 3 * W.ι i ≤ c.ϑ) (hι4 : 4 * W.ι i ≤ 1) (hN : W.T i ^ e₁ ≤ W.X i ^ (1 / 2 : ℝ))
    (hX1 : 1 ≤ W.X i)
    (U C3 K63 Kw KL K62 K32 M₀ : ℝ) (hU : 1 ≤ U) (hK0 : 0 ≤ K63) (auxConst_nonneg : 2 * K63 ≤ U ∧ K63 * 2 ^ (max C3 0) ≤ U) (hKw : 0 ≤ Kw ∧ Kw ≤ U)
    (hKL : KL ≤ U) (hK62 : 0 ≤ K62 ∧ K62 * W.𝓛 i ≤ U) (hK32 : 0 ≤ K32)
    (h63 : ∀ α, Shift W i α →
      (∀ ξ, OnC W c i M ξ → (∀ ξ₁, OnC W c i M ξ₁ → ‖pfG W α ξ ξ₁‖ ≤ K63 ∧ ‖regularPairFactor W (W.T i ^ e₁) α ξ ξ₁‖ ≤ K63) ∧
        ArtinGalois.A6.im W c i M (fun ξ₁ => ‖pfG W α ξ ξ₁ - regularPairFactor W (W.T i ^ e₁) α ξ ξ₁‖) ≤ ENNReal.ofReal (K63 * (1 + ‖α‖) ^ C3) ∧
        ArtinGalois.A6.im W c i M (fun ξ₁ => ‖pfG W α ξ₁ ξ - regularPairFactor W (W.T i ^ e₁) α ξ₁ ξ‖) ≤ ENNReal.ofReal (K63 * (1 + ‖α‖) ^ C3)) ∧
      ∀ a, Source W c i nB e₁ a → (∀ ξ, OnC W c i M ξ → ‖src W a α ξ‖ ≤ K63 ∧ ‖srcReg W (W.T i ^ e₁) a α ξ‖ ≤ K63) ∧
        ArtinGalois.A6.im W c i M (fun ξ => ‖src W a α ξ - srcReg W (W.T i ^ e₁) a α ξ‖) ≤ ENNReal.ofReal (K63 * (1 + ‖α‖) ^ C3))
    (h61 : ∀ ξ, OnC W c i M ξ → ‖wt W c i ξ‖ ≤ Kw / rho W ξ.1) (hrho : ∀ κ, IsAdmissibleKind W c i M κ → 0 < rho W κ)
    (hFL : ∀ a, Tame W c i nB a → (∀ p, W.X i ^ c.A < nm p → a p = 0) → ∀ (α : ℂ) ξ x, ArtinGalois.FactorConvergenceClaims.MembersInStrip W c i x ξ →
      x ≤ α.re + 2 * W.ι i → ‖pr a (sh (chG W ξ) α)‖ ≤ KL)
    (h62 : ∀ g, Long W c i e₁ g → ∀ half : KindPoint B → List (Ptc B), half = kindPointMembers ∨ half = hmL →
      ArtinGalois.A6.im W c i M (fun ξ => ‖ArtinGalois.A6.ev g ((1 : ℂ) • hv W (half ξ))‖ ^ 2) ≤ ENNReal.ofReal (K62 * gsq g))
    (hnsq : ∀ a, Tame W c i nB a → nsq (part 0 (W.X i ^ c.A) a) ≤ W.𝓛 i)
    (hIn : ∀ ζ, OnC W c i M ζ → ArtinGalois.FactorConvergenceClaims.MembersInStrip W c i (3 / 2 * W.ι i) ζ)
    (hball : ∀ (ξ : Fin m → KindPoint B) (α : Fin m → ℂ), (∀ k, ∃ x, ArtinGalois.FactorConvergenceClaims.MembersInStrip W c i x (ξ k) ∧ x ≤ (α k).re + c.ϑ / 2) →
      ∀ p, ‖(a₀ + ∑ k, sh (chG W (ξ k)) (α k)) p‖ ≤ M₀ * (nm p : ℝ) ^ (-c.ϑ / 2))
    (hl32 : ∀ a : B.P → ℂ, (∀ p, ‖a p‖ ≤ M₀ * (nm p : ℝ) ^ (-c.ϑ / 2)) → ‖W.placewiseMean i 1 a‖ ≤ K32)
    (hΓ : ∀ α cf o, W.Γs i α cf o = 1) (o₀ : W.Ω i) (hint : ∀ f : W.Ω i → ℂ, ∫ o, f o ∂W.μΩ i = f o₀)
    (θ : d.s → ℝ) :
    ‖fsum W c i e₁ M a₀ med lg d (groupVariables W i d θ)‖ ≤
      (U ^ (m * m + m) * U ^ (r + n) * (Fintype.card (Set (Fin m) → Fin 4) : ℝ) * (2 * U) ^ m * (K32 * U ^ m)) *
        (2 + ∑ l, |θ l|) ^ ((m : ℝ) * max C3 0) := by
  set α := groupVariables W i d θ with hα
  set Cp := max C3 0 with hCp
  set Sθ := ∑ l, |θ l| with hSθ
  have hS0 : 0 ≤ Sθ := Finset.sum_nonneg fun l _ => abs_nonneg _
  have hι0 : 0 < W.ι i := by
    have : 0 < W.𝓛 i := Real.log_pos hT1
    unfold TowerWithFamilies.ι; positivity
  set κ₀ := U * (2 + Sθ) ^ Cp with hκ₀
  have hU0 : 0 ≤ U := zero_le_one.trans hU
  have hpw1 : 1 ≤ (2 + Sθ) ^ Cp := Real.one_le_rpow (by linarith) (le_max_right _ _)
  have hκU : U ≤ κ₀ := by simpa using mul_le_mul_of_nonneg_left hpw1 hU0
  have hκ0 : 0 ≤ κ₀ := hU0.trans hκU
  have hpow : ∀ z : ℝ, 1 ≤ z → z ≤ 2 * (2 + Sθ) → K63 * z ^ C3 ≤ κ₀ := by
    intro z hz1 hz2
    have a1 : z ^ C3 ≤ z ^ Cp := Real.rpow_le_rpow_of_exponent_le hz1 (le_max_left _ _)
    have a2 : z ^ Cp ≤ (2 * (2 + Sθ)) ^ Cp := Real.rpow_le_rpow (by linarith) hz2 (le_max_right _ _)
    rw [Real.mul_rpow (by norm_num) (by linarith)] at a2
    calc K63 * z ^ C3 ≤ K63 * (2 ^ Cp * (2 + Sθ) ^ Cp) := mul_le_mul_of_nonneg_left (a1.trans a2) hK0
      _ = (K63 * 2 ^ Cp) * (2 + Sθ) ^ Cp := by ring
      _ ≤ U * (2 + Sθ) ^ Cp := mul_le_mul_of_nonneg_right auxConst_nonneg.2 (by positivity)
  have hαn : ∀ a, ‖α a‖ ≤ 1 + Sθ := fun a => by
    have := norm_groupVariables_le W i d θ a hι0.le; linarith
  have hsh : ∀ a, Shift W i (α a) ∧ 0 ≤ (α a).re := fun a => shift_alph_and_re_nonneg W i d hvd θ hι0 a
  set γ : Fin m → Fin m → ℂ := fun x y => if d.g x = d.g y then 0 else α x + α y with hγdef
  have hγs : ∀ x y, Shift W i (γ x y) := fun x y => gam_shift W i d hvd θ hι0 x y
  have hγn : ∀ x y, 1 + ‖γ x y‖ ≤ 2 * (2 + Sθ) := fun x y => by
    simp only [hγdef]; split_ifs
    · simp; linarith
    · have := norm_add_le (α x) (α y); linarith [hαn x, hαn y]
  have hγre : ∀ x y, 0 ≤ (γ x y).re := fun x y => by
    simp only [hγdef]; split_ifs
    · simp
    · rw [add_re]; linarith [(hsh x).2, (hsh y).2]
  obtain ⟨-, -, hSrc, hMed, hLg⟩ := hLegs
  have hA1 : (1 / 2 : ℝ) ≤ c.A := by
    have h := hW.A1.1
    have : (1 : ℝ) ≤ c.A := by exact_mod_cast h
    linarith
  have hXA : W.X i ^ (1 / 2 : ℝ) ≤ W.X i ^ (c.A : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 hA1
  have hleg' : ∀ j, Tame W c i nB (legDataAndShift med lg d α j).1 ∧
      (∀ p, (legDataAndShift med lg d α j).1 p ≠ 0 → W.T i ^ e₁ ≤ nm p ∧ (nm p : ℝ) ≤ W.X i ^ c.A) ∧ 0 ≤ (legDataAndShift med lg d α j).2.re := by
    intro j
    rcases j with l | k
    · refine ⟨(hLg l).1, fun p hp => ?_, ?_⟩
      · have := (hLg l).2 p hp
        exact ⟨hN.trans this.1.le, by simpa using this.2⟩
      · simp only [legDataAndShift]; split_ifs
        · simp
        · exact (hsh _).2
    · have hk := hMed (med k) (List.mem_ofFn.2 ⟨k, rfl⟩)
      refine ⟨hk.1, fun p hp => ?_, (hsh _).2⟩
      have := hk.2 p hp
      exact ⟨this.1.le, by have := this.2.trans hXA; simpa using this⟩
  set S : Fin r ⊕ Fin n → Finset B.P := fun _ => (hfinY (W.X i ^ c.A)).toFinset with hSdef
  have hSmem : ∀ j p, (legDataAndShift med lg d α j).1 p ≠ 0 → p ∈ S j := fun j p hp => by
    simp only [hSdef, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    have := ((hleg' j).2.1 p hp).2
    simpa using this
  have hbar2 : ∀ p : B.P, bar (bar p) = p ∧ 1 ≤ nm p := fun p => ⟨(hbar p).1, by have := (hbar p).2.2; omega⟩
  have hnm : ∀ q : B.P, ((nm q : ℕ) : ℂ) ≠ 0 := fun q => by
    have := (hbar q).2.2; exact_mod_cast (by omega : nm q ≠ 0)
  have hY : 0 < W.T i ^ e₁ := Real.rpow_pos_of_pos (by linarith) _
  have ha₀ : (Function.support a₀).Finite := (hfinY (W.T i ^ e₁)).subset fun p hp => by
    simp only [Set.mem_setOf_eq]
    by_contra h
    exact hp (hSrc.2 p (not_le.1 h))
  have key := perTheta W c i e₁ M a₀ med lg d α hvd hR S U Kw K32 κ₀ hU hκ0 hKw.1 hK32 (rng_meas W c i)
    (fun x y ζ ζ' hζ hζ' => by
      obtain ⟨h1, -⟩ := h63 (γ x y) (hγs x y)
      obtain ⟨hb, -, -⟩ := h1 ζ hζ
      obtain ⟨b1, b2⟩ := hb ζ' hζ'
      simp only [hγdef] at b1 b2
      unfold pairF
      simp only
      by_cases hE : (x, y) ∈ d.Edges₂
      · rw [if_pos hE]; exact (norm_sub_le _ _).trans (by linarith [auxConst_nonneg.1])
      · rw [if_neg hE]; linarith [auxConst_nonneg.1])
    (fun x y hE ζ hζ => by
      obtain ⟨h1, -⟩ := h63 (γ x y) (hγs x y)
      have e : (fun ζ' => ‖pairF W i e₁ d α x y ζ ζ'‖) =
          fun ζ' => ‖pfG W (γ x y) ζ ζ' - regularPairFactor W (W.T i ^ e₁) (γ x y) ζ ζ'‖ := by
        funext ζ'; unfold pairF; simp only [hγdef, if_pos hE]
      rw [e]
      exact (h1 ζ hζ).2.1.trans (ENNReal.ofReal_le_ofReal (hpow _ (by linarith [norm_nonneg (γ x y)]) (hγn x y))))
    (fun x y hE ζ' hζ' => by
      obtain ⟨h1, -⟩ := h63 (γ x y) (hγs x y)
      have e : (fun ζ => ‖pairF W i e₁ d α x y ζ ζ'‖) =
          fun ζ => ‖pfG W (γ x y) ζ ζ' - regularPairFactor W (W.T i ^ e₁) (γ x y) ζ ζ'‖ := by
        funext ζ; unfold pairF; simp only [hγdef, if_pos hE]
      rw [e]
      exact (h1 ζ' hζ').2.2.trans (ENNReal.ofReal_le_ofReal (hpow _ (by linarith [norm_nonneg (γ x y)]) (hγn x y))))
    (fun a ζ hζ => by
      obtain ⟨-, h2⟩ := h63 (α a) (hsh a).1
      obtain ⟨b1, b2⟩ := (h2 a₀ hSrc).1 ζ hζ
      unfold srcF
      split_ifs
      · exact (norm_sub_le _ _).trans (by linarith [auxConst_nonneg.1])
      · linarith [auxConst_nonneg.1])
    (fun a ha => by
      obtain ⟨-, h2⟩ := h63 (α a) (hsh a).1
      have e : (fun ζ => ‖srcF W i e₁ a₀ d α a ζ‖) = fun ζ => ‖src W a₀ (α a) ζ - srcReg W (W.T i ^ e₁) a₀ (α a) ζ‖ := by
        funext ζ; unfold srcF; rw [if_pos ha]
      rw [e]
      refine (h2 a₀ hSrc).2.trans (ENNReal.ofReal_le_ofReal (hpow _ (by linarith [norm_nonneg (α a)]) ?_))
      linarith [hαn a])
    (fun j ζ hζ => by
      obtain ⟨ht, hs, hre⟩ := hleg' j
      exact (hFL _ ht (fun p hp => by
        by_contra h; exact (not_lt.2 (hs p h).2) hp) _ ζ _ (hIn ζ hζ) (by linarith)).trans hKL)
    (fun j ζ => leg_eq W (fun p => ⟨(hbar p).1, (hbar p).2.1⟩) _ _ (S j) (hSmem j) ζ)
    (fun j h hh => by
      obtain ⟨ht, hs, hre⟩ := hleg' j
      have hJetsAtNodeToIntervalValues : Long W c i e₁ (gL (legDataAndShift med lg d α j).1 (legDataAndShift med lg d α j).2 (S j)) :=
        long_gL (fun p => ⟨(hbar p).1, (hbar p).2.1⟩) _ _ _ _ _ hs
      have h1 := h62 _ hJetsAtNodeToIntervalValues h hh
      simp only [one_smul] at h1
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      have hg := gsq_gL_le_sum_norm_sq hbar2 (legDataAndShift med lg d α j).1 (legDataAndShift med lg d α j).2 hre (S j)
      have hpart : part 0 (W.X i ^ c.A) (legDataAndShift med lg d α j).1 = (legDataAndShift med lg d α j).1 := by
        funext p; unfold part
        split_ifs with hc
        · rfl
        · by_contra hne
          exact hc ⟨by have := (hbar p).2.2; exact_mod_cast (by omega : 0 < nm p), (hs p (Ne.symm hne)).2⟩
      have hsum : ∑ p ∈ S j, ‖(legDataAndShift med lg d α j).1 p‖ ^ 2 ≤ W.𝓛 i := by
        refine le_trans ?_ (hnsq _ ht)
        rw [hpart]
        unfold nsq
        refine Summable.sum_le_tsum (S j) (fun p _ => sq_nonneg _) ?_
        refine summable_of_ne_finset_zero (s := S j) fun p hp => ?_
        have : (legDataAndShift med lg d α j).1 p = 0 := by by_contra h; exact hp (hSmem j p h)
        simp [this]
      calc K62 * gsq (gL (legDataAndShift med lg d α j).1 (legDataAndShift med lg d α j).2 (S j)) ≤ K62 * W.𝓛 i :=
            mul_le_mul_of_nonneg_left (hg.trans hsum) hK62.1
        _ ≤ U := hK62.2
        _ ≤ κ₀ := hκU)
    (fun ζ hζ => ⟨h61 ζ hζ, hrho ζ.1 hζ.1⟩)
    (fun ξ hξ => hl32 _ (hball ξ α fun k => ⟨3 / 2 * W.ι i, hIn _ (hξ k), by linarith [(hsh k).2]⟩))
    (fun ξ => by rw [hint]; simp [hΓ])
    (fun x y k k' hk hk' hne hne' => measurable_pairF W c i M e₁ d α hT hFR hW hY hγre hϑ hIn x y k k' hk hk' hne hne')
    (fun a k _ _ => meas_srcF W c i M e₁ a₀ d α hT hFR hW hY ha₀ a k)
    (fun j h hh k => meas_half W i M hnm _ _ _ h hh k)
  refine key.trans ?_
  have hZ : 0 ≤ (2 + Sθ) ^ ((m : ℝ) * Cp) := Real.rpow_nonneg (by linarith) _
  have e1 : (2 * κ₀) ^ m = (2 * U) ^ m * (2 + Sθ) ^ ((m : ℝ) * Cp) := by
    rw [hκ₀, ← mul_assoc, mul_pow, ← Real.rpow_natCast ((2 + Sθ) ^ Cp) m, ← Real.rpow_mul (by linarith), mul_comm Cp]
  rw [e1]
  have hX : 0 ≤ U ^ (m * m + m) * U ^ (r + n) * (Fintype.card (Set (Fin m) → Fin 4) : ℝ) * (2 * U) ^ m * K32 *
      (2 + Sθ) ^ ((m : ℝ) * Cp) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hU0 _) (pow_nonneg hU0 _))
      (Nat.cast_nonneg _)) (pow_nonneg (by linarith) _)) hK32) hZ
  have hw := pow_le_pow_left₀ hKw.1 hKw.2 m
  calc U ^ (m * m + m) * U ^ (r + n) * (Fintype.card (Set (Fin m) → Fin 4) : ℝ) * ((2 * U) ^ m * (2 + Sθ) ^ ((m : ℝ) * Cp)) *
        (K32 * Kw ^ m)
      = (U ^ (m * m + m) * U ^ (r + n) * (Fintype.card (Set (Fin m) → Fin 4) : ℝ) * (2 * U) ^ m * K32 *
          (2 + Sθ) ^ ((m : ℝ) * Cp)) * Kw ^ m := by ring
    _ ≤ (U ^ (m * m + m) * U ^ (r + n) * (Fintype.card (Set (Fin m) → Fin 4) : ℝ) * (2 * U) ^ m * K32 *
          (2 + Sθ) ^ ((m : ℝ) * Cp)) * U ^ m := mul_le_mul_of_nonneg_left hw hX
    _ = _ := by ring
end ArtinGaloisProofs.A6Rest
