import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.ThreeFormsVanishing.Stabilisers

namespace AbsoluteGrothendieck.SecondMomentDistributions.ThreeFormsVanishing
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
open Classical
variable (p : ℕ) [Fact p.Prime]

theorem lt_G_mul (lg : ℤ_[p] → ℤ_[p]) (h1 : ∀ u ∈ U2 p, ∀ v ∈ U2 p, lg (u * v) = lg u + lg v)
    (α : Fin 3 → ℤ_[p]) (N' N : ℕ) (hN' : 2 ≤ N') (hN'N : N' ≤ N)
    (f : LocallyConstant (Lat p (Fin 3)) ℂ_[p]) (hf : IsInd p f (cell p N' (fun _ => 1)))
    (hc : Continuous (lt_phase p lg α N')) (F : LocallyConstant ℤ_[p] ℂ_[p])
    (cc : Fin 3 → ℤ_[p]) (hcc : ∀ i, ‖cc i - 1‖ ≤ InvPrimePow₂ p N) (hs : ∑ i, α i * lg (cc i) = 0)
    (x : Lat p (Fin 3)) :
    (f * LocallyConstant.comap ⟨lt_phase p lg α N', hc⟩ F) (fun i => cc i * x i) =
      (f * LocallyConstant.comap ⟨lt_phase p lg α N', hc⟩ F) x := by
  have hFv : ∀ y, (f * LocallyConstant.comap ⟨lt_phase p lg α N', hc⟩ F) y =
      f y * F (lt_phase p lg α N' y) := fun y => rfl
  rw [hFv, hFv, lt_phase_mul p lg h1 α N' N hN' hN'N cc hcc hs x]
  congr 1
  by_cases hx : x ∈ cell p N' (fun _ => 1)
  · rw [(hf x).1 hx, (hf _).1 ((lt_mul_cell p N' N hN'N cc hcc x).2 hx)]
  · rw [(hf x).2 hx, (hf _).2 (fun h' => hx ((lt_mul_cell p N' N hN'N cc hcc x).1 h'))]

theorem lt_NuDec_thm (hU1 : U1_Cut p) (hD3 : LevelFourierExpansion p) (hD3C : ExistsLevelCharacters p) (hSP : StationaryPhaseFourierBound p)
    (hpermOrbitBound : CommutingPermOrbitSumBound p) (hSEP : SeparationProperty p) : lt_NuDec p := by
  intro μ B N' N u hN' hN'N hO hFT hR hSc hInv hu hinj lg h1 h2 h3 α hsum hsumu hα0 f hf hc e he
    ε hε
  set a : Fin 3 → ℕ := fun i => (α i).valuation with ha
  have hαa : ∀ i, ‖α i‖ = InvPrimePow₂ p (a i) := fun i => PadicInt.norm_eq_zpow_neg_valuation (hα0 i)
  set A := a 0 + a 1 + a 2 with hAdef
  have hA : ∀ i, a i ≤ A := fun i => by fin_cases i <;> simp [hAdef] <;> omega
  have hu01 : u 0 - u 1 ≠ 0 := fun h => by
    have := hinj (sub_eq_zero.mp h); exact absurd this (by decide)
  set κ := (u 0 - u 1).valuation
  have hκ : ‖u 0 - u 1‖ = InvPrimePow₂ p κ := PadicInt.norm_eq_zpow_neg_valuation hu01
  have hN2 : 2 ≤ N := le_trans hN' hN'N
  have h22 : InvPrimePow₂ p 2 = (p : ℝ) ^ (-2 : ℤ) := by unfold InvPrimePow₂; norm_num
  have hPN := invPrimePow_antitone₂ p hN2
  have hbN : ‖((1 + (p : ℤ_[p]) ^ N : ℤ_[p])) - 1‖ = InvPrimePow₂ p N := by simp [InvPrimePow₂]
  have hbU : (1 + (p : ℤ_[p]) ^ N : ℤ_[p]) ∈ U2 p := by
    simp only [U2, Set.mem_ofPred_eq]; linarith
  have huU : ∀ i, u i ∈ U2 p := fun i => by simp only [U2, Set.mem_ofPred_eq]; linarith [hu i]
  set bU : ℤ_[p]ˣ := (PadicInt.isUnit_iff.mpr (lt_norm_U2 p _ hbU)).unit with hbUdef
  have hbv : (bU : ℤ_[p]) = 1 + (p : ℤ_[p]) ^ N := IsUnit.unit_spec _
  set uU : Fin 3 → ℤ_[p]ˣ := fun i => (PadicInt.isUnit_iff.mpr (lt_norm_U2 p _ (huU i))).unit
    with huUdef
  have huv : ∀ i, (uU i : ℤ_[p]) = u i := fun i => IsUnit.unit_spec _
  set E := A + κ + N with hE
  have hB0 : 0 ≤ B := by
    obtain ⟨χ0, hχ0f, -⟩ := hD3C e he (Fin 3) 0 (fun _ => 0)
    exact le_trans (norm_nonneg _) (hFT e he 0 _ χ0 hχ0f)
  have hε' : 0 < ε / (B + 1) := div_pos hε (by linarith)
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hε'
  refine ⟨2 * N' + 2 * A + 4 * E + 2 * k + 2, fun M hM F hF => ?_⟩
  simp only [base_push_apply, base_res_apply]
  set G := f * LocallyConstant.comap ⟨lt_phase p lg α N', hc⟩ F with hGdef
  set n := M + 2 with hn
  have hGform : ∀ y, G y = if ∀ i, ‖y i - 1‖ ≤ InvPrimePow₂ p N' then
      e (∑ i, ((α i * lg (y i) : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ M) else 0 := by
    intro y
    have hGv : G y = f y * F (lt_phase p lg α N' y) := rfl
    rw [hGv, hF]
    by_cases hy : y ∈ cell p N' (fun _ => 1)
    · have hy' : ∀ i, ‖y i - 1‖ ≤ InvPrimePow₂ p N' := hy
      rw [if_pos hy', (hf y).1 hy, one_mul]
      unfold lt_phase
      rw [if_pos hy]
      congr 2
      rw [show ((∑ i, α i * lg (y i) : ℤ_[p]) : ℚ_[p]) =
        PadicInt.Coe.ringHom (∑ i, α i * lg (y i)) from rfl, map_sum, Finset.sum_div]
      rfl
    · have hy' : ¬ ∀ i, ‖y i - 1‖ ≤ InvPrimePow₂ p N' := hy
      rw [if_neg hy', (hf y).2 hy, zero_mul]
  obtain ⟨hLev, hcoef⟩ := hSP e lg he h1 h2 N' M α a hN' (by omega) hαa
    (fun i => by have := hA i; omega) (⇑G) hGform
  have hχ := fun δ => hD3C e he (Fin 3) n δ
  set χ := fun δ => Classical.choose (hχ δ) with hχdef
  have hχf : ∀ δ x, χ δ x =
      e ((∑ i, (((δ i).val : ℕ) : ℚ_[p]) * ((x i : ℤ_[p]) : ℚ_[p])) / (p : ℚ_[p]) ^ n) :=
    fun δ => (Classical.choose_spec (hχ δ)).1
  have hχ0 : ∀ δ, χ δ 0 = 1 := fun δ => (Classical.choose_spec (hχ δ)).2.1
  have hχm : ∀ δ x y, χ δ (x + y) = χ δ x * χ δ y := fun δ => (Classical.choose_spec (hχ δ)).2.2
  have hFou : μ G = ∑ δ, levelFourierCoeff p e n G δ * μ (χ δ) := by
    rw [hD3 e he (Fin 3) μ n G hLev χ hχf]
    simp only [Fintype.card_fin]
    rfl
  set σ := lt_mulPerm p n (fun _ => bU) with hσ
  set τ := lt_mulPerm p n uU with hτ
  have hpow : ∀ c : Fin 3 → ℤ_[p]ˣ, (∀ i, (c i : ℤ_[p]) ∈ U2 p) →
      lt_mulPerm p n c ^ (p ^ n) = 1 := by
    intro c hc'
    rw [lt_mulPerm_pow]
    apply lt_mulPerm_eq_one
    intro i
    simp only [Pi.pow_apply, Units.val_pow_eq_pow_val]
    rw [hU1 _ (hc' i) (p ^ n), Nat.cast_pow, PadicInt.norm_p_pow]
    calc (p : ℝ) ^ (-(n : ℤ)) * ‖(c i : ℤ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(n : ℤ)) * 1 := by
          gcongr; exact PadicInt.norm_le_one _
      _ = InvPrimePow₂ p n := by rw [mul_one]
  have hGb : ∀ x, G (fun i => ((fun _ => bU) i : ℤ_[p]) * x i) = G x := fun x => by
    simp only [hbv]
    exact lt_G_mul p lg h1 α N' N hN' hN'N f hf hc F (fun _ => 1 + (p : ℤ_[p]) ^ N)
      (fun _ => hbN.le) (by simp only [← Finset.sum_mul, hsum, zero_mul]) x
  have hGu : ∀ x, G (fun i => (uU i : ℤ_[p]) * x i) = G x := fun x => by
    simp only [huv]
    exact lt_G_mul p lg h1 α N' N hN' hN'N f hf hc F u hu hsumu x
  have hInvb : Inv p μ (fun x i => ((fun _ => bU) i : ℤ_[p]) * x i) := by
    simp only [hbv]
    exact hSc _ hbN.le
  have hInvu : Inv p μ (fun x i => (uU i : ℤ_[p]) * x i) := by
    simp only [huv]
    exact hInv
  set l := (M + 1) / 2 + 1 with hl
  set R := (p : ℝ) ^ (3 * l) * B with hR
  have hR0 : 0 ≤ R := by have := lt_p_pos p; positivity
  have hsum_bd := hpermOrbitBound (Fin 3 → ZMod (p ^ n)) σ τ n E
    (fun δ => levelFourierCoeff p e n G δ * μ (χ δ)) R hR0
    (by show σ * τ = τ * σ; rw [hσ, hτ, lt_mulPerm_mul, lt_mulPerm_mul, mul_comm])
    (hpow _ (fun _ => by rw [hbv]; exact hbU))
    (hpow _ (fun i => by rw [huv]; exact huU i))
    (fun δ => by
      rw [levelFourierCoeff_inv p e he n G hLev _ hGb δ, lt_chr_inv p e he n μ χ hχf _ hInvb δ])
    (fun δ => by
      rw [levelFourierCoeff_inv p e he n G hLev _ hGu δ, lt_chr_inv p e he n μ χ hχf _ hInvu δ])
    (fun δ => by
      rw [norm_mul]
      exact mul_le_mul ((hcoef δ _ rfl).1) (hFT e he n δ (χ δ) (hχf δ)) (norm_nonneg _)
        (by have := lt_p_pos p; positivity))
    (fun δ hδ s t hst => by
      have hg0 : levelFourierCoeff p e n G δ ≠ 0 := left_ne_zero_of_mul hδ
      have hnd := (hcoef δ _ rfl).2 hg0
      exact lt_stab p hSEP n bU uU N κ A (by rw [hbv]; exact hbU) (by rw [hbv]; exact hbN)
        (fun i => by rw [huv]; exact huU i) (by rw [huv, huv]; exact hκ) a hA (by omega)
        δ hnd s t hst)
  rw [hFou]
  refine le_trans hsum_bd ?_
  have hp := lt_p_pos p
  have hexp : 3 * l + 2 * E + k ≤ 2 * n := by omega
  have hle : (p : ℝ) ^ (3 * l) * (p : ℝ) ^ (2 * E) * (p : ℝ) ^ k ≤ (p : ℝ) ^ (2 * n) := by
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (lt_one_le_p p) hexp
  have hk' : (p : ℝ) ^ (-(k : ℤ)) = ((p : ℝ) ^ k)⁻¹ := by rw [zpow_neg, zpow_natCast]
  rw [hk'] at hk
  have hpk : 0 < (p : ℝ) ^ k := by positivity
  have hpn : 0 < (p : ℝ) ^ (2 * n) := by positivity
  calc R * (p : ℝ) ^ (2 * E) / (p : ℝ) ^ (2 * n)
      ≤ B * ((p : ℝ) ^ k)⁻¹ := by
        rw [hR, div_le_iff₀ hpn]
        calc (p : ℝ) ^ (3 * l) * B * (p : ℝ) ^ (2 * E)
            = B * ((p : ℝ) ^ k)⁻¹ * ((p : ℝ) ^ (3 * l) * (p : ℝ) ^ (2 * E) * (p : ℝ) ^ k) := by
              field_simp
          _ ≤ B * ((p : ℝ) ^ k)⁻¹ * (p : ℝ) ^ (2 * n) := by gcongr
    _ ≤ (B + 1) * ((p : ℝ) ^ k)⁻¹ := by gcongr; linarith
    _ ≤ ε := by
        have := (lt_div_iff₀' (by linarith : (0 : ℝ) < B + 1)).mp hk
        linarith

end
end AbsoluteGrothendieck.SecondMomentDistributions.ThreeFormsVanishing
