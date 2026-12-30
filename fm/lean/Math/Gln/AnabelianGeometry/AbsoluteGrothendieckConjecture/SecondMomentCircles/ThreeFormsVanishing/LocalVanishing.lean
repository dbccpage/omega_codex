import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.ThreeFormsVanishing.LocalPushforward

namespace AbsoluteGrothendieck.SecondMomentDistributions.ThreeFormsVanishing
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
open Classical
variable (p : ℕ) [Fact p.Prime]

theorem lt_cast_sum {κ : Type} [Fintype κ] (f : κ → ℤ_[p]) :
    ((∑ i, f i : ℤ_[p]) : ℚ_[p]) = ∑ i, ((f i : ℤ_[p]) : ℚ_[p]) := by
  rw [show ((∑ i, f i : ℤ_[p]) : ℚ_[p]) = PadicInt.Coe.ringHom (∑ i, f i) from rfl, map_sum]
  rfl

theorem localThreeFormsVanishing_of (hcore : L3coreE_Cut p) (hPhi : lt_PhiPow p) (hU1 : U1_Cut p)
    (hD3C : ExistsLevelCharacters p) (hD4F : FourierBoundCellRestriction p) (hD5O : OrderTwoGrowthPushforward p) (hIND : TopologicalExistenceClaim p) :
    localThreeFormsVanishing p := by
  intro ι _ μ B Φ lam u hΦ hlam hu hinj hO hFT hR hI hSc a V n hV hVn g hg
  have hp := lt_p_pos p
  have hVn' : V ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have h22 : InvPrimePow₂ p 2 = (p : ℝ) ^ (-2 : ℤ) := by unfold InvPrimePow₂; norm_num
  have hPn2 := invPrimePow_antitone₂ p hn2
  set Tc : C(Lat p ι, Lat p (Fin 3)) := ⟨lt_T p lam a, lt_T_cont p lam a⟩ with hTc
  set u' : Fin 3 → ℤ_[p] := fun j => u j ^ (p ^ n) with hu'
  have hu'1 : ∀ j, ‖u' j - 1‖ ≤ InvPrimePow₂ p n := by
    intro j
    show ‖u j ^ (p ^ n) - 1‖ ≤ InvPrimePow₂ p n
    rw [hU1 _ (hu j) (p ^ n), Nat.cast_pow, PadicInt.norm_p_pow]
    calc (p : ℝ) ^ (-(n : ℤ)) * ‖u j - 1‖ ≤ (p : ℝ) ^ (-(n : ℤ)) * 1 := by
          gcongr; exact PadicInt.norm_le_one _
      _ = InvPrimePow₂ p n := by rw [mul_one]
  have hu'U : ∀ j, u' j ∈ U2 p := fun j => by
    simp only [U2, Set.mem_ofPred_eq]; linarith [hu'1 j]
  have hu'n : ∀ j, ‖u' j‖ = 1 := fun j => lt_norm_U2 p _ (hu'U j)
  have hinj' : Function.Injective u' := by
    intro i j h
    apply hinj
    refine lt_pow_inj p hU1 _ _ (hu i) (hu j) (p ^ n) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
      ?_ h
    rw [Nat.cast_pow, PadicInt.norm_p_pow]; positivity
  have hOrd : HasOrderTwoGrowth p (push p (res p μ g) Tc) :=
    hD5O ι (Fin 3) μ g (cell p n a) Tc V hg
      (fun x hx y hy m hxy j => lt_T_lip p lam a V n hV hVn' x y hx hy m hxy j) hO
  have hRat : Rat p (push p (res p μ g) Tc) := lt_rat_push p μ g _ hg Tc hR
  have hcl : ∀ (A : Lat p ι → Lat p ι), (∀ x i, ‖A x i - x i‖ ≤ InvPrimePow₂ p n) → ∀ x, g (A x) = g x := by
    intro A hA x
    by_cases hx : x ∈ cell p n a
    · rw [(hg x).1 hx, (hg _).1 ((lt_close_cell p n a x (A x) (hA x)).2 hx)]
    · rw [(hg x).2 hx, (hg _).2 (fun h => hx ((lt_close_cell p n a x (A x) (hA x)).1 h))]
  have hScal : ∀ b : ℤ_[p], ‖b - 1‖ ≤ InvPrimePow₂ p n →
      Inv p (push p (res p μ g) Tc) (fun x => b • x) := by
    intro b hb
    have hbU : b ∈ U2 p := by simp only [U2, Set.mem_ofPred_eq]; linarith
    have hb1 : ‖b‖ = 1 := lt_norm_U2 p b hbU
    apply lt_push_inv p μ g Tc (fun x => b • x) (fun y => b • y)
    · apply hcl
      intro x i
      show ‖b * x i - x i‖ ≤ InvPrimePow₂ p n
      have : b * x i - x i = (b - 1) * x i := by ring
      rw [this, norm_mul]
      calc ‖b - 1‖ * ‖x i‖ ≤ InvPrimePow₂ p n * 1 :=
            mul_le_mul hb (PadicInt.norm_le_one _) (norm_nonneg _) (invPrimePow_gt_zero p n).le
        _ = InvPrimePow₂ p n := mul_one _
    · intro x
      show lt_T p lam a (b • x) = b • lt_T p lam a x
      rw [lt_T_smul p lam a (fun _ => b) (fun _ => hb1) (fun x => b • x)
        (fun j x => by simp [map_smul]) x]
      rfl
    · exact hSc b hbU
  have hDiag : Inv p (push p (res p μ g) Tc) (fun y i => u' i * y i) := by
    apply lt_push_inv p μ g Tc ⇑(Φ ^ (p ^ n)) (fun y i => u' i * y i)
    · apply hcl
      intro x i
      exact le_trans (hPhi ι Φ hΦ n x i) (invPrimePow_antitone₂ p (by omega))
    · intro x
      exact lt_T_smul p lam a u' hu'n _ (fun j x => lt_lam_pow p Φ (lam j) (u j) (hlam j) (p ^ n) x) x
    · exact lt_inv_pow p μ Φ hI (p ^ n)
  have hFTe : FourierBoundedOnCharacters p (push p (res p μ g) Tc) ((p : ℝ) ^ (Fintype.card ι * n) * B) := by
    intro e he m δ χ hχ
    simp only [base_push_apply, base_res_apply]
    have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have ha0 : ∀ j, ((lam j a : ℤ_[p]) : ℚ_[p]) ≠ 0 := by
      intro j h
      have : ‖lam j a‖ = 0 := by rw [PadicInt.norm_def, h, norm_zero]
      linarith [hV j, invPrimePow_gt_zero p V]
    have hd : ∀ j, ‖(p : ℚ_[p]) ^ V / ((lam j a : ℤ_[p]) : ℚ_[p])‖ ≤ 1 := by
      intro j
      rw [norm_div, Padic.norm_p_pow, PadicInt.padic_norm_e_of_padicInt,
        div_le_one (lt_of_lt_of_le (invPrimePow_gt_zero p V) (hV j))]
      exact hV j
    set d : Fin 3 → ℤ_[p] := fun j => clampToPadicInt p ((p : ℚ_[p]) ^ V / ((lam j a : ℤ_[p]) : ℚ_[p]))
      with hddef
    have hdv : ∀ j, ((d j : ℤ_[p]) : ℚ_[p]) = (p : ℚ_[p]) ^ V / ((lam j a : ℤ_[p]) : ℚ_[p]) :=
      fun j => clampToPadicInt_val p _ (hd j)
    set ℓ : Lat p ι →ₗ[ℤ_[p]] ℤ_[p] := ∑ j, ((((δ j).val : ℕ) : ℤ_[p]) * d j) • lam j with hℓdef
    have hℓ : ∀ x, ℓ x = ∑ j, (((δ j).val : ℕ) : ℤ_[p]) * d j * lam j x := fun x => by
      simp [hℓdef, LinearMap.sum_apply, smul_eq_mul]
    set δ' : ι → ZMod (p ^ (m + V)) :=
      fun i => PadicInt.toZModPow (m + V) (ℓ (fun k => if i = k then 1 else 0)) with hδ'
    obtain ⟨χ', hχ'f, hχ'0, hχ'm⟩ := hD3C e he ι (m + V) δ'
    have heq : g * LocallyConstant.comap Tc χ = g * χ' := by
      ext x
      show g x * χ (lt_T p lam a x) = g x * χ' x
      by_cases hx : x ∈ cell p n a
      · congr 1
        have hTv : ∀ j, ((lt_T p lam a x j : ℤ_[p]) : ℚ_[p]) =
            ((lam j x : ℤ_[p]) : ℚ_[p]) / ((lam j a : ℤ_[p]) : ℚ_[p]) :=
          fun j => (lt_T_near p lam a V n hV hVn' x hx j).1
        rw [hχ, hχ'f]
        have step1 : e ((∑ i, (((δ' i).val : ℕ) : ℚ_[p]) * ((x i : ℤ_[p]) : ℚ_[p])) /
            (p : ℚ_[p]) ^ (m + V)) = e (((ℓ x : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ (m + V)) := by
          have hc : (∑ i, (((δ' i).val : ℕ) : ℚ_[p]) * ((x i : ℤ_[p]) : ℚ_[p])) =
              ((∑ i, (((δ' i).val : ℕ) : ℤ_[p]) * x i : ℤ_[p]) : ℚ_[p]) := by
            rw [lt_cast_sum]; rfl
          rw [hc]
          apply lt_e_congr p e he (m + V)
          rw [← lt_zmod_eq, LinearMap.pi_apply_eq_sum_univ ℓ x]
          simp only [map_sum, map_mul, lt_val_cast, hδ', smul_eq_mul]
          apply Finset.sum_congr rfl
          intro i _
          ring
        rw [step1]
        congr 1
        rw [hℓ x, lt_cast_sum, Finset.sum_div, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro j _
        rw [PadicInt.coe_mul, PadicInt.coe_mul, hdv, hTv, PadicInt.coe_natCast, pow_add]
        field_simp [ha0 j, hp0]
      · rw [(hg x).2 hx, zero_mul, zero_mul]
    rw [heq]
    exact hD4F ι μ B n a g hg hFT χ' hχ'0 hχ'm
  obtain ⟨f0, hf0⟩ := hIND (Lat p (Fin 3)) (cell p (n - V) (fun _ => 1)) (lt_cell_clopen p _ _)
  have key := hcore (push p (res p μ g) Tc) ((p : ℝ) ^ (Fintype.card ι * n) * B) (n - V) n u'
    (by omega) (by omega) hOrd hFTe hRat hScal hDiag hu'1 hinj' f0 hf0
  have h0 : push p (res p μ g) Tc f0 = μ g := by
    simp only [base_push_apply, base_res_apply]
    congr 1
    ext x
    show g x * f0 (lt_T p lam a x) = g x
    by_cases hx : x ∈ cell p n a
    · rw [(hf0 _).1 (fun j => (lt_T_near p lam a V n hV hVn' x hx j).2), mul_one]
    · rw [(hg x).2 hx, zero_mul]
  rw [← h0]
  exact key

end
end AbsoluteGrothendieck.SecondMomentDistributions.ThreeFormsVanishing
