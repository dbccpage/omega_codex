import Gln.AnabelianGeometry.Foundations.TraceFormula.OrbitalIntegrals.Part02
noncomputable section
open Classical Matrix Polynomial Pointwise MulAction
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics Function
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {X : Ce ka K} {x : P ka K} {t : K} {V : P X.kb X.L}
  {Om : Type} [Field Om] {γ : GL (Fin k) K} {δ c : G X k}

theorem lg_one_eq_fj (j : ℤ) : (lg (one ka K) x x j : G (one ka K) k → Om) = fj x j := funext fun _ => if_pos fun _ h e => (e (Subtype.ext h)).elim

theorem ln_of_ln_inv (hk : 1 ≤ k) (hγ : Irreducible γ.val.charpoly) (h : IsLocalNormUpToUnit X x γ⁻¹) : IsLocalNormUpToUnit X x γ := by
  obtain ⟨δ, g, h1, h2⟩ := h
  rw [map_inv, Commute.inv_left_iff] at h1
  have : ∀ n, nm (tg X) n δ⁻¹ = (nm (tg X) n δ)⁻¹ ∧ Commute (io X γ) (nm (tg X) n δ) ∧ Commute (io X γ) ((tg X)^[n] δ) := fun n => by
    induction n with
    | zero => exact ⟨inv_one.symm, .one_right _, h1⟩
    | succ n ih =>
      rw [twistedNorm_succ, twistedNorm_succ, iterate_succ_apply', ih.1, iterate_map_inv]
      exact ⟨(commute_of_commute_baseChange_irreducible hk hγ ih.2.1 ih.2.2).mul_inv.symm, ih.2.1.mul_right ih.2.2, commute_io_tg ih.2.2⟩
  refine ⟨δ⁻¹, g, h1.inv_right, ?_⟩
  rw [map_inv, inv_inv, TwistedNorm₃, ← (this _).2.1.eq] at h2
  rw [TwistedNorm₃, (this _).1]
  simpa [mul_assoc] using inv_mem h2

theorem orbitalIntegral_third_lemma_of_premises : E0 → ClosureApproximationDescent → TwistedClassNorms → AdjoinRingOverPlace → LocalUnitCountComparison → LA → LegBiinvariance → L3 := by
  intro h0 _ _ _ hU hA hB ka K _ _ _ X Om _ _ k hX hk x V j j₀ hV hj e
  have h1 := (h0 ka K X ℚ 1 hX le_rfl).1
  obtain ⟨t, H⟩ := exists_isPlaceCycleAbove h0 hX hV
  have e1 : ∀ j₀ : ℤ, j₀ * x.deg = j₀ * (one ka K).n * x.deg := fun _ => by simp
  have B := fun j j₀ => hB ka K X Om k hX hk x V j j₀ hV
  have B1 := fun j₀ => hB ka K _ Om k h1 hk x x j₀ j₀ rfl (e1 j₀)
  have pos : ∀ j j₀ : ℤ, 0 < j → j₀ * x.deg = j * X.n * V.deg → ∀ γ : GL (Fin k) K, Irreducible γ.val.charpoly →
      (∀ δ, IsEllipticNormPair X γ δ → (LocalOrbitalSum X x 0 δ (lg X x V j) : Om) = LocalOrbitalSum (one ka K) x 0 γ (lg _ x x j₀)) ∧
      ((LocalOrbitalSum (one ka K) x 0 γ (lg _ x x j₀) : Om) ≠ 0 → IsLocalNormUpToUnit X x γ) := fun j j₀ hj e γ hγ => by
    have d1 : V.deg ≠ 0 := left_ne_zero_of_mul (H.deg ▸ place_deg_ne_zero_of_extension hX x)
    have d2 := H.n1
    have j0 : 0 < j₀ := pos_of_mul_pos_left (e ▸ by positivity : 0 < j₀ * x.deg) (Int.natCast_nonneg _)
    by_cases hd : HasIntegralCharpolyDetValuation x γ j₀
    · obtain ⟨κ, hκ⟩ := hA ka K Om k x γ j₀ j0 hγ hd
      rw [(hκ (one ka K) x j₀ h1 rfl (e1 _)).2 γ (pr_one_self_of_irreducible_charpoly hγ)]
      exact ⟨fun δ hP => by rw [(hκ X V j hX hV e).2 δ hP, hU ka K X Om k hX hk x γ δ j₀ hP hd],
        fun h => (hκ X V j hX hV e).1 (Nat.cast_ne_zero.1 (left_ne_zero_of_mul h))⟩
    · rw [((B1 j₀).2 γ γ (pr_one_self_of_irreducible_charpoly hγ)).1 j0 hd]
      exact ⟨fun δ hP => ((B j j₀ e).2 γ δ hP).1 hj hd, fun h => (h rfl).elim⟩
  rw [← lg_one_eq_fj]
  refine ⟨(B j j₀ e).1, (B1 j₀).1, fun γ hγ => ?_⟩
  rcases hj.lt_or_gt with hj | hj
  swap; · exact pos j j₀ hj e γ hγ
  have e' : -j₀ * x.deg = -j * X.n * V.deg := by linear_combination -e
  obtain ⟨p1, p2⟩ := pos _ _ (neg_pos.2 hj) e' _ (irreducible_charpoly_inv hγ)
  obtain ⟨η, q1, q2⟩ := ((B1 (-j₀)).2 γ γ (pr_one_self_of_irreducible_charpoly hγ)).2
  obtain rfl : η = γ⁻¹ := (mul_one η).symm.trans q1.2.2
  rw [neg_neg] at q2
  rw [q2]
  refine ⟨fun δ hP => ?_, fun h => ln_of_ln_inv hk hγ (p2 h)⟩
  obtain ⟨η, q3, q4⟩ := ((B _ _ e').2 γ δ hP).2
  rw [← p1 η q3, ← q4, neg_neg]
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
