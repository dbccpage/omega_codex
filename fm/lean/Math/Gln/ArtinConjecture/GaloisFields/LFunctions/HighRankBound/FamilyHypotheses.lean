import Gln.ArtinConjecture.GaloisFields.LFunctions.HighRankBound.PairFactorIdentity
set_option autoImplicit false
open MeasureTheory Complex Filter Topology Metric
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.A6High
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

lemma integrand_hypotheses_at_family (hAx : W.Ax c) (hApi : MeanValueSeriesProperties.MeanValueBasicProperties) (nB : ℕ) {e₁ : ℝ}
    (hdiff : ∀ (κ κ₁ : Kind B), DifferentiableOn ℂ (fun v : ℂ × ℂ × ℂ => pfG W v.1 (κ, v.2.1) (κ₁, v.2.2))
      {v | ∀ a ∈ kindPointMembers (κ, v.2.1), ∀ b ∈ kindPointMembers (κ₁, v.2.2), W.Pool c i a.1 ∧ W.Pool c i b.1 ∧
        |a.2.re| + |b.2.re| < v.1.re})
    {KA KL ε : ℝ}
    (hFA : ∀ (γ : ℂ) ξ ξ₁ (x x₁ : ℝ), ArtinGalois.FactorConvergenceClaims.MembersInStrip W c i x ξ → ArtinGalois.FactorConvergenceClaims.MembersInStrip W c i x₁ ξ₁ → x + x₁ + W.ι i / 2 ≤ γ.re →
      pfG W γ ξ ξ₁ = D (sh (chG W ξ) γ) (chG W ξ₁) ∧ ‖pfG W γ ξ ξ₁‖ ≤ KA * W.T i ^ ε)
    (hFL : ∀ a, Tame W c i nB a → (∀ p, W.X i ^ c.A < nm p → a p = 0) → ∀ (α : ℂ) ξ (x : ℝ),
      ArtinGalois.FactorConvergenceClaims.MembersInStrip W c i x ξ → x ≤ α.re + 2 * W.ι i → ‖pr a (sh (chG W ξ) α)‖ ≤ KL * W.T i ^ ε ∧
        ‖src W a α ξ‖ ≤ KL * W.T i ^ ε)
    {K₀ K₄ Km : ℝ} (hK₄ : 0 ≤ K₄) (hK₀ : ∀ a, Tame W c i nB a → ∀ p, ‖a p‖ ≤ K₀ * (nm p : ℝ) ^ (-c.ϑ))
    (hb41 : ∀ π, B.rank π ≤ c.R → ∀ p, ‖B.dat π p‖ ≤ K₄ * (nm p : ℝ) ^ (-c.ϑ)) {P₀ : ℕ}
    (hmB : ∀ a : B.P → ℂ, (∀ p, ‖a p‖ ≤ (max K₀ 0 + 2 * K₄ * P₀) * (nm p : ℝ) ^ (-c.ϑ / 2)) →
      ‖W.placewiseMean i 1 a‖ ≤ Km)
    (he : ArtinGaloisProofs.IdlePieceBound.Env W c i) (hε : 0 ≤ ε)
    {a₀ : B.P → ℂ} {med : List (B.P → ℂ)} {r : ℕ} {lg : Fin r → B.P → ℂ} (hL : Legs W c i nB e₁ a₀ med lg)
    (he₁ : W.T i ^ e₁ ≤ W.X i ^ c.A) (s : Finset (Fin r)) {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ c.ϑ / 2) :
    IntegrandHolomorphyHypotheses W c i a₀ (laS lg s) (loS med lg s) x (max 1 (max KA KL) * W.T i ^ ε) Km (max K₀ 0 + 2 * K₄ * P₀) P₀
      (2 * c.A) (nB + 2 * c.A) := by
  have hT1 : 1 ≤ W.T i := by linarith [hAx.T1 i]
  have hX1 : 1 ≤ W.X i := one_le_pow₀ hT1
  obtain ⟨hr, hmed, ⟨ha₀t, ha₀s⟩, hmedt, hlgt⟩ := hL
  have hTe : 1 ≤ W.T i ^ ε := Real.one_le_rpow hT1 hε
  have hKA : KA * W.T i ^ ε ≤ max 1 (max KA KL) * W.T i ^ ε :=
    mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)
  have hKL : KL * W.T i ^ ε ≤ max 1 (max KA KL) * W.T i ^ ε :=
    mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)
  have hXh : W.X i ^ (1 / 2 : ℝ) ≤ W.X i ^ c.A := by
    calc W.X i ^ (1 / 2 : ℝ) ≤ W.X i ^ ((c.A : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hX1 (by have := hAx.A1.1; norm_cast at this ⊢; linarith [show (1 : ℝ) ≤ c.A by exact_mod_cast this])
      _ = W.X i ^ c.A := Real.rpow_natCast _ _
  have hs₀ : ∀ p, W.X i ^ c.A < nm p → a₀ p = 0 := fun p hp => ha₀s p (lt_of_le_of_lt he₁ hp)
  have hsl : ∀ l ∈ laS lg s ++ loS med lg s, Tame W c i nB l ∧ ∀ p, W.X i ^ c.A < nm p → l p = 0 := by
    intro l hl
    rcases List.mem_append.1 hl with hl | hl
    · obtain ⟨k, rfl⟩ := exists_eq_of_mem_laS hl
      refine ⟨(hlgt k).1, fun p hp => ?_⟩
      by_contra h
      exact absurd (hlgt k).2 (fun hs => by have := (hs p h).2; linarith)
    · rcases mem_or_exists_eq_of_mem_loS hl with hl | ⟨k, rfl⟩
      · refine ⟨(hmedt l hl).1, fun p hp => ?_⟩
        by_contra h
        have := ((hmedt l hl).2 p h).2; linarith
      · refine ⟨(hlgt k).1, fun p hp => ?_⟩
        by_contra h
        have := ((hlgt k).2 p h).2; linarith
  have hmono := hApi.1
  have hfinS := ((hmono B.toPlaces hAx.pl).2.1 (W.X i ^ c.A)).1
  have hKm0 : 0 ≤ Km := (norm_nonneg _).trans (hmB 0 fun p => by
    simp only [Pi.zero_apply, norm_zero]
    have : 0 ≤ max K₀ 0 + 2 * K₄ * P₀ := by positivity
    positivity)
  refine integrand_hypotheses_of_bounds hAx hApi hdiff ⟨hfinS.toFinset, fun p hp => ?_⟩ ?_ hx0 he.hi ?_ ?_ ?_ ?_ hmB ?_ ?_ hKm0
  · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hp
    have hp' : W.X i ^ c.A < nm p := hp
    exact ⟨hs₀ p hp', fun l hl => (hsl l (List.mem_append_left _ hl)).2 p hp',
      fun l hl => (hsl l (List.mem_append_right _ hl)).2 p hp'⟩
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) hTe
  · intro γ ξ ξ₁ hp hp1 h1 h2 hγ
    rw [pairFactor_eq_groupPairFactor_inl]
    exact ((hFA γ _ _ x x (In_inl hp h1) (In_inl hp1 h2) (by linarith)).2).trans hKA
  · intro l hl β hβ ξ hp hxξ
    rw [← chG_inl_eq_chg]
    exact ((hFL l (hsl l hl).1 (hsl l hl).2 β _ x (In_inl hp hxξ) hβ).1).trans hKL
  · intro β hβ ξ hp hxξ
    exact ((hFL a₀ ha₀t hs₀ β _ x (In_inl hp hxξ) hβ).2).trans hKL
  · intro u gs hu hg hn p
    refine ball_bound hAx.pl hx hK₄ (fun p => (hK₀ a₀ ha₀t p).trans ?_) ?_ u gs hu hg hn p
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · intro π hπ q
      have hoff : ∀ π', ‖W.dat π' q‖ ≤ ‖B.dat π' q‖ := fun π' => by
        simp only [TowerWithFamilies.dat, off]; split_ifs <;> simp
      exact ⟨(hoff π).trans (hb41 π hπ.1 q),
        (hoff _).trans (hb41 _ (ArtinGaloisProofs.IdlePieceBound.pool_star hAx hπ).1 q)⟩
  · rw [length_laS]; have := Finset.card_le_univ s; simp at this; omega
  · rw [length_loS]; have := Finset.card_le_univ sᶜ; simp at this; omega

end ArtinGaloisProofs.A6High
