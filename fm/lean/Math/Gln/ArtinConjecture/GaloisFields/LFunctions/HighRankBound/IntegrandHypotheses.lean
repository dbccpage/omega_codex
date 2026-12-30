import Gln.ArtinConjecture.GaloisFields.LFunctions.HighRankBound.FamilyBound
set_option autoImplicit false
open MeasureTheory Complex Filter Topology Metric
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.A6High
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

lemma one_le_norm_of_places_ax (hB : B.toPlaces.HasBoundedNormMultiplicity) (p : B.P) : (1 : ℝ) ≤ nm p := by
  have h := ArtinGaloisProofs.IdlePieceBound.cast_nm_pos_of_ax hB p
  have : 0 < nm p := by exact_mod_cast h
  exact_mod_cast this

lemma nm_rpow_le_nm_rpow (hB : B.toPlaces.HasBoundedNormMultiplicity) (p : B.P) {a b : ℝ} (h : a ≤ b) : (nm p : ℝ) ^ a ≤ (nm p : ℝ) ^ b :=
  Real.rpow_le_rpow_of_exponent_le (one_le_norm_of_places_ax hB p) h

lemma ball_bound (hB : B.toPlaces.HasBoundedNormMultiplicity) {a₀ : B.P → ℂ} {K₀ K₄ x : ℝ} {P₀ : ℕ} (hx : x ≤ c.ϑ / 2)
    (hK₄ : 0 ≤ K₄) (ha₀ : ∀ p, ‖a₀ p‖ ≤ K₀ * (nm p : ℝ) ^ (-c.ϑ))
    (hdat : ∀ π, W.Pool c i π → ∀ p, ‖W.dat π p‖ ≤ K₄ * (nm p : ℝ) ^ (-c.ϑ) ∧
      ‖W.dat (B.star π) p‖ ≤ K₄ * (nm p : ℝ) ^ (-c.ϑ))
    (u : ℂ) (gs : List (Grp B)) (hu : 0 ≤ u.re)
    (hg : ∀ g ∈ gs, 0 ≤ g.1.re ∧ ∀ ξ ∈ g.2, W.Pool c i ξ.1 ∧ |ξ.2.re| ≤ x) (hn : particleCount gs ≤ P₀) (p : B.P) :
    ‖(sh a₀ u + TotalGroupData W gs) p‖ ≤ (K₀ + 2 * K₄ * P₀) * (nm p : ℝ) ^ (-c.ϑ / 2) := by
  have hth := ArtinGaloisProofs.IdlePieceBound.theta_pos (c := c)
  have hn0 : 0 < (nm p : ℝ) := ArtinGaloisProofs.IdlePieceBound.cast_nm_pos_of_ax hB p
  have hK₀ : 0 ≤ K₀ := by
    have := (norm_nonneg _).trans (ha₀ p)
    exact nonneg_of_mul_nonneg_left this (by positivity)
  have h1 : ‖sh a₀ u p‖ ≤ K₀ * (nm p : ℝ) ^ (-c.ϑ / 2) := by
    rw [ArtinGaloisProofs.IdlePieceBound.sh_norm hB]
    have hle : (nm p : ℝ) ^ (-u.re) ≤ 1 := by
      calc (nm p : ℝ) ^ (-u.re) ≤ (nm p : ℝ) ^ (0 : ℝ) := nm_rpow_le_nm_rpow hB p (by linarith)
        _ = 1 := Real.rpow_zero _
    calc ‖a₀ p‖ * (nm p : ℝ) ^ (-u.re) ≤ K₀ * (nm p : ℝ) ^ (-c.ϑ) * 1 :=
          mul_le_mul (ha₀ p) hle (by positivity) (by positivity)
      _ ≤ K₀ * (nm p : ℝ) ^ (-c.ϑ / 2) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left (nm_rpow_le_nm_rpow hB p (by linarith)) hK₀
  have hchg : ∀ ξ : Ptc B, W.Pool c i ξ.1 → |ξ.2.re| ≤ x →
      ‖W.chg ξ p‖ ≤ 2 * K₄ * (nm p : ℝ) ^ (-c.ϑ / 2) := by
    intro ξ hp hre
    have hb : ∀ z : ℂ, |z.re| ≤ x → ∀ d : B.P → ℂ, ‖d p‖ ≤ K₄ * (nm p : ℝ) ^ (-c.ϑ) →
        ‖sh d z p‖ ≤ K₄ * (nm p : ℝ) ^ (-c.ϑ / 2) := by
      intro z hz d hd
      rw [ArtinGaloisProofs.IdlePieceBound.sh_norm hB]
      calc ‖d p‖ * (nm p : ℝ) ^ (-z.re) ≤ K₄ * (nm p : ℝ) ^ (-c.ϑ) * (nm p : ℝ) ^ x :=
            mul_le_mul hd (nm_rpow_le_nm_rpow hB p (by linarith [neg_abs_le z.re])) (by positivity) (by positivity)
        _ = K₄ * (nm p : ℝ) ^ (-c.ϑ + x) := by rw [mul_assoc, ← Real.rpow_add hn0]
        _ ≤ K₄ * (nm p : ℝ) ^ (-c.ϑ / 2) :=
            mul_le_mul_of_nonneg_left (nm_rpow_le_nm_rpow hB p (by linarith)) hK₄
    have e : W.chg ξ p = sh (W.dat (B.star ξ.1)) (-ξ.2) p - sh (W.dat ξ.1) ξ.2 p := rfl
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have h2 := hb (-ξ.2) (by simpa using hre) _ (hdat ξ.1 hp p).2
    have h3 := hb ξ.2 hre _ (hdat ξ.1 hp p).1
    linarith
  have hJ : ‖TotalGroupData W gs p‖ ≤ particleCount gs * (2 * K₄ * (nm p : ℝ) ^ (-c.ϑ / 2)) := by
    unfold TotalGroupData particleCount
    rw [lsum_apply, List.map_map]
    refine (lsum_le' _ _ (fun g => g.2.length * (2 * K₄ * (nm p : ℝ) ^ (-c.ϑ / 2))) fun g hgm => ?_).trans
      (le_of_eq ?_)
    · simp only [Function.comp_apply]
      rw [ArtinGaloisProofs.IdlePieceBound.sh_norm hB]
      have hle : (nm p : ℝ) ^ (-g.1.re) ≤ 1 := by
        calc (nm p : ℝ) ^ (-g.1.re) ≤ (nm p : ℝ) ^ (0 : ℝ) := nm_rpow_le_nm_rpow hB p (by linarith [(hg g hgm).1])
          _ = 1 := Real.rpow_zero _
      have : ‖W.J g.2 p‖ ≤ g.2.length * (2 * K₄ * (nm p : ℝ) ^ (-c.ϑ / 2)) := by
        unfold TowerWithFamilies.J
        rw [lsum_apply, List.map_map]
        exact lsum_le _ _ fun ξ hξ => hchg ξ ((hg g hgm).2 ξ hξ).1 ((hg g hgm).2 ξ hξ).2
      calc ‖W.J g.2 p‖ * (nm p : ℝ) ^ (-g.1.re) ≤ (g.2.length * (2 * K₄ * (nm p : ℝ) ^ (-c.ϑ / 2))) * 1 :=
            mul_le_mul this hle (by positivity) (by positivity)
        _ = _ := mul_one _
    · rw [List.sum_map_mul_right]
      simp [Nat.cast_list_sum, List.map_map, Function.comp_def]
  rw [Pi.add_apply]
  refine (norm_add_le _ _).trans ?_
  have hP : (particleCount gs : ℝ) ≤ P₀ := by exact_mod_cast hn
  have : (particleCount gs : ℝ) * (2 * K₄ * (nm p : ℝ) ^ (-c.ϑ / 2)) ≤ P₀ * (2 * K₄ * (nm p : ℝ) ^ (-c.ϑ / 2)) :=
    mul_le_mul_of_nonneg_right hP (by positivity)
  nlinarith

lemma one_mem_lenK_one (i : W.Fam) : (1 : W.K → ℂ) ∈ W.LenK i 1 := by
  apply Submodule.subset_span
  refine ⟨0, by simp, by simp [len], ?_⟩
  funext g; simp [mono]

lemma integrand_hypotheses_of_bounds (hAx : W.Ax c) (hApi : MeanValueSeriesProperties.MeanValueBasicProperties)
    (hdiff : ∀ (κ κ₁ : Kind B), DifferentiableOn ℂ (fun v : ℂ × ℂ × ℂ => pfG W v.1 (κ, v.2.1) (κ₁, v.2.2))
      {v | ∀ a ∈ kindPointMembers (κ, v.2.1), ∀ b ∈ kindPointMembers (κ₁, v.2.2), W.Pool c i a.1 ∧ W.Pool c i b.1 ∧
        |a.2.re| + |b.2.re| < v.1.re})
    {a₀ : B.P → ℂ} {la lo : List (B.P → ℂ)} {x M Km Mb : ℝ} {P₀ nla nlo : ℕ}
    (fin : ∃ F : Finset B.P, ∀ p ∉ F, a₀ p = 0 ∧ (∀ l ∈ la, l p = 0) ∧ ∀ l ∈ lo, l p = 0)
    (hM : 1 ≤ M) (hx : 0 ≤ x) (hι : 0 < W.ι i)
    (pairFactor_bound : ∀ (γ : ℂ) (ξ ξ₁ : Ptc B), W.Pool c i ξ.1 → W.Pool c i ξ₁.1 → |ξ.2.re| ≤ x → |ξ₁.2.re| ≤ x →
      2 * x + W.ι i / 2 ≤ γ.re → ‖W.pf γ ξ ξ₁‖ ≤ M)
    (leg_bound : ∀ l ∈ la ++ lo, ∀ β : ℂ, x ≤ β.re + 2 * W.ι i → ∀ ξ : Ptc B, W.Pool c i ξ.1 → |ξ.2.re| ≤ x →
      ‖pr l (sh (W.chg ξ) β)‖ ≤ M)
    (source_bound : ∀ β : ℂ, x ≤ β.re + 2 * W.ι i → ∀ ξ : Ptc B, W.Pool c i ξ.1 → |ξ.2.re| ≤ x →
      ‖src W a₀ β (Sum.inl ξ.1, ξ.2)‖ ≤ M)
    (hball : ∀ (u : ℂ) (gs : List (Grp B)), 0 ≤ u.re →
      (∀ g ∈ gs, 0 ≤ g.1.re ∧ ∀ ξ ∈ g.2, W.Pool c i ξ.1 ∧ |ξ.2.re| ≤ x) → particleCount gs ≤ P₀ →
      ∀ p, ‖(sh a₀ u + TotalGroupData W gs) p‖ ≤ Mb * (nm p : ℝ) ^ (-c.ϑ / 2))
    (hmB : ∀ a : B.P → ℂ, (∀ p, ‖a p‖ ≤ Mb * (nm p : ℝ) ^ (-c.ϑ / 2)) → ‖W.placewiseMean i 1 a‖ ≤ Km)
    (hla : la.length ≤ nla) (hlo : lo.length ≤ nlo) (hKm : 0 ≤ Km) :
    IntegrandHolomorphyHypotheses W c i a₀ la lo x M Km Mb P₀ nla nlo := by
  obtain ⟨hmono, -, -, -, hmean, -, hpoint⟩ := hApi
  obtain ⟨o₀, hΓ1, hint, -⟩ := hpoint B c W hAx i
  have hm := (hmean B c W hAx.pl hAx.a3).2 i 1 le_rfl 1 (one_mem_lenK_one i)
  refine ⟨hAx.pl, fin, fun gs => ?_, fun π π' hπ hπ' => ?_, hM, hx, hι, pairFactor_bound, leg_bound, source_bound, hball, hmB,
    fun Z _ S a M' h1 h2 => hm.2.2.2.1 Z S a M' h1 h2, fun U a M' hU h1 h2 => hm.2.2.2.2 U a M' hU h1 h2,
    hla, hlo, hKm⟩
  · rw [hint]; simp [hΓ1]
  · have := hdiff (Sum.inl π) (Sum.inl π')
    refine (this.mono fun v hv => ?_).congr fun v _ => ?_
    · intro a ha b hb
      simp only [kindPointMembers, List.mem_singleton] at ha hb
      subst ha hb
      exact ⟨hπ, hπ', hv⟩
    · simp [pfG, kindPointMembers]

end ArtinGaloisProofs.A6High
