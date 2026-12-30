import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSubstitution.Defs
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSubstitution.Statement
noncomputable section
open Classical Filter Topology
set_option linter.unusedSectionVars false
namespace PadicSections.G.LocalCurveModels
section O6SbF
variable {r : ℕ} {S K : Type} [NormedField S] [IsUltrametricDist S] [CompleteSpace S] [NormedCommRing K] {L : Lr r S K}
  {π : Equiv.Perm (Fin (r + 1))} {φ : S →+* S} {U : Kˣ} {c : ℝ}

theorem ultrametric_norm_sub_le_max₁₀ (a b : S) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max a (-b)

theorem isCoeffwiseContinuous_discSubstitutionRingHom (hy : UnitZpowCoeffBounds L c U) (hφ : ∀ z, ‖φ z‖ = ‖z‖) : IsCoeffwiseContinuous L (DiscSubstitutionRingHom L π φ U hy hφ) := by
  intro x y M hM ht hcv
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
  constructor
  · intro ε hε
    obtain ⟨N, hN⟩ := ht ε hε
    obtain ⟨Mz, hMz⟩ := exists_uniform_norm_substitutedCoeffFamily_le (π := π) hy hφ hM0 hε (-(N : ℤ))
    refine ⟨(-Mz).toNat, fun k j n hn => ?_⟩
    rw [discSubstitutionRingHom_co]
    exact hMz (x k) j n (by omega) (hM k) (fun n' hn' => hN k (π j) n' hn')
  · intro j m
    rw [discSubstitutionRingHom_co]
    have e : (fun k => L.co (DiscSubstitutionRingHom L π φ U hy hφ (x k)) j m) = fun k => SubstitutedCoeffFamily L π φ U (x k) j m := by
      funext k; rw [discSubstitutionRingHom_co]
    rw [e, Metric.tendsto_atTop]
    intro ε hε
    set δ := ε / 2 with hδ
    have hδ0 : 0 < δ := by positivity
    set A := max M ‖y‖ with hA
    have hA0 : 0 ≤ A := le_trans hM0 (le_max_left _ _)
    obtain ⟨N, hN⟩ := ht δ hδ0
    obtain ⟨Ny, hNy⟩ := exists_forall_norm_lt_of_tendsto_atBot (tendsto_laurentCoeff_atBot₂ L y (π j)) hδ0
    set N1 := min (-(N : ℤ)) Ny
    obtain ⟨Nc, hNc⟩ := exists_forall_zpow_le_of_lt_one hy.c0 hy.c1 (show 0 < δ / (A + 1) by positivity)
    have hev : ∀ᶠ k in atTop, ∀ n ∈ Finset.Icc N1 (m + Nc), ‖L.co (x k) (π j) n - L.co y (π j) n‖ < δ := by
      rw [Filter.eventually_all_finset]
      intro n _
      have := hcv (π j) n
      rw [tendsto_iff_norm_sub_tendsto_zero] at this
      exact (tendsto_order.1 this).2 δ hδ0
    obtain ⟨K0, hK0⟩ := eventually_atTop.1 hev
    refine ⟨K0, fun k hk => ?_⟩
    rw [dist_eq_norm]
    have hd : HasSum (fun n => φ (L.co (x k) (π j) n - L.co y (π j) n) * L.co ((U ^ n : Kˣ) : K) j m)
        (SubstitutedCoeffFamily L π φ U (x k) j m - SubstitutedCoeffFamily L π φ U y j m) :=
      ((hasSum_substitutedCoeffFamily (π := π) hy hφ (x k) j m).sub (hasSum_substitutedCoeffFamily (π := π) hy hφ y j m)).congr_fun (fun n => by
        rw [map_sub, sub_mul])
    have hle : ‖SubstitutedCoeffFamily L π φ U (x k) j m - SubstitutedCoeffFamily L π φ U y j m‖ ≤ δ := by
      refine norm_le_of_hasSum_of_forall_le₂ hδ0.le hd (fun n => ?_)
      rw [norm_mul, hφ]
      have p1 := hy.P1 n j m
      have p0 := norm_nonneg (L.co ((U ^ n : Kˣ) : K) j m)
      have hdA : ‖L.co (x k) (π j) n - L.co y (π j) n‖ ≤ A :=
        (ultrametric_norm_sub_le_max₁₀ _ _).trans (max_le_max ((norm_laurentCoeff_le₂ L _ _ _).trans (hM k))
          (norm_laurentCoeff_le₂ L _ _ _))
      have d0 := norm_nonneg (L.co (x k) (π j) n - L.co y (π j) n)
      by_cases h1 : n ≤ N1
      · have hx1 : ‖L.co (x k) (π j) n‖ ≤ δ := hN k (π j) n (le_trans h1 (min_le_left _ _))
        have hy1 : ‖L.co y (π j) n‖ ≤ δ := (hNy n (le_trans h1 (min_le_right _ _))).le
        have : ‖L.co (x k) (π j) n - L.co y (π j) n‖ ≤ δ :=
          (ultrametric_norm_sub_le_max₁₀ _ _).trans (max_le hx1 hy1)
        nlinarith
      · by_cases h2 : m + Nc ≤ n
        · have hc := (hy.Pc n j m).trans (hNc (n - m) (by omega))
          have h3 : ‖L.co (x k) (π j) n - L.co y (π j) n‖ * ‖L.co ((U ^ n : Kˣ) : K) j m‖ ≤ A * (δ / (A + 1)) :=
            mul_le_mul hdA hc p0 hA0
          have h4 : A * (δ / (A + 1)) ≤ δ := by
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
          linarith
        · have := hK0 k hk n (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
          nlinarith
    linarith

end O6SbF

section SubstitutionIdentity
variable {r : ℕ} {S K : Type} [NormedField S] [IsUltrametricDist S] [CompleteSpace S] [NormedCommRing K] (L : Lr r S K)

def TruncatedCoeffFamily (N : ℕ) (f : LaurentCoefficientFamily r S) : LaurentCoefficientFamily r S := fun j n => if -(N : ℤ) ≤ n ∧ n ≤ N then f j n else 0

theorem truncatedCoeffFamily_le (N : ℕ) (f : LaurentCoefficientFamily r S) (j : Fin (r + 1)) (n : ℤ) : ‖TruncatedCoeffFamily N f j n‖ ≤ ‖f j n‖ := by
  unfold TruncatedCoeffFamily; split_ifs <;> simp

theorem coeff_of_truncatedCoeffFamily (N : ℕ) (x : K) : L.co (L.of (TruncatedCoeffFamily N (L.co x))) = TruncatedCoeffFamily N (L.co x) := by
  refine laurentCoeff_of₂ L _ ⟨‖x‖, fun j n => (truncatedCoeffFamily_le N _ j n).trans (norm_laurentCoeff_le₂ L x j n)⟩ (fun j => ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_lt_atBot (-(N : ℤ))] with n hn
  simp only [TruncatedCoeffFamily]; rw [if_neg (by omega)]

theorem coeff_discMonomial (j : Fin (r + 1)) (n : ℤ) : L.co (DiscMonomial L j n) = Pi.single j (Pi.single n 1) := by
  refine laurentCoeff_of₂ L _ ⟨1, fun j' i => ?_⟩ (fun j' => ?_)
  · by_cases h : j' = j
    · subst h; simp only [Pi.single_eq_same]
      by_cases h2 : i = n
      · subst h2; simp
      · rw [Pi.single_eq_of_ne h2, norm_zero]; exact zero_le_one
    · rw [Pi.single_eq_of_ne h]; simp
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot n] with i hi
    by_cases h : j' = j
    · subst h; simp [Pi.single_eq_of_ne (ne_of_lt hi)]
    · rw [Pi.single_eq_of_ne h]; simp

theorem coeff_const_mul_substitution (s : S) (y : K) (j : Fin (r + 1)) (n : ℤ) : L.co (L.c s * y) j n = s * L.co y j n := by
  rw [co_mul_fin L y j {0} (fun i hi => by rw [laurentCoeff_const, if_neg (Finset.notMem_singleton.1 hi)]) n]
  simp [laurentCoeff_const]

theorem truncatedCoeffFamily_eq (N : ℕ) (x : K) : L.of (TruncatedCoeffFamily N (L.co x)) =
    ∑ j, ∑ n ∈ Finset.Icc (-(N : ℤ)) N, L.c (L.co x j n) * DiscMonomial L j n := by
  apply laurentCoeff_injective₂ L
  rw [coeff_of_truncatedCoeffFamily]
  funext j' n'
  rw [map_sum, Finset.sum_apply, Finset.sum_apply]
  simp only [map_sum, Finset.sum_apply]
  simp only [coeff_const_mul_substitution, coeff_discMonomial]
  rw [Finset.sum_eq_single j' (fun j _ hj => by
        refine Finset.sum_eq_zero (fun n _ => ?_)
        rw [Pi.single_eq_of_ne (Ne.symm hj)]; simp) (fun h => absurd (Finset.mem_univ _) h)]
  simp only [Pi.single_eq_same]
  unfold TruncatedCoeffFamily
  split_ifs with h
  · rw [Finset.sum_eq_single n' (fun n _ hn => by rw [Pi.single_eq_of_ne (Ne.symm hn), mul_zero])
      (fun h2 => absurd (Finset.mem_Icc.2 h) h2)]
    simp
  · refine (Finset.sum_eq_zero (fun n hn => ?_)).symm
    have : n' ≠ n := by
      intro e; subst e; exact h (Finset.mem_Icc.1 hn)
    rw [Pi.single_eq_of_ne this, mul_zero]

theorem eq_self_of_fix_const_discMonomial (ψ : K →+* K) (hψ : IsCoeffwiseContinuous L ψ) (hc : ∀ s, ψ (L.c s) = L.c s)
    (hm : ∀ j n, ψ (DiscMonomial L j n) = DiscMonomial L j n) (x : K) : ψ x = x := by
  have hfix : ∀ N : ℕ, ψ (L.of (TruncatedCoeffFamily N (L.co x))) = L.of (TruncatedCoeffFamily N (L.co x)) := fun N => by
    rw [truncatedCoeffFamily_eq, map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [map_mul, hc, hm]
  have hb : ∀ N : ℕ, ‖L.of (TruncatedCoeffFamily N (L.co x))‖ ≤ ‖x‖ := fun N =>
    norm_le_of_laurentCoeff_le L (norm_nonneg x) (fun j n => by
      rw [coeff_of_truncatedCoeffFamily]; exact (truncatedCoeffFamily_le N _ j n).trans (norm_laurentCoeff_le₂ L x j n))
  have ht : ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ k j n, n ≤ -(N : ℤ) → ‖L.co (L.of (TruncatedCoeffFamily k (L.co x))) j n‖ ≤ ε := by
    intro ε hε
    have hev : ∀ᶠ n in atBot, ∀ j, ‖L.co x j n‖ < ε := Filter.eventually_all.2 (fun j =>
      (tendsto_order.1 (tendsto_norm_zero.comp (tendsto_laurentCoeff_atBot₂ L x j))).2 ε (by simpa using hε))
    obtain ⟨N0, hN0⟩ := eventually_atBot.1 hev
    refine ⟨(-N0).toNat, fun k j n hn => ?_⟩
    rw [coeff_of_truncatedCoeffFamily]
    exact (truncatedCoeffFamily_le k _ j n).trans (hN0 n (by omega) j).le
  have hcv : ∀ j n, Tendsto (fun k => L.co (L.of (TruncatedCoeffFamily k (L.co x))) j n) atTop (𝓝 (L.co x j n)) := by
    intro j n
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n.natAbs] with k hk
    rw [coeff_of_truncatedCoeffFamily]; simp only [TruncatedCoeffFamily]; rw [if_pos (by omega)]
  have h := (hψ _ x ‖x‖ hb ht hcv).2
  apply laurentCoeff_injective₂ L
  funext j n
  have h1 := h j n
  simp only [hfix] at h1
  exact tendsto_nhds_unique h1 (hcv j n)

end SubstitutionIdentity
end PadicSections.G.LocalCurveModels
