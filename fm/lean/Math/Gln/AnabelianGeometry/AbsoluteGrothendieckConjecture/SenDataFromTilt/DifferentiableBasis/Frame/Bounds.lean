import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Frame.FamilySums
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.KummerCocycle.TateBound

namespace AbsoluteGrothendieck.SenDataFromTilt.Claim

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

def toCzeroMatrixRing {J : Type} (Y : J → J → ℂ_[p]) (hY : isNullColMatrix Y) : nullColMatrix ℂ_[p] J := ⟨Y, hY⟩

theorem toCzeroMatrixRing_val {J : Type} (Y : J → J → ℂ_[p]) (hY : isNullColMatrix Y) :
    (toCzeroMatrixRing Y hY).1 = Y := rfl

theorem baseGaloisGroup_smul_padic_coe (σ : baseGaloisGroup p) (q : ℚ_[p]) : σ • ((q : ℚ_[p]) : ℂ_[p]) = (q : ℂ_[p]) :=
  completedMaxUnramified_fix σ _ (algebraMap_mem_completedMaxUnramified q)

theorem frame_bd {I : Type} {d : ℕ} {b : Fin d → ℂ_[p]} {F0 : I → I → ℂ_[p]}
    {X : (Fin d × I) → (Fin d × I) → ℂ_[p]} (hF0 : isNullColMatrix F0) (hF01 : ∀ i k, ‖F0 i k‖ ≤ 1)
    (hb : ∀ i, ‖b i‖ ≤ 1) (hX : isNullColMatrix X) (hX1 : ∀ j j', ‖X j j'‖ ≤ 1) :
    (∀ j i, ‖decompletionFrameVec p b F0 X j i‖ ≤ 1) ∧
      ∀ j, Tendsto (decompletionFrameVec p b F0 X j) cofinite (𝓝 0) := by
  classical
  have hc1 : ∀ j j', ‖infiniteIdentityMatrix j' j + X j' j‖ ≤ 1 := by
    intro j j'
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (hX1 j' j))
    unfold infiniteIdentityMatrix; split_ifs <;> simp
  have hG1 : ∀ (j' : Fin d × I) (i : I), ‖b j'.1 * F0 i j'.2‖ ≤ 1 := fun j' i => by
    rw [norm_mul]; exact mul_le_one₀ (hb _) (norm_nonneg _) (hF01 _ _)
  refine ⟨fun j i => ?_, fun j => ?_⟩
  · unfold decompletionFrameVec
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg zero_le_one (fun j' => ?_)
    rw [norm_mul]; exact mul_le_one₀ (hc1 j j') (norm_nonneg _) (hG1 j' i)
  · have hcol : Tendsto (fun j' => infiniteIdentityMatrix j' j + X j' j) cofinite (𝓝 0) :=
      isNullColMatrix_tendsto_column (isMat_add isMat_one hX) j
    have hGc : ∀ j' : Fin d × I, Tendsto (fun i => b j'.1 * F0 i j'.2) cofinite (𝓝 0) := by
      intro j'
      have h := (isNullColMatrix_tendsto_column hF0 j'.2).const_mul (b j'.1)
      rw [mul_zero] at h; exact h
    have ht := prod_tendsto (K := fun _ : I => (1 : ℂ_[p]))
      (c := fun j' => infiniteIdentityMatrix j' j + X j' j) (G := fun j' i => b j'.1 * F0 i j'.2)
      zero_le_one (fun _ => by simp) hcol zero_le_one hG1 hGc
    have := tendsto_tsum_cofinite_zero (fun (i : I) (j' : Fin d × I) =>
      (infiniteIdentityMatrix j' j + X j' j) * (b j'.1 * F0 i j'.2)) (by
        refine ht.congr (fun x => ?_)
        simp only [one_mul])
    exact this

theorem chi_pow_le (g : baseGaloisGroup p) (n : ℕ) :
    ‖cyclotomicCharValue p (g ^ n) - 1‖ ≤ ‖cyclotomicCharValue p g - 1‖ := by
  have e : cyclotomicCharValue p (g ^ n) = (cyclotomicCharValue p g) ^ n := by
    show ((inertiaCyclotomicChar p (g ^ n) : ℤ_[p]ˣ) : ℤ_[p]) = ((inertiaCyclotomicChar p g : ℤ_[p]ˣ) : ℤ_[p]) ^ n
    rw [map_pow, Units.val_pow_eq_pow_val]
  rw [e]
  set x := cyclotomicCharValue p g
  have hx : ‖x‖ = 1 := PadicInt.norm_units _
  have h : x ^ n - 1 = (x - 1) * ∑ k ∈ Finset.range n, x ^ k := by
    rw [mul_comm, geom_sum_mul]
  rw [h, norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one (fun k _ => ?_)
  rw [norm_pow, hx, one_pow]

theorem semilinearMatrixAction_pow_frame {I : Type} [Nonempty I] {d : ℕ} [Nonempty (Fin d × I)]
    {H : Subgroup (baseGaloisGroup p)} {V : baseGaloisGroup p → I → I → ℂ_[p]} (hV : isIntegralContinuousCocycle p H V)
    {g0 : baseGaloisGroup p} (hg0 : g0 ∈ H) {l : ℕ} (hl : ‖cyclotomicCharValue p g0 - 1‖ = (p : ℝ) ^ (-(l : ℤ)))
    {g : (Fin d × I) → I → ℂ_[p]} (hg1 : ∀ j i, ‖g j i‖ ≤ 1)
    (hgc : ∀ j, Tendsto (g j) cofinite (𝓝 0)) {Y : (Fin d × I) → (Fin d × I) → ℂ_[p]}
    (hY : isNullColMatrix Y) (hYK : ∀ j j', Y j j' ∈ cyclotomicLevelClosure p l)
    (h0 : ∀ j, semilinearMatrixAction p V g0 (g j) = fun i => ∑' j', Y j' j * g j' i) :
    ∀ n : ℕ, 1 ≤ n → ∀ j, semilinearMatrixAction p V (g0 ^ n) (g j) =
      fun i => ∑' j', (((toCzeroMatrixRing Y hY) ^ n).1 j' j) * g j' i := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => intro j; rw [pow_one, pow_one]; exact h0 j
  | succ n hn ih =>
    intro j
    have hgn : g0 ^ n ∈ H := pow_mem hg0 n
    have e1 : g0 ^ (n + 1) = g0 ^ n * g0 := pow_succ g0 n
    rw [e1, semilinearMatrixAction_mul hV hgn hg0 (hgc j), h0 j,
      semilinearMatrixAction_tsum_mul hV hgn hg1 hgc (isNullColMatrix_tendsto_column hY j)]
    funext i
    have hfix : ∀ j', (g0 ^ n) • Y j' j = Y j' j := fun j' => by
      exact hYK j' j _ ((chi_pow_le g0 n).trans hl.le)
    calc ∑' j', (g0 ^ n) • Y j' j * semilinearMatrixAction p V (g0 ^ n) (g j') i
        = ∑' j', Y j' j * ∑' j'', (((toCzeroMatrixRing Y hY) ^ n).1 j'' j') *
            g j'' i := tsum_congr (fun j' => by rw [hfix j', congrFun (ih j') i])
      _ = ∑' j'', (∑' j', (((toCzeroMatrixRing Y hY) ^ n).1 j'' j') * Y j' j) *
            g j'' i :=
          tsum_mul_tsum_mul_eq_tsum_tsum_mul hg1 (((toCzeroMatrixRing Y hY) ^ n).2)
            (isNullColMatrix_tendsto_column hY j) i
      _ = ∑' j'', (((toCzeroMatrixRing Y hY) ^ (n + 1)).1 j'' j) * g j'' i :=
          tsum_congr (fun j'' => by rw [pow_succ, nullColMatrix_val_mul]; rfl)

end

end AbsoluteGrothendieck.SenDataFromTilt.Claim
