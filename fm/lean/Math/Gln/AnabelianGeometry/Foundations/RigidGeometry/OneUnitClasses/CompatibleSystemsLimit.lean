import Gln.AnabelianGeometry.Foundations.RigidGeometry.OneUnitClasses.CompatibleSystems
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

theorem exists_limit_in_filtration {K : Type} [NormedCommRing K] (C : Ce K) {θ ρ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (g : ℕ → C.Q) (hg1 : ∀ m, g m ∈ C.G 1)
    (hg : ∀ m, g (m + 1) - g m ∈ C.G (θ ^ m * ρ)) :
    ∃ y ∈ C.G 1, ∀ m, g m - y ∈ C.G (θ ^ m * ρ) := by
  haveI := C.um.2.1
  have hN := oneUnitNormalForm_holds K C
  have hnf : ∀ m, ∃ z, C.h z = z ∧ ‖z‖ < 1 ∧ g m = C.cl (1 + z) := fun m => by
    obtain ⟨z, hz, hz1, -, e⟩ := (mem_filtration_iff_normalForm C 1 zero_le_one (g m)).1 (hg1 m)
    exact ⟨z, hz, hz1, e⟩
  choose s hsh hs1 hse using hnf
  have hq : ∀ m, 0 ≤ θ ^ m * ρ := fun m => mul_nonneg (pow_nonneg hθ0 m) hρ0
  have dle : ∀ m m' (t : ℝ), 0 ≤ t → g m - g m' ∈ C.G t → ‖s m - s m'‖ ≤ t := fun m m' t ht h => by
    rw [hse m, hse m'] at h
    exact ((hN.2.2 t ht).2 (s m) (s m') (hsh m) (hsh m') (hs1 m) (hs1 m')).1 h
  have tail : ∀ m k, g m - g (m + k) ∈ C.G (θ ^ m * ρ) := by
    intro m k
    induction k with
    | zero => simp
    | succ k ih =>
      have h2 : g (m + k) - g (m + k + 1) ∈ C.G (θ ^ m * ρ) := by
        have := (C.G _).neg_mem (hg (m + k))
        rw [neg_sub] at this
        exact classFiltration_mono C (mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one hθ0 hθ1.le (Nat.le_add_right m k)) hρ0) this
      have := (C.G _).add_mem ih h2
      rw [sub_add_sub_cancel] at this
      exact this
  have hsd : ∀ m k, ‖s m - s (m + k)‖ ≤ θ ^ m * ρ := fun m k => dle _ _ _ (hq m) (tail m k)
  have hcs : CauchySeq s := cauchySeq_of_le_geometric θ ρ hθ1 (fun m => by
    rw [dist_eq_norm, mul_comm]; exact hsd m 1)
  obtain ⟨Z, hZ⟩ := cauchySeq_tendsto_of_complete hcs
  have hmZ : ∀ m, ‖s m - Z‖ ≤ θ ^ m * ρ := fun m =>
    le_of_tendsto ((continuous_norm.tendsto _).comp
      (Filter.Tendsto.const_sub (s m) (hZ.comp (tendsto_add_atTop_nat m))))
      (Eventually.of_forall fun k => by
        show ‖s m - s (k + m)‖ ≤ θ ^ m * ρ
        rw [add_comm k m]; exact hsd m k)
  have hcont : Continuous C.h :=
    AddMonoidHomClass.continuous_of_bound C.h 1 (fun x => by simpa using norm_projH_le C x)
  have hZh : C.h Z = Z :=
    tendsto_nhds_unique (((hcont.tendsto Z).comp hZ).congr (fun m => hsh m)) hZ
  have hZ1 : ‖Z‖ < 1 := by
    have := ultrametric_norm_sub_le_max₉ C (s 0) (s 0 - Z)
    rw [sub_sub_cancel] at this
    exact lt_of_le_of_lt this (max_lt (hs1 0) (lt_of_le_of_lt (by simpa using hmZ 0) hρ1))
  refine ⟨C.cl (1 + Z), (mem_filtration_iff_normalForm C 1 zero_le_one _).2 ⟨Z, hZh, hZ1, hZ1.le, rfl⟩, fun m => ?_⟩
  rw [hse m]
  exact ((hN.2.2 _ (hq m)).2 (s m) Z (hsh m) hZh (hs1 m) hZ1).2 (hmZ m)

theorem compatibleSystemsLimit_holds : N2 := by
  intro l K _ C ρ x hl hl1 hρ0 hρ1 hx
  have hθ0 : 0 ≤ max ρ ‖(l : K)‖ := (norm_nonneg _).trans (le_max_right _ _)
  have hθ1 : max ρ ‖(l : K)‖ < 1 := max_lt hρ1 hl1
  have hq : ∀ m, 0 ≤ max ρ ‖(l : K)‖ ^ m * ρ := fun m => mul_nonneg (pow_nonneg hθ0 m) hρ0
  have hqm : ∀ m, max ρ ‖(l : K)‖ ^ (m + 1) * ρ ≤ max ρ ‖(l : K)‖ ^ m * ρ := fun m =>
    mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hθ0 hθ1.le (Nat.le_succ m)) hρ0
  have hstep : ∀ n m, l ^ (m + 1) • x (n + (m + 1)) - l ^ m • x (n + m) ∈
      C.G (max ρ ‖(l : K)‖ ^ m * ρ) := by
    intro n m
    have h := prime_pow_nsmul_mem_filtration C hl hl1 hρ0 hρ1 m (hx (n + m)).2
    rw [smul_sub, ← mul_nsmul', ← pow_succ] at h
    exact h
  have hlim : ∀ n, ∃ y ∈ C.G 1, ∀ m, l ^ m • x (n + m) - y ∈ C.G (max ρ ‖(l : K)‖ ^ m * ρ) :=
    fun n => exists_limit_in_filtration C hθ0 hθ1 hρ0 hρ1 (fun m => l ^ m • x (n + m))
      (fun m => (C.G 1).nsmul_mem (hx (n + m)).1 _) (fun m => hstep n m)
  choose Y hY1 hY using hlim
  have ha : ∀ n, Y n - x n ∈ C.G ρ := fun n => by
    have := (C.G _).neg_mem (hY n 0)
    simpa using this
  have hb : ∀ n, l • Y (n + 1) = Y n := fun n => by
    rw [← sub_eq_zero]
    apply eq_zero_of_mem_filtration_geometric C hθ0 hθ1 hρ0
    intro m
    have e1 : l • (l ^ m • x (n + 1 + m)) = l ^ (m + 1) • x (n + (m + 1)) := by
      rw [← mul_nsmul', ← pow_succ', show n + 1 + m = n + (m + 1) by omega]
    have h1 : l • (Y (n + 1) - l ^ m • x (n + 1 + m)) ∈ C.G (max ρ ‖(l : K)‖ ^ m * ρ) := by
      have := (C.G _).neg_mem (hY (n + 1) m)
      rw [neg_sub] at this
      exact (C.G _).nsmul_mem this l
    have h2 := classFiltration_mono C (hqm m) (hY n (m + 1))
    have e2 : l • Y (n + 1) - Y n = l • (Y (n + 1) - l ^ m • x (n + 1 + m)) +
        (l ^ (m + 1) • x (n + (m + 1)) - Y n) := by
      rw [smul_sub, e1]; abel
    rw [e2]
    exact (C.G _).add_mem h1 h2
  have hmem : (fun n => (⟨Y n, hY1 n⟩ : C.G 1)) ∈ CompatibleDivisionSequences l (C.G 1) :=
    (mem_compatibleSystems_iff₂ l _ _).2 fun n => Subtype.ext (by simpa using hb n)
  refine ⟨⟨_, hmem⟩, fun n => ha n, fun y' hy' => ?_⟩
  apply Subtype.ext
  funext n
  apply Subtype.ext
  show C.at y' n = Y n
  apply sub_eq_zero.mp
  apply eq_zero_of_mem_filtration_geometric C hθ0 hθ1 hρ0
  intro m
  have hy'S := (mem_compatibleSystems_iff₂ l _ _).1 y'.2
  have he : ∀ k, l • (C.at y' (k + 1) - Y (k + 1)) = C.at y' k - Y k := fun k => by
    rw [smul_sub, hb k]
    congr 1
    have := congrArg Subtype.val (hy'S k)
    simpa [Ce.at] using this
  have hem : ∀ m k, l ^ m • (C.at y' (k + m) - Y (k + m)) = C.at y' k - Y k := by
    intro m
    induction m with
    | zero => intro k; simp
    | succ m ih =>
      intro k
      show l ^ (m + 1) • (C.at y' (k + m + 1) - Y (k + m + 1)) = _
      rw [pow_succ, mul_nsmul', he (k + m), ih k]
  rw [← hem m n]
  refine prime_pow_nsmul_mem_filtration C hl hl1 hρ0 hρ1 m ?_
  have := (C.G ρ).sub_mem (hy' (n + m)) (ha (n + m))
  rwa [sub_sub_sub_cancel_right] at this

end PadicSections.G.LocalCurveModels
