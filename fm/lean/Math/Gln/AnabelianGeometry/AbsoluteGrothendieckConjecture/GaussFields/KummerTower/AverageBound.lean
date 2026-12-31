import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.KummerTower.AverageOnBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.KummerTower.DualGenerators

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.KummerTowerAverages

open AbsoluteGrothendieck.GaussFields.HyodoTheorem

variable {p : ℕ} [Fact p.Prime] {CC : Type*} [NontriviallyNormedField CC] [CharZero CC]
  [IsUltrametricDist CC]

theorem gaussField_mem_of_mem_base (S : gaussFieldSetting p CC) {a : CC} (ha : a ∈ S.FF0) : a ∈ S.FF := by
  rw [S.FF_eq]
  exact Subfield.subset_closure (Or.inl ha)

theorem gaussField_generator_mem (S : gaussFieldSetting p CC) : S.x ∈ S.FF := by
  rw [S.FF_eq]
  exact Subfield.subset_closure (Or.inr (Set.mem_singleton _))

theorem de_mem_FF (S : gaussFieldSetting p CC) : S.de ∈ S.FF := by
  unfold gaussFieldSetting.de
  rw [Polynomial.eval_eq_sum_range]
  apply sum_mem
  intro i _
  apply mul_mem _ (pow_mem (gaussField_generator_mem S) _)
  rw [Polynomial.coeff_derivative]
  exact mul_mem (gaussField_mem_of_mem_base S (S.F_coeff (i + 1)).1) (add_mem (natCast_mem _ i) (one_mem _))

theorem gaussField_norm_generator_le_one (S : gaussFieldSetting p CC) : ‖S.x‖ ≤ 1 := by
  by_contra hlt
  push Not at hlt
  have hN := gaussField_poly_natDegree_ne_zero S
  have h0 := S.F_root
  rw [S.F_monic.as_sum] at h0
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C] at h0
  set N := S.F.natDegree
  have hx1 : 1 ≤ ‖S.x‖ := hlt.le
  have hb : ‖∑ i ∈ Finset.range N, S.F.coeff i * S.x ^ i‖ ≤ ‖S.x‖ ^ (N - 1) := by
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro i hi
    rw [norm_mul, norm_pow]
    have hi' : i ≤ N - 1 := by have := Finset.mem_range.1 hi; omega
    calc ‖S.F.coeff i‖ * ‖S.x‖ ^ i ≤ 1 * ‖S.x‖ ^ (N - 1) :=
          mul_le_mul (S.F_coeff i).2 (pow_le_pow_right₀ hx1 hi') (by positivity) zero_le_one
      _ = ‖S.x‖ ^ (N - 1) := one_mul _
  have he : S.x ^ N = -∑ i ∈ Finset.range N, S.F.coeff i * S.x ^ i := by
    linear_combination h0
  have h1 : ‖S.x‖ ^ N ≤ ‖S.x‖ ^ (N - 1) := by
    rw [← norm_pow, he, norm_neg]
    exact hb
  have h2 : ‖S.x‖ ^ (N - 1) < ‖S.x‖ ^ N := pow_lt_pow_right₀ hlt (by omega)
  linarith

theorem de_ne_zero (S : gaussFieldSetting p CC) : S.de ≠ 0 := by
  intro h0
  have hN := gaussField_poly_natDegree_ne_zero S
  have hd : Polynomial.derivative S.F ≠ 0 := fun hd =>
    hN (Polynomial.derivative_eq_zero.1 hd)
  have hmin := S.F_min (Polynomial.derivative S.F) hd (fun n => by
    rw [Polynomial.coeff_derivative]
    exact mul_mem (S.F_coeff (n + 1)).1 (add_mem (natCast_mem _ n) (one_mem _))) h0
  have hlt := Polynomial.natDegree_derivative_lt hN
  omega

theorem galoisMultiPowerMean_euler (S : gaussFieldSetting p CC) (s : Fin S.g → isometricAutFixing S.FF) (k : ℕ) {a : CC}
    {c : ℕ → CC} (hc : S.de * a = ∑ i ∈ Finset.range S.F.natDegree, c i * S.x ^ i) :
    S.de * galoisMultiPowerMean p k s a =
      ∑ i ∈ Finset.range S.F.natDegree, galoisMultiPowerMean p k s (c i) * S.x ^ i := by
  rw [mul_comm, ← galoisMultiPowerMean_mul k s a (de_mem_FF S), mul_comm a, hc, galoisMultiPowerMean_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact galoisMultiPowerMean_mul k s (c i) (pow_mem (gaussField_generator_mem S) i)

theorem maps_rootTowerLevel_of_mul_root (S : gaussFieldSetting p CC) (σ : isometricAutFixing S.FF) (r : Fin S.g → ℕ → CC) (n : ℕ)
    (hσ : ∀ i, ∃ ζ ∈ S.FF, σ.1 (r i n) = ζ * r i n) :
    ∀ a ∈ rootTowerLevel S r n, σ.1 a ∈ rootTowerLevel S r n := by
  set T := Subfield.closure ((S.FF : Set CC) ∪ Set.range (fun i => r i n)) with hT
  have h1 : T ≤ T.comap (σ.1 : CC →+* CC) := by
    rw [Subfield.closure_le]
    rintro a (ha | ⟨i, rfl⟩)
    · show σ.1 a ∈ T
      rw [isometricAutFixing_fix σ ha]
      exact Subfield.subset_closure (Or.inl ha)
    · show σ.1 (r i n) ∈ T
      obtain ⟨ζ, hζ, he⟩ := hσ i
      rw [he]
      exact mul_mem (Subfield.subset_closure (Or.inl hζ))
        (Subfield.subset_closure (Or.inr ⟨i, rfl⟩))
  intro a ha
  have := image_closure_subset_closure_image (continuous_isometricAutFixing σ) (Set.mem_image_of_mem σ.1 ha)
  refine closure_mono ?_ this
  rintro y ⟨z, hz, rfl⟩
  exact h1 hz

theorem rootTowerLevel_mono₂ (S : gaussFieldSetting p CC) {r : Fin S.g → ℕ → CC} (hr : isGaussVariableRootSystem S r)
    (n : ℕ) : rootTowerLevel S r n ⊆ rootTowerLevel S r (n + 1) := by
  apply closure_mono
  apply SetLike.coe_mono
  rw [Subfield.closure_le]
  rintro a (ha | ⟨i, rfl⟩)
  · exact Subfield.subset_closure (Or.inl ha)
  · have h1 : r i (n + 1) ∈ Subfield.closure ((S.FF : Set CC) ∪ Set.range (fun i => r i (n + 1))) :=
      Subfield.subset_closure (Or.inr ⟨i, rfl⟩)
    have h2 := pow_mem h1 p
    rwa [(hr i).2 n] at h2

section setting

variable (S : gaussFieldSetting p CC) {ε : ℕ → CC} {r : Fin S.g → ℕ → CC}
  {κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]} (h : isKummerData S ε r κ) {m0 : ℕ}
  {s : Fin S.g → isometricAutFixing S.FF} (hs : isKummerDualGenerators S κ m0 s)

include h hs in
theorem galoisMultiPowerMean_bound0 (hD : rootMonomialDecompositionAt S) (k : ℕ) {c : CC}
    (hc : c ∈ baseRootTowerLevel S r (m0 + k)) : ‖galoisMultiPowerMean p k s c‖ ≤ ‖c‖ := by
  classical
  have hp := (Fact.out : p.Prime)
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hr : isGaussVariableRootSystem S r := fun i => (h.2 i).1
  obtain ⟨v, hv, rfl⟩ := hD r hr m0 k c hc
  rw [galoisMultiPowerMean_sum, Finset.sum_congr rfl
    (fun b _ => (galoisMultiPowerMean_mono2 S h hs k b (baseRootTowerLevel_sub S r m0 (hv b))).1),
    Finset.sum_ite_eq' Finset.univ (0 : Fin S.g → Fin (p ^ k)) v, if_pos (Finset.mem_univ _),
    rootMonomialOrthonormalAt_thm S r hr m0 k v hv]
  exact_mod_cast Finset.le_sup (f := fun b => ‖v b‖₊) (Finset.mem_univ 0)

include h hs in
theorem galoisMultiPowerMean_bound (hD : rootMonomialDecompositionAt S) (hE : eulerExpansionTowerAt S) (k : ℕ) {a : CC}
    (ha : a ∈ rootTowerLevel S r (m0 + k)) : ‖S.de * galoisMultiPowerMean p k s a‖ ≤ ‖a‖ := by
  have hr : isGaussVariableRootSystem S r := fun i => (h.2 i).1
  obtain ⟨c, hc1, hc2⟩ := hE r hr (m0 + k) a ha
  rw [galoisMultiPowerMean_euler S s k hc2]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg a)
  intro i _
  rw [norm_mul, norm_pow]
  calc ‖galoisMultiPowerMean p k s (c i)‖ * ‖S.x‖ ^ i ≤ ‖c i‖ * 1 :=
        mul_le_mul (galoisMultiPowerMean_bound0 S h hs hD k (hc1 i).1)
          (pow_le_one₀ (norm_nonneg _) (gaussField_norm_generator_le_one S)) (by positivity) (norm_nonneg _)
    _ ≤ ‖a‖ := by rw [mul_one]; exact (hc1 i).2

include h hs in
theorem galoisMultiPowerMean_succ (hD : rootMonomialDecompositionAt S) (hE : eulerExpansionTowerAt S) (k : ℕ) {a : CC}
    (ha : a ∈ rootTowerLevel S r (m0 + k)) : galoisMultiPowerMean p (k + 1) s a = galoisMultiPowerMean p k s a := by
  have hr : isGaussVariableRootSystem S r := fun i => (h.2 i).1
  obtain ⟨c, hc1, hc2⟩ := hE r hr (m0 + k) a ha
  have hcc : ∀ i, galoisMultiPowerMean p (k + 1) s (c i) = galoisMultiPowerMean p k s (c i) := by
    intro i
    obtain ⟨v, hv, he⟩ := hD r hr m0 k (c i) (hc1 i).1
    rw [he, galoisMultiPowerMean_sum, galoisMultiPowerMean_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [(galoisMultiPowerMean_mono2 S h hs k b (baseRootTowerLevel_sub S r m0 (hv b))).1,
      (galoisMultiPowerMean_mono2 S h hs k b (baseRootTowerLevel_sub S r m0 (hv b))).2]
  apply mul_left_cancel₀ (de_ne_zero S)
  rw [galoisMultiPowerMean_euler S s (k + 1) hc2, galoisMultiPowerMean_euler S s k hc2]
  simp only [hcc]

include h hs in
theorem galoisMultiPowerMean_maps (k : ℕ) : ∀ a ∈ rootTowerLevel S r (m0 + k),
    galoisMultiPowerMean p k s a ∈ rootTowerLevel S r (m0 + k) := by
  intro a ha
  have key : ∀ b : Fin S.g → Fin (p ^ k), (galoisMultiPower s b).1 a ∈
      (Subfield.closure ((S.FF : Set CC) ∪ Set.range (fun i => r i (m0 + k)))).topologicalClosure :=
    fun b => maps_rootTowerLevel_of_mul_root S (galoisMultiPower s b) r (m0 + k)
      (fun i => ⟨ε k ^ (b i : ℕ), pow_mem (eps_mem_FF S h k) _, galoisMultiPower_r S h hs k b i⟩) a ha
  show galoisMultiPowerMean p k s a ∈
    (Subfield.closure ((S.FF : Set CC) ∪ Set.range (fun i => r i (m0 + k)))).topologicalClosure
  unfold galoisMultiPowerMean
  exact mul_mem (inv_mem (natCast_mem _ _)) (sum_mem fun b _ => key b)

end setting

end AbsoluteGrothendieck.GaussFields.KummerTowerAverages

end
