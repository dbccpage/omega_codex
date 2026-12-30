import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.FirstCohomology.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.KummerTower.ComponentMap
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.KummerTower.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.KummerTower.IndexBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.AxLemma.Tower
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.RootSystems

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.HyodoTheorem

open AbsoluteGrothendieck.GaussFields.KummerTowerAverages

section general

variable {CC : Type*} [NormedField CC] [IsUltrametricDist CC]

theorem norm_pow_sub_one_le_norm_sub_one₃ {ζ : CC} (hζ : ‖ζ‖ ≤ 1) (N : ℕ) : ‖ζ ^ N - 1‖ ≤ ‖ζ - 1‖ := by
  rw [← geom_sum_mul, norm_mul]
  have h : ‖∑ i ∈ Finset.range N, ζ ^ i‖ ≤ 1 :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
      (fun i _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hζ)
  nlinarith [norm_nonneg (ζ - 1), norm_nonneg (∑ i ∈ Finset.range N, ζ ^ i)]

theorem inv_le_norm_rootOfUnity_sub_one {p : ℕ} [Fact p.Prime] (hpn : ‖(p : CC)‖ = (p : ℝ)⁻¹) {ζ : CC} {k : ℕ}
    (h1 : ζ ^ (p ^ k) = 1) (hne : ζ ≠ 1) : (p : ℝ)⁻¹ ≤ ‖ζ - 1‖ := by
  classical
  have hp := (Fact.out : p.Prime)
  have hnorm : ‖ζ‖ = 1 := by
    have : ‖ζ‖ ^ (p ^ k) = 1 := by rw [← norm_pow, h1, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero _ hp.ne_zero)).1 this
  have hex : ∃ e, ζ ^ (p ^ e) = 1 := ⟨k, h1⟩
  have he0 : Nat.find hex ≠ 0 := by
    intro h0
    have := Nat.find_spec hex
    rw [h0, pow_zero, pow_one] at this
    exact hne this
  obtain ⟨e', he'⟩ := Nat.exists_eq_succ_of_ne_zero he0
  have hω1 : ζ ^ (p ^ e') ≠ 1 := Nat.find_min hex (by omega)
  have hωp : (ζ ^ (p ^ e')) ^ p = 1 := by
    rw [← pow_mul, ← pow_succ]
    have := Nat.find_spec hex
    rw [he'] at this
    exact this
  have hωn : ‖ζ ^ (p ^ e')‖ ≤ 1 := by rw [norm_pow, hnorm, one_pow]
  have hsum : ∑ i ∈ Finset.range p, (1 - (ζ ^ (p ^ e')) ^ i) = (p : CC) := by
    rw [Finset.sum_sub_distrib, geom_sum_eq hω1, hωp, sub_self, zero_div, sub_zero,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have h2 : ‖(p : CC)‖ ≤ ‖ζ ^ (p ^ e') - 1‖ := by
    rw [← hsum]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
    intro i _
    rw [norm_sub_rev]
    exact norm_pow_sub_one_le_norm_sub_one₃ hωn i
  calc (p : ℝ)⁻¹ = ‖(p : CC)‖ := hpn.symm
    _ ≤ ‖ζ ^ (p ^ e') - 1‖ := h2
    _ ≤ ‖ζ - 1‖ := norm_pow_sub_one_le_norm_sub_one₃ hnorm.le _

end general

variable {p : ℕ} [Fact p.Prime] {CC : Type*} [NontriviallyNormedField CC] [CharZero CC]
  [IsUltrametricDist CC]

def rootTowerLevelSubfield (S : gaussFieldSetting p CC) (r : Fin S.g → ℕ → CC) (m : ℕ) : Subfield CC :=
  (Subfield.closure ((S.FF : Set CC) ∪ Set.range (fun i => r i m))).topologicalClosure

theorem rootTowerLevelSubfield_eq (S : gaussFieldSetting p CC) (r : Fin S.g → ℕ → CC) (m : ℕ) :
    (rootTowerLevelSubfield S r m : Set CC) = rootTowerLevel S r m := rfl

def rootTowerLimitSubfield (S : gaussFieldSetting p CC) (r : Fin S.g → ℕ → CC) : Subfield CC :=
  (Subfield.closure ((S.FF : Set CC) ∪
    Set.range (fun q : Fin S.g × ℕ => r q.1 q.2))).topologicalClosure

theorem rootTowerLimitSubfield_eq (S : gaussFieldSetting p CC) (r : Fin S.g → ℕ → CC) :
    (rootTowerLimitSubfield S r : Set CC) = rootsAdjoinClosure S r := rfl

theorem FFm_le (S : gaussFieldSetting p CC) {r : Fin S.g → ℕ → CC} (hr : isGaussVariableRootSystem S r)
    {m m' : ℕ} (hm : m ≤ m') : rootTowerLevel S r m ⊆ rootTowerLevel S r m' := by
  induction m', hm using Nat.le_induction with
  | base => exact subset_rfl
  | succ m' _ ih => exact ih.trans (rootTowerLevel_mono₂ S hr m')

theorem rootTowerLevel_subset_rootsAdjoinClosure (S : gaussFieldSetting p CC) (r : Fin S.g → ℕ → CC) (m : ℕ) :
    rootTowerLevel S r m ⊆ rootsAdjoinClosure S r := by
  apply closure_mono
  apply SetLike.coe_mono
  rw [Subfield.closure_le]
  rintro a (ha | ⟨i, rfl⟩)
  · exact Subfield.subset_closure (Or.inl ha)
  · exact Subfield.subset_closure (Or.inr ⟨(i, m), rfl⟩)

section kd

variable (S : gaussFieldSetting p CC) {ε : ℕ → CC} {r : Fin S.g → ℕ → CC}
  {κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]} (h : isKummerData S ε r κ)

include h in
theorem isometricAut_mem_rootsAdjoinClosure (σ : isometricAutFixing S.FF) : ∀ a ∈ rootsAdjoinClosure S r, σ.1 a ∈ rootsAdjoinClosure S r := by
  set T := Subfield.closure ((S.FF : Set CC) ∪ Set.range (fun q : Fin S.g × ℕ => r q.1 q.2))
    with hT
  have h1 : T ≤ T.comap (σ.1 : CC →+* CC) := by
    rw [Subfield.closure_le]
    rintro a (ha | ⟨⟨i, n⟩, rfl⟩)
    · show σ.1 a ∈ T
      rw [isometricAutFixing_fix σ ha]
      exact Subfield.subset_closure (Or.inl ha)
    · show σ.1 (r i n) ∈ T
      rw [(h.2 i).2 σ n]
      have he : ε n ∈ T := Subfield.subset_closure (Or.inl (eps_mem_FF S h n))
      have hr' : r i n ∈ T := Subfield.subset_closure (Or.inr ⟨(i, n), rfl⟩)
      exact mul_mem (pow_mem he _) hr'
  intro a ha
  have := image_closure_subset_closure_image (continuous_isometricAutFixing σ) (Set.mem_image_of_mem σ.1 ha)
  refine closure_mono ?_ this
  rintro y ⟨z, hz, rfl⟩
  exact h1 hz

include h in
theorem Goo_fix (σ : isometricAutFixing S.FF) (hσ : σ ∈ kummerKernel S κ) :
    ∀ a ∈ rootsAdjoinClosure S r, σ.1 a = a := by
  apply isometricAut_fix_closure_subfield
  rintro a (ha | ⟨⟨i, n⟩, rfl⟩)
  · exact isometricAutFixing_fix σ ha
  · show σ.1 (r i n) = r i n
    rw [(h.2 i).2 σ n, show κ i σ = 0 from hσ i, map_zero, ZMod.val_zero, pow_zero, one_mul]

include h in
theorem kummerCongruenceSubgroup_fixes_rootTowerLevel (m0 : ℕ) (σ : isometricAutFixing S.FF) (hσ : σ ∈ kummerCongruenceSubgroup S κ m0) :
    ∀ a ∈ rootTowerLevel S r m0, σ.1 a = a := by
  apply isometricAut_fix_closure_subfield
  rintro a (ha | ⟨i, rfl⟩)
  · exact isometricAutFixing_fix σ ha
  · show σ.1 (r i m0) = r i m0
    rw [(h.2 i).2 σ m0, show PadicInt.toZModPow m0 (κ i σ) = 0 from hσ i, ZMod.val_zero,
      pow_zero, one_mul]

include h in
theorem isometricAut_comm_on_rootsAdjoinClosure (σ τ : isometricAutFixing S.FF) : ∀ a ∈ rootsAdjoinClosure S r, σ.1 (τ.1 a) = τ.1 (σ.1 a) := by
  intro a ha
  refine G_eq_on (σ * τ) (τ * σ) _ ?_ a ha
  rintro z (hz | ⟨⟨i, n⟩, rfl⟩)
  · show σ.1 (τ.1 z) = τ.1 (σ.1 z)
    rw [isometricAutFixing_fix τ hz, isometricAutFixing_fix σ hz, isometricAutFixing_fix τ hz]
  · show σ.1 (τ.1 (r i n)) = τ.1 (σ.1 (r i n))
    have e1 := (h.2 i).2 τ n
    have e2 := (h.2 i).2 σ n
    have f1 := isometricAutFixing_fix σ (pow_mem (eps_mem_FF S h n)
      ((PadicInt.toZModPow n (κ i τ)).val))
    have f2 := isometricAutFixing_fix τ (pow_mem (eps_mem_FF S h n)
      ((PadicInt.toZModPow n (κ i σ)).val))
    rw [e1, map_mul, f1, e2, map_mul, f2, e1]
    ring

include h in
theorem exists_rootTowerLevel_norm_sub_lt (m0 : ℕ) : ∀ a ∈ rootsAdjoinClosure S r, ∀ η : ℝ, 0 < η →
    ∃ k, ∃ a' ∈ rootTowerLevel S r (m0 + k), ‖a - a'‖ < η := by
  have hr : isGaussVariableRootSystem S r := fun i => (h.2 i).1
  have hlev : ∀ z ∈ Subfield.closure ((S.FF : Set CC) ∪
      Set.range (fun q : Fin S.g × ℕ => r q.1 q.2)), ∃ k, z ∈ rootTowerLevelSubfield S r (m0 + k) := by
    intro z hz
    induction hz using Subfield.closure_induction with
    | mem x hx =>
      rcases hx with hx | ⟨⟨i, n⟩, rfl⟩
      · exact ⟨0, subset_closure (Subfield.subset_closure (Or.inl hx))⟩
      · refine ⟨n, ?_⟩
        have e := isCompatiblePowRoots_add_pow (hr i) n m0
        have hm : r i (n + m0) ∈ rootTowerLevelSubfield S r (m0 + n) := by
          rw [Nat.add_comm n m0]
          exact subset_closure (Subfield.subset_closure (Or.inr ⟨i, rfl⟩))
        show r i n ∈ rootTowerLevelSubfield S r (m0 + n)
        rw [← e]
        exact pow_mem hm _
    | one => exact ⟨0, one_mem _⟩
    | add x y _ _ hx hy =>
      obtain ⟨k1, h1⟩ := hx
      obtain ⟨k2, h2⟩ := hy
      exact ⟨max k1 k2, add_mem (FFm_le S hr (by omega) h1)
        (FFm_le S hr (by omega) h2)⟩
    | neg x _ hx =>
      obtain ⟨k1, h1⟩ := hx
      exact ⟨k1, neg_mem h1⟩
    | inv x _ hx =>
      obtain ⟨k1, h1⟩ := hx
      exact ⟨k1, inv_mem h1⟩
    | mul x y _ _ hx hy =>
      obtain ⟨k1, h1⟩ := hx
      obtain ⟨k2, h2⟩ := hy
      exact ⟨max k1 k2, mul_mem (FFm_le S hr (by omega) h1)
        (FFm_le S hr (by omega) h2)⟩
  intro a ha η hη
  obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.1 ha η hη
  obtain ⟨k, hk⟩ := hlev z hz
  exact ⟨k, z, hk, by rw [← dist_eq_norm]; exact hd⟩

end kd

end AbsoluteGrothendieck.GaussFields.HyodoTheorem

end
