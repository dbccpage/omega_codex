import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.TorsionValues.WeightZero.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.NormalizedTraces.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.MatrixPower.UnitLogarithm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.KummerCocycle.VanishingCocycle
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.KummerCocycle.CoboundaryOnKernel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.StableExtensions.OpenSubgroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.RankOneLatticeBound.ConjugateVectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.CyclotomicTower.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.CoboundaryVanishing.LevelSubgroups

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem norm_pow_sub_one_le_norm_sub_one_padicInt (a : ℤ_[p]) (j : ℕ) : ‖a ^ j - 1‖ ≤ ‖a - 1‖ := by
  obtain ⟨c, hc⟩ : a - 1 ∣ a ^ j - 1 := by simpa using sub_dvd_pow_sub_pow a 1 j
  rw [hc, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one c)

theorem cyclotomicChar_map_pow₂ (σ : padicInertiaSubgroup p) (j : ℕ) : inertiaCyclotomicCharVal p (σ ^ j) = inertiaCyclotomicCharVal p σ ^ j := by
  simp [inertiaCyclotomicCharVal, map_pow]

theorem cyclotomicChar_map_mul (σ τ : padicInertiaSubgroup p) : inertiaCyclotomicCharVal p (σ * τ) = inertiaCyclotomicCharVal p σ * inertiaCyclotomicCharVal p τ := by
  simp [inertiaCyclotomicCharVal, map_mul]

theorem cyclotomicChar_map_one : inertiaCyclotomicCharVal p 1 = 1 := by simp [inertiaCyclotomicCharVal]

theorem prime_real_zpow_pos (l : ℤ) : (0 : ℝ) < (p : ℝ) ^ l :=
  zpow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _

theorem norm_cyclotomicChar_eq_one (σ : padicInertiaSubgroup p) : ‖inertiaCyclotomicCharVal p σ‖ = 1 := PadicInt.norm_units _

theorem mem_HH0 {σ : padicInertiaSubgroup p} (h : inertiaCyclotomicCharVal p σ = 1) : σ ∈ cyclotomicCharKer p :=
  MonoidHom.mem_ker.2 (Units.ext h)

theorem inertia_smul_eq_of_fixes_basis {M : IntermediateField (completedMaxUnramified p) ℂ_[p]} {r : ℕ}
    (b : Module.Basis (Fin r) (completedMaxUnramified p) M) (σ : padicInertiaSubgroup p)
    (h : ∀ i, σ • ((b i : M) : ℂ_[p]) = ((b i : M) : ℂ_[p])) (y : M) :
    σ • (y : ℂ_[p]) = y := by
  have e : (y : ℂ_[p]) = ∑ i, ((b.repr y i : completedMaxUnramified p) : ℂ_[p]) * ((b i : M) : ℂ_[p]) := by
    conv_lhs => rw [← b.sum_repr y]
    rw [IntermediateField.coe_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [IntermediateField.coe_smul, Algebra.smul_def]
    rfl
  rw [e, inertia_smul_sum_padicComplex]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inertia_smul_mul_padicComplex, inertia_smul_eq_of_mem_completedMaxUnramified σ (b.repr y i).2, h i]

theorem exists_mem_norm_cyclotomicChar_sub_one_eq (H : Subgroup (padicInertiaSubgroup p)) (hH : IsOpen (H : Set (padicInertiaSubgroup p))) :
    ∃ (γ : padicInertiaSubgroup p) (l : ℕ), γ ∈ H ∧ 1 ≤ l ∧ ‖inertiaCyclotomicCharVal p γ - 1‖ = (p : ℝ) ^ (-(l : ℤ)) := by
  obtain ⟨M, hfd, -, hMU⟩ := AbsoluteGrothendieck.PadicGaloisTowers.InertiaCharacterIndependence.openSubgroupContainsFixer_holds p H hH
  have := hfd
  have : Module.Free (completedMaxUnramified p) M := Module.Free.of_divisionRing _ _
  obtain ⟨n1, hn1⟩ := AbsoluteGrothendieck.PadicGaloisTowers.TateBoundOpenSubgroup.basisImageVectorSet_stab (Module.finBasis (completedMaxUnramified p) M)
  obtain ⟨γ, hγb, hγ⟩ := AbsoluteGrothendieck.PadicGaloisTowers.TateBoundOpenSubgroup.exists_fixes_basis_norm_char_sub_one_eq (Module.finBasis (completedMaxUnramified p) M)
    (AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂.onto_all p) hn1 (n := max n1 1) (le_max_left _ _) (le_max_right _ _)
  exact ⟨γ, max n1 1, hMU γ fun y hy => inertia_smul_eq_of_fixes_basis _ γ hγb ⟨y, hy⟩, le_max_right _ _, hγ⟩

theorem tendsto_pow_factorial_nhds_one (γ : padicInertiaSubgroup p) :
    Tendsto (fun k : ℕ => γ ^ (Nat.factorial k)) atTop (𝓝 1) := by
  rw [(nhds_basis_opens (1 : padicInertiaSubgroup p)).tendsto_right_iff]
  rintro U ⟨h1U, hU⟩
  obtain ⟨N, hNo, hNn, hNU⟩ := AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.exists_open_normal_subgroup_inertia_subset U (hU.mem_nhds h1U)
  have : N.Normal := ⟨fun n hn g => hNn g n hn⟩
  have : Finite (padicInertiaSubgroup p ⧸ N) := Subgroup.quotient_finite_of_isOpen N hNo
  have hm : 0 < N.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  filter_upwards [eventually_ge_atTop N.index] with k hk
  obtain ⟨c, hc⟩ := Nat.dvd_factorial hm hk
  apply hNU
  show γ ^ (Nat.factorial k) ∈ (N : Set (padicInertiaSubgroup p))
  rw [hc, pow_mul]
  exact N.pow_mem (N.pow_index_mem γ) c

def cyclotomicCharLevelSubgroup (H : Subgroup (padicInertiaSubgroup p)) (l : ℕ) : Subgroup (padicInertiaSubgroup p) where
  carrier := {σ | σ ∈ H ∧ ‖inertiaCyclotomicCharVal p σ - 1‖ ≤ (p : ℝ) ^ (-(l : ℤ))}
  mul_mem' := by
    rintro σ τ ⟨hσ, hσl⟩ ⟨hτ, hτl⟩
    refine ⟨H.mul_mem hσ hτ, ?_⟩
    have e : inertiaCyclotomicCharVal p (σ * τ) - 1 = (inertiaCyclotomicCharVal p σ - 1) * inertiaCyclotomicCharVal p τ + (inertiaCyclotomicCharVal p τ - 1) := by
      rw [cyclotomicChar_map_mul]; ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hτl)
    rw [norm_mul, norm_cyclotomicChar_eq_one, mul_one]
    exact hσl
  one_mem' := ⟨H.one_mem, by rw [cyclotomicChar_map_one, sub_self, norm_zero]; exact (prime_real_zpow_pos _).le⟩
  inv_mem' := by
    rintro σ ⟨hσ, hσl⟩
    refine ⟨H.inv_mem hσ, ?_⟩
    have e : inertiaCyclotomicCharVal p σ⁻¹ - 1 = -(((inertiaCyclotomicChar p σ)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (inertiaCyclotomicCharVal p σ - 1) := by
      simp only [inertiaCyclotomicCharVal, map_inv]
      linear_combination Units.inv_mul (inertiaCyclotomicChar p σ)
    rw [e, norm_mul, norm_neg, PadicInt.norm_units, one_mul]
    exact hσl

theorem cyclotomicCharLevelSubgroup_le (H : Subgroup (padicInertiaSubgroup p)) (l : ℕ) : cyclotomicCharLevelSubgroup H l ≤ H := fun _ h => h.1

theorem cyclotomicCharLevelSubgroup_open (H : Subgroup (padicInertiaSubgroup p)) (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (l : ℕ) :
    IsOpen (cyclotomicCharLevelSubgroup H l : Set (padicInertiaSubgroup p)) := by
  have hb : IsOpen (Metric.closedBall (1 : ℤ_[p]) ((p : ℝ) ^ (-(l : ℤ)))) :=
    IsUltrametricDist.isOpen_closedBall _ (prime_real_zpow_pos _).ne'
  have h := hH.inter (hb.preimage inertiaCyclotomicChar_cont)
  convert h using 1
  ext σ
  simp only [Set.mem_inter_iff, Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm]
  rfl

end

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
