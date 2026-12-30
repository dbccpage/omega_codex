import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.FirstCohomology.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.AxLemma.Tower
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.KummerMaps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.CommutatorCochain
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.AlgebraicCase
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.KummerTower.ComponentMap
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.KummerTower.IndexBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.KummerTower.MonomialDecomposition
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.KummerTower.EulerBound

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.HyodoTheorem

open AbsoluteGrothendieck.GaussFields.KummerTowerAverages

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]

def rootLevelClosedSubfield (S : gaussFieldSetting p CC) (r : Fin S.g → ℕ → CC) (n : ℕ) : Subfield CC :=
  (Subfield.closure ((S.FF : Set CC) ∪ Set.range (fun i => r i n))).topologicalClosure

theorem coe_rootLevelClosedSubfield (S : gaussFieldSetting p CC) (r : Fin S.g → ℕ → CC) (n : ℕ) :
    (rootLevelClosedSubfield S r n : Set CC) = rootTowerLevel S r n := rfl

theorem rootTowerLevel_mono (S : gaussFieldSetting p CC) {r : Fin S.g → ℕ → CC} (hr : isGaussVariableRootSystem S r)
    {n n' : ℕ} (hnn : n ≤ n') : rootTowerLevel S r n ⊆ rootTowerLevel S r n' := by
  induction hnn with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (rootTowerLevel_mono₂ S hr _)

theorem exists_mem_rootTowerLevel_of_mem_closure (S : gaussFieldSetting p CC) {r : Fin S.g → ℕ → CC} (hr : isGaussVariableRootSystem S r)
    {z : CC} (hz : z ∈ Subfield.closure ((S.FF : Set CC) ∪
      Set.range (fun q : Fin S.g × ℕ => r q.1 q.2))) : ∃ n, z ∈ rootTowerLevel S r n := by
  let L : ℕ → Subfield CC := fun n => Subfield.closure ((S.FF : Set CC) ∪ Set.range (fun i => r i n))
  have hmono : Monotone L := by
    refine monotone_nat_of_le_succ fun n => ?_
    rw [Subfield.closure_le]
    rintro a (ha | ⟨i, rfl⟩)
    · exact Subfield.subset_closure (Or.inl ha)
    · show r i n ∈ L (n + 1)
      have : r i n = r i (n + 1) ^ p := ((hr i).2 n).symm
      rw [this]
      have hmem : r i (n + 1) ∈ L (n + 1) :=
        Subfield.subset_closure (Or.inr ⟨i, rfl⟩ :
          r i (n + 1) ∈ (S.FF : Set CC) ∪ Set.range (fun i => r i (n + 1)))
      exact (L (n + 1)).pow_mem hmem p
  have hle : Subfield.closure ((S.FF : Set CC) ∪ Set.range (fun q : Fin S.g × ℕ => r q.1 q.2)) ≤
      ⨆ n, L n := by
    rw [Subfield.closure_le]
    rintro a (ha | ⟨⟨i, n⟩, rfl⟩)
    · exact (le_iSup L 0) (Subfield.subset_closure (Or.inl ha))
    · exact (le_iSup L n) (Subfield.subset_closure (Or.inr ⟨i, rfl⟩))
  obtain ⟨n, hn⟩ := (Subfield.mem_iSup_of_directed hmono.directed_le).mp (hle hz)
  exact ⟨n, subset_closure hn⟩

theorem kummerCoeffUniqueAt_log_natDegree (S : gaussFieldSetting p CC) :
    kummerCoeffUniqueAt S (Nat.log p S.F.natDegree) := by
  classical
  intro ε r κ h γ y hγ hrel j
  have hp : p.Prime := Fact.out
  set m0 := Nat.log p S.F.natDegree with hm0
  have hr : isGaussVariableRootSystem S r := fun i => (h.2 i).1
  obtain ⟨s, hs⟩ := (kummerDualGeneratorsOfIndexBoundAt_thm S).2 ε r κ h (kummerImageIndexBoundAt_thm S ε r κ h).1
    (kummerImageIndexBoundAt_thm S ε r κ h).2
  have hsS : isKummerDualGenerators S κ m0 s := hs
  have hsG : ∀ j, s j ∈ kummerCongruenceSubgroup S κ m0 := by
    intro j i
    rw [hs i j]
    split_ifs
    · rw [map_pow, map_natCast]
      exact ZMod.natCast_self (p ^ m0) ▸ by push_cast; rfl
    · exact map_zero _
  have hrelj : (p : CC) ^ m0 * γ j = (s j).1 y - y := by
    rw [← hrel (s j) (hsG j), Finset.sum_eq_single j]
    · rw [hs j j, if_pos rfl, map_pow, map_natCast, mul_comm]
    · intro i _ hij
      rw [hs i j, if_neg hij, map_zero, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hyoo : y ∈ rootsAdjoinClosure S r := by
    obtain ⟨x'', hx'', hle⟩ := axLemmaTowerLimit_of_isKummerData S ε r κ h y 0 (by
      intro σ hσ
      have hσG : σ ∈ kummerCongruenceSubgroup S κ m0 := fun i => by rw [hσ i, map_zero]
      rw [← hrel σ hσG, Finset.sum_eq_zero (fun i _ => by rw [hσ i, map_zero, mul_zero])]
      simp)
    rw [mul_zero] at hle
    have : y = x'' := sub_eq_zero.mp (norm_le_zero_iff.mp hle)
    rw [this]; exact hx''
  have hγm : γ j ∈ rootTowerLevel S r m0 := by
    have hFFK : S.FF ≤ rootLevelClosedSubfield S r m0 := fun a ha =>
      Subfield.le_topologicalClosure _ (Subfield.subset_closure (Or.inl ha))
    obtain ⟨x'', hx'', hle⟩ := ax_lemma_of_dense_algebraic (rootLevelClosedSubfield S r m0)
      (Subfield.isClosed_topologicalClosure _) S.norm_p (dense_isAlgebraic_of_gaussField_le S _ hFFK) (γ j) 0 (by
        intro σ hσn hσK
        let σ' : isometricAutFixing S.FF := ⟨σ, hσn, fun a ha => hσK a (hFFK ha)⟩
        have hσ'G : σ' ∈ kummerCongruenceSubgroup S κ m0 := by
          intro i
          have hy0 : S.y i ≠ 0 := by
            intro h0; have := norm_gaussVariable_eq_one S i; rw [h0, norm_zero] at this; exact zero_ne_one this
          have hr0 : r i m0 ≠ 0 := isCompatiblePowRoots_ne_zero (h.2 i).1 hy0 m0
          have hk := (h.2 i).2 σ' m0
          have hfix : σ'.1 (r i m0) = r i m0 :=
            hσK _ (Subfield.le_topologicalClosure _ (Subfield.subset_closure (Or.inr ⟨i, rfl⟩)))
          rw [hfix] at hk
          have h1 : ε m0 ^ (PadicInt.toZModPow m0 (κ i σ')).val = 1 := by
            have := mul_right_cancel₀ hr0 (hk.symm.trans (one_mul (r i m0)).symm)
            exact this
          have hdvd := ((isCompatibleRootsOfUnity_isPrimitiveRoot h.1 m0).pow_eq_one_iff_dvd _).mp h1
          have hlt := ZMod.val_lt (PadicInt.toZModPow m0 (κ i σ'))
          have h0 : (PadicInt.toZModPow m0 (κ i σ')).val = 0 :=
            Nat.eq_zero_of_dvd_of_lt hdvd hlt
          exact (ZMod.val_eq_zero _).mp h0
        have := hγ j σ' hσ'G
        change ‖σ'.1 (γ j) - γ j‖ ≤ 0
        rw [this, sub_self, norm_zero])
    rw [mul_zero] at hle
    have : γ j = x'' := sub_eq_zero.mp (norm_le_zero_iff.mp hle)
    rw [this, ← coe_rootLevelClosedSubfield]; exact hx''
  have hD := rootMonomialDecompositionAt_holds S
  have hE := EulerTower_at_thm S
  have hpm : ((p : CC) ^ m0) ∈ S.FF := pow_mem (natCast_mem _ p) _
  have hest : ∀ η : ℝ, 0 < η → ‖S.de * ((p : CC) ^ m0 * γ j)‖ ≤ η := by
    intro η hη
    obtain ⟨z, hz, hyz⟩ := Metric.mem_closure_iff.mp hyoo η hη
    obtain ⟨n, hzn⟩ := exists_mem_rootTowerLevel_of_mem_closure S hr hz
    set k := n with hk
    have hzk : z ∈ rootTowerLevel S r (m0 + k) := rootTowerLevel_mono S hr (by omega) hzn
    have hγk : (p : CC) ^ m0 * γ j ∈ rootTowerLevel S r (m0 + k) := by
      have : (p : CC) ^ m0 * γ j ∈ rootLevelClosedSubfield S r m0 :=
        (rootLevelClosedSubfield S r m0).mul_mem (Subfield.le_topologicalClosure _
          (Subfield.subset_closure (Or.inl hpm))) hγm
      exact rootTowerLevel_mono S hr (by omega) this
    have hsz : (s j).1 z ∈ rootTowerLevel S r (m0 + k) := by
      refine maps_rootTowerLevel_of_mul_root S (s j) r (m0 + k) (fun i => ⟨_, ?_, dualGenerator_apply_root S h hsS i j (m0 + k)⟩) z hzk
      exact pow_mem (eps_mem_FF S h _) _
    set e := (s j).1 z - z - (p : CC) ^ m0 * γ j with he
    have hek : e ∈ rootTowerLevel S r (m0 + k) := by
      rw [← coe_rootLevelClosedSubfield] at hzk hγk hsz ⊢
      exact (rootLevelClosedSubfield S r (m0 + k)).sub_mem ((rootLevelClosedSubfield S r (m0 + k)).sub_mem hsz hzk) hγk
    have hen : ‖e‖ ≤ η := by
      have : e = (s j).1 (z - y) - (z - y) := by rw [he, map_sub, hrelj]; ring
      rw [this, sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [isometricAutFixing_norm, ← dist_eq_norm, dist_comm]; exact hyz.le
      · rw [norm_neg, ← dist_eq_norm, dist_comm]; exact hyz.le
    have hA : galoisMultiPowerMean p k s e = -((p : CC) ^ m0 * γ j) := by
      have h1 : galoisMultiPowerMean p k s ((s j).1 z) = galoisMultiPowerMean p k s z := galoisMultiPowerMean_shift S h hsS k j z hzk
      have h2 : galoisMultiPowerMean p k s ((p : CC) ^ m0 * γ j) = (p : CC) ^ m0 * γ j := by
        have hv : (p : CC) ^ m0 * γ j ∈ rootTowerLevel S r m0 := by
          rw [← coe_rootLevelClosedSubfield] at hγm ⊢
          exact (rootLevelClosedSubfield S r m0).mul_mem (Subfield.le_topologicalClosure _
            (Subfield.subset_closure (Or.inl hpm))) hγm
        have := galoisMultiPowerMean_mono S h hsS k (fun _ => 0) (fun _ => pow_pos hp.pos _) hv
        rw [if_pos (fun _ => rfl)] at this
        simpa [rootMonomial] using this
      rw [he, sub_eq_add_neg, sub_eq_add_neg, galoisMultiPowerMean_add, galoisMultiPowerMean_add, galoisMultiPowerMean_neg, galoisMultiPowerMean_neg,
        h1, h2]
      ring
    have hb := galoisMultiPowerMean_bound S h hsS hD hE k hek
    rw [hA, mul_neg, norm_neg] at hb
    exact hb.trans hen
  have hzero : S.de * ((p : CC) ^ m0 * γ j) = 0 := by
    by_contra hne
    have hpos : 0 < ‖S.de * ((p : CC) ^ m0 * γ j)‖ := norm_pos_iff.mpr hne
    have := hest _ (half_pos hpos)
    linarith
  have hde := de_ne_zero S
  have hpne : ((p : CC) ^ m0) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  rcases mul_eq_zero.mp hzero with h1 | h1
  · exact absurd h1 hde
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd h2 hpne
    · exact h2

end AbsoluteGrothendieck.GaussFields.HyodoTheorem
