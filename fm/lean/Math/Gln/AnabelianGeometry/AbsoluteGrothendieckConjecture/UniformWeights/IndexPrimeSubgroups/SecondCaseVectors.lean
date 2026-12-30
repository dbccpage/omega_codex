import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.IndexPrimeSubgroups.FirstCase
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.IndexPrimeSubgroups.Nilpotence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.IndexPrimeSubgroups.PrimitiveElement

namespace AbsoluteGrothendieck.UniformWeights.Core
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F]

theorem co_c2_l0 {n : ℕ} {N : Subgroup F → Subgroup F} (hH : co_H p n N) (hn : 1 ≤ n)
    (χ : F →* Multiplicative (ZMod p)) (hχ : IsLocallyConstant χ) {y0 : F} (hy0N : y0 ∈ N ⊤) (hy0 : χ y0 ≠ 1) :
    ∃ l0 : F → ℤ_[p], IsContinuousHomKilling p χ.ker (N χ.ker) l0 ∧ (∀ t y : F, l0 (t * y * t⁻¹) = l0 y) ∧
      ∃ y ∈ χ.ker, ¬ (p : ℤ_[p]) ∣ l0 y := by
  obtain ⟨hI, hWo⟩ := co_idx_ker p χ hχ hy0
  have hS1 : IsProPSurfaceQuotient p ⊤ (N ⊤) (1 + n) := by
    have := (hH.1 ⊤ co_top_open).2.2.2; rwa [Subgroup.index_top, one_mul] at this
  obtain ⟨c, f, hc, hcf⟩ := co_three p hS1 (by omega)
  have hcadd : ∀ y z, c 0 (y * z) = c 0 y + c 0 z := fun y z => (hc 0).1.2 y trivial z trivial
  have hy2 : ∃ y ∈ χ.ker, c 0 y ≠ 0 := by
    by_contra h
    push_neg at h
    have := co_van p χ (c 0) hcadd (fun y hy => h y hy) hy0 ((hc 0).2 y0 hy0N) (f 0)
    rw [hcf] at this; simp at this
  obtain ⟨y2, hy2W, hy2c⟩ := hy2
  obtain ⟨M, hM, hMe⟩ := co_lift p co_top_open hS1 (by omega) (c 0) (hc 0).1 (fun y _ hy => (hc 0).2 y hy)
  have hNT : N χ.ker ≤ N ⊤ := (hH.2 _ ⊤ hWo co_top_open le_top).1
  refine ⟨M, ⟨⟨hM.1.1.mono (fun _ _ => trivial), fun y _ z _ => hM.1.2 y trivial z trivial⟩,
    fun y hy => hM.2 y (hNT hy)⟩, fun t y => co_hom_conj p hM.1 trivial trivial, y2, hy2W, fun hd => ?_⟩
  have := (co_dvd_iff p _).1 hd
  rw [hMe y2 trivial] at this
  exact hy2c this

theorem co_c2_l1 (hNrm : Nrm_Cut p) (hp2 : p ≠ 2) {n : ℕ} {N : Subgroup F → Subgroup F} (hH : co_H p n N)
    (hn : 1 ≤ n) (hP : ProP p F) (χ : F →* Multiplicative (ZMod p)) (hχ : IsLocallyConstant χ)
    {y0 : F} (hy0N : y0 ∈ N ⊤) (hy0 : χ y0 ≠ 1) {x : F} (hx : χ x ≠ 1) (hxp : x ^ p ∈ N χ.ker) :
    ∃ l1 : F → ℤ_[p], IsContinuousHomKilling p χ.ker (N χ.ker) l1 ∧ (∀ y ∈ χ.ker, conjugationNorm p x l1 y = 0) ∧
      (∃ y ∈ χ.ker, ¬ (p : ℤ_[p]) ∣ l1 y) ∧ ∀ y ∈ χ.ker, (p : ℤ_[p]) ∣ co_D p x l1 y := by
  classical
  obtain ⟨hI, hWo⟩ := co_idx_ker p χ hχ hy0
  obtain ⟨_, hNW, -, -⟩ := hH.1 _ hWo
  haveI : (N χ.ker).Normal := subgroupFamily_ker_normal p hH χ hWo
  have hWn : ∀ t y, t * y * t⁻¹ ∈ χ.ker ↔ y ∈ χ.ker := co_conj_ker p χ
  have hNn : ∀ t y, y ∈ N χ.ker → t * y * t⁻¹ ∈ N χ.ker := fun t y hy => (inferInstance : (N χ.ker).Normal).conj_mem y hy t
  have hNV : ¬ N ⊤ ≤ χ.ker := fun h => hy0 (h hy0N)
  have hm : 1 ≤ (⊤ : Subgroup F).index * n := by rw [Subgroup.index_top, one_mul]; exact hn
  obtain ⟨-, l, hl, y1, hy1, hne⟩ := co_nrm p hNrm hp2 hH hP co_top_open hWo hI hm hNV trivial hx
  have hxpW : x ^ p ∈ χ.ker := hNW hxp
  obtain ⟨l2, hl2, hl2N, hl2p⟩ := co_prim p hWn (co_D_hom p hWn hNn hl x) (fun y hy => conjugationNorm_difference p hl.1 hxpW hy)
    hy1 (sub_ne_zero.2 hne)
  let g : ℕ → F → ℤ_[p] := fun k => (co_D p x)^[k] l2
  have hgQ : ∀ k, IsContinuousHomKilling p χ.ker (N χ.ker) (g k) := fun k => by
    induction k with
    | zero => exact hl2
    | succ k ih => simp only [g, Function.iterate_succ_apply']; exact co_D_hom p hWn hNn ih x
  have hgN : ∀ k, ∀ y ∈ χ.ker, conjugationNorm p x (g k) y = 0 := fun k => by
    cases k with
    | zero => exact hl2N
    | succ k =>
      intro y hy
      simp only [g, Function.iterate_succ_apply']
      exact conjugationNorm_difference p (hgQ k).1 hxpW hy
  have hred : ∀ k, (fun y => PadicInt.toZMod (g k y)) = (conjugationDifferenceMod p x)^[k] (fun y => PadicInt.toZMod (l2 y)) :=
    fun k => co_red_iter p x l2 k
  have hadd : ∀ y ∈ χ.ker, ∀ z ∈ χ.ker, PadicInt.toZMod (l2 (y * z)) = PadicInt.toZMod (l2 y) + PadicInt.toZMod (l2 z) :=
    fun y hy z hz => by rw [hl2.1.2 y hy z hz, map_add]
  have hexP : ∃ k : ℕ, ∀ y ∈ χ.ker, PadicInt.toZMod (g (k + 1) y) = 0 := by
    refine ⟨p - 1, fun y hy => ?_⟩
    have h1 : p - 1 + 1 = p := Nat.sub_add_cancel (Fact.out : p.Prime).one_lt.le
    rw [h1]
    exact (congrFun (hred p) y).trans (conjugationDifferenceMod_iterate_prime p _ hadd hxpW hy)
  refine ⟨g (Nat.find hexP), hgQ _, hgN _, ?_, fun y hy => ?_⟩
  · rcases hk : Nat.find hexP with _ | k
    · exact hl2p
    · have hmin := Nat.find_min hexP (show k < Nat.find hexP by omega)
      push_neg at hmin
      obtain ⟨y, hy, hne⟩ := hmin
      exact ⟨y, hy, fun hd => hne ((co_dvd_iff p _).1 hd)⟩
  · have := Nat.find_spec hexP y hy
    rw [co_dvd_iff]
    simpa only [g, Function.iterate_succ_apply'] using this

end

end
end AbsoluteGrothendieck.UniformWeights.Core
