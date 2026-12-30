import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.Main
import Mathlib.GroupTheory.Nilpotent

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.OneCuspCover
open AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.DepthThreeHigherOrderDivision AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.PowerAutomorphism AbsoluteGrothendieck.InertiaProjectiveLifting AbsoluteGrothendieck.InertiaProjectiveLifting.Lift Topology
open scoped commutatorElement
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def closedCentralSeries (R : Subgroup G) : ℕ → Subgroup G
  | 0 => R
  | k + 1 => (⁅closedCentralSeries R k, (⊤ : Subgroup G)⁆ : Subgroup G).topologicalClosure

theorem R_normal (R : Subgroup G) (hR : R.Normal) : ∀ k, (closedCentralSeries R k).Normal
  | 0 => hR
  | k + 1 => by
    have := R_normal R hR k
    exact Subgroup.is_normal_topologicalClosure _

theorem R_closed (R : Subgroup G) (hR : IsClosed (R : Set G)) : ∀ k, IsClosed (closedCentralSeries R k : Set G)
  | 0 => hR
  | _ + 1 => Subgroup.isClosed_topologicalClosure _

theorem closedCentralSeries_succ_le (R : Subgroup G) (hn : R.Normal) (hR : IsClosed (R : Set G)) (k : ℕ) :
    closedCentralSeries R (k + 1) ≤ closedCentralSeries R k := by
  have := R_normal R hn k
  exact Subgroup.topologicalClosure_minimal _ (Subgroup.commutator_le_left _ _) (R_closed R hR k)

theorem closedCentralSeries_le (R : Subgroup G) (hn : R.Normal) (hR : IsClosed (R : Set G)) : ∀ k, closedCentralSeries R k ≤ R
  | 0 => le_rfl
  | k + 1 => (closedCentralSeries_succ_le R hn hR k).trans (closedCentralSeries_le R hn hR k)

theorem three_subgroups_closure_le (S : Subgroup G) [S.Normal]
    (hS : S ≤ (⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ : Subgroup G).topologicalClosure) :
    (⁅S, S⁆ : Subgroup G).topologicalClosure ≤
      (⁅(⁅S, (⊤ : Subgroup G)⁆ : Subgroup G).topologicalClosure, (⊤ : Subgroup G)⁆ : Subgroup G).topologicalClosure := by
  set M := (⁅(⁅S, (⊤ : Subgroup G)⁆ : Subgroup G).topologicalClosure,
    (⊤ : Subgroup G)⁆ : Subgroup G).topologicalClosure with hM
  have h0 : ((⁅S, (⊤ : Subgroup G)⁆ : Subgroup G).topologicalClosure).Normal :=
    Subgroup.is_normal_topologicalClosure _
  have hMn : M.Normal := Subgroup.is_normal_topologicalClosure _
  have hMc : IsClosed (M : Set G) := Subgroup.isClosed_topologicalClosure _
  have h1 : (⁅(⁅S, (⊤ : Subgroup G)⁆ : Subgroup G), (⊤ : Subgroup G)⁆ : Subgroup G) ≤ M :=
    (Subgroup.commutator_mono (Subgroup.le_topologicalClosure _) le_rfl).trans (Subgroup.le_topologicalClosure _)
  have key : ∀ K : Subgroup G, K.map (QuotientGroup.mk' M) = ⊥ ↔ K ≤ M := fun K => by
    rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  have h2 : (⁅(⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ : Subgroup G), S⁆ : Subgroup G) ≤ M := by
    have h3 := (key _).2 h1
    rw [← key]
    simp only [Subgroup.map_commutator] at h3 ⊢
    refine Subgroup.commutator_commutator_eq_bot_of_rotate ?_ h3
    rwa [Subgroup.commutator_comm _ (S.map _)]
  refine Subgroup.topologicalClosure_minimal _ ?_ hMc
  rw [Subgroup.commutator_le]
  intro y hy r hr
  have hcl : IsClosed {z : G | ⁅z, r⁆ ∈ M} := hMc.preimage (f := fun z : G => ⁅z, r⁆) (by
    simp only [commutatorElement_def]; fun_prop)
  have hsub : ((⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ : Subgroup G) : Set G) ⊆ {z : G | ⁅z, r⁆ ∈ M} :=
    fun z hz => h2 (Subgroup.commutator_mem_commutator hz hr)
  exact closure_minimal hsub hcl (hS hy)

variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

theorem eq_one_of_mem_closedCentralSeries (hP : ProP p G) (R : Subgroup G) (y : G) (hy : ∀ k, y ∈ closedCentralSeries R k) : y = 1 := by
  apply eq_one_of_mem_all_open_normal₂
  intro N hNo hNn
  obtain ⟨hfin, hpg⟩ := proP_quotient_finite_and_isPGroup p hP N hNo
  obtain ⟨n, hn⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.1 (IsPGroup.isNilpotent hpg)
  have h : ∀ k, closedCentralSeries R k ≤ ((⊤ : Subgroup (G ⧸ N)).lowerCentralSeries k).comap (QuotientGroup.mk' N) := by
    intro k
    induction k with
    | zero => exact fun _ _ => Subgroup.mem_top _
    | succ k ih =>
      refine Subgroup.topologicalClosure_minimal _ ?_ (Subgroup.isClosed_of_isOpen _
        (Subgroup.isOpen_mono (fun v hv => ?_) hNo))
      · rw [Subgroup.commutator_le]
        intro a ha b _
        rw [Subgroup.mem_comap, map_commutatorElement]
        exact Subgroup.commutator_mem_commutator (ih ha) (Subgroup.mem_top _)
      · rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff v).2 hv]
        exact Subgroup.one_mem _
  have := h n (hy n)
  rw [hn, Subgroup.mem_comap, Subgroup.mem_bot] at this
  exact (QuotientGroup.eq_one_iff y).1 this

theorem exists_commutator_product_solution (hP : ProP p G) {g : ℕ} (v : Fin g × Fin 2 → G) (R : Subgroup G) (hn : R.Normal)
    (hc : IsClosed (R : Set G))
    (hR : R ≤ (⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ : Subgroup G).topologicalClosure)
    (hR1 : ∀ t : G →* Multiplicative (ZMod p), IsLocallyConstant t → ∀ r ∈ R, t r = 1)
    (hv : ∀ t : G →* Multiplicative (ZMod p), IsLocallyConstant t → (∀ i, t (v i) = 1) → t = 1)
    (w : G) (hw : w ∈ closedCentralSeries R 1) :
    ∃ r : Fin g × Fin 2 → G, (∀ i, r i ∈ R) ∧ w21_x (fun i => r i * v i) = w * w21_x v := by
  let S : ℕ → Set (Fin g × Fin 2 → G) := fun k =>
    {r | (∀ i, r i ∈ R) ∧ w21_x (fun i => r i * v i) * (w * w21_x v)⁻¹ ∈ closedCentralSeries R (k + 1)}
  have hcl : ∀ k, IsClosed (S k) := fun k => by
    refine IsClosed.inter ?_ ((R_closed R hc (k + 1)).preimage
      (f := fun r : Fin g × Fin 2 → G => w21_x (fun i => r i * v i) * (w * w21_x v)⁻¹)
      ((continuous_commutatorProduct _ fun i => (continuous_apply i).mul continuous_const).mul continuous_const))
    show IsClosed {r : Fin g × Fin 2 → G | ∀ i, r i ∈ R}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => hc.preimage (continuous_apply i)
  have hne : ∀ k, (S k).Nonempty := by
    intro k
    induction k with
    | zero => exact ⟨fun _ => 1, fun _ => R.one_mem, by simpa using hw⟩
    | succ k ih =>
      obtain ⟨r, hr, hx⟩ := ih
      have := R_normal R hn k
      obtain ⟨r', hr', hx'⟩ := liftChangeFillsCommutator_holds p G g (fun i => r i * v i) (closedCentralSeries R k) hP this (R_closed R hc k)
        (fun t ht h => hv t ht fun i => by simpa [hR1 t ht _ (hr i)] using h i) _ (Subgroup.inv_mem _ hx)
      refine ⟨fun i => r' i * r i, fun i => R.mul_mem (closedCentralSeries_le R hn hc k (hr' i)) (hr i), ?_⟩
      have h3 := three_subgroups_closure_le (closedCentralSeries R k) ((closedCentralSeries_le R hn hc k).trans hR) hx'
      show _ ∈ Subgroup.topologicalClosure ⁅Subgroup.topologicalClosure ⁅closedCentralSeries R k, (⊤ : Subgroup G)⁆, (⊤ : Subgroup G)⁆
      simp only [mul_assoc] at h3 ⊢
      simpa only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one, mul_inv_cancel_left] using h3
  obtain ⟨r, hr⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S
    (fun k r hr => ⟨hr.1, closedCentralSeries_succ_le R hn hc _ hr.2⟩) hne (hcl 0).isCompact hcl
  rw [Set.mem_iInter] at hr
  refine ⟨r, (hr 0).1, mul_inv_eq_one.1 (eq_one_of_mem_closedCentralSeries p hP R _ fun k => closedCentralSeries_succ_le R hn hc k (hr k).2)⟩
end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.OneCuspCover
