import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.Tower.RankLowerBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.Tower.GaloisStability

namespace AbsoluteGrothendieck.WeightTowerSplitting.SplittingTower₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.T0 AbsoluteGrothendieck.UniformWeightSurfaceGroups
noncomputable section
variable {p : ℕ} [Fact p.Prime] {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
  [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {ρ : H0 →* MulAut F}

section
variable (hG : GalHypS p H0 F ρ)
  (hsys : ∀ W : Subgroup F, IsOpen (W : Set F) → ∃ (g' : ℕ) (a' b' : Fin g' → W), SurfSys p W g' a' b')
include hG hsys

theorem isOpen_tower_and_nonempty_level (V : Subgroup F) (hV : IsOpen (V : Set F)) (i : ℕ) :
    IsOpen (tow p ρ V i : Set F) ∧ Nonempty (SurfaceTowerFloor p ρ (tow p ρ V i)) := by
  induction i with
  | zero =>
    have hW : IsOpen (tow p ρ V 0 : Set F) := hV
    obtain ⟨g', a', b', hS⟩ := hsys _ hW
    exact ⟨hW, nonempty_floor_of_isOpen hG hW hS⟩
  | succ i ih =>
    obtain ⟨hW, ⟨L⟩⟩ := ih
    have hW' : IsOpen (tow p ρ V (i + 1) : Set F) := by rw [tw_tow_succ]; exact isOpen_nextFloor L hW
    obtain ⟨g', a', b', hS⟩ := hsys _ hW'
    exact ⟨hW', nonempty_floor_of_isOpen hG hW' hS⟩

omit hG hsys in
theorem tw_tow_le (V : Subgroup F) {i j : ℕ} (hij : i ≤ j) : tow p ρ V j ≤ tow p ρ V i := by
  have := tw_tow_anti (ρ := ρ) V i (j - i)
  rwa [Nat.add_sub_cancel' hij] at this

theorem tw_tow_cpt (V : Subgroup F) (hV : IsOpen (V : Set F)) (U : Subgroup F) (hU : IsOpen (U : Set F))
    (hle : TowerIntersection p ρ V ≤ U) : ∃ i, tow p ρ V i ≤ U := by
  by_contra hcon
  push Not at hcon
  have hcl : ∀ i, IsClosed (tow p ρ V i : Set F) := fun i =>
    Subgroup.isClosed_of_isOpen _ (isOpen_tower_and_nonempty_level hG hsys V hV i).1
  have hne : ∀ i, ((tow p ρ V i : Set F) \ U).Nonempty := fun i => by
    obtain ⟨x, hx, hxU⟩ := Set.not_subset.1 (hcon i)
    exact ⟨x, hx, hxU⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (fun i => (tow p ρ V i : Set F) \ U)
    (fun i j => ⟨max i j, Set.sdiff_subset_sdiff_left (SetLike.coe_subset_coe.2 (tw_tow_le V (le_max_left i j))),
      Set.sdiff_subset_sdiff_left (SetLike.coe_subset_coe.2 (tw_tow_le V (le_max_right i j)))⟩) hne
    (fun i => ((hcl i).sdiff hU).isCompact) (fun i => (hcl i).sdiff hU)
  rw [Set.mem_iInter] at hx
  exact (hx 0).2 (hle (Subgroup.mem_iInf.2 fun i => (hx i).1))

theorem tw_kill (V : Subgroup F) (hV : IsOpen (V : Set F)) (U : Subgroup F) (hU : IsOpen (U : Set F))
    (hle : TowerIntersection p ρ V ≤ U) : ∀ φ ∈ HomsOfWeight₂ p ρ U 1, ∀ y : U, (y : F) ∈ TowerIntersection p ρ V → φ y = 0 := by
  intro φ hφ y hy
  obtain ⟨i, hi⟩ := tw_tow_cpt hG hsys V hV U hU hle
  let L := Classical.choice (isOpen_tower_and_nonempty_level hG hsys V hV i).2
  have h0 := floor_map_eq_zero_of_mem_tower_limit V (fun i => (isOpen_tower_and_nonempty_level hG hsys V hV i).2) i L hy
  have hyi : (y : F) ∈ tow p ρ V i := Subgroup.mem_iInf.1 hy i
  exact (floor_map_eq_zero_iff_weight_one_homs_vanish L hyi).1 h0 _ (restrict_mem_weight_homs hi hφ)

theorem tower_limit_le_tower_limit_of_le (V : Subgroup F) (hV : IsOpen (V : Set F)) (U : Subgroup F) (hU : IsOpen (U : Set F))
    (hle : TowerIntersection p ρ V ≤ U) : TowerIntersection p ρ V ≤ TowerIntersection p ρ U := by
  have key : ∀ k, TowerIntersection p ρ V ≤ tow p ρ U k := by
    intro k
    induction k with
    | zero => exact hle
    | succ k ih =>
      intro y hy
      rw [tw_tow_succ]
      let L := Classical.choice (isOpen_tower_and_nonempty_level hG hsys U hU k).2
      refine (mem_nextFloor_iff L y).2 ⟨ih hy, fun j => ?_⟩
      have h0 : L.ab y = 0 := (floor_map_eq_zero_iff_weight_one_homs_vanish L (ih hy)).2 fun φ hφ =>
        tw_kill hG hsys V hV _ (isOpen_tower_and_nonempty_level hG hsys U hU k).1 ih φ hφ ⟨y, ih hy⟩ hy
      rw [h0]
      exact dvd_zero _
  intro y hy
  exact Subgroup.mem_iInf.2 fun k => key k hy

end

theorem tw_Tow (p : ℕ) [Fact p.Prime] : UniformWeightSurfaceGroups.SubAuxiliaryStatement p → UniformWeightSurfaceGroups.SymAuxiliaryStatement p → UniformWeightSurfaceGroups.TowerProperty p := by
  intro hSub _ H0 F _ _ _ _ _ _ ρ g a b s hH V hV
  have hG : GalHypS p H0 F ρ := hH.1
  have hU : SenWeightsSurfaceGroups.Unif p ρ s := hH.2.2.2
  have hsys : ∀ W : Subgroup F, IsOpen (W : Set F) → ∃ (g' : ℕ) (a' b' : Fin g' → W), SurfSys p W g' a' b' :=
    fun W hW => (hSub H0 F ρ g a b s hH W hW).1
  have hop := isOpen_tower_and_nonempty_level hG hsys V hV
  have hne : ∀ i, Nonempty (SurfaceTowerFloor p ρ (tow p ρ V i)) := fun i => (hop i).2
  have hiff : ∀ (W : Subgroup F) (v : F),
      (∀ v' : F, (∀ y, v' * y * v'⁻¹ ∈ V ↔ y ∈ V) → ∀ y ∈ W, v' * y * v'⁻¹ ∈ W) →
      (∀ y, v * y * v⁻¹ ∈ V ↔ y ∈ V) → ∀ y, v * y * v⁻¹ ∈ W ↔ y ∈ W := by
    intro W v h hv y
    refine ⟨fun hy => ?_, h v hv y⟩
    have hv2 : ∀ z, v⁻¹ * z * v⁻¹⁻¹ ∈ V ↔ z ∈ V := fun z => by
      have e : z = v * (v⁻¹ * z * v⁻¹⁻¹) * v⁻¹ := by group
      conv_rhs => rw [e]
      exact (hv _).symm
    have h2 := h v⁻¹ hv2 _ hy
    have e : v⁻¹ * (v * y * v⁻¹) * v⁻¹⁻¹ = y := by group
    rwa [e] at h2
  have hconj : ∀ i (v : F), (∀ y, v * y * v⁻¹ ∈ V ↔ y ∈ V) → ∀ y ∈ tow p ρ V i, v * y * v⁻¹ ∈ tow p ρ V i := by
    intro i
    induction i with
    | zero => intro v hv y hy; exact (hv y).2 hy
    | succ i ih =>
      intro v hv
      have hv' := hiff _ v ih hv
      let L := Classical.choice (hne i)
      rw [tw_tow_succ]
      exact map_mem_nextFloor_of_preserves_kernel hG L (MulAut.conj v).toMonoidHom hv' (fun y hy h0 => tw_ab_conj hG L (hop i).1 hv' hy h0)
  obtain ⟨K, hKo, hK0, hK⟩ := SenOperatorOnFunctions.OrderOneCase.tgt_grp p ρ hG.2.2.2.2.1 hG.2.1 V hV
  have hkV := SenOperatorOnFunctions.OrderOneCase.tgt_keeps p ρ V K hK
  have hgal : ∀ i (σ : H0), (σ : padicInertiaSubgroup p) ∈ K → ∀ y, ρ σ y ∈ tow p ρ V i ↔ y ∈ tow p ρ V i := by
    intro i
    induction i with
    | zero => exact hkV
    | succ i ih =>
      intro σ hσ y
      let L := Classical.choice (hne i)
      have key : ∀ τ : H0, (τ : padicInertiaSubgroup p) ∈ K → ∀ y ∈ nxt p ρ (tow p ρ V i), ρ τ y ∈ nxt p ρ (tow p ρ V i) :=
        fun τ hτ => map_mem_nextFloor_of_preserves_kernel hG L (ρ τ).toMonoidHom (ih τ hτ) (fun y hy h0 => tw_ab_gal hG L τ (ih τ hτ) hy h0)
      rw [tw_tow_succ]
      refine ⟨fun h => ?_, key σ hσ y⟩
      have h2 := key σ⁻¹ (by simpa using K.inv_mem hσ) _ h
      simpa using h2
  have hkeep : actionPreservesSubgroup p ρ K (TowerIntersection p ρ V) := fun σ hσ u => by
    simp only [TowerIntersection, Subgroup.mem_iInf]
    exact forall_congr' fun i => hgal i σ hσ u
  refine ⟨fun i => ⟨(hop i).1, ?_, fun v hv y hy => hconj i v hv y hy, hne i, fun L => ⟨one_add_index_mul_le_floor_rank hG hU (hop i).1 L,
      fun y => by rw [tw_tow_succ]; exact mem_nextFloor_iff L y, fun y hy => floor_map_eq_zero_of_mem_tower_limit V hne i L hy, fun v hvV y hy h0 => ?_,
      fun L' y hy h0 => floor_map_eq_zero_of_subgroup_floor L (tw_tow_anti V i 1) L' hy h0⟩⟩, ?_, ⟨K, hKo, hK0, hkeep⟩,
    fun U hU hle => ⟨tw_tow_cpt hG hsys V hV U hU hle, tower_limit_le_tower_limit_of_le hG hsys V hV U hU hle, fun hUV => ?_,
      tw_kill hG hsys V hV U hU hle⟩⟩
  · rw [tw_tow_succ]
    let L := Classical.choice (hne i)
    exact tw_lt L (by have := one_add_index_mul_le_floor_rank hG hU (hop i).1 L; omega)
  · have hvV' : ∀ z, v * z * v⁻¹ ∈ V ↔ z ∈ V := fun z =>
      ⟨fun h => by
        have h2 := V.mul_mem (V.mul_mem (V.inv_mem hvV) h) hvV
        have e : v⁻¹ * (v * z * v⁻¹) * v = z := by group
        rwa [e] at h2,
       fun h => V.mul_mem (V.mul_mem hvV h) (V.inv_mem hvV)⟩
    exact tw_ab_conj hG L (hop i).1 (hiff _ v (fun v' hv' => hconj i v' hv') hvV') hy h0
  · rw [TowerIntersection, Subgroup.coe_iInf]
    exact isClosed_iInter fun i => Subgroup.isClosed_of_isOpen _ (hop i).1
  · refine le_antisymm ?_ (tower_limit_le_tower_limit_of_le hG hsys V hV U hU hle)
    exact tower_limit_le_tower_limit_of_le hG hsys U hU V hV
      (show TowerIntersection p ρ U ≤ V from (iInf_le (fun i => tow p ρ U i) 0).trans hUV)

end
end AbsoluteGrothendieck.WeightTowerSplitting.SplittingTower₂
