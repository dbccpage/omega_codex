import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.GenericRank.InductiveStep

namespace AbsoluteGrothendieck.WeightTowerSplitting.GenericRank₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.T0 AbsoluteGrothendieck.WeightTowerSplitting.SplittingAssembly Module
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

def FloorCompatibleWithSubfloor {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F} {V W N : Subgroup F} (D : KillingFloorOfRankTwoLe p W N) (L : UniformWeightSurfaceGroups.SurfaceTowerFloor p ρ V) :
    Prop := (∀ v ∈ W, D.ab v = 0 ↔ L.ab v = 0) ∧ ∀ v ∈ floorLevelSubgroup D 1, ∀ j, (p : ℤ_[p]) ∣ L.ab v j

theorem exists_floor_compatible_on_subgroup [CompactSpace F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F} {V W N : Subgroup F}
    (L : UniformWeightSurfaceGroups.SurfaceTowerFloor p ρ V) (hW : IsOpen (W : Set F)) (hNW : N ≤ W) (hWV : W ≤ V) (h2 : 2 ≤ L.h)
    (hk : ∀ y ∈ N, L.ab y = 0) (hs : ∃ (g : ℕ) (a b : Fin g → W), SurfSys p W g a b) :
    ∃ D : KillingFloorOfRankTwoLe p W N, FloorCompatibleWithSubfloor D L := by
  obtain ⟨g, a, b, hs⟩ := hs
  obtain ⟨ab, ψ, T, hC, hT, e⟩ := exists_lattice_coordinates_on_open_subgroup hW hWV L.hom L.onto
  have hz : ∀ v ∈ W, ab v = 0 ↔ L.ab v = 0 := fun v hv => by rw [e v hv, map_eq_zero_iff T hT]
  refine ⟨⟨g, L.h, Sum.elim a (Sum.elim b Fin.elim0), ab, ψ, hs, hC, h2, fun y hy => (hz y (hNW hy)).2 (hk y hy)⟩,
    hz, fun v hv j => ?_⟩
  choose c hc using hv.2
  have : ab v = (p : ℤ_[p]) • c := funext fun l => by simpa using hc l
  rw [e v hv.1, this, map_smul]
  exact Dvd.intro _ rfl

theorem radical_generic_rank_small_of_hypotheses (p : ℕ) [Fact p.Prime] : UniformWeightSurfaceGroups.TowerProperty p → UniformWeightSurfaceGroups.SubAuxiliaryStatement p → UniformWeightSurfaceGroups.SymAuxiliaryStatement p → FloorSatisfiesDuality p → Gen_Cut p →
    Shp_Cut p → GroupRankBound p → Small_Cut p := by
  intro hTow hSub hSym hOk hGen hShp hRg H0 F _ _ _ _ _ _ ρ g a b s hH hN V hV
  obtain ⟨-, hsym, -, h0, -⟩ := hSym H0 F ρ g a b s hH
  have h1 : 1 ≤ s 1 := by rw [hsym 1]; simpa using h0
  obtain ⟨hT, -, -, hU⟩ := hTow H0 F ρ g a b s hH V hV
  obtain ⟨C, hC⟩ := hRg H0 F ρ g a b s hH hN V hV
  have hS := hSub H0 F ρ g a b s hH
  have hanti : Antitone (tow p ρ V) := antitone_nat_of_succ_le fun i => (hT i).2.1.le
  have hV0 : ∀ i, tow p ρ V i ≤ V := fun i => hanti (Nat.zero_le i)
  have hNi : ∀ i, TowerIntersection p ρ V ≤ tow p ρ V i := fun i => iInf_le _ i
  have hNn : ∀ v ∈ V, ∀ y ∈ TowerIntersection p ρ V, v * y * v⁻¹ ∈ TowerIntersection p ρ V := fun v hv y hy =>
    Subgroup.mem_iInf.2 fun j => (hT j).2.2.1 v (fun y => ⟨fun h => by
      have := V.mul_mem (V.mul_mem (V.inv_mem hv) h) hv
      simpa [mul_assoc] using this, fun h => V.mul_mem (V.mul_mem hv h) (V.inv_mem hv)⟩) y
      (Subgroup.mem_iInf.1 hy j)
  have hix : ∀ i, i + 1 ≤ (tow p ρ V i).index := fun i => by
    induction i with
    | zero => exact_mod_cast index_cast_pos_of_isOpen (hT 0).1
    | succ i ih =>
      have : (tow p ρ V (i + 1)).FiniteIndex := ⟨by exact_mod_cast (index_cast_pos_of_isOpen (hT (i + 1)).1).ne'⟩
      exact lt_of_le_of_lt ih (Subgroup.index_strictAnti (hT i).2.1)
  have hh : ∀ i (L : UniformWeightSurfaceGroups.SurfaceTowerFloor p ρ (tow p ρ V i)), i + 2 ≤ L.h := fun i L => by
    have := ((hT i).2.2.2.2 L).1
    have := hix i
    nlinarith
  generalize hNd : TowerIntersection p ρ V = N at *
  have hFl : ∀ W : Subgroup F, IsOpen (W : Set F) → N ≤ W → W ≤ V → ∀ D : KillingFloorOfRankTwoLe p W N, LevelRankBounds D :=
    fun W o l1 l2 D => levelRankBounds_holds hOk hGen hShp hH.1.1 hH.1.2.2.1 o l1 (fun v hv => hNn v (l2 hv)) D
  have hex : ∀ i (L : UniformWeightSurfaceGroups.SurfaceTowerFloor p ρ (tow p ρ V i)) (W : Subgroup F), IsOpen (W : Set F) → N ≤ W → W ≤ tow p ρ V i →
      ∃ D : KillingFloorOfRankTwoLe p W N, FloorCompatibleWithSubfloor D L := fun i L W o l1 l2 =>
    exists_floor_compatible_on_subgroup L o l1 l2 (by have := hh i L; omega) ((hT i).2.2.2.2 L).2.2.1 (hS W o).1
  have hchain : ∀ U : Subgroup F, IsOpen (U : Set F) → N ≤ U → U ≤ V → ∀ j (L : UniformWeightSurfaceGroups.SurfaceTowerFloor p ρ (tow p ρ V j))
      (W : Subgroup F), W = U ⊓ tow p ρ V j → ∀ D : KillingFloorOfRankTwoLe p W N, FloorCompatibleWithSubfloor D L →
      (kap p U N : ℝ) / U.index ≤ (floorChainData D).kg / W.index := by
    intro U o l1 l2 j
    induction j with
    | zero =>
      intro L W e D _
      obtain rfl : W = U := e.trans (inf_eq_left.2 l2)
      exact rank_div_index_le_generic_rank_div_index o (hFl _ o l1 l2 D) o 0 le_rfl fun v hv => hv.1
    | succ j ih =>
      rintro L' W' rfl D' hD'
      obtain ⟨L⟩ := (hT j).2.2.2.1
      have o1 : IsOpen ((U ⊓ tow p ρ V j : Subgroup F) : Set F) := o.inter (hT j).1
      have o2 : IsOpen ((U ⊓ tow p ρ V (j + 1) : Subgroup F) : Set F) := o.inter (hT (j + 1)).1
      obtain ⟨D, hD⟩ := hex j L _ o1 (le_inf l1 (hNi j)) inf_le_right
      have hL := (hT j).2.2.2.2 L
      have l3 : U ⊓ tow p ρ V (j + 1) ≤ U ⊓ tow p ρ V j := inf_le_inf_left _ (hT j).2.1.le
      exact (ih L _ rfl D hD).trans (generic_rank_div_index_mono o1 o2 (hFl _ o1 (le_inf l1 (hNi j)) (inf_le_left.trans l2) D)
        (hFl _ o2 (le_inf l1 (hNi _)) (inf_le_left.trans l2) D') l3
        (fun v hv => ⟨hv.1.1, (hL.2.1 v).2 ⟨hv.1.2, hD.2 v hv⟩⟩)
        fun v hv e => (hD.1 v (l3 hv)).2 (hL.2.2.2.2 L' v hv.2 ((hD'.1 v hv).1 e)))
  let S : Set ℝ := {x | ∃ U : Subgroup F, IsOpen (U : Set F) ∧ N ≤ U ∧ U ≤ V ∧ x = (kap p U N : ℝ) / U.index}
  have hbd : BddAbove S := by
    refine ⟨2 * (1 + g), ?_⟩
    rintro _ ⟨U, o, l1, l2, rfl⟩
    obtain ⟨L⟩ := (hT 0).2.2.2.1
    obtain ⟨D, -⟩ := hex 0 L U o l1 l2
    obtain ⟨H1, ρ1, hH1, hρ⟩ := (hS U o).2.1
    have e := (((hS U o).2.2 H1 ρ1 hH1 hρ).1 D.g _ _ D.sys).1
    refine (rank_div_index_le_generic_rank_div_index o (hFl _ o l1 l2 D) o 0 le_rfl fun v hv => hv.1).trans ?_
    have i1 : 0 < U.index := by exact_mod_cast index_cast_pos_of_isOpen o
    have i2 : U.index * (g - 1) ≤ U.index * g := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have i3 : D.g ≤ 1 + U.index * g := by omega
    have i4 : (floorChainData D).kg ≤ 2 * (1 + g) * U.index := by nlinarith [kg_le_two_mul_genus D]
    rw [div_le_iff₀ (index_cast_pos_of_isOpen o)]
    exact_mod_cast i4
  have hle : ∀ U : Subgroup F, IsOpen (U : Set F) → N ≤ U → U ≤ V → (kap p U N : ℝ) ≤ sSup S * U.index :=
    fun U o l1 l2 => (div_le_iff₀ (index_cast_pos_of_isOpen o)).1 (le_csSup hbd ⟨U, o, l1, l2, rfl⟩)
  have hv := index_cast_pos_of_isOpen hV
  have hε : (0 : ℝ) < 1 / ((C + 1) * V.index) := by positivity
  obtain ⟨_, ⟨U, o, l1, l2, rfl⟩, hx⟩ := exists_lt_of_lt_csSup (s := S) ⟨_, V, hV, hNi 0, le_rfl, rfl⟩
    (sub_lt_self (sSup S) hε)
  obtain ⟨i1, hi1⟩ := (hU U o l1).1
  refine ⟨max i1 2, fun i hi L => ⟨by have := hh i L; omega, ?_⟩⟩
  have oi := (hT i).1
  let D : KillingFloorOfRankTwoLe p (tow p ρ V i) N := ⟨L.g, L.h, L.s, L.ab, L.ψ, L.sys, ⟨L.hom, L.onto, L.ψ_eq⟩,
    by have := hh i L; omega, ((hT i).2.2.2.2 L).2.2.1⟩
  have hD := hFl _ oi (hNi i) (hV0 i) D
  have c1 := hchain U o l1 l2 i L _ (inf_eq_right.2 ((hanti (le_of_max_le_left hi)).trans hi1)).symm D
    ⟨fun _ _ => Iff.rfl, fun v hv j => by simpa using hv.2 j⟩
  have c2 := radical_rank_le_one_add_mul_sub hD C (sSup S) fun k => by
    have l3 : floorLevelSubgroup D k ≤ V := fun v hv => hV0 i hv.1
    refine hC (floorLevelSubgroup D k) (isOpen_divisibleClassSubgroup oi D.chr.1 k) (fun y hy => ⟨hNi i hy, fun j => by simp [D.kill y hy]⟩) l3 _
      fun U' o' m1 m2 => ?_
    have h2 : (U'.relIndex (floorLevelSubgroup D k) : ℝ) * (floorLevelSubgroup D k).index = U'.index := by
      exact_mod_cast Subgroup.relIndex_mul_index m2
    have := hle U' o' m1 (m2.trans l3)
    rw [← h2] at this
    linarith
  have h3 : ((tow p ρ V i).relIndex V : ℝ) * V.index = (tow p ρ V i).index := by
    exact_mod_cast Subgroup.relIndex_mul_index (hV0 i)
  have hw := index_cast_pos_of_isOpen oi
  have c3 := (lt_div_iff₀ hw).1 (hx.trans_le c1)
  have h4 : 1 / ((C + 1) * V.index) * ((tow p ρ V i).index : ℝ) = (tow p ρ V i).relIndex V / (C + 1) := by
    rw [← h3]; field_simp
  rw [sub_mul, h4] at c3
  have hr : (0 : ℝ) < (tow p ρ V i).relIndex V := by
    rw [← h3] at hw; exact (mul_pos_iff_of_pos_right hv).1 hw
  have C0 : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  have h5 : (C : ℝ) * ((tow p ρ V i).relIndex V / (C + 1)) < (tow p ρ V i).relIndex V := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; nlinarith
  have h6 : (rkRad p (floorChainData D) : ℝ) < (tow p ρ V i).relIndex V + 1 := by
    nlinarith [mul_le_mul_of_nonneg_left c3.le C0]
  exact Nat.lt_succ_iff.1 (by exact_mod_cast h6)

end
end AbsoluteGrothendieck.WeightTowerSplitting.GenericRank₂
