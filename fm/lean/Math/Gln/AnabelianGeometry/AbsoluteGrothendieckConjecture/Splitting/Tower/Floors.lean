import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.Statement

namespace AbsoluteGrothendieck.WeightTowerSplitting.SplittingTower₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.T0 AbsoluteGrothendieck.UniformWeightSurfaceGroups
noncomputable section
variable {p : ℕ} [Fact p.Prime] {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
  [IsTopologicalGroup F] {ρ : H0 →* MulAut F}

theorem tw_hom_one {W : Subgroup F} {l : F → ℤ_[p]} (hl : IsHom p W l) : l 1 = 0 := by
  have := hl.2 1 W.one_mem 1 W.one_mem
  simp only [mul_one] at this
  linear_combination -this

theorem tw_lhom_pow {W : Subgroup F} {l : F → ℤ_[p]} (hl : IsHom p W l) {u : F} (hu : u ∈ W) (n : ℕ) :
    l (u ^ n) = (n : ℤ_[p]) * l u := by
  induction n with
  | zero => simp [tw_hom_one hl]
  | succ n ih =>
    rw [pow_succ, hl.2 _ (W.pow_mem hu n) _ hu, ih]
    push_cast; ring

theorem tw_hom_inv {W : Subgroup F} {l : F → ℤ_[p]} (hl : IsHom p W l) {u : F} (hu : u ∈ W) :
    l u⁻¹ = -l u := by
  have := hl.2 u hu u⁻¹ (W.inv_mem hu)
  rw [mul_inv_cancel, tw_hom_one hl] at this
  linear_combination -this

theorem restrict_mem_weight_homs {W W' : Subgroup F} (hle : W' ≤ W) {k : ℤ} {φ : W → ℂ_[p]} (hφ : φ ∈ HomsOfWeight₂ p ρ W k) :
    (fun u : W' => φ ⟨u, hle u.2⟩) ∈ HomsOfWeight₂ p ρ W' k := by
  obtain ⟨H, ho, hH0, ⟨hc, hm⟩, he⟩ := hφ
  exact ⟨H, ho, hH0, ⟨hc.comp (continuous_subtype_val.subtype_mk _), fun u v => hm ⟨u, hle u.2⟩ ⟨v, hle v.2⟩⟩,
    fun σ hσ u hu => he σ hσ ⟨u, hle u.2⟩ (hle hu)⟩

theorem tw_dvd_one : ¬ (p : ℤ_[p]) ∣ 1 := by
  rw [← PadicInt.norm_lt_one_iff_dvd]; simp

variable {W : Subgroup F}

variable (L : SurfaceTowerFloor p ρ W)

theorem tw_ab_mul {x y : F} (hx : x ∈ W) (hy : y ∈ W) : L.ab (x * y) = L.ab x + L.ab y :=
  funext fun i => (L.hom i).2 x hx y hy

theorem tw_ab_pow {x : F} (hx : x ∈ W) (n : ℕ) : L.ab (x ^ n) = (n : ℤ_[p]) • L.ab x :=
  funext fun i => by simp [tw_lhom_pow (L.hom i) hx n]

theorem tw_ab_inv {x : F} (hx : x ∈ W) : L.ab x⁻¹ = -L.ab x :=
  funext fun i => by simp [tw_hom_inv (L.hom i) hx]

theorem floor_map_eq_zero_iff_weight_one_homs_vanish {y : F} (hy : y ∈ W) : L.ab y = 0 ↔ ∀ φ ∈ HomsOfWeight₂ p ρ W 1, φ ⟨y, hy⟩ = 0 := L.ker ⟨y, hy⟩

theorem mem_nextFloor_iff (y : F) : y ∈ nxt p ρ W ↔ y ∈ W ∧ ∀ j, (p : ℤ_[p]) ∣ L.ab y j := by
  let S : Subgroup F :=
    { carrier := {v | v ∈ W ∧ ∀ j, (p : ℤ_[p]) ∣ L.ab v j}
      mul_mem' := fun {a b} ha hb => ⟨W.mul_mem ha.1 hb.1, fun j => by
        rw [tw_ab_mul L ha.1 hb.1]; exact dvd_add (ha.2 j) (hb.2 j)⟩
      one_mem' := ⟨W.one_mem, fun j => by
        have := tw_ab_pow L W.one_mem 0; simp only [pow_zero, Nat.cast_zero, zero_smul] at this
        rw [this]; exact dvd_zero _⟩
      inv_mem' := fun {a} ha => ⟨W.inv_mem ha.1, fun j => by
        rw [tw_ab_inv L ha.1]; exact (dvd_neg).2 (ha.2 j)⟩ }
  have h1 : {v | v ∈ W ∧ ∀ l : F → ℤ_[p], IsHom p W l →
      (∀ y : W, (∀ φ ∈ HomsOfWeight₂ p ρ W 1, φ y = 0) → l y = 0) → (p : ℤ_[p]) ∣ l v} = (S : Set F) := by
    ext v
    constructor
    · rintro ⟨hv, hl⟩
      exact ⟨hv, fun j => hl _ (L.hom j) fun y hy => by rw [(L.ker y).2 hy]; rfl⟩
    · rintro ⟨hv, hd⟩
      refine ⟨hv, fun l hl hk => ?_⟩
      choose b hb using hd
      obtain ⟨u, hu, hub⟩ := L.onto b
      have hy : v * (u ^ p)⁻¹ ∈ W := W.mul_mem hv (W.inv_mem (W.pow_mem hu p))
      have h0 : L.ab (v * (u ^ p)⁻¹) = 0 := by
        rw [tw_ab_mul L hv (W.inv_mem (W.pow_mem hu p)), tw_ab_inv L (W.pow_mem hu p), tw_ab_pow L hu, hub]
        funext j; simp [hb j]
      have hl0 : l (v * (u ^ p)⁻¹) = 0 := hk ⟨_, hy⟩ ((L.ker ⟨_, hy⟩).1 h0)
      have e : v = (v * (u ^ p)⁻¹) * u ^ p := by group
      rw [e, hl.2 _ hy _ (W.pow_mem hu p), hl0, tw_lhom_pow hl hu, zero_add]
      exact dvd_mul_right _ _
  show y ∈ Subgroup.closure _ ↔ y ∈ S
  rw [h1, Subgroup.closure_eq]

theorem nextFloor_le (W : Subgroup F) : nxt p ρ W ≤ W := (Subgroup.closure_le _).2 fun _ hv => hv.1

theorem isOpen_nextFloor (L : SurfaceTowerFloor p ρ W) (hW : IsOpen (W : Set F)) : IsOpen (nxt p ρ W : Set F) := by
  have e : (nxt p ρ W : Set F) = (W : Set F) ∩
      ⋂ j, ((W : Set F) ∩ (fun y => L.ab y j) ⁻¹' {x : ℤ_[p] | ‖x‖ < 1}) := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq, SetLike.mem_coe,
      mem_nextFloor_iff L, PadicInt.norm_lt_one_iff_dvd]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun j => ⟨h1, h2 j⟩⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun j => (h2 j).2⟩
  rw [e]
  exact hW.inter (isOpen_iInter_of_finite fun j =>
    (L.hom j).1.isOpen_inter_preimage hW (isOpen_lt continuous_norm continuous_const))

theorem tw_lt (h1 : 0 < L.h) : nxt p ρ W < W := by
  refine lt_of_le_of_ne (nextFloor_le W) fun e => ?_
  obtain ⟨v, hv, hv1⟩ := L.onto (Pi.single ⟨0, h1⟩ 1)
  have h2 : v ∈ nxt p ρ W := by rw [e]; exact hv
  have h3 := ((mem_nextFloor_iff L v).1 h2).2 ⟨0, h1⟩
  rw [hv1, Pi.single_eq_same] at h3
  exact tw_dvd_one h3

theorem floor_map_eq_zero_of_subgroup_floor {W' : Subgroup F} (hle : W' ≤ W) (L' : SurfaceTowerFloor p ρ W') {y : F} (hy : y ∈ W') (h0 : L'.ab y = 0) :
    L.ab y = 0 := by
  rw [floor_map_eq_zero_iff_weight_one_homs_vanish L (hle hy)]
  intro φ hφ
  exact (floor_map_eq_zero_iff_weight_one_homs_vanish L' hy).1 h0 _ (restrict_mem_weight_homs hle hφ)

theorem tw_zero_of_dvd {x : ℤ_[p]} (h : ∀ k : ℕ, (p : ℤ_[p]) ^ k ∣ x) : x = 0 := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h1 : ∀ k : ℕ, ‖x‖ ≤ ((p : ℝ)⁻¹) ^ k := fun k => by
    have := (PadicInt.norm_le_pow_iff_mem_span_pow x k).2 (Ideal.mem_span_singleton.2 (h k))
    simpa [zpow_neg, zpow_natCast, inv_pow] using this
  have h2 : ‖x‖ ≤ 0 := ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    (inv_lt_one_of_one_lt₀ hp)) h1
  exact norm_le_zero_iff.1 h2

theorem tw_tow_succ (V : Subgroup F) (i : ℕ) : tow p ρ V (i + 1) = nxt p ρ (tow p ρ V i) :=
  Function.iterate_succ_apply' _ _ _

theorem tw_tow_anti (V : Subgroup F) (i k : ℕ) : tow p ρ V (i + k) ≤ tow p ρ V i := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [← add_assoc, tw_tow_succ]; exact (nextFloor_le _).trans ih

theorem prime_pow_dvd_floor_map_of_mem_tower (V : Subgroup F) (hne : ∀ i, Nonempty (SurfaceTowerFloor p ρ (tow p ρ V i))) (k : ℕ) :
    ∀ (i : ℕ) (L : SurfaceTowerFloor p ρ (tow p ρ V i)) (y : F), y ∈ tow p ρ V (i + k) → ∀ j, (p : ℤ_[p]) ^ k ∣ L.ab y j := by
  induction k with
  | zero => intro i L y _ j; simp
  | succ k ih =>
    intro i L y hy j
    have hy' : y ∈ tow p ρ V ((i + 1) + k) := by rw [show i + 1 + k = i + (k + 1) by omega]; exact hy
    have hy1 : y ∈ tow p ρ V (i + 1) := tw_tow_anti V (i + 1) k hy'
    let L' := Classical.choice (hne (i + 1))
    choose b hb using ih (i + 1) L' y hy'
    obtain ⟨w, hw, hwb⟩ := L'.onto b
    have hz : y * (w ^ (p ^ k))⁻¹ ∈ tow p ρ V (i + 1) :=
      Subgroup.mul_mem _ hy1 (Subgroup.inv_mem _ (Subgroup.pow_mem _ hw _))
    have h0 : L'.ab (y * (w ^ (p ^ k))⁻¹) = 0 := by
      rw [tw_ab_mul L' hy1 (Subgroup.inv_mem _ (Subgroup.pow_mem _ hw _)), tw_ab_inv L' (Subgroup.pow_mem _ hw _),
        tw_ab_pow L' hw, hwb]
      funext j'; simp [hb j']
    have hle : tow p ρ V (i + 1) ≤ tow p ρ V i := tw_tow_anti V i 1
    have h1 := floor_map_eq_zero_of_subgroup_floor L hle L' hz h0
    have hwi : w ∈ tow p ρ V i := hle hw
    have e : y = (y * (w ^ (p ^ k))⁻¹) * w ^ (p ^ k) := by group
    have h2 : L.ab y = ((p ^ k : ℕ) : ℤ_[p]) • L.ab w := by
      rw [e, tw_ab_mul L (hle hz) (Subgroup.pow_mem _ hwi _), h1, zero_add, tw_ab_pow L hwi]
    have h3 := ((mem_nextFloor_iff L w).1 (by rw [← tw_tow_succ]; exact hw)).2 j
    rw [h2]
    simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_pow]
    rw [pow_succ]
    exact mul_dvd_mul_left _ h3

theorem floor_map_eq_zero_of_mem_tower_limit (V : Subgroup F) (hne : ∀ i, Nonempty (SurfaceTowerFloor p ρ (tow p ρ V i))) (i : ℕ) (L : SurfaceTowerFloor p ρ (tow p ρ V i))
    {y : F} (hy : y ∈ TowerIntersection p ρ V) : L.ab y = 0 :=
  funext fun j => tw_zero_of_dvd fun k => prime_pow_dvd_floor_map_of_mem_tower V hne k i L y (Subgroup.mem_iInf.1 hy (i + k)) j

end
end AbsoluteGrothendieck.WeightTowerSplitting.SplittingTower₂
