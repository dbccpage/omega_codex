import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.ProPAutomorphisms.Charts

namespace AbsoluteGrothendieck.SenOperatorFreeProP.ProPAutomorphisms
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.ScaledProcyclicMoments.ChartLinearAlgebra Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F]

theorem subgroup_isHom_map_one {V : Subgroup F} {g : F → ℤ_[p]} (hg : IsHom p V g) : g 1 = 0 := by
  have := hg.2 1 V.one_mem 1 V.one_mem
  rw [mul_one] at this
  simpa using this

theorem subgroup_isHom_map_inv {V : Subgroup F} {g : F → ℤ_[p]} (hg : IsHom p V g) {x : F} (hx : x ∈ V) :
    g x⁻¹ = - g x := by
  have := hg.2 x hx x⁻¹ (V.inv_mem hx)
  rw [mul_inv_cancel, subgroup_isHom_map_one p hg] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

def fhS (V : Subgroup F) {h : ℕ} (π : Fin h → F → ℤ_[p]) (hπ : ∀ i, IsHom p V (π i)) (n : ℕ) :
    Subgroup F where
  carrier := {x | x ∈ V ∧ ∀ i, ‖π i x‖ ≤ (p : ℝ) ^ (-(n : ℤ))}
  one_mem' := ⟨V.one_mem, fun i => by rw [subgroup_isHom_map_one p (hπ i), norm_zero]; positivity⟩
  mul_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨V.mul_mem hx hy, fun i => ?_⟩
    rw [(hπ i).2 x hx y hy]
    exact (PadicInt.nonarchimedean _ _).trans (max_le (hx' i) (hy' i))
  inv_mem' := by
    rintro x ⟨hx, hx'⟩
    refine ⟨V.inv_mem hx, fun i => ?_⟩
    rw [subgroup_isHom_map_inv p (hπ i) hx, norm_neg]
    exact hx' i

theorem isOpen_small_coordinate_subgroup (V : Subgroup F) (hV : IsOpen (V : Set F)) {h : ℕ} (π : Fin h → F → ℤ_[p])
    (hπ : ∀ i, IsHom p V (π i)) (n : ℕ) : IsOpen (fhS p V π hπ n : Set F) := by
  have hr : (p : ℝ) ^ (-(n : ℤ)) ≠ 0 := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  have : (fhS p V π hπ n : Set F) = (V : Set F) ∩
      ⋂ i, ((V : Set F) ∩ π i ⁻¹' Metric.closedBall 0 ((p : ℝ) ^ (-(n : ℤ)))) := by
    ext x
    constructor
    · rintro ⟨hx, hx'⟩
      exact ⟨hx, Set.mem_iInter.2 fun i => ⟨hx, by simpa using hx' i⟩⟩
    · rintro ⟨hx, hx'⟩
      exact ⟨hx, fun i => by simpa using (Set.mem_iInter.1 hx' i).2⟩
  rw [this]
  exact hV.inter (isOpen_iInter_of_finite fun i =>
    (hπ i).1.isOpen_inter_preimage hV (IsUltrametricDist.isOpen_closedBall _ hr))

theorem keeps_of_inv_mul_mem {W V : Subgroup F} (hWV : W ≤ V) (T : F → F) (hT : ∀ x, x⁻¹ * T x ∈ W) :
    Keeps T V := by
  intro x
  constructor
  · intro hx
    have := V.mul_mem hx (V.inv_mem (hWV (hT x)))
    simpa using this
  · intro hx
    have := V.mul_mem hx (hWV (hT x))
    simpa using this

theorem level_two_units_mul_mem {a b : ℤ_[p]} (ha : a ∈ U2 p) (hb : b ∈ U2 p) : a * b ∈ U2 p := by
  show ‖a * b - 1‖ ≤ _
  have : a * b - 1 = a * (b - 1) + (a - 1) := by ring
  rw [this]
  refine (PadicInt.nonarchimedean _ _).trans (max_le ?_ ha)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one a)).trans hb

theorem level_two_units_inv_mem (u : ℤ_[p]ˣ) (hu : (u : ℤ_[p]) ∈ U2 p) : ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ∈ U2 p := by
  show ‖_ - 1‖ ≤ _
  have : ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) - 1 = ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (1 - u) := by
    rw [mul_sub, mul_one, Units.inv_mul]
  rw [this, norm_mul, PadicInt.norm_units, one_mul, norm_sub_rev]
  exact hu

def fhH (H0 : Subgroup (padicInertiaSubgroup p)) (ρ : H0 →* MulAut F) (W : Subgroup F) :
    Subgroup (padicInertiaSubgroup p) where
  carrier := {τ | ∃ hτ : τ ∈ H0, AbsoluteGrothendieck.SenOperatorFreeProP.cyclotomicCharPadicInt₃ p (⟨τ, hτ⟩ : H0) ∈ U2 p ∧
    ∀ x : F, x⁻¹ * ρ ⟨τ, hτ⟩ x ∈ W}
  one_mem' := by
    refine ⟨H0.one_mem, ?_, fun x => ?_⟩
    · show ‖((inertiaCyclotomicChar p (1 : padicInertiaSubgroup p) : ℤ_[p]ˣ) : ℤ_[p]) - 1‖ ≤ _
      rw [map_one, Units.val_one, sub_self, norm_zero]
      positivity
    · have : (⟨1, H0.one_mem⟩ : H0) = 1 := rfl
      rw [this, map_one, MulAut.one_apply, inv_mul_cancel]
      exact W.one_mem
  mul_mem' := by
    rintro a b ⟨ha, ha1, ha2⟩ ⟨hb, hb1, hb2⟩
    refine ⟨H0.mul_mem ha hb, ?_, fun x => ?_⟩
    · show ((inertiaCyclotomicChar p (a * b) : ℤ_[p]ˣ) : ℤ_[p]) ∈ U2 p
      rw [map_mul, Units.val_mul]
      exact level_two_units_mul_mem p ha1 hb1
    · have : (⟨a * b, H0.mul_mem ha hb⟩ : H0) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
      rw [this, map_mul, MulAut.mul_apply]
      have := W.mul_mem (hb2 x) (ha2 (ρ ⟨b, hb⟩ x))
      simpa [mul_assoc] using this
  inv_mem' := by
    rintro a ⟨ha, ha1, ha2⟩
    refine ⟨H0.inv_mem ha, ?_, fun x => ?_⟩
    · show ((inertiaCyclotomicChar p a⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ∈ U2 p
      rw [map_inv]
      exact level_two_units_inv_mem p _ ha1
    · have : (⟨a⁻¹, H0.inv_mem ha⟩ : H0) = (⟨a, ha⟩ : H0)⁻¹ := rfl
      rw [this]
      have hy : ρ ⟨a, ha⟩ (ρ (⟨a, ha⟩ : H0)⁻¹ x) = x := by
        rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
      have := W.inv_mem (ha2 (ρ (⟨a, ha⟩ : H0)⁻¹ x))
      rw [hy] at this
      simpa using this

theorem isOpen_trivial_action_subgroup [CompactSpace F] {H0 : Subgroup (padicInertiaSubgroup p)}
    (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p))) {ρ : H0 →* MulAut F} (hAct : isJointlyContinuousAction p H0 F ρ)
    {W : Subgroup F} (hW : IsOpen (W : Set F)) [IsTopologicalGroup F] :
    IsOpen (fhH p H0 ρ W : Set (padicInertiaSubgroup p)) := by
  have hC : IsOpen {σ : H0 | AbsoluteGrothendieck.SenOperatorFreeProP.cyclotomicCharPadicInt₃ p σ ∈ U2 p} := by
    have hc : Continuous fun σ : H0 => AbsoluteGrothendieck.SenOperatorFreeProP.cyclotomicCharPadicInt₃ p σ :=
      (inertiaCyclotomicChar_cont (p := p)).comp continuous_subtype_val
    have hr : (p : ℝ) ^ (-2 : ℤ) ≠ 0 := by
      have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
      positivity
    have : {σ : H0 | AbsoluteGrothendieck.SenOperatorFreeProP.cyclotomicCharPadicInt₃ p σ ∈ U2 p} =
        (fun σ : H0 => AbsoluteGrothendieck.SenOperatorFreeProP.cyclotomicCharPadicInt₃ p σ) ⁻¹' Metric.closedBall 1 ((p : ℝ) ^ (-2 : ℤ)) := by
      ext σ
      simp [U2, dist_eq_norm]
    rw [this]
    exact (IsUltrametricDist.isOpen_closedBall _ hr).preimage hc
  have hD : IsOpen {σ : H0 | ∀ x : F, x⁻¹ * ρ σ x ∈ W} := by
    rw [isOpen_iff_mem_nhds]
    intro σ0 hσ0
    have hg : Continuous fun q : H0 × F => q.2⁻¹ * ρ q.1 q.2 := continuous_snd.inv.mul hAct
    have := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := σ0)
      (P := fun σ x => x⁻¹ * ρ σ x ∈ W)
      (fun y _ => hg.continuousAt.preimage_mem_nhds (hW.mem_nhds (hσ0 y)))
    filter_upwards [this] with σ hσ x using hσ x (Set.mem_univ x)
  have hS : (fhH p H0 ρ W : Set (padicInertiaSubgroup p)) = Subtype.val ''
      ({σ : H0 | AbsoluteGrothendieck.SenOperatorFreeProP.cyclotomicCharPadicInt₃ p σ ∈ U2 p} ∩ {σ : H0 | ∀ x : F, x⁻¹ * ρ σ x ∈ W}) := by
    ext τ
    constructor
    · rintro ⟨hτ, h1, h2⟩
      exact ⟨⟨τ, hτ⟩, ⟨h1, h2⟩, rfl⟩
    · rintro ⟨σ, ⟨h1, h2⟩, rfl⟩
      exact ⟨σ.2, h1, h2⟩
  rw [hS]
  exact hH0.isOpenMap_subtype_val _ (hC.inter hD)

variable [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

theorem exists_open_subgroup_norm_coord_le (hF : ProP p F) (hfr : IsFreeProP p (⊤ : Subgroup F)) (V : Subgroup F)
    (hV : IsOpen (V : Set F)) {h : ℕ} (π : Fin h → F → ℤ_[p]) (hπ : ∀ i, IsHom p V (π i)) :
    ∃ W : Subgroup F, IsOpen (W : Set F) ∧ W ≤ V ∧ W ≤ LevelKernelClosure p 1 (⊤ : Subgroup F) ∧
      ∀ w ∈ W, ∀ i, ‖π i w‖ ≤ (p : ℝ) ^ (-2 : ℤ) := by
  obtain ⟨⟨h', π', hπ', -, hrep'⟩, -⟩ :=
    (freeness_holds₂ p F (AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierFreeProP_holds p F hF hfr) ⊤ isOpen_univ).1
  refine ⟨fhS p V π hπ 2 ⊓ fhS p ⊤ π' hπ' 1,
    (isOpen_small_coordinate_subgroup p V hV π hπ 2).inter (isOpen_small_coordinate_subgroup p ⊤ isOpen_univ π' hπ' 1), fun x hx => hx.1.1,
    fun x hx => ?_, fun w hw i => by simpa using hw.1.2 i⟩
  apply Subgroup.subset_closure
  refine ⟨Subgroup.mem_top x, fun lam hlam => ?_⟩
  obtain ⟨c, hc⟩ := hrep' lam hlam
  rw [hc x (Subgroup.mem_top x)]
  have hr : (0 : ℝ) ≤ (p : ℝ) ^ (-((1 : ℕ) : ℤ)) := by positivity
  refine padicInt_norm_sum_le p _ _ hr fun j _ => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans (hx.2.2 j)
end

end
end AbsoluteGrothendieck.SenOperatorFreeProP.ProPAutomorphisms
