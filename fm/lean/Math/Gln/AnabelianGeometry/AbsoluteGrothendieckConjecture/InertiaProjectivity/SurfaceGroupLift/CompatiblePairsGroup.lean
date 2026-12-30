import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.SurfaceGroupLift.FreeProPEndomorphisms

namespace AbsoluteGrothendieck.InertiaProjectiveLifting.Lift
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.DepthThreeHigherOrderDivision AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.PowerAutomorphism AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem a_x_comm {A : Type} [CommGroup A] {g : ℕ} (v : Fin g × Fin 2 → A) : w21_x v = 1 := by
  unfold w21_x
  apply List.prod_eq_one
  intro y hy
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
  rw [mul_comm (v (i, 0)) (v (i, 1)), mul_inv_cancel_right, mul_inv_cancel]

section gen
variable {Ph : Type} [Group Ph] [TopologicalSpace Ph] [IsTopologicalGroup Ph] {g : ℕ}
  (gen : Fin g × Fin 2 → Ph)

theorem a_R_normal : (surfaceRelatorClosure gen).Normal :=
  Subgroup.is_normal_topologicalClosure _

theorem a_C_normal : ((⁅surfaceRelatorClosure gen, surfaceRelatorClosure gen⁆ : Subgroup Ph).topologicalClosure).Normal := by
  have := a_R_normal gen
  exact Subgroup.is_normal_topologicalClosure _

theorem a_x_mem : w21_x gen ∈ surfaceRelatorClosure gen :=
  Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure (Set.mem_singleton _))

theorem a_R_ker {A : Type} [CommGroup A] [TopologicalSpace A] [T1Space A] (L : Ph →* A)
    (hL : Continuous L) : ∀ r ∈ surfaceRelatorClosure gen, L r = 1 := by
  have hle : surfaceRelatorClosure gen ≤ L.ker := by
    apply Subgroup.topologicalClosure_minimal
    · apply Subgroup.normalClosure_le_normal
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      show _ ∈ L.ker
      rw [MonoidHom.mem_ker, map_commutator_product, a_x_comm]
    · rw [MonoidHom.coe_ker]
      exact isClosed_singleton.preimage hL
  exact fun r hr => hle hr

theorem a_keepC (α : Ph →* Ph) (hα : Continuous α) (hR : ∀ r ∈ surfaceRelatorClosure gen, α r ∈ surfaceRelatorClosure gen) :
    ∀ c ∈ (⁅surfaceRelatorClosure gen, surfaceRelatorClosure gen⁆ : Subgroup Ph).topologicalClosure,
      α c ∈ (⁅surfaceRelatorClosure gen, surfaceRelatorClosure gen⁆ : Subgroup Ph).topologicalClosure := by
  have hle : (⁅surfaceRelatorClosure gen, surfaceRelatorClosure gen⁆ : Subgroup Ph).topologicalClosure ≤
      ((⁅surfaceRelatorClosure gen, surfaceRelatorClosure gen⁆ : Subgroup Ph).topologicalClosure).comap α := by
    apply Subgroup.topologicalClosure_minimal
    · rw [Subgroup.commutator_le]
      intro r hr r' hr'
      rw [Subgroup.mem_comap, map_commutatorElement]
      exact Subgroup.le_topologicalClosure _ (Subgroup.commutator_mem_commutator (hR r hr) (hR r' hr'))
    · rw [Subgroup.coe_comap]
      exact (Subgroup.isClosed_topologicalClosure _).preimage hα
  exact fun c hc => hle hc

theorem mul_inv_mem_of_oneParameter_agree_at_one (C : Subgroup Ph) (hCn : C.Normal) (hC : IsClosed (C : Set Ph))
    (f1 f2 : ℤ_[p] → Ph) (h1 : Continuous f1) (h2 : Continuous f2)
    (a1 : ∀ s t, f1 (s + t) = f1 s * f1 t) (a2 : ∀ s t, f2 (s + t) = f2 s * f2 t)
    (h : f1 1 * (f2 1)⁻¹ ∈ C) : ∀ t, f1 t * (f2 t)⁻¹ ∈ C := by
  have z1 : f1 0 = 1 := by
    have := a1 0 0
    rw [add_zero] at this
    exact (mul_eq_left.1 this.symm)
  have z2 : f2 0 = 1 := by
    have := a2 0 0
    rw [add_zero] at this
    exact (mul_eq_left.1 this.symm)
  have hn : ∀ n : ℕ, f1 n * (f2 n)⁻¹ ∈ C := by
    intro n
    induction n with
    | zero => simp [z1, z2, C.one_mem]
    | succ n ih =>
      rw [Nat.cast_succ, a1, a2]
      have e1 : f1 n * f1 1 * (f2 n * f2 1)⁻¹ =
          (f1 n * (f1 1 * (f2 1)⁻¹) * (f1 n)⁻¹) * (f1 n * (f2 n)⁻¹) := by group
      rw [e1]
      exact C.mul_mem (hCn.conj_mem _ h _) ih
  intro t
  have hcl : IsClosed {t : ℤ_[p] | f1 t * (f2 t)⁻¹ ∈ C} := hC.preimage (h1.mul h2.inv)
  exact (PadicInt.denseRange_natCast (p := p)).induction_on (p := fun t => f1 t * (f2 t)⁻¹ ∈ C) t hcl hn
end gen

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
  (ρ : H0 →* MulAut F) {Ph : Type} [Group Ph] [TopologicalSpace Ph] [IsTopologicalGroup Ph]
  [CompactSpace Ph] [T2Space Ph] {g : ℕ} (gen : Fin g × Fin 2 → Ph) (pr : Ph →* F)
  (e : Multiplicative ℤ_[p] →* Ph)

def IsCompatiblePair (q : H0 × MulAut Ph) : Prop :=
  Continuous q.2 ∧ (∀ v, pr (q.2 v) = ρ q.1 (pr v)) ∧
    q.2 (w21_x gen) * (e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (q.1 : padicInertiaSubgroup p))))⁻¹ ∈
      (⁅surfaceRelatorClosure gen, surfaceRelatorClosure gen⁆ : Subgroup Ph).topologicalClosure

variable {p ρ gen pr e}

theorem a_keepR (hpre : SurfaceFreeCoverData p ρ gen pr e) {σ : H0} {α : MulAut Ph}
    (h : ∀ v, pr (α v) = ρ σ (pr v)) (v : Ph) : α v ∈ surfaceRelatorClosure gen ↔ v ∈ surfaceRelatorClosure gen := by
  rw [← hpre.ker, ← hpre.ker, h]
  exact (ρ σ).map_eq_one_iff

theorem a_law (hpre : SurfaceFreeCoverData p ρ gen pr e) {q : H0 × MulAut Ph}
    (hq : IsCompatiblePair p ρ gen pr e q) (t : ℤ_[p]) :
    q.2 (e (Multiplicative.ofAdd t)) *
      (e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (q.1 : padicInertiaSubgroup p) * t)))⁻¹ ∈
      (⁅surfaceRelatorClosure gen, surfaceRelatorClosure gen⁆ : Subgroup Ph).topologicalClosure := by
  refine mul_inv_mem_of_oneParameter_agree_at_one p _ (a_C_normal gen) (Subgroup.isClosed_topologicalClosure _)
    (fun t => q.2 (e (Multiplicative.ofAdd t)))
    (fun t => e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (q.1 : padicInertiaSubgroup p) * t)))
    (hq.1.comp (hpre.ec.comp continuous_ofAdd))
    (hpre.ec.comp (continuous_ofAdd.comp (continuous_const.mul continuous_id)))
    (fun s t => by rw [ofAdd_add, map_mul, map_mul])
    (fun s t => by rw [mul_add, ofAdd_add, map_mul]) ?_ t
  simp only [mul_one]
  rw [hpre.e1]
  exact hq.2.2

theorem isCompatiblePair_one (hpre : SurfaceFreeCoverData p ρ gen pr e) : IsCompatiblePair p ρ gen pr e 1 := by
  refine ⟨continuous_id, fun v => by simp, ?_⟩
  have : inertiaCyclotomicCharVal p ((1 : H0 × MulAut Ph).1 : padicInertiaSubgroup p) = 1 := by simp
  rw [this, hpre.e1]
  simp

theorem isCompatiblePair_mul (hpre : SurfaceFreeCoverData p ρ gen pr e) {q q' : H0 × MulAut Ph}
    (hq : IsCompatiblePair p ρ gen pr e q) (hq' : IsCompatiblePair p ρ gen pr e q') :
    IsCompatiblePair p ρ gen pr e (q * q') := by
  refine ⟨hq.1.comp hq'.1, fun v => ?_, ?_⟩
  · show pr (q.2 (q'.2 v)) = ρ (q.1 * q'.1) (pr v)
    rw [hq.2.1, hq'.2.1, map_mul]
    rfl
  · have hchi : inertiaCyclotomicCharVal p ((q * q').1 : padicInertiaSubgroup p) =
        inertiaCyclotomicCharVal p (q.1 : padicInertiaSubgroup p) * inertiaCyclotomicCharVal p (q'.1 : padicInertiaSubgroup p) := by
      show ((inertiaCyclotomicChar p ((q.1 : padicInertiaSubgroup p) * (q'.1 : padicInertiaSubgroup p)) : ℤ_[p]ˣ) : ℤ_[p]) = _
      rw [map_mul, Units.val_mul]
    rw [hchi]
    show q.2 (q'.2 (w21_x gen)) * _ ∈ _
    have hk := a_keepC gen q.2.toMonoidHom hq.1
      (fun r hr => (a_keepR hpre hq.2.1 r).2 hr) _ hq'.2.2
    have hl := a_law hpre hq (inertiaCyclotomicCharVal p (q'.1 : padicInertiaSubgroup p))
    have := Subgroup.mul_mem _ hk hl
    convert this using 1
    simp only [MulEquiv.coe_toMonoidHom, map_mul, map_inv]
    group

theorem isCompatiblePair_inv (hpre : SurfaceFreeCoverData p ρ gen pr e) {q : H0 × MulAut Ph}
    (hq : IsCompatiblePair p ρ gen pr e q) : IsCompatiblePair p ρ gen pr e q⁻¹ := by
  have hc : Continuous (q.2⁻¹ : MulAut Ph) :=
    Continuous.continuous_symm_of_equiv_compact_to_t2 (f := q.2.toEquiv) hq.1
  have hp : ∀ v, pr ((q.2⁻¹ : MulAut Ph) v) = ρ q.1⁻¹ (pr v) := by
    intro v
    have h1 := hq.2.1 ((q.2⁻¹ : MulAut Ph) v)
    rw [MulAut.apply_inv_self] at h1
    rw [map_inv, h1, MulAut.inv_apply_self]
  refine ⟨hc, hp, ?_⟩
  have hu : inertiaCyclotomicCharVal p (q.1 : padicInertiaSubgroup p) * inertiaCyclotomicCharVal p ((q⁻¹).1 : padicInertiaSubgroup p) = 1 := by
    show ((inertiaCyclotomicChar p (q.1 : padicInertiaSubgroup p) : ℤ_[p]ˣ) : ℤ_[p]) *
      ((inertiaCyclotomicChar p ((q.1 : padicInertiaSubgroup p)⁻¹) : ℤ_[p]ˣ) : ℤ_[p]) = 1
    rw [map_inv, Units.mul_inv]
  have hl := a_law hpre hq (inertiaCyclotomicCharVal p ((q⁻¹).1 : padicInertiaSubgroup p))
  rw [hu, hpre.e1] at hl
  have hk := a_keepC gen (q.2⁻¹ : MulAut Ph).toMonoidHom hc
    (fun r hr => (a_keepR hpre hp r).2 hr) _ hl
  have := Subgroup.inv_mem _ hk
  convert this using 1
  simp only [MulEquiv.coe_toMonoidHom, map_mul, map_inv, MulAut.inv_apply_self, mul_inv_rev, inv_inv]
  rfl

variable (p ρ gen pr e)

def compatiblePairGroup (hpre : SurfaceFreeCoverData p ρ gen pr e) : Subgroup (H0 × MulAut Ph) where
  carrier := {q | IsCompatiblePair p ρ gen pr e q}
  mul_mem' := fun h h' => isCompatiblePair_mul hpre h h'
  one_mem' := isCompatiblePair_one hpre
  inv_mem' := fun h => isCompatiblePair_inv hpre h
end
end
end AbsoluteGrothendieck.InertiaProjectiveLifting.Lift
