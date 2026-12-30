import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GrothendieckTeichmuller.Part01
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
open PadicSections.GrothendieckTeichmullerTheory.K

private theorem sq_eq (n i : ℕ) : sq n i = Hat.of (QuotientGroup.mk (sd n i) : BraidModFullTwist n) := by
  simp [sq, sb, qq, Hat.lift_of]

private theorem sd0 : sd 2 0 = PresentedGroup.of 0 := by simp [sd]
private theorem sd1 : sd 2 1 = PresentedGroup.of 1 := by simp [sd]

private theorem om3 {G : Type} [Group G] (σ : ℕ → G) :
    om σ 3 = σ 0 * σ 0 * (σ 1 * (σ 0 * σ 0) * σ 1) := by simp [om, yy]

private theorem sq_two_braid_relation : sq 2 0 * sq 2 1 * sq 2 0 = sq 2 1 * sq 2 0 * sq 2 1 := by
  have : sd 2 0 * sd 2 1 * sd 2 0 = sd 2 1 * sd 2 0 * sd 2 1 := by
    rw [sd0, sd1, ← mul_inv_eq_one]
    exact PresentedGroup.one_of_mem (rels := artinBraidRelations 2) ⟨0, 1, Or.inl ⟨rfl, rfl⟩⟩
  simp only [sq_eq, ← map_mul, ← QuotientGroup.mk_mul, this]

private theorem rel_tw : sq 2 0 * sq 2 0 * (sq 2 1 * (sq 2 0 * sq 2 0) * sq 2 1) = 1 := by
  simp only [sq_eq, ← map_mul, ← QuotientGroup.mk_mul]
  have : (QuotientGroup.mk (om (sd 2) 3) : BraidModFullTwist 2) = 1 :=
    (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure (Set.mem_singleton _))
  rw [← om3, this, map_one]

private theorem grp {G : Type} [Group G] (R : Subgroup G) {s t : G} (h : s * t * s = t * s * t)
    (k : s * s * (t * (s * s) * t) = 1) (hx : s ^ 2 ∈ R) (hy : t ^ 2 ∈ R) :
    ∀ g, (g = s ∨ g = t ∨ g = s⁻¹ ∨ g = t⁻¹) → g * s ^ 2 * g⁻¹ ∈ R ∧ g * t ^ 2 * g⁻¹ ∈ R := by
  have k' : t * s ^ 2 * t = (s ^ 2)⁻¹ := by
    rw [pow_two]; exact eq_inv_of_mul_eq_one_right k
  have e1 : t⁻¹ * s ^ 2 * t = (t ^ 2)⁻¹ * (s ^ 2)⁻¹ := by rw [← k']; group
  have h' : s * t * s⁻¹ = t⁻¹ * s * t := by
    calc s * t * s⁻¹ = t⁻¹ * (t * s * t) * s⁻¹ := by group
      _ = t⁻¹ * s * t := by rw [← h]; group
  have e2 : s * t ^ 2 * s⁻¹ = (t ^ 2)⁻¹ * (s ^ 2)⁻¹ := by
    rw [← e1]
    calc s * t ^ 2 * s⁻¹ = (s * t * s⁻¹) * (s * t * s⁻¹) := by rw [pow_two]; group
      _ = _ := by rw [h', pow_two]; group
  have m : (t ^ 2)⁻¹ * (s ^ 2)⁻¹ ∈ R := R.mul_mem (R.inv_mem hy) (R.inv_mem hx)
  rintro g (rfl | rfl | rfl | rfl)
  · exact ⟨by convert hx using 1; group, e2 ▸ m⟩
  · refine ⟨?_, by convert hy using 1; group⟩
    convert R.mul_mem (R.mul_mem hy m) (R.inv_mem hy) using 1
    rw [← e1]; group
  · refine ⟨by convert hx using 1; group, ?_⟩
    convert R.mul_mem (R.mul_mem (R.inv_mem hx) m) hx using 1
    rw [← e2]; group
  · exact ⟨by rw [inv_inv]; exact e1 ▸ m, by convert hy using 1; group⟩

private theorem rng_closed : IsClosed (e3.toMonoidHom.range : Set (ProfiniteBraidModFullTwist 2)) :=
  (isCompact_range e3.continuous).isClosed

private theorem rx : sq 2 0 ^ 2 ∈ e3.toMonoidHom.range := ⟨fx, ev_x _ _⟩
private theorem ry : sq 2 1 ^ 2 ∈ e3.toMonoidHom.range := ⟨fy, ev_y _ _⟩

private theorem rng_normal : e3.toMonoidHom.range.Normal := by
  have base : ∀ g, (g = sq 2 0 ∨ g = sq 2 1 ∨ g = (sq 2 0)⁻¹ ∨ g = (sq 2 1)⁻¹) →
      ∀ r ∈ e3.toMonoidHom.range, g * r * g⁻¹ ∈ e3.toMonoidHom.range := by
    rintro g hg _ ⟨w, rfl⟩
    have := grp _ sq_two_braid_relation rel_tw rx ry g hg
    have e := ev_mem _ rng_closed this.1 this.2 w
    rw [ev_conj] at e
    exact e
  have key : ∀ g : ProfiniteBraidModFullTwist 2, g ∈ {g : ProfiniteBraidModFullTwist 2 | ∀ r ∈ e3.toMonoidHom.range,
      g * r * g⁻¹ ∈ e3.toMonoidHom.range} := by
    refine hat_ind ?_ ?_
    · simp only [Set.ofPred_forall]
      refine isClosed_iInter fun r => isClosed_iInter fun _ => ?_
      exact rng_closed.preimage ((continuous_id.mul continuous_const).mul continuous_inv)
    · intro g
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ g
      obtain ⟨g, rfl⟩ := PresentedGroup.mk_surjective _ g
      have e0 : Hat.of (QuotientGroup.mk' _ (PresentedGroup.mk (artinBraidRelations 2) (FreeGroup.of 0))) =
        sq 2 0 := by rw [sq_eq, sd0]; rfl
      have e1 : Hat.of (QuotientGroup.mk' _ (PresentedGroup.mk (artinBraidRelations 2) (FreeGroup.of 1))) =
        sq 2 1 := by rw [sq_eq, sd1]; rfl
      induction g using CompatibilityTheory.FreeGroup.induction_on with
      | C1 => intro r hr; simpa using hr
      | of i =>
        fin_cases i
        · exact base _ (Or.inl e0)
        · exact base _ (Or.inr (Or.inl e1))
      | inv_of i h =>
        simp only [map_inv]
        fin_cases i
        · exact base _ (Or.inr (Or.inr (Or.inl (congrArg _ e0))))
        · exact base _ (Or.inr (Or.inr (Or.inr (congrArg _ e1))))
      | mul a b ha hb =>
        simp only [map_mul]
        intro r hr
        convert ha _ (hb r hr) using 1
        group
  exact ⟨fun r hr g => key g r hr⟩

private theorem sq_mem (i : ℕ) : sq 2 i ^ 2 ∈ AuxiliaryBraidTypeOfRank 2 :=
  Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure ⟨i, rfl⟩)

private theorem pq_two_le_range : AuxiliaryBraidTypeOfRank 2 ≤ e3.toMonoidHom.range := by
  refine Subgroup.topologicalClosure_minimal _ ?_ rng_closed
  have := rng_normal
  refine Subgroup.normalClosure_le_normal ?_
  rintro _ ⟨i, rfl⟩
  match i with
  | 0 => exact rx
  | 1 => exact ry
  | i + 2 =>
    have : sq 2 (i + 2) = 1 := by
      rw [sq_eq, sd, dif_neg (by omega), QuotientGroup.mk_one, map_one]
    simp only [this, one_pow]
    exact Subgroup.one_mem _

private def pA (K : Type) [Group K] : Equiv.Perm (K × K) where
  toFun x := (x.1, x.1⁻¹ * x.2⁻¹)
  invFun x := (x.1, (x.1 * x.2)⁻¹)
  left_inv x := by simp
  right_inv x := by simp

private def pB (K : Type) [Group K] : Equiv.Perm (K × K) where
  toFun x := (x.2⁻¹ * x.1⁻¹, x.2)
  invFun x := ((x.2 * x.1)⁻¹, x.2)
  left_inv x := by simp
  right_inv x := by simp

private theorem pA_apply₂ {K : Type} [Group K] (x : K × K) : pA K x = (x.1, x.1⁻¹ * x.2⁻¹) := rfl
private theorem pB_apply₂ {K : Type} [Group K] (x : K × K) : pB K x = (x.2⁻¹ * x.1⁻¹, x.2) := rfl

private def braidActionOnPairs (K : Type) [Group K] : Br 2 →* Equiv.Perm (K × K) :=
  PresentedGroup.toGroup (f := ![pA K, pB K]) (by
    rintro r ⟨i, j, ⟨h, rfl⟩ | ⟨h, rfl⟩⟩
    · obtain rfl : i = 0 := by omega
      obtain rfl : j = 1 := by omega
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [mul_inv_eq_one]
      ext x <;> simp [pA_apply₂, pB_apply₂]
    · omega)

private theorem braidActionOnPairs_generator_two_zero (K : Type) [Group K] : braidActionOnPairs K (sd 2 0) = pA K := by
  rw [sd0]; exact PresentedGroup.toGroup.of _
private theorem braidActionOnPairs_sd_one (K : Type) [Group K] : braidActionOnPairs K (sd 2 1) = pB K := by
  rw [sd1]; exact PresentedGroup.toGroup.of _

private def braidQuotientActionOnPairs (K : Type) [Group K] : BraidModFullTwist 2 →* Equiv.Perm (K × K) :=
  QuotientGroup.lift _ (braidActionOnPairs K) (Subgroup.normalClosure_le_normal (N := (braidActionOnPairs K).ker) (by
    rintro _ rfl
    show braidActionOnPairs K (om (sd 2) 3) = 1
    simp only [om3, map_mul, braidActionOnPairs_generator_two_zero, braidActionOnPairs_sd_one]
    ext x <;> simp [pA_apply₂, pB_apply₂, mul_assoc]))

private theorem ev_commute_of_braid_image_eq_one (K : Type) [Group K] [Finite K] [TopologicalSpace K] [DiscreteTopology K]
    (w : F2) (hw : e3 w = 1) (p q : K) :
    ev p q w * p = p * ev p q w ∧ ev p q w * q = q * ev p q w := by
  let _ : TopologicalSpace (Equiv.Perm (K × K)) := ⊥
  have : DiscreteTopology (Equiv.Perm (K × K)) := ⟨rfl⟩
  let Ψ : F2 →ₜ* Equiv.Perm (K × K) := (Hat.lift (braidQuotientActionOnPairs K)).comp e3
  have hx : Ψ fx = pA K * pA K := by
    show Hat.lift (braidQuotientActionOnPairs K) (ev _ _ fx) = _
    rw [ev_x, map_pow, sq_eq, Hat.lift_of, pow_two]
    show braidActionOnPairs K (sd 2 0) * braidActionOnPairs K (sd 2 0) = _
    rw [braidActionOnPairs_generator_two_zero]
  have hy : Ψ fy = pB K * pB K := by
    show Hat.lift (braidQuotientActionOnPairs K) (ev _ _ fy) = _
    rw [ev_y, map_pow, sq_eq, Hat.lift_of, pow_two]
    show braidActionOnPairs K (sd 2 1) * braidActionOnPairs K (sd 2 1) = _
    rw [braidActionOnPairs_sd_one]
  let S : Subgroup F2 :=
    { carrier := {w | ∀ p q : K, Ψ w (p, q) =
        ((ev p q w)⁻¹ * p * (ev p q w)⁻¹⁻¹, (ev p q w)⁻¹ * q * (ev p q w)⁻¹⁻¹)}
      one_mem' := fun p q => by simp
      mul_mem' := fun {a b} ha hb p q => by
        rw [map_mul, Equiv.Perm.mul_apply, hb, ha, ev_conj, map_mul]
        ext <;> group
      inv_mem' := fun {a} ha p q => by
        rw [map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_eq, ha, ev_conj, map_inv]
        ext <;> group }
  have c : IsClosed (S : Set F2) := by
    show IsClosed {w | ∀ p q : K, _}
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun p => isClosed_iInter fun q => isClosed_eq ?_ ?_
    · exact (continuous_of_discreteTopology
        (f := fun π : Equiv.Perm (K × K) => π (p, q))).comp Ψ.continuous
    · exact (continuous_of_discreteTopology
        (f := fun g : K => (g⁻¹ * p * g⁻¹⁻¹, g⁻¹ * q * g⁻¹⁻¹))).comp (ev p q).continuous
  have := f2_ind S c (fun p q => by simp [hx, pA_apply₂, mul_assoc])
    (fun p q => by simp [hy, pB_apply₂, mul_assoc]) w p q
  have h1 : Ψ w = 1 := by
    show Hat.lift (braidQuotientActionOnPairs K) (e3 w) = 1
    rw [hw, map_one]
  rw [h1, Equiv.Perm.one_apply, Prod.mk.injEq, inv_inv, mul_assoc, mul_assoc,
    eq_inv_mul_iff_mul_eq, eq_inv_mul_iff_mul_eq] at this
  exact this

theorem fr3Of_holds : Fr3Of := by
  intro hc
  refine ⟨fun w _ => ev_mem _ (Subgroup.isClosed_topologicalClosure _) (sq_mem 0) (sq_mem 1) w,
    Function.Injective.injOn ((injective_iff_map_eq_one e3).2 fun w hw => ?_), fun g hg => ?_⟩
  · have e : ∀ (K : Type) [Group K] [Finite K] [TopologicalSpace K] [DiscreteTopology K]
        (u : F2 →ₜ* K), u w = ev (u fx) (u fy) w := fun K _ _ _ _ u => by
      rw [← ev_map, ev_id]
    have cx : Commute w fx := sep fun K _ _ _ _ u => by
      rw [map_mul, map_mul, e K u]; exact (ev_commute_of_braid_image_eq_one K w hw _ _).1
    have cy : Commute w fy := sep fun K _ _ _ _ u => by
      rw [map_mul, map_mul, e K u]; exact (ev_commute_of_braid_image_eq_one K w hw _ _).2
    obtain ⟨j, hj⟩ := hc.1 w cx
    obtain ⟨k, hk⟩ := hc.1 (ev fy fx w) (by simpa using cy.map (ev fy fx))
    have h1 := congrArg (ev 1 fx) hk
    rw [map_profinitePow, ev_map, ev_x, ev_y, one_profinitePow, ← hj, map_profinitePow, ev_x, hj] at h1
    exact h1.symm
  · obtain ⟨w, hw⟩ := pq_two_le_range hg
    exact ⟨w, trivial, hw⟩

end PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
