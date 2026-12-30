import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.Statement

namespace AbsoluteGrothendieck.W72.Sex
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] {h : ℕ} {V : Subgroup F}
  {ab : F → Fin h → ℤ_[p]}

theorem isHom_apply_mul (hab : ∀ i, IsHom p V fun y => ab y i) {x y : F} (hx : x ∈ V) (hy : y ∈ V) :
    ab (x * y) = ab x + ab y := funext fun i => (hab i).2 x hx y hy

theorem abelianization_coords_map_one (hab : ∀ i, IsHom p V fun y => ab y i) : ab 1 = 0 := by
  have h1 := isHom_apply_mul hab V.one_mem V.one_mem
  rw [mul_one] at h1
  simpa using h1

theorem isHom_apply_inv₂ (hab : ∀ i, IsHom p V fun y => ab y i) {x : F} (hx : x ∈ V) : ab x⁻¹ = -ab x := by
  have h1 := isHom_apply_mul hab hx (V.inv_mem hx)
  rw [mul_inv_cancel, abelianization_coords_map_one hab] at h1
  exact (neg_eq_of_add_eq_zero_right h1.symm).symm

theorem isHom_apply_conj₂ (hab : ∀ i, IsHom p V fun y => ab y i) {v w : F} (hv : v ∈ V) (hw : w ∈ V) :
    ab (v * w * v⁻¹) = ab w := by
  rw [isHom_apply_mul hab (V.mul_mem hv hw) (V.inv_mem hv), isHom_apply_mul hab hv hw, isHom_apply_inv₂ hab hv]
  abel

def modPPowKernelSubgroup (V : Subgroup F) (ab : F → Fin h → ℤ_[p]) (hab : ∀ i, IsHom p V fun y => ab y i) (k : ℕ) :
    Subgroup F where
  carrier := {v | v ∈ V ∧ ∀ i, (p : ℤ_[p]) ^ k ∣ ab v i}
  mul_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨V.mul_mem hx hy, fun i => ?_⟩
    rw [isHom_apply_mul hab hx hy]
    exact dvd_add (hx' i) (hy' i)
  one_mem' := ⟨V.one_mem, fun i => by rw [abelianization_coords_map_one hab]; exact dvd_zero _⟩
  inv_mem' := by
    rintro x ⟨hx, hx'⟩
    refine ⟨V.inv_mem hx, fun i => ?_⟩
    rw [isHom_apply_inv₂ hab hx]
    exact (dvd_neg).mpr (hx' i)

theorem mem_pPowDivisibleSubgroup (hab : ∀ i, IsHom p V fun y => ab y i) (k : ℕ) (v : F) :
    v ∈ modPPowKernelSubgroup V ab hab k ↔ v ∈ V ∧ ∀ i, (p : ℤ_[p]) ^ k ∣ ab v i := Iff.rfl

theorem isOpen_setOf_padicInt_pow_dvd (k : ℕ) : IsOpen {x : ℤ_[p] | (p : ℤ_[p]) ^ k ∣ x} := by
  have hr : ((p : ℝ) ^ (-(k : ℤ))) ≠ 0 := zpow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  convert IsUltrametricDist.isOpen_closedBall (0 : ℤ_[p]) hr using 1
  ext x
  rw [Set.mem_setOf_eq, mem_closedBall_zero_iff, PadicInt.norm_le_pow_iff_mem_span_pow,
    Ideal.mem_span_singleton]

theorem isOpen_pPowDivisibleSubgroup (hab : ∀ i, IsHom p V fun y => ab y i) (k : ℕ) (hV : IsOpen (V : Set F)) :
    IsOpen (modPPowKernelSubgroup V ab hab k : Set F) := by
  have hc : ContinuousOn ab V := continuousOn_pi.mpr fun i => (hab i).1
  have hD : IsOpen {a : Fin h → ℤ_[p] | ∀ i, (p : ℤ_[p]) ^ k ∣ a i} := by
    have : {a : Fin h → ℤ_[p] | ∀ i, (p : ℤ_[p]) ^ k ∣ a i} =
        ⋂ i, (fun a : Fin h → ℤ_[p] => a i) ⁻¹' {x | (p : ℤ_[p]) ^ k ∣ x} := by
      ext a; simp
    rw [this]
    exact isOpen_iInter_of_finite fun i => (isOpen_setOf_padicInt_pow_dvd k).preimage (continuous_apply i)
  exact hc.isOpen_inter_preimage hV hD

theorem mem_pPowDivisibleSubgroup_iff_conj_mem (hab : ∀ i, IsHom p V fun y => ab y i) (k : ℕ) {v : F} (hv : v ∈ V) (w : F) :
    w ∈ modPPowKernelSubgroup V ab hab k ↔ v * w * v⁻¹ ∈ modPPowKernelSubgroup V ab hab k := by
  constructor
  · rintro ⟨hw, hw'⟩
    refine ⟨V.mul_mem (V.mul_mem hv hw) (V.inv_mem hv), fun i => ?_⟩
    rw [isHom_apply_conj₂ hab hv hw]; exact hw' i
  · rintro ⟨hw, hw'⟩
    have hw0 : w ∈ V := by
      have := V.mul_mem (V.mul_mem (V.inv_mem hv) hw) hv
      simpa [mul_assoc] using this
    refine ⟨hw0, fun i => ?_⟩
    have := hw' i
    rwa [isHom_apply_conj₂ hab hv hw0] at this

theorem pPowDivisibleSubgroup_le (hab : ∀ i, IsHom p V fun y => ab y i) (k : ℕ) : modPPowKernelSubgroup V ab hab k ≤ V := fun _ hv => hv.1

theorem normal_pPowDivisibleSubgroup_subgroupOf (hab : ∀ i, IsHom p V fun y => ab y i) (k : ℕ) :
    ((modPPowKernelSubgroup V ab hab k).subgroupOf V).Normal :=
  ⟨fun n hn g => by
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    exact (mem_pPowDivisibleSubgroup_iff_conj_mem hab k g.2 n).mp hn⟩

theorem finite_quotient_pPowDivisibleSubgroup [IsTopologicalGroup F] [CompactSpace F] (hab : ∀ i, IsHom p V fun y => ab y i) (k : ℕ)
    (hV : IsOpen (V : Set F)) : Finite (V ⧸ (modPPowKernelSubgroup V ab hab k).subgroupOf V) := by
  refine Subgroup.quotient_finite_of_isOpen' V _ hV ?_
  rw [Subgroup.coe_subgroupOf]
  exact (isOpen_pPowDivisibleSubgroup hab k hV).preimage continuous_subtype_val

end
end AbsoluteGrothendieck.W72.Sex
