import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.CuspClasses.Independence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightOneForms.AxSenTate

namespace AbsoluteGrothendieck.W82.Md
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_eq_conj_of_mem_cyc {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [T2Space F]
    (e : Multiplicative ℤ_[p] →* F) (he : Continuous e) (t y : F)
    (hy : y ∈ Cyc (t * e (Multiplicative.ofAdd 1) * t⁻¹)) :
    ∃ b : ℤ_[p], y = t * e (Multiplicative.ofAdd b) * t⁻¹ := by
  let f : Multiplicative ℤ_[p] →* F := (MulAut.conj t).toMonoidHom.comp e
  have hf : Continuous f := by
    show Continuous fun b => t * e b * t⁻¹
    exact (continuous_const.mul he).mul continuous_const
  have hc : IsClosed (f.range : Set F) := by
    rw [MonoidHom.coe_range]
    exact (isCompact_range hf).isClosed
  have hle : Cyc (t * e (Multiplicative.ofAdd 1) * t⁻¹) ≤ f.range :=
    Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 ⟨Multiplicative.ofAdd 1, rfl⟩) hc
  obtain ⟨b, hb⟩ := hle hy
  exact ⟨Multiplicative.toAdd b, hb.symm⟩

theorem apply_ofAdd_eq_conj_ofAdd_mul {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [T2Space F]
    (e : Multiplicative ℤ_[p] →* F) (he : Continuous e) (σ : MulAut F) (hσ : Continuous σ) (s : F) (χ : ℤ_[p])
    (h : σ (e (Multiplicative.ofAdd 1)) = s * e (Multiplicative.ofAdd χ) * s⁻¹) (a : ℤ_[p]) :
    σ (e (Multiplicative.ofAdd a)) = s * e (Multiplicative.ofAdd (χ * a)) * s⁻¹ := by
  refine PadicInt.denseRange_intCast.induction_on a (isClosed_eq (hσ.comp (he.comp continuous_ofAdd))
    ((continuous_const.mul (he.comp (continuous_ofAdd.comp (continuous_const.mul continuous_id)))).mul
      continuous_const)) fun m => ?_
  have h1 : Multiplicative.ofAdd ((m : ℤ_[p])) = (Multiplicative.ofAdd (1 : ℤ_[p])) ^ m := by
    rw [← ofAdd_zsmul, zsmul_one]
  have h2 : Multiplicative.ofAdd (χ * m) = (Multiplicative.ofAdd χ) ^ m := by
    rw [← ofAdd_zsmul, zsmul_eq_mul, mul_comm]
  rw [h1, h2, map_zpow, map_zpow, map_zpow, h, conj_zpow]

theorem additive_on_subgroup_map_one₂ {F : Type} [Group F] {V : Subgroup F} {w : F → ℂ_[p]}
    (hw : ∀ v ∈ V, ∀ v' ∈ V, w (v * v') = w v + w v') : w 1 = 0 := by
  have := hw 1 V.one_mem 1 V.one_mem
  rw [mul_one] at this
  exact left_eq_add.mp this

theorem additive_on_subgroup_map_conj {F : Type} [Group F] {V : Subgroup F} {w : F → ℂ_[p]}
    (hw : ∀ v ∈ V, ∀ v' ∈ V, w (v * v') = w v + w v') {a b : F} (ha : a ∈ V) (hb : b ∈ V) :
    w (a * b * a⁻¹) = w b := by
  have h1 := additive_on_subgroup_map_one₂ hw
  have h2 : w a + w a⁻¹ = 0 := by rw [← hw a ha _ (V.inv_mem ha), mul_inv_cancel, h1]
  rw [hw _ (V.mul_mem ha hb) _ (V.inv_mem ha), hw a ha b hb]
  linear_combination h2

theorem additive_on_subgroup_map_pow₂ {F : Type} [Group F] {V : Subgroup F} {w : F → ℂ_[p]}
    (hw : ∀ v ∈ V, ∀ v' ∈ V, w (v * v') = w v + w v') {y : F} (hy : y ∈ V) (n : ℕ) :
    w (y ^ n) = n * w y := by
  induction n with
  | zero => rw [pow_zero, additive_on_subgroup_map_one₂ hw, Nat.cast_zero, zero_mul]
  | succ n ih =>
    rw [pow_succ, hw _ (V.pow_mem hy n) _ hy, ih]
    push_cast
    ring

theorem mem_range_algebraMap_of_open_smul_mem (R : Set ℂ_[p]) (hR : R.Finite) (a : ℂ_[p]) (U : Subgroup (padicAbsGaloisGroup p))
    (hU : IsOpen (U : Set (padicAbsGaloisGroup p))) (h : ∀ σ ∈ U, σ • a ∈ R) :
    ∃ s : Qb p, algebraMap (Qb p) ℂ_[p] s = a := by
  let H := U ⊓ MulAction.stabilizer (padicAbsGaloisGroup p) a
  have hO : IsOpen ((R \ {a})ᶜ) := ((hR.subset Set.sdiff_subset).isClosed).isOpen_compl
  have hP : IsOpen {σ : padicAbsGaloisGroup p | σ • a ∈ (R \ {a})ᶜ} := hO.preimage (continuous_padicAbsGalois_orbit a)
  have hHo : IsOpen (H : Set (padicAbsGaloisGroup p)) := by
    refine Subgroup.isOpen_of_mem_nhds H (g := 1) ?_
    refine Filter.mem_of_superset ((hU.inter hP).mem_nhds ⟨U.one_mem, fun hm => hm.2 (one_smul _ a)⟩) ?_
    rintro σ ⟨h1, h2⟩
    refine Subgroup.mem_inf.2 ⟨h1, ?_⟩
    rw [MulAction.mem_stabilizer_iff]
    by_contra hne
    exact h2 ⟨h σ h1, hne⟩
  exact AbsoluteGrothendieck.CrossedProductTowers.OM.exists_algebraMap_eq_of_fixed_by_open H hHo a fun σ hσ => MulAction.mem_stabilizer_iff.1 (Subgroup.mem_inf.1 hσ).2

end
end AbsoluteGrothendieck.W82.Md
