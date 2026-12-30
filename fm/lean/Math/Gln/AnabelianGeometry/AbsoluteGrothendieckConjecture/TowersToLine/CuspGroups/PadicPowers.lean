import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.ProcyclicSubgroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.GaloisRestriction.ArithmeticFormsBasic

namespace AbsoluteGrothendieck.TowerFormsPoints.CU
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints
open Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem continuous_zc_cuspGroups : Continuous (GaussFieldAbelConverse.zc p) := by
  exact (AddMonoidHomClass.isometry_of_norm (GaussFieldAbelConverse.zc p) AbsoluteGrothendieck.GaussFieldAbelConverse.GaloisRestriction.norm_zc₂).continuous

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem cyc_le_of_isOpen_of_mem {V : Subgroup F} (hV : IsOpen (V : Set F)) {y : F} (hy : y ∈ V) : Cyc y ≤ V :=
  Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 hy) (Subgroup.isClosed_of_isOpen V hV)

theorem additiveOn_apply_one₂ {V : Subgroup F} {w : F → ℂ_[p]} (hw : ∀ v ∈ V, ∀ v' ∈ V, w (v * v') = w v + w v') :
    w 1 = 0 := by
  have := hw 1 V.one_mem 1 V.one_mem
  rw [mul_one] at this
  linear_combination -this

theorem additiveOn_apply_inv {V : Subgroup F} {w : F → ℂ_[p]} (hw : ∀ v ∈ V, ∀ v' ∈ V, w (v * v') = w v + w v')
    {v : F} (hv : v ∈ V) : w v⁻¹ = - w v := by
  have := hw v hv v⁻¹ (V.inv_mem hv)
  rw [mul_inv_cancel, additiveOn_apply_one₂ hw] at this
  linear_combination -this

theorem w_npow {V : Subgroup F} {w : F → ℂ_[p]} (hw : ∀ v ∈ V, ∀ v' ∈ V, w (v * v') = w v + w v')
    {v : F} (hv : v ∈ V) (n : ℕ) : w (v ^ n) = (n : ℂ_[p]) * w v := by
  induction n with
  | zero => simp [additiveOn_apply_one₂ hw]
  | succ k ih =>
    rw [pow_succ, hw _ (V.pow_mem hv k) _ hv, ih]
    push_cast; ring

theorem w_zpow {V : Subgroup F} {w : F → ℂ_[p]} (hw : ∀ v ∈ V, ∀ v' ∈ V, w (v * v') = w v + w v')
    {v : F} (hv : v ∈ V) (n : ℤ) : w (v ^ n) = (n : ℂ_[p]) * w v := by
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · rw [zpow_natCast, w_npow hw hv]; push_cast; ring
  · rw [zpow_neg, zpow_natCast, additiveOn_apply_inv hw (V.pow_mem hv k), w_npow hw hv]; push_cast; ring

theorem additiveOn_apply_padicPower {V : Subgroup F} (hV : IsOpen (V : Set F)) {w : F → ℂ_[p]} (hwc : ContinuousOn w V)
    (hw : ∀ v ∈ V, ∀ v' ∈ V, w (v * v') = w v + w v') (E : Multiplicative ℤ_[p] →* F)
    (hE : Continuous E) (h1 : E (Multiplicative.ofAdd 1) ∈ V) (a : ℤ_[p]) :
    w (E (Multiplicative.ofAdd a)) = GaussFieldAbelConverse.zc p a * w (E (Multiplicative.ofAdd 1)) := by
  have hmem : ∀ u, E u ∈ V := fun u => cyc_le_of_isOpen_of_mem hV h1 (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.padicInt_hom_mem_cyc p E hE u)
  have hc1 : Continuous fun a : ℤ_[p] => w (E (Multiplicative.ofAdd a)) :=
    hwc.comp_continuous (hE.comp continuous_ofAdd) (fun a => hmem _)
  have hc2 : Continuous fun a : ℤ_[p] => GaussFieldAbelConverse.zc p a * w (E (Multiplicative.ofAdd 1)) :=
    continuous_zc_cuspGroups.mul continuous_const
  have hd := PadicInt.denseRange_intCast (p := p)
  have key := hd.equalizer hc1 hc2 (funext fun n : ℤ => by
    show w (E (Multiplicative.ofAdd (n : ℤ_[p]))) = GaussFieldAbelConverse.zc p (n : ℤ_[p]) * w (E (Multiplicative.ofAdd 1))
    have : Multiplicative.ofAdd (n : ℤ_[p]) = (Multiplicative.ofAdd (1 : ℤ_[p])) ^ n := by
      rw [← ofAdd_zsmul, zsmul_one]
    rw [this, map_zpow, w_zpow hw h1, map_intCast])
  exact congrFun key a
end

theorem padicPowers_proof : PadicPowers p := by
  intro X y ν
  have hP : ProP p X.F := X.hyp.1.2.2.1
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hν
      obtain ⟨e, hec, he1, hiff⟩ := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.exists_padicInt_hom_range_cyc p hP y
      obtain ⟨u, hu⟩ := (hiff ν).1 hν
      exact ⟨Multiplicative.toAdd u, e, hec, he1, by rw [ofAdd_toAdd]; exact hu⟩
    · rintro ⟨h, E, hEc, hE1, hEh⟩
      have := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.padicInt_hom_mem_cyc p E hEc (Multiplicative.ofAdd h)
      rwa [hE1, hEh] at this
  · rintro ⟨E, -, -, hE0⟩
    rw [← hE0, ofAdd_zero, map_one]
  · intro h V w hPw hV hwc hw e hye hν
    obtain ⟨E, hEc, hE1, hEh⟩ := hPw
    let E' : Multiplicative ℤ_[p] →* X.F := E.comp (powMonoidHom e)
    have hE'c : Continuous E' := hEc.comp (continuous_pow e)
    have h1 : E' (Multiplicative.ofAdd 1) = y ^ e := by
      show E ((Multiplicative.ofAdd 1) ^ e) = y ^ e
      rw [map_pow, hE1]
    have hh : E' (Multiplicative.ofAdd h) = ν ^ e := by
      show E ((Multiplicative.ofAdd h) ^ e) = ν ^ e
      rw [map_pow, hEh]
    have := additiveOn_apply_padicPower hV hwc hw E' hE'c (by rw [h1]; exact hye) h
    rw [h1, hh, w_npow hw hν] at this
    exact this

theorem padicPowers_of_in (p : ℕ) [Fact p.Prime] (_h : In p) : PadicPowers p := padicPowers_proof

end
end AbsoluteGrothendieck.TowerFormsPoints.CU
