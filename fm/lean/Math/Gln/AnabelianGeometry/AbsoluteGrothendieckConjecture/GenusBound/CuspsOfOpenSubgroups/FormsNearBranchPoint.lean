import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.CuspsOfOpenSubgroups.RatioStabiliserSubgroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.BranchResidues.WeightOneCuspForm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.BranchResidues.BranchPlaceValue

namespace AbsoluteGrothendieck.W83.CuspsOfOpenSubgroups₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY AbsoluteGrothendieck.TowerFormsPoints.S8
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

theorem valuation_algebraMap_const_eq_one₆ {K : Type} [Field K] [Algebra (Qb p) K] (O : ValuationSubring K)
    (hO : ∀ c : Qb p, algebraMap (Qb p) K c ∈ O) {c : Qb p} (hc : c ≠ 0) :
    O.valuation (algebraMap (Qb p) K c) = 1 := by
  refine le_antisymm ((O.valuation_le_one_iff _).mpr (hO c)) ?_
  have h2 := (O.valuation_le_one_iff _).mpr (hO c⁻¹)
  rw [map_inv₀, map_inv₀] at h2
  exact (inv_le_one₀ ((Valuation.pos_iff _).mpr ((map_ne_zero _).mpr hc))).mp h2

theorem valuation_eq_one_of_sub_const_lt_one₂ {K : Type} [Field K] [Algebra (Qb p) K] (O : ValuationSubring K)
    (hO : ∀ c : Qb p, algebraMap (Qb p) K c ∈ O) {a : K} {c : Qb p} (hc : c ≠ 0)
    (h : O.valuation (a - algebraMap (Qb p) K c) < 1) : O.valuation a = 1 := by
  have h1 := valuation_algebraMap_const_eq_one₆ O hO hc
  rw [← sub_add_cancel a (algebraMap (Qb p) K c), Valuation.map_add_eq_of_lt_right _ (h1.symm ▸ h), h1]

theorem exists_parameter_and_derivative_at_place (h : TowerFormsPoints.In p) (T : Pre A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
    {O : Place (Qb p) T.KK} {ν : X.F} (hν : T.Gen V O ν) :
    ∃ τ D : T.KK, ∀ w ∈ WeightOneHomomorphisms A V, ∀ g, T.IsFormOfHomomorphism V w g → ∃ c : Qb p, (c = 0 ↔ w ν = 0) ∧
      O.1.valuation (g / D * τ - algebraMap (Qb p) T.KK c) < 1 := by
  have hG := h.gal X A T.toPre0 V hV
  haveI := hG.1
  obtain ⟨τ, hτ⟩ := (hG.2.2.2.2.2.1 O).1
  obtain ⟨Dx, -, hDx⟩ := (h.om X A T V hV).2
  refine ⟨τ, Dx τ, fun w hw g hg => ?_⟩
  have gm := characterDifferential_mem h.gal h.om T hV hw hg
  have hτ0 : (⟨τ, hτ.1⟩ : T.M V) ≠ 0 := fun h0 => hτ.2.1 (congrArg Subtype.val h0)
  obtain ⟨n, r, hn, hr, hv⟩ := exists_value_at_branch_place h T hV (g := ⟨g, gm⟩) hν hw hg hτ0 hτ.2.2.1 Dx hDx
  refine ⟨r / n, ?_, hv⟩
  rw [← hr, div_eq_zero_iff, map_eq_zero_iff _ (algebraMap (Qb p) ℂ_[p]).injective]
  have : (n : Qb p) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp [this]

theorem form_ne_zero_of_generator_ne_zero (h : TowerFormsPoints.In p) (T : Pre A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
    {O : Place (Qb p) T.KK} {ν : X.F} (hν : T.Gen V O ν) {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHomomorphisms A V)
    {g : T.KK} (hg : T.IsFormOfHomomorphism V w g) (hw0 : w ν ≠ 0) : g ≠ 0 := by
  obtain ⟨τ, D, hD⟩ := exists_parameter_and_derivative_at_place h T hV hν
  obtain ⟨c, hc, hv⟩ := hD w hw g hg
  intro h0
  rw [h0, zero_div, zero_mul, zero_sub, Valuation.map_neg,
    valuation_algebraMap_const_eq_one₆ O.1 O.2.1 (fun h1 => hw0 (hc.1 h1))] at hv
  exact lt_irrefl _ hv

theorem valuation_div_lt_one_of_generator_eq_zero (h : TowerFormsPoints.In p) (T : Pre A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
    {O : Place (Qb p) T.KK} {ν : X.F} (hν : T.Gen V O ν) {w w' : X.F → ℂ_[p]} (hw : w ∈ WeightOneHomomorphisms A V)
    (hw' : w' ∈ WeightOneHomomorphisms A V) {g g' : T.KK} (hg : T.IsFormOfHomomorphism V w g) (hg' : T.IsFormOfHomomorphism V w' g') (hw0 : w ν ≠ 0)
    (hw1 : w' ν = 0) : g ≠ 0 ∧ O.1.valuation (g' / g) < 1 := by
  obtain ⟨τ, D, hD⟩ := exists_parameter_and_derivative_at_place h T hV hν
  obtain ⟨c, hc, hv⟩ := hD w hw g hg
  obtain ⟨c', hc', hv'⟩ := hD w' hw' g' hg'
  rw [hc'.2 hw1, map_zero, sub_zero] at hv'
  have h1 := valuation_eq_one_of_sub_const_lt_one₂ O.1 O.2.1 (fun h1 => hw0 (hc.1 h1)) hv
  have hP : g / D * τ ≠ 0 := fun h0 => by rw [h0, map_zero] at h1; exact zero_ne_one h1
  have hg0 : g ≠ 0 := fun h0 => hP (by rw [h0]; simp)
  have hD0 : D ≠ 0 := fun h0 => hP (by rw [h0]; simp)
  have hτ0 : τ ≠ 0 := fun h0 => hP (by rw [h0]; simp)
  refine ⟨hg0, ?_⟩
  have he : g' / g = (g' / D * τ) / (g / D * τ) := by field_simp
  rw [he, Valuation.map_div, h1, div_one]
  exact hv'

theorem generator_eq_zero_iff_of_cyc_eq (T : Pre A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) {O : Place (Qb p) T.KK}
    {c : Fin X.n} {t ti v s y ν : X.F} (hO : ∀ d, T.MapsPlaceTo₃ d O O ↔ d ∈ Cyc (t * X.x c * t⁻¹))
    (hν : T.Gen V O ν) (hv : v ∈ V) (hs : s ∈ Cyc (X.x c)) (ht : t = v * ti * s)
    (hy : Cyc y = Cyc (ti * X.x c * ti⁻¹) ⊓ V) {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHomomorphisms A V) :
    (w ν = 0 ↔ w y = 0) := by
  have hyV : y ∈ V := by
    have h0 := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_self y; rw [hy] at h0; exact (Subgroup.mem_inf.1 h0).2
  have hmem : ∀ d, d ∈ Cyc ν ↔ d ∈ Cyc (v * y * v⁻¹) := by
    intro d
    rw [hν.1 d, hO d, AbsoluteGrothendieck.CrossedProductTowers.CP.mem_cyc_conj_iff_conj_mem_cyc v y d, hy, Subgroup.mem_inf]
    have htx : t * X.x c * t⁻¹ = v * (ti * X.x c * ti⁻¹) * v⁻¹ := by
      rw [ht]
      have hc := commute_of_mem_cyc₃ hs
      calc v * ti * s * X.x c * (v * ti * s)⁻¹ = v * ti * (s * X.x c) * s⁻¹ * ti⁻¹ * v⁻¹ := by group
        _ = v * (ti * X.x c * ti⁻¹) * v⁻¹ := by rw [hc]; group
    rw [htx, AbsoluteGrothendieck.CrossedProductTowers.CP.mem_cyc_conj_iff_conj_mem_cyc v _ d]
    constructor
    · rintro ⟨hd, h1⟩; exact ⟨h1, V.mul_mem (V.mul_mem (V.inv_mem hv) hd) hv⟩
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h1⟩
      have hd : d = v * (v⁻¹ * d * v) * v⁻¹ := by group
      rw [hd]; exact V.mul_mem (V.mul_mem hv h2) (V.inv_mem hv)
  have hzV : v * y * v⁻¹ ∈ V := V.mul_mem (V.mul_mem hv hyV) (V.inv_mem hv)
  have hνV : ν ∈ V := ((hν.1 ν).1 (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_self ν)).1
  have hP := padicPowers_holds₃ p
  obtain ⟨k1, hk1⟩ := (hP X (v * y * v⁻¹) ν).1.1 ((hmem ν).1 (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_self ν))
  have e1 := (hP X (v * y * v⁻¹) ν).2.2 k1 V w hk1 hV hw.1 hw.2.1 1 (by rw [pow_one]; exact hzV) hνV
  obtain ⟨k2, hk2⟩ := (hP X ν (v * y * v⁻¹)).1.1 ((hmem _).2 (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_self _))
  have e2 := (hP X ν (v * y * v⁻¹)).2.2 k2 V w hk2 hV hw.1 hw.2.1 1 (by rw [pow_one]; exact hνV) hzV
  rw [pow_one, Nat.cast_one, one_mul] at e1 e2
  rw [weightOne_apply_conj hw hv hyV] at e1 e2
  constructor
  · intro h0; rw [e2, h0, mul_zero]
  · intro h0; rw [e1, h0, mul_zero]

end
end AbsoluteGrothendieck.W83.CuspsOfOpenSubgroups₂
