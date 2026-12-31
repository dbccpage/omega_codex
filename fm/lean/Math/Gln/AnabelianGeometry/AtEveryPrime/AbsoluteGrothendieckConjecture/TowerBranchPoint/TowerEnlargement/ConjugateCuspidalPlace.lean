import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.TowerEnlargement.ConjugateCuspidalPlace
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.Defs


namespace AbsoluteGrothendieck.W82.En
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.CrossedProductTowers.E3 AbsoluteGrothendieck.TowerFormsPoints
  AbsoluteGrothendieck.TowerFormsPoints.KY Filter Topology
set_option autoImplicit false

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem exists_isConjugateTower_tower₂_atEveryPrime (h : InAtEveryPrime p) (T : PreAtEveryPrime A) (hT : T.Tower) (g : X.F) :
    ∃ (T' : PreAtEveryPrime A) (φ : T.KK ≃+* T'.KK), IsConjugateTower₂AtEveryPrime T T' g φ ∧ T'.Tower := by
  obtain ⟨T', φ, a1, a2, a3, a4, a5, a6, -⟩ := h.h.conj X A T (SemidirectProduct.inl g)
  refine ⟨T', φ, ⟨a1, a2, a3, a4, fun V V' w w' hV hw => a5 V V' w w' hV fun v v' e => ?_⟩, a6 hT⟩
  have e1 : v' = g * v * g⁻¹ := SemidirectProduct.inl_injective (by rw [e, map_mul, map_mul, map_inv])
  rw [e1, (hw v).2]
  refine ⟨(hw v).1, ?_⟩
  have e2 : chi p (1 : padicAbsGaloisGroup p) = 1 := by simp [chi]
  change _ = chi p (1 : padicAbsGaloisGroup p) * (1 : padicAbsGaloisGroup p) • w v
  rw [e2, one_mul]
  exact (one_smul (padicAbsGaloisGroup p) (w v)).symm

def conjComapSubgroupAtEveryPrime (f : X.F) (W : Subgroup X.F) : Subgroup X.F := W.comap (MulAut.conj f).toMonoidHom

theorem mem_conjugateSubgroup_iff_atEveryPrime (f : X.F) (W : Subgroup X.F) (v : X.F) : v ∈ conjComapSubgroupAtEveryPrime f W ↔ f * v * f⁻¹ ∈ W := by
  rfl

theorem isOpen_conjugateSubgroup_atEveryPrime (f : X.F) {W : Subgroup X.F} (hW : IsOpen (W : Set X.F)) : IsOpen (conjComapSubgroupAtEveryPrime f W : Set X.F) := by
  have : (conjComapSubgroupAtEveryPrime f W : Set X.F) = (fun v => f * v * f⁻¹) ⁻¹' (W : Set X.F) := by
    ext v; exact mem_conjugateSubgroup_iff_atEveryPrime f W v
  rw [this]; exact hW.preimage (by fun_prop : Continuous fun v : X.F => f * v * f⁻¹)

theorem lead_conjugateTower_atEveryPrime {T T' : PreAtEveryPrime A} {f : X.F} {φ : T.KK ≃+* T'.KK} (hc : IsConjugateTower₂AtEveryPrime T T' f φ)
    {O : Place (Qb p) T.KK} {O' : Place (Qb p) T'.KK}
    (hO : ∀ a b, O'.1.valuation (φ a) < O'.1.valuation (φ b) ↔ O.1.valuation a < O.1.valuation b)
    {W : Subgroup X.F} (hW : IsOpen (W : Set X.F)) {y : X.F} (hy : f * y * f⁻¹ = y)
    (hl : LeadAtEveryPrime T.toPre0AtEveryPrime O (conjComapSubgroupAtEveryPrime f W) y) : LeadAtEveryPrime T'.toPre0AtEveryPrime O' W y := by
  intro w1 a1 w2 a2 γ1 γ2 a3 a4 a5 a6
  have t := fun u : X.F → ℂ_[p] => hc.2.2.2.2 (conjComapSubgroupAtEveryPrime f W) W (fun v => u (f * v * f⁻¹)) u (isOpen_conjugateSubgroup_atEveryPrime f hW)
    fun v => ⟨(mem_conjugateSubgroup_iff_atEveryPrime f W v).symm, rfl⟩
  have b1 := (t w1).2.2 (φ.symm γ1)
  have b2 := (t w2).2.2 (φ.symm γ2)
  rw [RingEquiv.apply_symm_apply] at b1 b2
  have k := hl _ ((t w1).2.1.mp a1) _ ((t w2).2.1.mp a2) _ _ (b1.mp a3) (b2.mp a4)
    (by simp only [hy]; exact a5) (by simp only [hy]; exact a6)
  have k2 := (hO (φ.symm γ1) (φ.symm γ2)).mpr k
  rwa [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply] at k2

theorem isCuspidalPlaceAtAllLevels_conjugateTower_atEveryPrime {T T' : PreAtEveryPrime A} {f : X.F} {φ : T.KK ≃+* T'.KK} (hc : IsConjugateTower₂AtEveryPrime T T' f φ)
    {O : Place (Qb p) T.KK} {O' : Place (Qb p) T'.KK}
    (hO : ∀ a b, O'.1.valuation (φ a) < O'.1.valuation (φ b) ↔ O.1.valuation a < O.1.valuation b)
    {I : Subgroup X.F} (hI : ∀ a ∈ I, ∀ b ∈ I, a * b = b * a) (hf : f ∈ I)
    (hcp : IsCuspidalPlaceAtAllLevelsAtEveryPrime T.toPre0AtEveryPrime O I) : IsCuspidalPlaceAtAllLevelsAtEveryPrime T'.toPre0AtEveryPrime O' I := by
  intro W hW y hy
  have e : f * y * f⁻¹ = y := by rw [hI f hf y hy.1, mul_inv_cancel_right]
  refine lead_conjugateTower_atEveryPrime hc hO hW e (hcp _ (isOpen_conjugateSubgroup_atEveryPrime f hW) y ⟨hy.1, ?_⟩)
  show y ∈ conjComapSubgroupAtEveryPrime f W
  rw [mem_conjugateSubgroup_iff_atEveryPrime, e]; exact hy.2

end

end AbsoluteGrothendieck.W82.En
