import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Families
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.DualCrystallinePeriods.Lemmas
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open PadicHodge ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal
open scoped Matrix
namespace ArtinAllFieldsProofs.DualCrystallineWeights
open ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem hasDeg_iff (s : PadicAbsoluteGaloisGroup₂ p) (n : ℕ) : HasDeg s n ↔ PadicHodge.Deg s 0 n := by simp [ArtinSoluble.L.HasDeg, PadicHodge.Deg]

theorem toQ_cyc (E : PadicCoeffField p) (s : PadicAbsoluteGaloisGroup₂ p) : PeriodModule.UnitValueMap.unitValue (PeriodModule.DiagonalSubsetCharacters.integralCyclotomicCharacter E s) = toQ (ArtinAllFields.EF.EveryFieldAutomorphy.epsL s) :=
  IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (PadicAlgCl p) _

theorem exactResidueDegree_fixingSubgroup (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] : PeriodModule.RDx 𝒦.fixingSubgroup (resDeg 𝒦) := by
  obtain ⟨f, hf⟩ := PeriodModule.ResidueDegreeRestriction.exists_least_residueDegree 𝒦.fixingSubgroup_isOpen
  obtain ⟨F, hF, hdF⟩ := SemistableCompatibility.FrobeniusElementResidueDegree.frob_ex 𝒦.fixingSubgroup_isOpen hf
  have mem : f ∈ {f | 0 < f ∧ ∃ s ∈ 𝒦.fixingSubgroup, HasDeg s f} := ⟨hf.1.1, F, hF, (hasDeg_iff _ _).2 hdF⟩
  obtain ⟨pos, s, hs, hd⟩ := Nat.sInf_mem ⟨f, mem⟩
  have le : resDeg 𝒦 ≤ f := Nat.sInf_le mem
  have rd := PeriodModule.UnitValueMap.residueDegree_of_frobenius hs pos ((hasDeg_iff _ _).1 hd)
  have ge := Nat.le_of_dvd pos (hf.2 _ rd)
  rwa [show resDeg 𝒦 = f from le_antisymm le ge]

section rep
variable {𝒦 : PField p} [FiniteDimensional ℚ_[p] 𝒦] {E : PadicCoeffField p} {n : ℕ} {V : 𝒦.fixingSubgroup → Mat n (OE E)}
  (hV : IsLiftQ fun s => (V s).map (OE E).val)

include hV

theorem v_one : V 1 = 1 := by
  apply Matrix.map_injective (f := (OE E).val) Subtype.val_injective
  dsimp only
  rw [Matrix.map_one _ (map_zero _) (map_one _)]
  refine sub_eq_zero.1 (map_eq_zero_of_idem (hV.res 1) (Or.inr ?_))
  have e := hV.mul 1 1
  simp only [mul_one] at e
  rw [mul_sub, sub_mul, sub_mul, ← e, one_mul, mul_one, mul_one]
  abel

theorem v_mul (a b : 𝒦.fixingSubgroup) : V (a * b) = V a * V b := by
  apply Matrix.map_injective (f := (OE E).val) Subtype.val_injective
  dsimp only
  rw [Matrix.map_mul]
  exact hV.mul a b

theorem v_det (s : 𝒦.fixingSubgroup) : IsUnit ((V s).map (OE E).val).det := by
  rw [← Matrix.isUnit_iff_isUnit_det]
  refine IsUnit.map (OE E).val.toRingHom.mapMatrix ?_
  exact ⟨⟨V s, V s⁻¹, by rw [← v_mul hV, mul_inv_cancel, v_one hV], by rw [← v_mul hV, inv_mul_cancel, v_one hV]⟩, rfl⟩

omit hV in
open Classical in
def du (hV : IsLiftQ fun s => (V s).map (OE E).val) (g : Γ p) : GL (Fin (n + 1)) (OE E) :=
  if h : g ∈ 𝒦.fixingSubgroup then
    ⟨(V ⟨g, h⟩⁻¹)ᵀ, (V ⟨g, h⟩)ᵀ, by rw [← Matrix.transpose_mul, ← v_mul hV, mul_inv_cancel, v_one hV, Matrix.transpose_one],
      by rw [← Matrix.transpose_mul, ← v_mul hV, inv_mul_cancel, v_one hV, Matrix.transpose_one]⟩
  else 1

theorem dualRep_val₃ {g : Γ p} (h : g ∈ 𝒦.fixingSubgroup) : (du hV g).val = (V ⟨g, h⟩⁻¹)ᵀ := by simp [du, h]

theorem rp_dual₂ : PeriodModule.Rp 𝒦.fixingSubgroup fun g => (du hV g).val := by
  have hH := 𝒦.fixingSubgroup_isOpen
  refine ⟨hH, ?_, fun a ha b hb => ?_, fun k => ?_⟩
  · rw [dualRep_val₃ hV (one_mem _), ← Matrix.transpose_one]
    congr 1
    rw [show (⟨1, one_mem _⟩ : 𝒦.fixingSubgroup) = 1 from rfl, inv_one, v_one hV]
  · simp only [dualRep_val₃ hV (mul_mem ha hb), dualRep_val₃ hV ha, dualRep_val₃ hV hb]
    rw [← Matrix.transpose_mul, ← v_mul hV, ← mul_inv_rev]; rfl
  · have hc : Continuous fun s : 𝒦.fixingSubgroup => ((V s⁻¹).map (OE E).val)ᵀ :=
      (hV.cont.comp continuous_inv).matrix_transpose
    obtain ⟨U, hU, h⟩ := eventually_congruent_one_of_continuous hH hc (by simp [v_one hV]) k
    refine ⟨U, hU, fun g hg hgH a b => (p_pow_dvd_integers_iff_norm_le E k _).2 ?_⟩
    refine le_of_eq_of_le ?_ ((h g hg hgH a b).trans (le_of_eq (by rw [npQ])))
    rw [dualRep_val₃ hV hgH]
    congr 1
    simp [Matrix.sub_apply, Matrix.one_apply, apply_ite (Subtype.val : OE E → Qp p)]

theorem dualRep_toLocal_val_eq_inv_transpose {g : Γ p} (h : g ∈ 𝒦.fixingSubgroup) :
    (PadicHodge.toL (du hV) g).val = ((ArtinAllFieldsProofs.CrystallinePath.toL (fun s => (V s).map (OE E).val) g)⁻¹).valᵀ := by
  change (du hV g).val.map (OE E).val = _
  rw [dualRep_val₃ hV h, Matrix.transpose_map]
  congr 1
  rw [Matrix.coe_units_inv, ArtinAllFieldsProofs.CrystallinePath.toL, dif_pos h, dif_pos (v_det hV _)]
  change _ = ((V ⟨g, h⟩).map (OE E).val)⁻¹
  refine (Matrix.inv_eq_right_inv ?_).symm
  rw [← Matrix.map_mul, ← v_mul hV, mul_inv_cancel, v_one hV, Matrix.map_one _ (map_zero _) (map_one _)]

end rep

section chr
variable {𝒦 : PField p} [FiniteDimensional ℚ_[p] 𝒦] {E : PadicCoeffField p}

open Classical in
def chi (δ : 𝒦.fixingSubgroup →* OE E) (g : Γ p) : (OE E)ˣ :=
  if h : g ∈ 𝒦.fixingSubgroup then (δ.toHomUnits ⟨g, h⟩)⁻¹ else 1

theorem chi_inv (δ : 𝒦.fixingSubgroup →* OE E) {g : Γ p} (h : g ∈ 𝒦.fixingSubgroup) :
    (((chi δ g)⁻¹ : (OE E)ˣ) : OE E) = δ ⟨g, h⟩ := by
  simp [chi, h]

theorem uval_chi_eq_inv (δ : 𝒦.fixingSubgroup →* OE E) {g : Γ p} (h : g ∈ 𝒦.fixingSubgroup) :
    PeriodModule.UnitValueMap.unitValue (chi δ g) = ((δ ⟨g, h⟩ : OE E) : Qp p)⁻¹ := by
  rw [← chi_inv δ h]
  simp only [PeriodModule.UnitValueMap.unitValue, PeriodModule.CharacterGroupOperations.coe_inv, inv_inv]

theorem crys_chi (C : Const p) (i : Fin C.N) {c : Qp p} {δ : 𝒦.fixingSubgroup →* OE E}
    (hδ : IsEpsUnrQ C (OE E).val.toRingHom i c δ) :
    Classicality.IsCrystallineCharacter 𝒦.fixingSubgroup (resDeg 𝒦) (chi δ) ((p : Qp p) ^ (-((resDeg 𝒦 : ℤ) * C.h i)) * c)⁻¹ fun _ => C.h i := by
  have hH : IsOpen (𝒦.fixingSubgroup : Set (Γ p)) := 𝒦.fixingSubgroup_isOpen
  set f := resDeg 𝒦
  have cc := PeriodModule.CrystallineDataRestriction.crystallineChar_cyclotomic (PhiModuleTheory.T.deRhamBasis_laws p) (PeriodModule.cycFAll p) E f hH
  have rpx : PeriodModule.Rp 𝒦.fixingSubgroup fun g => Matrix.diagonal fun _ : Fin 1 => ((chi δ g : (OE E)ˣ) : OE E) := by
    refine PeriodModule.UnitValueMap.isContinuousRep_of_norm_sub_one_le hH ?_ (fun a ha b hb => ?_) fun k => ?_
    · rw [uval_chi_eq_inv δ (one_mem 𝒦.fixingSubgroup), show (⟨1, (one_mem 𝒦.fixingSubgroup)⟩ : 𝒦.fixingSubgroup) = 1 from rfl, map_one, OneMemClass.coe_one, inv_one]
    · rw [uval_chi_eq_inv δ (mul_mem ha hb), uval_chi_eq_inv δ ha, uval_chi_eq_inv δ hb, ← mul_inv, ← Subalgebra.coe_mul, ← map_mul]
      rfl
    · have hc : Continuous fun s : 𝒦.fixingSubgroup => Matrix.diagonal fun _ : Fin 1 => ((δ s⁻¹ : OE E) : Qp p) :=
        (continuous_pi fun _ => (hδ.1.comp continuous_inv : Continuous fun s => ((δ s⁻¹ : OE E) : Qp p))).matrix_diagonal
      obtain ⟨U, hU, h⟩ := eventually_congruent_one_of_continuous hH hc (by simp) k
      refine ⟨U, hU, fun g hg gH => ?_⟩
      refine le_of_eq_of_le ?_ (h g hg gH 0 0)
      rw [uval_chi_eq_inv δ gH]
      have e : ((δ ⟨g, gH⟩⁻¹ : OE E) : Qp p) = ((δ ⟨g, gH⟩ : OE E) : Qp p)⁻¹ :=
        eq_inv_of_mul_eq_one_left (by rw [← Subalgebra.coe_mul, ← map_mul, inv_mul_cancel, map_one, OneMemClass.coe_one])
      simp [e]
  have cz := PeriodModule.UnramifiedCharacterCrystalline.crys_zpow cc (C.h i)
  set u := chi δ * PeriodModule.DiagonalSubsetCharacters.integralCyclotomicCharacter E ^ C.h i with hu
  have uv : ∀ g (hg : g ∈ 𝒦.fixingSubgroup), PeriodModule.UnitValueMap.unitValue (u g) =
      ((δ ⟨g, hg⟩ : OE E) : Qp p)⁻¹ * toQ (ArtinAllFields.EF.EveryFieldAutomorphy.epsL g) ^ C.h i := fun g hg => by
    rw [hu, Pi.mul_apply, PeriodModule.UnitValueMap.unitValue_mul, Pi.pow_apply, PeriodModule.UnitValueMap.unitValue_zpow, uval_chi_eq_inv δ hg, toQ_cyc]
  have ne : ∀ g, toQ (ArtinAllFields.EF.EveryFieldAutomorphy.epsL g) ^ C.h i ≠ 0 := fun g => zpow_ne_zero _ (by
    rw [← toQ_cyc E g]; exact PeriodModule.CharacterGroupOperations.coe_ne _)
  have hur : PeriodModule.IsUnramifiedCharWithValue₂ 𝒦.fixingSubgroup f u c⁻¹ := by
    refine ⟨PeriodModule.UnitValueMap.isContinuousRep_char_mul hH rpx cz.1, fun g hg hd => Units.ext (Subtype.ext ?_), fun g hg hd => ?_⟩
    · change PeriodModule.UnitValueMap.unitValue (u g) = 1
      rw [uv g hg, show ((δ ⟨g, hg⟩ : OE E) : Qp p) = _ from hδ.2.1 ⟨g, hg⟩ ((hasDeg_iff _ _).2 hd),
        inv_mul_cancel₀ (ne g)]
    · change PeriodModule.UnitValueMap.unitValue (u g) = c⁻¹
      rw [uv g hg, show ((δ ⟨g, hg⟩ : OE E) : Qp p) = _ from hδ.2.2 ⟨g, hg⟩ ((hasDeg_iff _ _).2 hd),
        mul_inv, mul_right_comm, inv_mul_cancel₀ (ne g), one_mul]
  have h := PeriodModule.UnramifiedCharacterCrystalline.crys_mul (PeriodModule.UnramifiedCharacterCrystalline.crys_unr (exactResidueDegree_fixingSubgroup 𝒦) hur) (PeriodModule.UnramifiedCharacterCrystalline.crys_zpow cc (-C.h i))
  have e1 : u * PeriodModule.DiagonalSubsetCharacters.integralCyclotomicCharacter E ^ (-C.h i) = chi δ := by
    rw [hu, zpow_neg, mul_inv_cancel_right]
  have e2 : c⁻¹ * (((p : Qp p) ^ f)⁻¹) ^ (-C.h i) = ((p : Qp p) ^ (-((f : ℤ) * C.h i)) * c)⁻¹ := by
    rw [mul_inv, mul_comm, inv_zpow, zpow_neg, zpow_neg, inv_inv, inv_inv, ← zpow_natCast, ← zpow_mul]
  have e3 : ((0 : Γ p → ℤ) + (-C.h i) • fun _ => (-1 : ℤ)) = fun _ => C.h i := funext fun _ => by simp
  rw [e1, e2, e3] at h
  exact h

end chr
end ArtinAllFieldsProofs.DualCrystallineWeights
