import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.ClopenVanishing.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.Moments.Distribution
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.Moments.ConjugationInvariance
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.OperatorExistence.Main

namespace AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspDistributionFormula
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def oneDistributionPerCusp₂ : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x →
    GaloisEigenclassElements p ρ ⊆ Cusp x → OneDistributionPerCusp p H0 F ρ x

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

open scoped Classical in
theorem isLocallyConstant_inv_char_extend_by_zero (V M : Subgroup F) (hM : IsOpen (M : Set F)) (hMV : M ≤ V) (ψ : V →* ℂ_[p]ˣ)
    (hψ : ∀ m : V, (m : F) ∈ M → ψ m = 1) :
    IsLocallyConstant fun z : F =>
      if hz : z ∈ V then (((ψ ⟨z, hz⟩)⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) else 0 := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro z
  have hO : IsOpen ((fun y => z⁻¹ * y) ⁻¹' (M : Set F)) :=
    hM.preimage (continuous_const.mul continuous_id)
  have hz : z ∈ (fun y => z⁻¹ * y) ⁻¹' (M : Set F) := by
    simp only [Set.mem_preimage, inv_mul_cancel, SetLike.mem_coe]
    exact M.one_mem
  filter_upwards [hO.mem_nhds hz] with y hy
  have hy' : z⁻¹ * y ∈ M := hy
  by_cases hzV : z ∈ V
  · have hyV : y ∈ V := by
      have := V.mul_mem hzV (hMV hy')
      rwa [mul_inv_cancel_left] at this
    rw [dif_pos hyV, dif_pos hzV]
    have : (⟨y, hyV⟩ : V) = ⟨z, hzV⟩ * ⟨z⁻¹ * y, hMV hy'⟩ := Subtype.ext (by simp)
    rw [this, map_mul, hψ ⟨z⁻¹ * y, hMV hy'⟩ hy', mul_one]
  · have hyV : y ∉ V := fun hyV => hzV (by
      have := V.mul_mem hyV (V.inv_mem (hMV hy'))
      rwa [mul_inv_rev, inv_inv, mul_inv_cancel_left] at this)
    rw [dif_neg hyV, dif_neg hzV]

open scoped Classical in
def invCharExtendByZero (V M : Subgroup F) (hM : IsOpen (M : Set F)) (hMV : M ≤ V) (ψ : V →* ℂ_[p]ˣ)
    (hψ : ∀ m : V, (m : F) ∈ M → ψ m = 1) : LocallyConstant F ℂ_[p] :=
  ⟨fun z => if hz : z ∈ V then (((ψ ⟨z, hz⟩)⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) else 0,
    isLocallyConstant_inv_char_extend_by_zero p V M hM hMV ψ hψ⟩

open scoped Classical in
theorem invCharExtendByZero_apply (V M : Subgroup F) (hM : IsOpen (M : Set F)) (hMV : M ≤ V) (ψ : V →* ℂ_[p]ˣ)
    (hψ : ∀ m : V, (m : F) ∈ M → ψ m = 1) (z : F) :
    invCharExtendByZero p V M hM hMV ψ hψ z = if hz : z ∈ V then (((ψ ⟨z, hz⟩)⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) else 0 :=
  rfl

theorem invCharExtendByZero_conj (V M : Subgroup F) (hM : IsOpen (M : Set F)) (hMV : M ≤ V) (ψ : V →* ℂ_[p]ˣ)
    (hψ : ∀ m : V, (m : F) ∈ M → ψ m = 1) (v : F) (hv : v ∈ V) (w : F) :
    invCharExtendByZero p V M hM hMV ψ hψ (v⁻¹ * w * v) = invCharExtendByZero p V M hM hMV ψ hψ w := by
  classical
  rw [invCharExtendByZero_apply, invCharExtendByZero_apply]
  by_cases hw : w ∈ V
  · have hw' : v⁻¹ * w * v ∈ V := V.mul_mem (V.mul_mem (V.inv_mem hv) hw) hv
    rw [dif_pos hw', dif_pos hw]
    have : (⟨v⁻¹ * w * v, hw'⟩ : V) = (⟨v, hv⟩ : V)⁻¹ * ⟨w, hw⟩ * ⟨v, hv⟩ := rfl
    rw [this, map_mul, map_mul, map_inv, mul_comm (ψ ⟨v, hv⟩)⁻¹, inv_mul_cancel_right]
  · have hw' : v⁻¹ * w * v ∉ V := fun h => hw (by
      have := V.mul_mem (V.mul_mem hv h) (V.inv_mem hv)
      simpa [mul_assoc] using this)
    rw [dif_neg hw', dif_neg hw]

def invCharSubTrivial (V M : Subgroup F) (hM : IsOpen (M : Set F)) (hMV : M ≤ V)
    (ψ : V →* ℂ_[p]ˣ) (hψ : ∀ m : V, (m : F) ∈ M → ψ m = 1) : LocallyConstant F ℂ_[p] :=
  invCharExtendByZero p V M hM hMV ψ hψ - invCharExtendByZero p V M hM hMV 1 (fun _ _ => rfl)

theorem invCharSubTrivial_conj (V M : Subgroup F) (hM : IsOpen (M : Set F)) (hMV : M ≤ V)
    (ψ : V →* ℂ_[p]ˣ) (hψ : ∀ m : V, (m : F) ∈ M → ψ m = 1) (v : F) (hv : v ∈ V) (w : F) :
    invCharSubTrivial p V M hM hMV ψ hψ (v⁻¹ * w * v) = invCharSubTrivial p V M hM hMV ψ hψ w := by
  simp only [invCharSubTrivial, LocallyConstant.sub_apply, invCharExtendByZero_conj p V M hM hMV _ _ v hv w]

theorem invCharSubTrivial_conj_out (V M : Subgroup F) (hM : IsOpen (M : Set F)) (hMV : M ≤ V)
    (ψ : V →* ℂ_[p]ˣ) (hψ : ∀ m : V, (m : F) ∈ M → ψ m = 1) (r z : F) :
    invCharSubTrivial p V M hM hMV ψ hψ (r⁻¹ * z * r) = invCharSubTrivial p V M hM hMV ψ hψ
      ((Quotient.out (r : F ⧸ V))⁻¹ * z * Quotient.out (r : F ⧸ V)) := by
  obtain ⟨v, hv⟩ := QuotientGroup.mk_out_eq_mul V r
  rw [hv, ← invCharSubTrivial_conj p V M hM hMV ψ hψ v v.2 (r⁻¹ * z * r)]
  congr 1
  group

open scoped Classical in
theorem invCharSubTrivial_one (V M : Subgroup F) (hM : IsOpen (M : Set F)) (hMV : M ≤ V)
    (ψ : V →* ℂ_[p]ˣ) (hψ : ∀ m : V, (m : F) ∈ M → ψ m = 1) :
    invCharSubTrivial p V M hM hMV ψ hψ 1 = 0 := by
  have h1 : (⟨1, V.one_mem⟩ : V) = 1 := rfl
  simp only [invCharSubTrivial, LocallyConstant.sub_apply, invCharExtendByZero_apply, dif_pos V.one_mem, h1, map_one,
    inv_one, Units.val_one, sub_self]

def conjInvContinuousMap (q : F) : C(F, F) :=
  ⟨fun z => q⁻¹ * z * q, (continuous_const.mul continuous_id).mul continuous_const⟩

def inducedInvCharSubTrivial (V M : Subgroup F) [Fintype (F ⧸ V)] (hM : IsOpen (M : Set F)) (hMV : M ≤ V)
    (ψ : V →* ℂ_[p]ˣ) (hψ : ∀ m : V, (m : F) ∈ M → ψ m = 1) : LocallyConstant F ℂ_[p] :=
  ∑ q : F ⧸ V, (invCharSubTrivial p V M hM hMV ψ hψ).comap (conjInvContinuousMap (Quotient.out q))

theorem inducedInvCharSubTrivial_eq_sum (V M : Subgroup F) [Fintype (F ⧸ V)] (hM : IsOpen (M : Set F)) (hMV : M ≤ V)
    (ψ : V →* ℂ_[p]ˣ) (hψ : ∀ m : V, (m : F) ∈ M → ψ m = 1) (z : F) :
    inducedInvCharSubTrivial p V M hM hMV ψ hψ z =
      ∑ q : F ⧸ V, invCharSubTrivial p V M hM hMV ψ hψ ((Quotient.out q)⁻¹ * z * Quotient.out q) := by
  show LocallyConstant.coeFnAddMonoidHom (inducedInvCharSubTrivial p V M hM hMV ψ hψ) z = _
  rw [inducedInvCharSubTrivial, map_sum, Finset.sum_apply]
  rfl

open scoped Classical in
theorem inducedInvCharSubTrivial_apply (V M : Subgroup F) [Fintype (F ⧸ V)] (hM : IsOpen (M : Set F)) (hMV : M ≤ V)
    (ψ : V →* ℂ_[p]ˣ) (hψ : ∀ m : V, (m : F) ∈ M → ψ m = 1) (z : F) :
    inducedInvCharSubTrivial p V M hM hMV ψ hψ z = ∑ᶠ q : F ⧸ V,
      if hv : (Quotient.out q)⁻¹ * z * Quotient.out q ∈ V then
        (((ψ ⟨_, hv⟩)⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) - 1 else 0 := by
  rw [finsum_eq_sum_of_fintype, inducedInvCharSubTrivial_eq_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [invCharSubTrivial, LocallyConstant.sub_apply, invCharExtendByZero_apply]
  by_cases hv : (Quotient.out q)⁻¹ * z * Quotient.out q ∈ V
  · rw [dif_pos hv, dif_pos hv, dif_pos hv, MonoidHom.one_apply, inv_one, Units.val_one]
  · rw [dif_neg hv, dif_neg hv, dif_neg hv, sub_zero]

theorem inducedInvCharSubTrivial_conj (V M : Subgroup F) [Fintype (F ⧸ V)] (hM : IsOpen (M : Set F)) (hMV : M ≤ V)
    (ψ : V →* ℂ_[p]ˣ) (hψ : ∀ m : V, (m : F) ∈ M → ψ m = 1) (s z : F) :
    inducedInvCharSubTrivial p V M hM hMV ψ hψ (s * z * s⁻¹) = inducedInvCharSubTrivial p V M hM hMV ψ hψ z := by
  rw [inducedInvCharSubTrivial_eq_sum, inducedInvCharSubTrivial_eq_sum]
  calc ∑ q : F ⧸ V, invCharSubTrivial p V M hM hMV ψ hψ ((Quotient.out q)⁻¹ * (s * z * s⁻¹) * Quotient.out q)
      = ∑ q : F ⧸ V, invCharSubTrivial p V M hM hMV ψ hψ
          ((Quotient.out (s⁻¹ • q))⁻¹ * z * Quotient.out (s⁻¹ • q)) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        have hq : ((s⁻¹ * Quotient.out q : F) : F ⧸ V) = s⁻¹ • q := by
          rw [← smul_eq_mul, ← MulAction.Quotient.smul_coe, QuotientGroup.out_eq']
        rw [← hq, ← invCharSubTrivial_conj_out]
        congr 1
        group
    _ = ∑ q : F ⧸ V, invCharSubTrivial p V M hM hMV ψ hψ ((Quotient.out q)⁻¹ * z * Quotient.out q) :=
        Equiv.sum_comp (MulAction.toPerm (s⁻¹ : F) : Equiv.Perm (F ⧸ V))
          (fun q => invCharSubTrivial p V M hM hMV ψ hψ ((Quotient.out q)⁻¹ * z * Quotient.out q))

theorem inducedInvCharSubTrivial_one (V M : Subgroup F) [Fintype (F ⧸ V)] (hM : IsOpen (M : Set F)) (hMV : M ≤ V)
    (ψ : V →* ℂ_[p]ˣ) (hψ : ∀ m : V, (m : F) ∈ M → ψ m = 1) :
    inducedInvCharSubTrivial p V M hM hMV ψ hψ 1 = 0 := by
  rw [inducedInvCharSubTrivial_eq_sum]
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [mul_one, inv_mul_cancel, invCharSubTrivial_one]

theorem map_inducedInvCharSubTrivial_eq_index_mul (V M : Subgroup F) [Fintype (F ⧸ V)] (hM : IsOpen (M : Set F)) (hMV : M ≤ V)
    (ψ : V →* ℂ_[p]ˣ) (hψ : ∀ m : V, (m : F) ∈ M → ψ m = 1) (Q : Dist p F)
    (hQ : ∀ g : F, Inv p Q fun x => g * x * g⁻¹) :
    Q (inducedInvCharSubTrivial p V M hM hMV ψ hψ) = (V.index : ℂ_[p]) *
      (Q (invCharExtendByZero p V M hM hMV ψ hψ) - Q (invCharExtendByZero p V M hM hMV 1 (fun _ _ => rfl))) := by
  have h : ∀ q : F ⧸ V, Q ((invCharSubTrivial p V M hM hMV ψ hψ).comap (conjInvContinuousMap (Quotient.out q))) =
      Q (invCharSubTrivial p V M hM hMV ψ hψ) := fun q =>
    hQ (Quotient.out q)⁻¹ _ _ fun w => by rw [inv_inv]; rfl
  rw [inducedInvCharSubTrivial, map_sum]
  simp only [h]
  rw [invCharSubTrivial, map_sub, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Subgroup.index_eq_card,
    Nat.card_eq_fintype_card]
end

theorem oneDistributionPerCusp_of_cuspDistribution (hCuspFormOfCuspidalRep : CuspProperties p) (hKAP : KappaProperty p) (hLNK : MomentEqIndexMulDistribution p) : oneDistributionPerCusp₂ p := by
  classical
  intro H0 F _ _ _ _ _ _ ρ g n α β x hyp hZ j hj e he he1
  obtain ⟨Q, hQ⟩ := AbsoluteGrothendieck.SenOperatorFreeProP.SenMoments.momentDistributionExists_of_senOperator p (AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_main p) H0 F ρ hyp.1 j
  have hInv := AbsoluteGrothendieck.SenOperatorFreeProP.SenMoments.inv_main p (AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_main p) H0 F ρ hyp.1 j Q hQ
  obtain ⟨κ, -, hκ⟩ := hKAP hCuspFormOfCuspidalRep hyp.1.1 F g n α β x hyp.1.2.2.1 hyp.2.1 e he he1 Q
    (fun f hf => AbsoluteGrothendieck.ProcyclicUniformWeights.ClopenVanishing.gc_main p H0 F ρ hyp.1 j Q hj hQ f fun d hd => hf d (hZ hd))
  refine ⟨κ, ?_⟩
  intro V M hV hMo hMn hMV ψ hψ Th hTh h hh
  have : Finite (F ⧸ V) := V.quotient_finite_of_isOpen hV
  let : Fintype (F ⧸ V) := Fintype.ofFinite _
  have e1 := hLNK H0 F ρ hyp.1 j Q hQ V M hV hMo hMn hMV ψ hψ Th hTh
    (invCharExtendByZero p V M hMo hMV ψ hψ) fun z => rfl
  have e0 := hLNK H0 F ρ hyp.1 j Q hQ V M hV hMo hMn hMV 1 (fun _ _ => rfl) Th hTh
    (invCharExtendByZero p V M hMo hMV 1 (fun _ _ => rfl)) fun z => rfl
  have e2 := hκ (inducedInvCharSubTrivial p V M hMo hMV ψ hψ) h (inducedInvCharSubTrivial_conj p V M hMo hMV ψ hψ)
    (fun c a => by rw [hh c a, inducedInvCharSubTrivial_apply])
  rw [inducedInvCharSubTrivial_one, zero_mul, zero_add, map_inducedInvCharSubTrivial_eq_index_mul p V M hMo hMV ψ hψ Q hInv, mul_sub, e1, e0] at e2
  rw [← e2]
  ring

end
end AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspDistributionFormula
