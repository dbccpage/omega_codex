import Gln.AnabelianGeometry.TeichmullerForms.Prym.Kummer
import Gln.AnabelianGeometry.TeichmullerForms.Prym.Semilinear
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Words.Words

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Motives.Jacobians
open Forms.Prym Forms.Rigidity WithZero
open ProPGrothendieck.FW (Pl Un Pic To Ph)

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def placeEquiv : Place k F ≃ Pl k F where
  toFun v := ⟨v.ring, v.algebraMap_mem, v.ne_top⟩
  invFun V := ⟨V.1, V.2.2, V.2.1⟩

def divisorClass : Divisor k F →+ Pic k F :=
  (QuotientAddGroup.mk' _).comp (Finsupp.domCongr placeEquiv).toAddMonoidHom

theorem divisorClass_surjective : Function.Surjective (divisorClass (k := k) (F := F)) :=
  QuotientAddGroup.mk_surjective.comp (Finsupp.domCongr placeEquiv).surjective

theorem pushForward_divisorClass {σ : k ≃+* k} {s : F ≃+* F} (hs : IsSemilinear σ s) {x y : To k F}
    {D : Divisor k F} (hy : y.1 = divisorClass D) (hx : x.1 = divisorClass (D.mapDomain hs.points)) :
    Ph s.symm.toRingHom y x := by
  refine ⟨D.equivMapDomain placeEquiv, placeEquiv ∘ hs.points ∘ placeEquiv.symm, fun _ => rfl, hy,
    hx.trans (congrArg QuotientAddGroup.mk ?_)⟩
  simp [Finsupp.equivMapDomain_eq_mapDomain, ← Finsupp.mapDomain_comp, Function.comp_def]

variable [IsFunctionField k F]

theorem isEquiv_valuation (v : Place k F) : (placeEquiv v).1.valuation.IsEquiv v.valuation :=
  Valuation.isEquiv_iff_val_le_one.2 ((v.ring.valuation_le_one_iff _).trans v.valuation_le_one_iff.symm)

theorem uniformiser_iff (v : Place k F) (t : F) : Un (placeEquiv v) t ↔ v.valuation t = exp (-1) := by
  have lt (x : ℤᵐ⁰) : x < 1 ↔ x ≤ exp (-1) := by
    rw [← lt_mul_exp_iff_le exp_ne_zero, ← exp_add, neg_add_cancel, exp_zero]
  simp only [Un, (isEquiv_valuation v).lt_one_iff_lt_one, isEquiv_valuation v _ _, lt]
  obtain ⟨u, hu⟩ := v.valuation_surjective (exp (-1))
  exact ⟨fun h => h.1.antisymm (hu ▸ h.2 u hu.le), fun h => ⟨h.le, fun _ ha => h ▸ ha⟩⟩

theorem ord_eq_iff (v : Place k F) {f : F} (hf : f ≠ 0) (n : ℤ) : v.ord f = n ↔
    ∀ t, Un (placeEquiv v) t → (placeEquiv v).1.valuation f = (placeEquiv v).1.valuation t ^ n := by
  simp only [uniformiser_iff, ← map_zpow₀, (isEquiv_valuation v).eq_iff]
  simp only [map_zpow₀]
  rw [← v.valuation_surjective.forall (p := fun x => x = exp (-1) → v.valuation f = x ^ n), forall_eq,
    v.valuation_eq_exp hf, ← exp_zsmul, exp_inj]
  simp

theorem divisorClass_eq_zero_iff {D : Divisor k F} : divisorClass D = 0 ↔ D ∈ principalDivisors k F := by
  have principal : {E : Pl k F →₀ ℤ | ∃ f ≠ 0, ∀ V t, Un V t → V.1.valuation f = V.1.valuation t ^ E V} =
      (principalDivisors k F).comap (Finsupp.domCongr placeEquiv).symm.toAddMonoidHom :=
    Set.ext fun E => exists_congr fun f => and_congr_right fun hf => placeEquiv.surjective.forall.trans
      (Finsupp.ext_iff.trans (forall_congr' fun v => ord_eq_iff v hf _)).symm
  refine (QuotientAddGroup.eq_zero_iff _).trans ?_
  simp only [principal, AddSubgroup.closure_eq, AddSubgroup.mem_comap, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.symm_apply_apply]

end MainClauses.AnabelianReciprocity.ProP.Motives.Jacobians
