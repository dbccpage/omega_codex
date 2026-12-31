import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroupLocalTheorem.GenusComparison.GenusLowerBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.QuotientComparison.PlaceRestriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.QuotientComparison.RiemannHurwitz

namespace AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.GenusComparison
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll Up QuotientKernel IsOpenNormalInExtension Quo InAll IsCompatiblePrimitiveRootSystem₃ Lin IsGaloisTowerRamifiedAtCusps IsSemilinearTowerAction₂ IsArithmeticSemilinearAction IsQuotW IsQuotE)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.QuotientComparison AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.Tr
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (Fix MapsPlaceTo)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem quotient_comparison_of_genus_bound (hFa : FaithfulActionStatement p) (hSur : Sur_Cut p) (hUpC : ProfiniteSurfaceGroupLocal.Up_Cut) (hOrb : ProfiniteSurfaceGroupLocal.Orb_Cut)
    (hGal : ProfiniteSurfaceGroupLocal.Gal_Cut) (hR : ProPCurveIsomorphisms.RiemannHurwitzWithPoints) (hGi : DeterminantFactorization.SurfaceSubgroupFirstProperty p) (hGG : ClosedSurfaceTowers.QuotientBoundByGenus p) : Cmp_Cut p := by
  intro hp F _ _ _ _ _ _ g α β U F1 _ _ _ _ _ _ q KK _ _ ac af hg hPA hU hUn hUp hLin hac hGT
  classical
  obtain ⟨hToRemainingCoordinates, hfa, ⟨M1, _, _, _, _, _, j1, hF1, hg1⟩, ⟨O1, hP1⟩⟩ := hGT
  have hinj : ∀ f : F1, af f = 1 → f = 1 := fun f h => Subgroup.mem_bot.1 ((hfa f).1 h)
  have hN : ∀ f : F, ac f = 1 ↔ f ∈ QuotientKernel q := fun f => by
    constructor
    · intro hf
      have hs : f ∈ U := hFa F g α β U F1 q hg hPA hU hUn hUp f fun u u' hu => by
        have e : af (q u') = af (q u) := by
          rw [← hac, ← hac, hu, map_mul, map_mul, map_inv, hf, inv_one, one_mul, mul_one]
        have e2 : af (q u' * (q u)⁻¹) = 1 := by rw [map_mul, e, map_inv, mul_inv_cancel]
        exact mul_inv_eq_one.1 (hinj _ e2)
      exact (coe_mem_quotientKernel_iff ⟨f, hs⟩).2 (hinj _ (by rw [← hac]; exact hf))
    · rintro ⟨v, hv, rfl⟩
      show ac (v : F) = 1
      rw [hac, MonoidHom.mem_ker.1 hv, map_one]
  have HF : FixedFieldActionHypotheses (Qb p) U q ac af j1 := ⟨hLin.1, hac, hUp.2.1, hN, hUn, hF1, hToRemainingCoordinates.2⟩
  obtain ⟨hfr, hfd⟩ := cm_M0_finrank HF hU
  haveI := hfd
  obtain ⟨i1, i2, i3⟩ := cm_qr (cm_M0 HF)
  have hFix := cm_fix HF
  obtain ⟨-, o02, o03⟩ := hOrb (Qb p) (cm_M0 HF) F KK ac (cm_j HF) hLin hFix
  obtain ⟨o11, o12, o13⟩ := hOrb (Qb p) M1 F1 KK af j1 hToRemainingCoordinates hF1
  let r0 := cm_res (cm_j HF) o02
  let r1 := cm_res j1 o12
  have hr0 : ∀ P, (r0 P).1 = P.1.comap (cm_j HF : cm_M0 HF →+* KK) := cm_res_spec _ o02
  have hr1 : ∀ P, (r1 P).1 = P.1.comap (j1 : M1 →+* KK) := cm_res_spec _ o12
  have hr01 : ∀ P, (r1 P).1.comap (algebraMap (cm_M0 HF) M1) = (r0 P).1 := fun P => by
    rw [hr0, hr1]; ext m; exact Iff.rfl
  have hr0eq : ∀ P P', r0 P = r0 P' ↔ ∃ f, MapsPlaceTo ac f P P' := fun P P' => by
    constructor
    · intro h; exact (o03 P P').1 (by rw [← hr0, ← hr0, h])
    · intro h; exact Subtype.ext (by rw [hr0, hr0]; exact (o03 P P').2 h)
  have hr1eq : ∀ P P', r1 P = r1 P' ↔ ∃ f, MapsPlaceTo af f P P' := fun P P' => by
    constructor
    · intro h; exact (o13 P P').1 (by rw [← hr1, ← hr1, h])
    · intro h; exact Subtype.ext (by rw [hr1, hr1]; exact (o13 P P').2 h)
  have hram : ∀ (P : Place (Qb p) KK) (u : U), MapsPlaceTo ac (u : F) P P → (u : F) ∈ QuotientKernel q := fun P u hu => by
    rcases hP1.2 P with ⟨c, -⟩ | h
    · exact c.elim0
    · exact (coe_mem_quotientKernel_iff u).2 (Subgroup.mem_bot.1 (h (q u) (by unfold MapsPlaceTo at hu ⊢; rwa [← hac])))
  have hlow := fixedField_genus_lower_bound p hp hUpC hSur hGi hGal hGG hg hPA hU hUn hUp hLin (fun f hf => (hN f).1 hf) (cm_j HF) hFix hram
  have hcov : ∀ (W : Place (Qb p) M1) (V : Place (Qb p) (cm_M0 HF)), V ∈ (∅ : Finset _) →
      W.1.comap (algebraMap (cm_M0 HF) M1) = V.1 → W ∈ (∅ : Finset _) := fun _ V hV => absurd hV (Finset.notMem_empty V)
  have e1 : (FunctionFieldAdelesRiemannRoch.gen (Qb p) M1 : ℤ) = U.index * (g - 1) + 1 := by
    rw [hg1]
    push_cast [Nat.cast_sub (show 1 ≤ g by omega)]
    rfl
  have hi : 0 < U.index := Nat.pos_of_ne_zero (by
    have := Subgroup.quotient_finite_of_isOpen U hU; exact Subgroup.index_ne_zero_of_finite)
  have hrh := hR (Qb p) (cm_M0 HF) M1 ∅ ∅ hcov
  rw [hfr, Finset.card_empty, Finset.card_empty, e1] at hrh
  have hup : FunctionFieldAdelesRiemannRoch.gen (Qb p) (cm_M0 HF) ≤ g := by
    have h5 : (U.index : ℤ) * (2 * (FunctionFieldAdelesRiemannRoch.gen (Qb p) (cm_M0 HF) : ℤ) - 2) ≤ U.index * (2 * g - 2) := by
      push_cast at hrh
      linarith
    have h6 := le_of_mul_le_mul_left h5 (by exact_mod_cast hi)
    omega
  have hgen : FunctionFieldAdelesRiemannRoch.gen (Qb p) (cm_M0 HF) = g := le_antisymm hup hlow
  have hc := cm_card HF
  haveI : Fintype (cm_Phi HF).range :=
    @Fintype.ofFinite _ (Nat.finite_of_card_ne_zero (by rw [hc]; omega))
  have hcard : Fintype.card (cm_Phi HF).range = U.index := by rw [← Nat.card_eq_fintype_card, hc]
  have htr : ∀ W W' : Place (Qb p) M1, W.1.comap (algebraMap (cm_M0 HF) M1) = W'.1.comap (algebraMap (cm_M0 HF) M1) →
      ∃ h : (cm_Phi HF).range, W' = cm_mv (range_subtype_fixedFieldAction_fixes_algebraMap HF) h W := by
    intro W W' hWW
    obtain ⟨P, hP⟩ := o11 W
    obtain ⟨P', hP'⟩ := o11 W'
    have e : W = r1 P := Subtype.ext (by rw [hr1]; exact hP.symm)
    have e' : W' = r1 P' := Subtype.ext (by rw [hr1]; exact hP'.symm)
    subst e e'
    obtain ⟨f, hf⟩ := (hr0eq P P').1 (Subtype.ext (by rw [← hr01, ← hr01]; exact hWW))
    rw [cm_Mv_iff hLin.1] at hf
    exact ⟨fixedFieldAutOfElement HF f, by rw [hf]; exact cm_r1_mv HF o12 f P⟩
  have hun : ∀ (P : Place (Qb p) KK) (f : F), MapsPlaceTo ac f P P → f ∈ QuotientKernel q := by
    intro P f hf
    have hfix1 : cm_mv (range_subtype_fixedFieldAction_fixes_algebraMap HF) (fixedFieldAutOfElement HF f) (r1 P) = r1 P := by
      rw [← cm_r1_mv HF o12 f P, (cm_st hLin.1 f P).1 hf]
    have h1' := riemannHurwitz_of_places_over_finset hR (cm_M0 HF) (cm_Phi HF).range (range_subtype_fixedFieldAction_fixes_algebraMap HF) (hfr.trans hcard.symm) htr ∅ ∅ hcov
      (by rw [hcard, Finset.card_empty, Finset.card_empty, e1, hgen]; push_cast; linarith)
      (r1 P) (r0 P) (hr01 P) (Finset.notMem_empty _) (fixedFieldAutOfElement HF f) hfix1
    exact hram P ⟨f, Phi_faith HF f (congrArg Subtype.val h1')⟩ hf
  exact ⟨hLin, hN, ⟨cm_M0 HF, inferInstance, i1, i2, inferInstance, i3, cm_j HF, hFix, hgen⟩, nil _,
    fun c => c.elim0, fun P => Or.inr (hun P)⟩

end
end AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.GenusComparison
