import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.LocalSelections
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.FinitelyGenerated
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.IntegralStability
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.OpenCompact
import Gln.ArtinConjecture.GaloisFields.Families.HomotopyActions.HeckeConvolution
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TensorFactorIrreducibility
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
open ArtinGalois ArtinGalois.Fam ArtinGaloisProofs.LatticeIntegralStability

variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D}

theorem pO : ∃ a : c.O, (a : Ql B.p) = (B.p : Ql B.p) := ⟨(B.p : c.O), by simp⟩

theorem p_ne : (B.p : Ql B.p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : B.p.Prime).ne_zero

theorem pow_int (r : Ql B.p) : ∃ k, ∀ m, k ≤ m → (B.p : Ql B.p) ^ m * r ∈ Zbp B := by
  have hp : ‖(B.p : Ql B.p)‖ < 1 := ArtinGaloisProofs.CoefficientLatticeFiniteness.norm_p_lt
  have h0 : Filter.Tendsto (fun m : ℕ => ‖(B.p : Ql B.p)‖ ^ m * ‖r‖) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hp).mul_const ‖r‖
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.1 (h0.eventually (eventually_le_nhds (show (0 : ℝ) < 1 from one_pos)))
  exact ⟨k, fun m hm => mem_Zbp.mpr (by rw [norm_mul, norm_pow]; exact hk m hm)⟩

theorem descendedBasicLattice_galois_fixed {x : AmbientWeightTensorSpace (WFb W0)} (hx : x ∈ DescendedBasicLattice c W0) (s : Ql B.p ≃ₐ[c.Ep] Ql B.p)
    (f : AmbientWeightTensorSpace (WFb W0) →+ AmbientWeightTensorSpace (WFb W0)) (hf : IsGalV c W0 s f) : f x = x := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact hx.2 s f hf
  | zero => exact map_zero f
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | smul a x _ hx =>
    show f ((a : Ql B.p) • x) = (a : Ql B.p) • x
    rw [hf.1, hx]
    exact congrArg (· • x) (s.commutes ⟨(a : Ql B.p), a.2.1⟩)

theorem smul_mem_Vlam {r : Ql B.p} (hr : r ∈ Zbp B) {x : AmbientWeightTensorSpace (WFb W0)} (hx : x ∈ WeylModuleLattice (Zbp B) (WFb W0)) :
    r • x ∈ WeylModuleLattice (Zbp B) (WFb W0) := Submodule.smul_mem _ (⟨r, hr⟩ : Zbp B) hx

theorem mem_Vlam_of_mem_descendedBasicLattice {x : AmbientWeightTensorSpace (WFb W0)} (hx : x ∈ DescendedBasicLattice c W0) : x ∈ WeylModuleLattice (Zbp B) (WFb W0) := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact hx.1
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx => exact smul_mem_Vlam a.2.2 hx

theorem exists_pow_smul_mem_Vlam (c : Coef B) {y : AmbientWeightTensorSpace (WFb W0)} (hy : y ∈ WeylModuleTensorSpan (WFb W0)) :
    ∃ k, ∀ m, k ≤ m → (B.p : Ql B.p) ^ m • y ∈ WeylModuleLattice (Zbp B) (WFb W0) := by
  obtain ⟨-, -, h⟩ := descendedLatticeFreeSpanning_holds D c W0
  rw [← h] at hy
  induction hy using Submodule.span_induction with
  | mem x hx => exact ⟨0, fun m _ => smul_mem_Vlam (Subring.pow_mem _ (natCast_mem _ _) m) (mem_Vlam_of_mem_descendedBasicLattice hx)⟩
  | zero => exact ⟨0, fun m _ => by rw [smul_zero]; exact zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨k, hk⟩ := hx
    obtain ⟨l, hl⟩ := hy
    exact ⟨max k l, fun m hm => by rw [smul_add]; exact add_mem (hk m (le_of_max_le_left hm)) (hl m (le_of_max_le_right hm))⟩
  | smul r x _ hx =>
    obtain ⟨k, hk⟩ := hx
    obtain ⟨l, hl⟩ := pow_int r
    refine ⟨k + l, fun m hm => ?_⟩
    have e : (B.p : Ql B.p) ^ m • r • x = ((B.p : Ql B.p) ^ (m - k) * r) • (B.p : Ql B.p) ^ k • x := by
      rw [smul_smul, smul_smul, mul_right_comm, ← pow_add, Nat.sub_add_cancel (by omega)]
    rw [e]
    exact smul_mem_Vlam (hl _ (by omega)) (hk k le_rfl)

theorem VRep_mem_VS (g : PadicGeneralLinearProduct D) {x : AmbientWeightTensorSpace (WFb W0)} (hx : x ∈ WeylModuleTensorSpan (WFb W0)) : WeylModulePadicRepresentation (WFb W0) g x ∈ WeylModuleTensorSpan (WFb W0) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, hf, rfl⟩ := hx
    exact Submodule.subset_span ⟨fun i => W0.ξ (embeddingFactorHom D i g) (f i), fun i => W0.stab _ _ (hf i), coefficientRep_tprod_eq_tprod_factorComponent g f⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

theorem scale (g : PadicGeneralLinearProduct D) : ∃ a : c.O, a ≠ 0 ∧ ∀ x ∈ DescendedBasicLattice c W0, a • WeylModulePadicRepresentation (WFb W0) g x ∈ DescendedBasicLattice c W0 := by
  obtain ⟨T, hT⟩ := ArtinGaloisProofs.CoefficientLatticeFiniteness.descendedBasicLattice_fg (c := c) (W0 := W0)
  have hTm : ∀ x ∈ T, x ∈ DescendedBasicLattice c W0 := fun x hx => hT ▸ Submodule.subset_span hx
  have hk : ∀ x : T, ∃ k, ∀ m, k ≤ m → (B.p : Ql B.p) ^ m • WeylModulePadicRepresentation (WFb W0) g x.1 ∈ WeylModuleLattice (Zbp B) (WFb W0) :=
    fun x => exists_pow_smul_mem_Vlam c (VRep_mem_VS g (ArtinGaloisProofs.CoefficientLatticeFiniteness.descendedBasicLattice_le_restrictScalars (hTm x x.2)))
  choose k hk using hk
  obtain ⟨a, ha⟩ := pO (c := c)
  refine ⟨a ^ (Finset.univ.sup k), fun h => ?_, fun x hx => ?_⟩
  · have h' := congrArg (fun z : c.O => (z : Ql B.p)) h
    rw [SubmonoidClass.coe_pow, ha, ZeroMemClass.coe_zero] at h'
    exact pow_ne_zero _ (p_ne (B := B)) h'
  rw [← hT] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    refine Submodule.subset_span ⟨?_, fun s f hf => ?_⟩
    · rw [Subring.smul_def, SubmonoidClass.coe_pow, ha]
      exact hk ⟨x, hx⟩ _ (Finset.le_sup (Finset.mem_univ _))
    · rw [Subring.smul_def, SubmonoidClass.coe_pow, ha, hf.1, map_pow, map_natCast, gal_comm s f hf g,
        descendedBasicLattice_galois_fixed (hTm x hx) s f hf]
  | zero => rw [map_zero, smul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add, smul_add]; exact add_mem hx hy
  | smul r x _ hx => rw [LinearMap.map_smul_of_tower, smul_comm]; exact Submodule.smul_mem _ r hx

open ArtinGaloisProofs.LocalLevelHeckeOperator

theorem pPart_int {u : FiniteAdelicGL₁₁ D} (hu : u ∈ LocalLevelProductSet D) : IsIntegralAboveP (pPart D u) := by
  intro w
  by_cases h : D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w.1
  · exact ⟨((hu w.1).1 h).1, ((hu w.1).1 h).2.1⟩
  · show atW D w.1 u ∈ IntegralGeneralLinear₃ D w.1
    rw [(hu w.1).2 h]
    exact one_mem_integralPoints

theorem exists_hecke_smul_doubleCoset_indicator {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w) (t : FiniteAdelicGL₁₁ D) (ht : ∀ w', w' ≠ w → atW D w' t = 1) :
    ∃ (hh : RamifiedHeckeFunction D c W0) (a : c.O), a ≠ 0 ∧
      ∀ g, hh.h g = if ∃ u ∈ TameLocalLevelSubgroup D, ∃ u' ∈ TameLocalLevelSubgroup D, g = u * t * u' then a else 0 := by
  obtain ⟨a, ha0, ha⟩ := scale (c := c) (W0 := W0) (pPart D t)
  refine ⟨{ h := fun g => if ∃ u ∈ TameLocalLevelSubgroup D, ∃ u' ∈ TameLocalLevelSubgroup D, g = u * t * u' then a else 0
            supp := ?_, cpt := ?_, binv := ?_, integ := ?_ }, a, ha0, fun g => rfl⟩
  · intro g hg w' hw'
    split at hg
    · rename_i h
      obtain ⟨u, hu, u', hu', rfl⟩ := h
      rw [map_mul, map_mul, (hu w').2 hw', (hu' w').2 hw', ht w' (by rintro rfl; exact hw' hw), one_mul, mul_one]
    · exact absurd rfl hg
  · refine ⟨{t}, fun g hg => ⟨t, Finset.mem_singleton_self _, ?_⟩⟩
    split at hg
    · rename_i h
      obtain ⟨u, hu, u', hu', rfl⟩ := h
      exact ⟨u, hu, u', hu', rfl⟩
    · exact absurd rfl hg
  · intro x u u' hu hu'
    refine if_congr ⟨?_, ?_⟩ rfl rfl
    · rintro ⟨v, hv, v', hv', e⟩
      refine ⟨u⁻¹ * v, (TameLocalLevelSubgroup D).mul_mem ((TameLocalLevelSubgroup D).inv_mem hu) hv, v' * u'⁻¹,
        (TameLocalLevelSubgroup D).mul_mem hv' ((TameLocalLevelSubgroup D).inv_mem hu'), ?_⟩
      have : x = u⁻¹ * (u * x * u') * u'⁻¹ := by group
      rw [this, e]; group
    · rintro ⟨v, hv, v', hv', e⟩
      exact ⟨u * v, (TameLocalLevelSubgroup D).mul_mem hu hv, v' * u', (TameLocalLevelSubgroup D).mul_mem hv' hu', by rw [e]; group⟩
  · intro g x hx
    split
    · rename_i h
      obtain ⟨u, hu, u', hu', rfl⟩ := h
      have e : pPart D (u * t * u') = pPart D u * pPart D t * pPart D u' := funext fun w => by
        show atW D w.1 (u * t * u') = _
        rw [map_mul, map_mul]; rfl
      rw [e, map_mul, map_mul, LinearMap.smul_apply, Module.End.mul_apply, Module.End.mul_apply, ← Subring.smul_def,
        ← LinearMap.map_smul_of_tower]
      exact descendedLatticeIntegralStable_holds D c W0 _ (pPart_int hu) _ (ha _ (descendedLatticeIntegralStable_holds D c W0 _ (pPart_int hu') _ hx))
    · simp

end ArtinGaloisProofs.TensorFactorIrreducibility
