import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.FreeActions.InvariantMeasuresVanish
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Shapiro.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Shapiro.PushforwardTransfer

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.FreeActionCrossedMaps
noncomputable section
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights.InvariantFunctionalVanishing

variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

def cosetIndicator (U : Subgroup F) (hU : IsOpen (U : Set F)) (q : F ⧸ U) : LocallyConstant F (ZMod p) :=
  (openSubgroupIndicatorModP p U hU).comap (leftTranslationMap₃ q.out⁻¹)

open scoped Classical in
theorem cosetIndicator_apply₂ (U : Subgroup F) (hU : IsOpen (U : Set F)) (q : F ⧸ U) (x : F) :
    cosetIndicator p U hU q x = if (x : F ⧸ U) = q then 1 else 0 := by
  rw [cosetIndicator, LocallyConstant.coe_comap, Function.comp_apply, fr_ind_apply]
  have : leftTranslationMap₃ q.out⁻¹ x ∈ U ↔ (x : F ⧸ U) = q := by
    show q.out⁻¹ * x ∈ U ↔ _
    rw [← QuotientGroup.eq, QuotientGroup.out_eq', eq_comm]
  by_cases h : (x : F ⧸ U) = q
  · rw [if_pos (this.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (this.mp h')), if_neg h]

theorem cosetIndicator_comap (U : Subgroup F) (hU : IsOpen (U : Set F)) (q : F ⧸ U) (g : F) :
    (cosetIndicator p U hU q).comap ⟨fun x => g • x, continuous_const_smul g⟩ =
      cosetIndicator p U hU (g⁻¹ • q) := by
  classical
  ext x
  rw [LocallyConstant.coe_comap, Function.comp_apply, cosetIndicator_apply₂, cosetIndicator_apply₂]
  have : ((g • x : F) : F ⧸ U) = q ↔ (x : F ⧸ U) = g⁻¹ • q := by
    rw [eq_inv_smul_iff]; rfl
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (this.mp h1) h2
  · exact absurd (this.mpr h2) h1
  · rfl

theorem cosetIndicator_split (U U' : Subgroup F) (hU : IsOpen (U : Set F)) (hU' : IsOpen (U' : Set F))
    (hle : U' ≤ U) [Fintype (F ⧸ U')] [DecidableEq (F ⧸ U)] (q : F ⧸ U) :
    cosetIndicator p U hU q = ∑ q' ∈ Finset.univ.filter (fun q' => Subgroup.quotientMapOfLE hle q' = q),
      cosetIndicator p U' hU' q' := by
  classical
  ext x
  rw [fr_sum_apply, cosetIndicator_apply₂, Finset.sum_filter]
  simp only [cosetIndicator_apply₂]
  rw [Finset.sum_eq_single (x : F ⧸ U')]
  · rw [if_pos rfl, Subgroup.quotientMapOfLE_apply_mk]
    split_ifs <;> rfl
  · intro b _ hb
    rw [if_neg (Ne.symm hb)]
    split_ifs <;> rfl
  · intro h; exact absurd (Finset.mem_univ _) h

theorem fr_lc_fin [CompactSpace F] [TotallyDisconnectedSpace F] [T2Space F]
    (f : LocallyConstant F (ZMod p)) :
    ∃ U : Subgroup F, IsOpen (U : Set F) ∧ U.Normal ∧ ∀ x, ∀ y ∈ U, f (x * y) = f x := by
  let H2 : LocallyConstant (F × F) (ZMod p) := f.comap ⟨fun q : F × F => q.2 * q.1, by fun_prop⟩
  have hloc := (fr_sec_lc H2).eventually_eq 1
  obtain ⟨U, hUsub, hUo, hU1⟩ := mem_nhds_iff.mp hloc
  obtain ⟨N0, hN0⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hUo hU1
  refine ⟨N0.toSubgroup, N0.isOpen', N0.isNormal', fun x y hy => ?_⟩
  have := congrArg (fun φ : LocallyConstant F (ZMod p) => φ x) (hUsub (hN0 hy))
  simpa [H2, LocallyConstant.coe_comap] using this

theorem eq_sum_smul_cosetIndicator (U : Subgroup F) (hU : IsOpen (U : Set F)) [Fintype (F ⧸ U)]
    (f : LocallyConstant F (ZMod p)) (hf : ∀ x, ∀ y ∈ U, f (x * y) = f x) :
    f = ∑ q : F ⧸ U, f q.out • cosetIndicator p U hU q := by
  classical
  ext x
  rw [fr_sum_apply]
  simp only [LocallyConstant.coe_smul, Pi.smul_apply, cosetIndicator_apply₂, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_eq_single (x : F ⧸ U)]
  · rw [if_pos rfl]
    have h3 : x⁻¹ * (x : F ⧸ U).out ∈ U := by
      rw [← QuotientGroup.eq, QuotientGroup.out_eq']
    have := hf x _ h3
    rw [mul_inv_cancel_left] at this
    exact this.symm
  · intro c _ hc
    rw [if_neg (Ne.symm hc)]
  · intro h; exact absurd (Finset.mem_univ _) h
end

theorem fr_V0_of (hK : transferFromSmallNormalVanishes p) : surfaceRegularCrossedMapsCoboundary p := by
  intro F _ _ _ _ _ _ g a b hP hS u hu
  classical
  have hfi : ∀ U : Subgroup F, IsOpen (U : Set F) → U.Normal → U.FiniteIndex := by
    intro U hUo hUn
    obtain ⟨n, hn⟩ := hP U hUo hUn
    exact ⟨by rw [hn]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let uL : ∀ U : Subgroup F, IsOpen (U : Set F) → F → F ⧸ U → ZMod p :=
    fun U hU g q => u g (cosetIndicator p U hU q)
  have hact : ∀ (g : F) (μ : zmodMeasure p F) (f : LocallyConstant F (ZMod p)),
      zmodMeasureAction p g μ f = μ (f.comap ⟨fun x => g • x, continuous_const_smul g⟩) := fun _ _ _ => rfl
  have hCr : ∀ U hU, isCosetCrossedMap p U (uL U hU) := by
    intro U hU
    refine ⟨fun q => hu.2 _, fun g h => ?_⟩
    funext q
    show u (g * h) (cosetIndicator p U hU q) = u g (cosetIndicator p U hU q) + u h (cosetIndicator p U hU (g⁻¹ • q))
    rw [hu.1 g h, LinearMap.add_apply, hact, cosetIndicator_comap]
  have hcob : ∀ (U : Subgroup F) (hU : IsOpen (U : Set F)), U.Normal → isCosetCoboundary p U (uL U hU) := by
    intro U hUo hUn
    obtain ⟨U', hU'o, hU'n, hle, hK'⟩ := hK F g a b hP hS U hUo hUn
    have hfiU := hfi U hUo hUn
    have hfiU' := hfi U' hU'o hU'n
    have hrel0 : U'.relIndex U ≠ 0 := by
      intro h0
      have := Subgroup.relIndex_mul_index hle
      rw [h0, zero_mul] at this
      exact hfiU'.index_ne_zero this.symm
    have : (U'.subgroupOf U).FiniteIndex := ⟨hrel0⟩
    let _ : Fintype (F ⧸ U') := Fintype.ofFinite _
    obtain ⟨hHom', -, -⟩ := shapiroModP_holds (p := p) F U' hU'o
    obtain ⟨-, hCob, -⟩ := shapiroModP_holds (p := p) F U hUo
    obtain ⟨-, hTr⟩ := shapiroTransfer_holds (p := p) F U' U hle hU'o (uL U' hU'o) (hCr U' hU'o)
    have hl := hHom' _ (hCr U' hU'o)
    let l : F → ZMod p := fun h => uL U' hU'o h ((1 : F) : F ⧸ U')
    let ϕ : U'.subgroupOf U →* Multiplicative (ZMod p) :=
      { toFun := fun x => Multiplicative.ofAdd (l ((x : U) : F))
        map_one' := by
          have h0 : l 1 = 0 := by
            have h1 : l (1 * 1) = l 1 + l 1 := hl.2 1 U'.one_mem 1 U'.one_mem
            rw [mul_one] at h1
            linear_combination -h1
          show Multiplicative.ofAdd (l 1) = 1
          rw [h0]; rfl
        map_mul' := by
          intro x y
          show Multiplicative.ofAdd (l (((x : U) : F) * ((y : U) : F))) =
            Multiplicative.ofAdd (l ((x : U) : F)) * Multiplicative.ofAdd (l ((y : U) : F))
          exact congrArg Multiplicative.ofAdd
            (hl.2 _ (Subgroup.mem_subgroupOf.mp x.2) _ (Subgroup.mem_subgroupOf.mp y.2)) }
    have hϕlc : IsLocallyConstant (fun x : U'.subgroupOf U => ϕ x) := by
      have hc : Continuous (fun x : U'.subgroupOf U =>
          (⟨((x : U) : F), Subgroup.mem_subgroupOf.mp x.2⟩ : U')) :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      exact (hl.1.comp_continuous hc).comp Multiplicative.ofAdd
    have hT := hTr ϕ (fun x => rfl)
    refine (hCob _ (hCr U hUo)).mpr fun h hh => ?_
    have hpush : cosetPushforward p hle (uL U' hU'o) h ((1 : F) : F ⧸ U) = uL U hUo h ((1 : F) : F ⧸ U) := by
      rw [cosetPushforward]
      rw [finsum_congr (fun q' => finsum_eq_if)]
      rw [finsum_eq_sum_of_fintype, ← Finset.sum_filter]
      show _ = u h (cosetIndicator p U hUo _)
      rw [cosetIndicator_split p U U' hUo hU'o hle, map_sum]
    rw [← hpush]
    refine (hT ⟨h, hh⟩).trans ?_
    rw [hK' ϕ hϕlc ⟨h, hh⟩]
    rfl
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  letI : TopologicalSpace (ZMod p) := ⊥
  have : DiscreteTopology (ZMod p) := ⟨rfl⟩
  let ι := {U : Subgroup F // IsOpen (U : Set F) ∧ U.Normal}
  let S : ι → Set (LocallyConstant F (ZMod p) → ZMod p) := fun U =>
    {m | ∀ f f', m (f + f') = m f + m f'} ∩ {m | ∀ (s : ZMod p) f, m (s • f) = s * m f} ∩
      {m | ∀ g q, uL U.1 U.2.1 g q = m (cosetIndicator p U.1 U.2.1 q) - m (cosetIndicator p U.1 U.2.1 (g⁻¹ • q))}
  have hScl : ∀ U, IsClosed (S U) := by
    intro U
    have hc : ∀ f, Continuous (fun m : LocallyConstant F (ZMod p) → ZMod p => m f) :=
      fun f => continuous_apply f
    have hd : ∀ (φ : ZMod p × ZMod p → ZMod p), Continuous φ := fun φ => continuous_of_discreteTopology
    refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
    · simp only [Set.setOf_forall]
      exact isClosed_iInter fun f => isClosed_iInter fun f' =>
        isClosed_eq (hc _) ((hd fun z => z.1 + z.2).comp ((hc f).prodMk (hc f')))
    · simp only [Set.setOf_forall]
      exact isClosed_iInter fun s => isClosed_iInter fun f =>
        isClosed_eq (hc _) ((hd fun z => s * z.1).comp ((hc f).prodMk (hc f)))
    · simp only [Set.setOf_forall]
      exact isClosed_iInter fun g => isClosed_iInter fun q =>
        isClosed_eq continuous_const ((hd fun z => z.1 - z.2).comp ((hc _).prodMk (hc _)))
  have hSne : ∀ U, (S U).Nonempty := by
    intro U
    obtain ⟨φ, hφ⟩ := hcob U.1 U.2.1 U.2.2
    have := hfi U.1 U.2.1 U.2.2
    let _ : Fintype (F ⧸ U.1) := Fintype.ofFinite _
    refine ⟨fun f => ∑ q : F ⧸ U.1, (-φ q) * f q.out, ⟨?_, ?_⟩, ?_⟩
    · intro f f'
      simp only [LocallyConstant.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    · intro s f
      simp only [LocallyConstant.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by ring
    · intro g q
      have hev : ∀ q0 : F ⧸ U.1, ∑ q : F ⧸ U.1, (-φ q) * cosetIndicator p U.1 U.2.1 q0 q.out = -φ q0 := by
        intro q0
        simp only [cosetIndicator_apply₂, QuotientGroup.out_eq', mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq']
        simp
      have := congrFun (hφ g) q
      simp only [Pi.sub_apply] at this
      show uL U.1 U.2.1 g q = (∑ q' : F ⧸ U.1, (-φ q') * cosetIndicator p U.1 U.2.1 q q'.out) -
        ∑ q' : F ⧸ U.1, (-φ q') * cosetIndicator p U.1 U.2.1 (g⁻¹ • q) q'.out
      rw [hev, hev, this]
      ring
  have hdir : Directed (· ⊇ ·) S := by
    intro U1 U2
    let U3 : ι := ⟨U1.1 ⊓ U2.1, U1.2.1.inter U2.2.1, by
      have := U1.2.2; have := U2.2.2; exact Subgroup.normal_inf_normal _ _⟩
    have hlev : ∀ (V : ι), U3.1 ≤ V.1 → S U3 ⊆ S V := by
      intro V hle m hm
      refine ⟨hm.1, fun g q => ?_⟩
      let L : LocallyConstant F (ZMod p) →ₗ[ZMod p] ZMod p :=
        { toFun := m, map_add' := hm.1.1, map_smul' := hm.1.2 }
      have := hfi U3.1 U3.2.1 U3.2.2
      let _ : Fintype (F ⧸ U3.1) := Fintype.ofFinite _
      show u g (cosetIndicator p V.1 V.2.1 q) = L (cosetIndicator p V.1 V.2.1 q) -
        L (cosetIndicator p V.1 V.2.1 (g⁻¹ • q))
      rw [← cosetIndicator_comap p V.1 V.2.1 q g, cosetIndicator_split p V.1 U3.1 V.2.1 U3.2.1 hle q,
        map_sum, map_sum]
      have hcs : (∑ q' ∈ Finset.univ.filter (fun q' => Subgroup.quotientMapOfLE hle q' = q),
          cosetIndicator p U3.1 U3.2.1 q').comap ⟨fun x => g • x, continuous_const_smul g⟩ =
          ∑ q' ∈ Finset.univ.filter (fun q' => Subgroup.quotientMapOfLE hle q' = q),
          (cosetIndicator p U3.1 U3.2.1 q').comap ⟨fun x => g • x, continuous_const_smul g⟩ :=
        map_sum (LocallyConstant.comapₗ (ZMod p) ⟨fun x => g • x, continuous_const_smul g⟩) _ _
      rw [hcs, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q' _ => ?_
      rw [cosetIndicator_comap]
      exact hm.2 g q'
    exact ⟨U3, hlev U1 inf_le_left, hlev U2 inf_le_right⟩
  have : Nonempty ι := ⟨⟨⊤, isOpen_univ, inferInstance⟩⟩
  obtain ⟨m, hm⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S hdir hSne
    (fun U => (hScl U).isCompact) hScl
  have hmU : ∀ U, m ∈ S U := fun U => Set.mem_iInter.mp hm U
  obtain ⟨⟨hadd, hsm⟩, -⟩ := hmU ⟨⊤, isOpen_univ, inferInstance⟩
  let L : zmodMeasure p F := { toFun := m, map_add' := hadd, map_smul' := hsm }
  refine ⟨L, fun g0 => ?_⟩
  apply LinearMap.ext
  intro f
  obtain ⟨U, hUo, hUn, hf⟩ := fr_lc_fin p f
  have := hfi U hUo hUn
  let _ : Fintype (F ⧸ U) := Fintype.ofFinite _
  have hlev := (hmU ⟨U, hUo, hUn⟩).2
  have key : ∀ q, u g0 (cosetIndicator p U hUo q) = (L - zmodMeasureAction p g0 L) (cosetIndicator p U hUo q) := by
    intro q
    rw [LinearMap.sub_apply, hact, cosetIndicator_comap]
    exact hlev g0 q
  rw [eq_sum_smul_cosetIndicator p U hUo f hf, map_sum, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_smul, map_smul, key q]

end
end AbsoluteGrothendieck.ProcyclicUniformWeights.FreeActionCrossedMaps
