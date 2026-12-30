import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TwistedJets.FreeRank
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TwistedJets.TwistedDerivatives
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TwistedJets.EigenfunctionTransport
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TwistedJets.MarkedGroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.MagnusSeriesIdentities.FreeBasis.Part01
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.EquivariantQuotient.FillingCusps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Sections.Centralizer

namespace AbsoluteGrothendieck.UniformWeights.TwistedJets
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.T0
noncomputable section
variable (p : ℕ) [Fact p.Prime]
open AbsoluteGrothendieck.UniformWeights.Jet

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

theorem j2_sum (ρ : H0 →* MulAut F) (N : Subgroup F) [N.Normal] (hN : IsOpen (N : Set F)) (j : ℕ)
    (h : ∀ d : F, ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧
      ∀ ψ ∈ ContinuousKilledByDifferences p (V := N) j, j2_E p N d ψ ∈
        Submodule.span ℂ_[p] {f' | f' ∈ funsKilledByDiffs p N j ∧ ∃ k, HasCyclotomicWeightOn p ρ H k f'}) :
    Spd p ρ (funsKilledByDiffs p N j) := by
  classical
  have : Finite (F ⧸ N) := N.quotient_finite_of_isOpen hN
  have := Fintype.ofFinite (F ⧸ N)
  choose H ho hle hsp using h
  refine ⟨⨅ q : F ⧸ N, H q.out, by rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite fun q => ho _,
    (iInf_le _ 1).trans (hle _), fun φ hφ => ?_⟩
  have e : φ = ∑ q : F ⧸ N, j2_E p N q.out fun z : N => φ (z * q.out) := by
    funext y
    have key : ∀ q : F ⧸ N, y * q.out⁻¹ ∈ N ↔ q = (y : F ⧸ N) := fun q => by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.out_eq',
        mul_inv_eq_one, eq_comm]
    rw [Finset.sum_apply, Finset.sum_eq_single (y : F ⧸ N), j2_E_pos p N _ _ y ((key _).2 rfl)]
    · simp
    · exact fun q _ hq => j2_E_neg p N _ _ y fun h => hq ((key q).1 h)
    · simp
  rw [e]
  refine Submodule.sum_mem _ fun q _ => Submodule.span_mono ?_ (hsp q.out _ (j2_res_mem p N _ j φ hφ))
  rintro f' ⟨h1, k, hk⟩
  exact ⟨h1, k, fun σ hσ => hk σ (Subgroup.mem_iInf.1 hσ q)⟩

theorem j2_coset {H1 : Subgroup (padicInertiaSubgroup p)} (ρ : H0 →* MulAut F) (N : Subgroup F) (hN : IsOpen (N : Set F))
    (h : H1 ≤ H0) (hK : actionPreservesSubgroup p ρ H1 N) (ρ1 : H1 →* MulAut N)
    (he : ∀ (σ : H1) (v : N), ((ρ1 σ v : N) : F) = ρ ⟨σ, h σ.2⟩ v) (d : F) (g : H1 → N)
    (hg : Near p H1 fun σ => (g σ : F) = d * (ρ ⟨σ, h σ.2⟩ d)⁻¹) (j : ℕ)
    (hS : SpT p ρ1 (fun _ => 1) g j) :
    ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧
      ∀ ψ ∈ ContinuousKilledByDifferences p (V := N) j, j2_E p N d ψ ∈
        Submodule.span ℂ_[p] {f' | f' ∈ funsKilledByDiffs p N j ∧ ∃ k, HasCyclotomicWeightOn p ρ H k f'} := by
  obtain ⟨H2, o2, l2, hsp⟩ := hS
  obtain ⟨H3, o3, -, h3⟩ := hg
  refine ⟨H2 ⊓ H3, by rw [Subgroup.coe_inf]; exact o2.inter o3, (inf_le_left.trans l2).trans h,
    fun ψ hψ => ?_⟩
  have h0 := Submodule.mem_map_of_mem (f := j2_E p N d) (hsp ψ hψ)
  rw [Submodule.map_span] at h0
  refine Submodule.span_mono ?_ h0
  rintro _ ⟨χ, ⟨hχ, k, hk⟩, rfl⟩
  refine ⟨j2_E_mem p N hN d j χ hχ, k, fun σ hσ y => ?_⟩
  have hσ1 := l2 hσ.1
  have hg1 : (g ⟨σ, hσ1⟩ : F) = d * (ρ σ d)⁻¹ := h3 ⟨σ, hσ1⟩ hσ.2
  have e : ρ σ y * d⁻¹ = ρ σ (y * d⁻¹) * ((g ⟨σ, hσ1⟩ : F))⁻¹ := by
    rw [hg1, map_mul, map_inv]; group
  have hiff : ρ σ y * d⁻¹ ∈ N ↔ y * d⁻¹ ∈ N := by
    rw [e, N.mul_mem_cancel_right (N.inv_mem (g ⟨σ, hσ1⟩).2)]
    exact hK σ hσ1 _
  by_cases hy : y * d⁻¹ ∈ N
  · rw [j2_E_pos p N d χ y hy, j2_E_pos p N d χ _ (hiff.2 hy), ← hk ⟨σ, hσ1⟩ hσ.1 ⟨_, hy⟩]
    congr 1
    refine Subtype.ext ?_
    simp only [one_mul, Subgroup.coe_mul, Subgroup.coe_inv, he]
    exact e
  · rw [j2_E_neg p N d χ y hy, j2_E_neg p N d χ _ fun h' => hy (hiff.1 h'), smul_eq_inertiaRingHom, map_zero, mul_zero]

end

theorem j2_of : HodgeTateJetsOfTwistOfParts p := by
  intro hC hD hK hG H0 F _ _ _ _ _ _ ρ ρ' g n α β x f y hM hf hm hρ hy hAt hJ N hN hNn j
  have hH0 := hM.1.2.1
  have hA := hM.1.2.2.2.2.1
  have hA' := TruncatedMagnusSeries.CuspSections₃.sec_act_tw p ρ ρ' f hf hρ hA
  have : CompactSpace N := isCompact_iff_compactSpace.1 (N.isClosed_of_isOpen hN).isCompact
  obtain ⟨H1, o1, h, hKp⟩ := ClosedSurfaceGroups.VertexGaloisAction.keeps_open p ρ hH0 hA N hN
  have hKp' : actionPreservesSubgroup p ρ' H1 N := fun σ hσ u => by
    rw [hρ, ← hKp σ hσ u]
    exact ⟨fun h => by simpa [mul_assoc] using hNn.conj_mem _ h (f σ)⁻¹, fun h => hNn.conj_mem _ h _⟩
  let ρ1 := GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.restrictedActionHom p N ρ H1 h hKp
  let ρ2 := GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.restrictedActionHom p N ρ' H1 h hKp'
  have e1 : ∀ (σ : H1) (v : N), ((ρ1 σ v : N) : F) = ρ ⟨σ, h σ.2⟩ v := fun _ _ => rfl
  have e2 : ∀ (σ : H1) (v : N), ((ρ2 σ v : N) : F) = ρ' ⟨σ, h σ.2⟩ v := fun _ _ => rfl
  obtain ⟨g', m, α', β', y', hMy, -⟩ := GenusZeroAndOpenSubgroups.Top.open_subgroup_type_with_cusps p F g n α β x hM.1.2.2.1 hM.2.1 N hN
    ⟨0, hM.2.1.1⟩
  obtain ⟨R, b, hR, hb⟩ := j2_free p α' β' y' hMy
  have hP : ProP p N := GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.proP_subgroup_of_isOpen p hM.1.2.2.1 hN
  have hB1 : IsFreeProPContinuousAction p H1 N ρ1 b := ⟨hM.1.1, o1, hP, hb, GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.isAction_restrict_subgroup p (ρ := ρ) (h10 := h) ρ1 e1 hA⟩
  have hB2 : IsFreeProPContinuousAction p H1 N ρ2 b := ⟨hM.1.1, o1, hP, hb, GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.isAction_restrict_subgroup p (ρ := ρ') (h10 := h) ρ2 e2 hA'⟩
  obtain ⟨μ, hμ⟩ := MagnusFoxCusps.MagnusSeriesIdentities.magnusIdentityOne_freeBasis_holds p H1 N ρ1 _ _ hB1
  have s1 : ∀ i, SpT p ρ1 (fun _ => 1) (fun _ => 1) i := fun i => by
    obtain ⟨H, ho, hle, hsp⟩ := hodgeTateJets_pass_to_open_subgroups p H0 F ρ N H1 h ρ1 hN o1 hA e1 hJ ⊤ isOpen_univ inferInstance i
    refine ⟨H, ho, hle, fun φ hφ => Submodule.span_mono ?_ (hsp φ ⟨hφ.1, fun l _ => hφ.2 l⟩)⟩
    rintro ψ ⟨hψ, k, hk⟩
    exact ⟨⟨hψ.1, fun l => hψ.2 l fun _ _ => trivial⟩, k, fun σ hσ v => by simpa using hk σ hσ v⟩
  obtain ⟨fN, cf, nf⟩ := j2_germ p ρ hH0 hA N hN h o1 ρ1 e1 f hf hm
  obtain ⟨e, ec, he1, heσ⟩ := hAt
  have : Finite (F ⧸ N) := N.quotient_finite_of_isOpen hN
  have : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hpow : ∀ a : ℤ_[p], e (Multiplicative.ofAdd ((N.index : ℤ_[p]) * a)) =
      e (Multiplicative.ofAdd a) ^ N.index := fun a => by
    rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul]
  let eN : Multiplicative ℤ_[p] →* N := (e.comp (CuspGroups₂.padicMulHom p N.index)).codRestrict N fun u => by
    show e (Multiplicative.ofAdd ((N.index : ℤ_[p]) * Multiplicative.toAdd u)) ∈ N
    rw [hpow]
    exact N.pow_index_mem _
  have eNv : ∀ a : ℤ_[p], (eN (Multiplicative.ofAdd a) : F) = e (Multiplicative.ofAdd a) ^ N.index := hpow
  have hz : eN (Multiplicative.ofAdd 1) ≠ 1 := fun h0 => by
    have hi := (TruncatedMagnusSeries.CuspSections₃.sec_cen p F g n α β x hM.1.2.2.1 hM.2.1).2 e ec (by rw [he1]; exact hy)
    have h1 : e (Multiplicative.ofAdd ((N.index : ℤ_[p]) * 1)) = e 1 :=
      (congrArg Subtype.val h0).trans (map_one e).symm
    have h2 : (N.index : ℤ_[p]) * 1 = 0 := hi h1
    rw [mul_one] at h2
    exact Subgroup.FiniteIndex.index_ne_zero (H := N) (by exact_mod_cast h2)
  have hAt1 : TwistActsByCharacterPower p ρ1 fN (eN (Multiplicative.ofAdd 1)) := by
    obtain ⟨H2, o2, l2, h2⟩ := nf
    refine ⟨eN, (ec.comp (CuspGroups₂.padicMulHom_cont p _)).subtype_mk _, rfl, H2, o2, l2, fun σ hσ => Subtype.ext ?_⟩
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, e1, h2 σ hσ, ← hρ, eNv, eNv, map_pow, he1, heσ]
  have s2 : ∀ i, SpT p ρ2 (fun _ => 1) (fun _ => 1) i := fun i => by
    refine j2_tr p ρ1 ρ2 fN fN _ _ (MulEquiv.refl N) continuous_id continuous_id ?_ i
      (j2_c p hC hK hG hB1 hμ fN cf _ hz hAt1 s1 i)
    obtain ⟨H2, o2, l2, h2⟩ := nf
    refine ⟨H2, o2, l2, fun σ hσ v => Subtype.ext ?_⟩
    simp only [MulEquiv.refl_apply, one_mul, inv_one, mul_one, Subgroup.coe_mul, Subgroup.coe_inv, e1, e2,
      h2 σ hσ, hρ]
  refine j2_sum p ρ' N hN j fun d => ?_
  obtain ⟨gN, cg, ng⟩ := j2_germ p ρ' hH0 hA' N hN h o1 ρ2 e2 (fun σ => d * (ρ' σ d)⁻¹)
    (continuous_const.mul (hA'.comp (continuous_id.prodMk continuous_const)).inv)
    (fun σ τ => by simp [mul_assoc])
  have cc : ∀ u : F, Continuous (MulAut.conjNormal (H := N) u) := fun u =>
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  have s3 : ∀ i, SpT p ρ2 gN gN i := fun i => by
    refine j2_tr p ρ2 ρ2 _ _ gN gN (MulAut.conjNormal (H := N) d) (cc d) ?_ ?_ i (s2 i)
    · have := cc d⁻¹
      rw [map_inv] at this
      exact this
    obtain ⟨H2, o2, l2, h2⟩ := ng
    refine ⟨H2, o2, l2, fun σ hσ v => Subtype.ext ?_⟩
    simp only [one_mul, inv_one, mul_one, Subgroup.coe_mul, Subgroup.coe_inv, e2, h2 σ hσ,
      MulAut.conjNormal_apply, map_mul, map_inv]
    group
  exact j2_coset p ρ' N hN h hKp' ρ2 e2 d gN ng j (j2_d p hD hK hB2 hμ hR gN cg s2 s3 j)

theorem j2_all : AllMarkedFromHodgeTateJets p := j2_all_main p

end
end AbsoluteGrothendieck.UniformWeights.TwistedJets
