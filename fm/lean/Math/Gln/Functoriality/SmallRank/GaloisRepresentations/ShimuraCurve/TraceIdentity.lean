import Gln.Functoriality.SmallRank.GaloisRepresentations.ShimuraCurve.Statements
import Gln.Functoriality.SmallRank.ModuliSpaces.TwistedShimuraVariety.OrdinaryFixedPoints
import Gln.Functoriality.SmallRank.ModuliSpaces.TwistedShimuraVariety.ConstantTerm
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.HeckeOperators
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Semisimplification
section
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open UnitarySimilitudeShimura (HFn GLw KOs)
open UnitarySimilitudeShimura.ParahoricTrace₂ (KPw IsParahoricExtensionOfLeviFunction ctW Mw)
open UnitarySimilitudeShimura.LocalHeckeLift (Sp out_r)
open UnitarySimilitudeShimura.Cg (IsCommutingSplitting SplitProductSubgroup rest)
open HilbertGaloisRepresentation.TwistedShimuraCohomology (TwistedUnitarySimilitudeGroup cwG MM TwistedLineStabiliser ct IsTwistedUOperatorElement Ext GoodAt)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.TraceIdentityLemmas
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdelicConjHermitianUnit k B} {w : Pl k} {ψ : Spl B N w} [NeZero N]
  {H A : Type} [Group H] [Group A]
theorem extension_constantTerm_tensor [IsTopologicalGroup (TwistedUnitarySimilitudeGroup B C)] (J : HilbertGaloisRepresentation.TwistedShimuraCohomology.PointReduction₂.Inc (C := C) ψ) {E₀ : Fld} {K : Subgroup (TwistedUnitarySimilitudeGroup B C)}
    (hK : GoodAt E₀ K ψ) (hc : Continuous (cwG (C := C) ψ)) (ho : IsOpen (K : Set (TwistedUnitarySimilitudeGroup B C)))
    (hk : IsCompact (K : Set (TwistedUnitarySimilitudeGroup B C))) (e : TwistedUnitarySimilitudeGroup B C ≃* H × A) {KH : Subgroup H} {KA : Subgroup A}
    {pH : H →* GLw w N} {a : GLw w N →* H} (S : IsCommutingSplitting pH a) (SH : Sp pH a KH (KOs w N)) (hle : K ≤ K1 e KH KA)
    (hp : ∀ δ, cwG ψ δ = pH (e δ).1) (hι : ∀ h, e (J.ι h) = (a h, 1)) {Φ : H → ℤ} (hΦ : HFn KH Φ)
    (hT : ∀ z g, HFn K (tn e KA Φ z g)) {r : ℕ} {u : MM (C := C) ψ} {cH : H} (hu : IsTwistedUOperatorElement ψ E₀ r u (jH e cH))
    (hcz : jH e cH ∈ Subgroup.center (TwistedUnitarySimilitudeGroup B C)) (hcH : cH ∈ Subgroup.center H) {F₀ : TwistedUnitarySimilitudeGroup B C → ℤ}
    (h₀ : Ext K ψ (fun m => ct K ψ (tn e KA Φ 1 ((1 : A) : A ⧸ KA)) (m * u⁻¹)) F₀) :
    ∃ F : H → ℤ, HFn (SplitProductSubgroup S (KPw w N) KH) F ∧
      (∀ l, pH l = 1 → IsParahoricExtensionOfLeviFunction w N (fun m => ctW w N (fun g => Φ (a g * l)) (m.1 * (cwG ψ u.1)⁻¹))
        fun h => F (cH * (a h * l))) ∧
      ∀ z g, Ext K ψ (fun m => ct K ψ (tn e KA Φ z g) (m * u⁻¹)) (tn e KA F z g) := by
  have SK := HilbertGaloisRepresentation.TwistedShimuraCohomology.TwistedLocalHeckeLift.splitting_of_goodAt hK J.inc J.comm
  have SP : Sp (cwG ψ) J.ι (TwistedLineStabiliser K ψ) (KPw w N) := by
    rw [HilbertGaloisRepresentation.TwistedShimuraCohomology.TwistedParahoricLevel.parabolicLevel_eq J hK]; exact UnitarySimilitudeShimura.Cg.Sp_Km _ _ _
  have hr : ∀ z g δ, ∀ κ ∈ K, tn e KA Φ z g (δ * κ) = tn e KA Φ z g δ := fun z g δ κ hκ => ((hT z g).1 κ hκ δ).2
  have hsl : ∀ z g l, (fun h => tn e KA Φ z g (J.ι h * l)) = fun h => Φ (a h * (e l).1) * chi KA z g (e l).2 :=
    fun z g l => funext fun h => by simp only [tn, map_mul, hι, Prod.fst_mul, Prod.snd_mul, one_mul]
  have hpc : pH cH = 1 := by
    have := HilbertGaloisRepresentation.TwistedShimuraCohomology.TwistedParahoricLevel.localComponent_eq_one_of_oppositeCentral J hu.1
    rwa [hp, map_jH_eq_pair_one] at this
  have hιH : ∀ h, jH e (a h) = J.ι h := fun h => e.injective (by rw [map_jH_eq_pair_one, hι])
  set F : H → ℤ := fun x => F₀ (jH e x) with hF
  have EH : ∀ l, pH l = 1 → IsParahoricExtensionOfLeviFunction w N (fun m => ctW w N (fun g => Φ (a g * l)) (m.1 * (cwG ψ u.1)⁻¹))
      fun h => F (cH * (a h * l)) := fun l hl => by
    have := HilbertGaloisRepresentation.TwistedShimuraCohomology.TwistedParahoricLevel.ext_slice J SK SP (hr _ _) hu hcz h₀ (l := jH e l) (by rw [hp, map_jH_eq_pair_one, hl])
    rw [hsl] at this
    simpa only [map_jH_eq_pair_one, chi_one, mul_one, hF, map_mul, hιH] using this
  have hd : ∀ x : H, ∃ l, pH l = 1 ∧ x = cH * (a (pH x) * l) := fun x => by
    obtain ⟨l, hl, h⟩ := SH.split (cH⁻¹ * x)
    rw [map_mul, map_inv, hpc, inv_one, one_mul] at h
    exact ⟨l, hl, by rw [← h, mul_inv_cancel_left]⟩
  have hu1 : ∀ l l', pH l = 1 → pH l' = 1 → (∀ g, Φ (a g * l') = Φ (a g * l)) → ∀ h,
      F (cH * (a h * l')) = F (cH * (a h * l)) := fun l l' hl hl' h g =>
    (extW_eq_mul_of_eq_mul (EH l hl) (EH l' hl') (t := 1) (fun m => by simp only [h, mul_one]) g).trans (mul_one _)
  refine ⟨F, ⟨fun κ hκ x => ?_, ?_⟩, EH, fun z g => ?_⟩
  · have h1 := S.p_rest κ
    have h2 : J.ι (pH κ) ∈ TwistedLineStabiliser K ψ := SP.aK _ hκ.1
    have h3 : rest pH a κ ∈ KH := hκ.2
    rw [UnitarySimilitudeShimura.Cg.dec_rest (p := pH) (a := a) κ]
    generalize rest pH a κ = y at h1 h3 ⊢
    have hm : ∀ h l, y * (a h * l) = a h * (y * l) := fun h l => by
      rw [← mul_assoc, ← (S.comm h y h1).eq, mul_assoc]
    constructor
    · obtain ⟨l, hl, hx⟩ := hd x
      have : F (a (pH κ) * y * x) = F (y * x) := by
        simp only [hF, mul_assoc, map_mul (jH e) (a _), hιH, (h₀.hF.1 _ h2 _).1]
      rw [this, hx, ← mul_assoc, Subgroup.mem_center_iff.1 hcH y, mul_assoc, hm]
      exact hu1 _ _ hl (by rw [map_mul, h1, hl, mul_one]) (fun g => by rw [← hm, (hΦ.1 y h3 _).1]) _
    · obtain ⟨l, hl, hx⟩ := hd x
      have : F (x * (a (pH κ) * y)) = F (x * y) := by
        rw [(S.comm _ y h1).eq, ← mul_assoc]
        simp only [hF, map_mul (jH e) _ (a _), hιH, (h₀.hF.1 _ h2 _).2]
      rw [this, hx, mul_assoc, mul_assoc]
      exact hu1 _ _ hl (by rw [map_mul, h1, hl, mul_one]) (fun g => by rw [← mul_assoc, (hΦ.1 y h3 _).2]) _
  · refine (h₀.hF.2.image fun δ => (((e δ.out).1 : H) : H ⧸ SplitProductSubgroup S (KPw w N) KH)).subset fun x hx => ?_
    refine ⟨(jH e x.out : TwistedUnitarySimilitudeGroup B C), ?_, ?_⟩
    · show F₀ _ ≠ 0
      rw [out_r fun g κ hκ => (h₀.hF.1 κ hκ g).2]; exact hx
    · obtain ⟨κ, h⟩ := QuotientGroup.mk_out_eq_mul (TwistedLineStabiliser K ψ) (jH e x.out)
      have h1 : (e κ.1).1 ∈ KH := (mem_K1.1 (hle (HilbertGaloisRepresentation.TwistedShimuraCohomology.PointReduction₂.parabolicLevel_le₂ κ.2))).1
      have h2 : (e κ.1).1 ∈ SplitProductSubgroup S (KPw w N) KH :=
        ⟨by rw [← hp]; exact SP.pK _ κ.2, mul_mem (inv_mem (SH.aK _ (SH.pK _ h1))) h1⟩
      show (((e _).1 : H) : H ⧸ SplitProductSubgroup S (KPw w N) KH) = x
      rw [h, map_mul, map_jH_eq_pair_one, Prod.fst_mul, QuotientGroup.mk_mul_of_mem _ h2, QuotientGroup.out_eq']
  · obtain ⟨F', hF'⟩ := HilbertGaloisRepresentation.TwistedShimuraCohomology.PointReduction₂.ext_exists J hK hc ho hk (HilbertGaloisRepresentation.TwistedShimuraCohomology.PointReduction₂.heckeFunction_constantTerm J hK (hT z g) hu hcz) fun m hm => by
      obtain ⟨l, hl, h⟩ := SK.split (m * u⁻¹).1
      have hm' : ct K ψ (tn e KA Φ z g) (m * u⁻¹) ≠ 0 := hm
      rw [HilbertGaloisRepresentation.TwistedShimuraCohomology.TwistedParahoricLevel.constantTerm_slice J SK (hr z g) _ hl h, hsl, ctW_mul_const] at hm'
      refine (EH (e l).1 (by rw [← hp, hl])).sl ⟨cwG ψ m.1, HilbertGaloisRepresentation.TwistedShimuraCohomology.TwistedParahoricLevel.localComponent_mem_localLevi J m.2⟩ ?_
      have := left_ne_zero_of_mul hm'
      rwa [Subgroup.coe_mul, map_mul, Subgroup.coe_inv, map_inv] at this
    rw [show tn e KA F z g = F' from funext fun δ => ?_]
    · exact hF'
    obtain ⟨l, hl, h⟩ := SK.split ((jH e cH)⁻¹ * δ)
    have h' : δ = jH e cH * (J.ι (cwG ψ ((jH e cH)⁻¹ * δ)) * l) := by rw [← h, mul_inv_cancel_left]
    have h1 := HilbertGaloisRepresentation.TwistedShimuraCohomology.TwistedParahoricLevel.ext_slice J SK SP (hr z g) hu hcz hF' hl
    rw [hsl] at h1
    rw [h']
    refine Eq.trans ?_ (extW_eq_mul_of_eq_mul (EH (e l).1 (by rw [← hp, hl])) h1 (fun m => ctW_mul_const _ _ _) _).symm
    simp only [tn, map_mul e, map_jH_eq_pair_one, hι, Prod.fst_mul, Prod.snd_mul, one_mul]
end HilbertGaloisRepresentation.TraceIdentityLemmas
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open NumberField IsDedekindDomain Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
open UnitarySimilitudeShimura (RationalFiniteAdeles SplitE Far Over GLw KOs HFn hk conv subgroupFixedVectors trOn rt DoubleCosetFunctions HeckeIndicator₂ EigV IsResultantHeckeFunction qw)
open UnitarySimilitudeShimura.ParahoricTrace₂ (KPw)
open UnitarySimilitudeShimura.Cg (IsCommutingSplitting SplitProductSubgroup)
open HilbertGaloisRepresentation.A (CMQuaternionData)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.TraceIdentityLemmas
theorem trace_eq_trace_on_automorphicForms {Γ H A L : Type} [Group Γ] [Group H] [Group A] [Group L] (e : Γ ≃* H × A) (Δ : Subgroup Γ)
    (KH : Subgroup H) {K' : Subgroup A} (Φ : H → ℤ) {f : A → ℂ} (hf : IsComplexHeckeFunction K' f) {z : A} (hz : z ∈ Subgroup.center A)
    (K₀ : Subgroup L) (a : L →* H) (T : L → ℤ) (x y : H) (q : ℂ) (r : ℕ) {ρ : H →* Module.End ℂ (Γ → ℂ)}
    (hρ : ρ = (rt Γ).comp (jH e)) :
    trOn (DoubleCosetFunctions (KH.prod K') (Δ.map e.toMonoidHom)) (hk KH ((rt _).comp (MonoidHom.inl H A)) Φ *
      complexHeckeOperator K' ((rt _).comp (MonoidHom.inr H A)) (fun g => f (z⁻¹ * g)) *
      nw (hk K₀ (((rt _).comp (MonoidHom.inl H A)).comp a) T * ((rt _).comp (MonoidHom.inl H A)) x)
        (q • ((rt _).comp (MonoidHom.inl H A)) y) r) =
    trOn (DoubleCosetFunctions (K1 e KH K') Δ) (hk KH ρ Φ * rt _ (jA e z) * complexHeckeOperator K' ((rt _).comp (jA e)) f *
      nw (hk K₀ (ρ.comp a) T * ρ x) (q • ρ y) r) := by
  have h1 : Th e (hk K₀ (((rt _).comp (MonoidHom.inl H A)).comp a) T) = hk K₀ (ρ.comp a) T := by
    rw [hρ]; exact operatorTransport_hecke e K₀ ((MonoidHom.inl H A).comp a) T
  have h2 : ∀ x, Th e (((rt _).comp (MonoidHom.inl H A)) x) = ρ x := fun x => by rw [hρ]; exact operatorTransport_rightTranslation e _
  have h3 := map_auxOperator (Th e).toRingEquiv.toRingHom
  simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, AlgEquiv.coe_ringEquiv] at h3
  rw [← trOn_Th, map_mul, map_mul, operatorTransport_hecke, Th_hkc_eq_hkc, h3, map_mul, map_smul, h1, h2, h2, ← hρ]
  refine UnitarySimilitudeShimura.D.trOn_congr fun v hv => ?_
  have hc : ∀ k x, Commute (rt Γ (jA e k)) (ρ x) := fun k x => by
    rw [hρ]
    exact (Commute.map (e.injective (by rw [map_mul, map_mul, map_jH_eq_pair_one, map_jA_eq_one_pair]; simp)) (rt Γ) :
      Commute (rt Γ (jA e k)) (rt Γ (jH e x)))
  have hv' : nw (hk K₀ (ρ.comp a) T * ρ x) (q • ρ y) r v ∈ subgroupFixedVectors K' ((rt Γ).comp (jA e)) :=
    UnitarySimilitudeShimura.Hk.mem_subgroupFixedVectors₂.2 fun k hk' => by
      have h4 : Commute (rt Γ (jA e k)) (hk K₀ (ρ.comp a) T) := UnitarySimilitudeShimura.Cg.commute_hk_of_commute_rep _ _ fun g => (hc k (a g)).eq
      have := LinearMap.congr_fun (commute_auxOperator (h4.mul_right (hc k x)) ((hc k y).smul_right q) r).eq v
      rw [Module.End.mul_apply, Module.End.mul_apply,
        UnitarySimilitudeShimura.Hk.mem_subgroupFixedVectors₂.1 hv.1 (jA e k) (by rw [mem_K1, map_jA_eq_one_pair]; exact ⟨one_mem _, hk'⟩)] at this
      exact this
  simp only [Module.End.mul_apply]
  rw [hkc_translate_of_mem_center _ hf hz hv']
  rfl
theorem fin_idx {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] {K K₁ : Subgroup Γ}
    (ho : IsOpen (K : Set Γ)) (hc : IsCompact (K₁ : Set Γ)) : (K.subgroupOf K₁).FiniteIndex := by
  have : CompactSpace K₁ := isCompact_iff_compactSpace.1 hc
  have := Subgroup.quotient_finite_of_isOpen (K.subgroupOf K₁) (ho.preimage continuous_subtype_val)
  exact Subgroup.finiteIndex_of_finite_quotient
theorem cpt_comap {Γ Γ' : Type} [Group Γ] [Group Γ'] [TopologicalSpace Γ] [TopologicalSpace Γ'] (e : Γ ≃* Γ')
    (h : Continuous e.symm) {L : Subgroup Γ'} (hc : IsCompact (L : Set Γ')) :
    IsCompact (L.comap e.toMonoidHom : Set Γ) := by
  convert hc.image h
  ext x
  exact ⟨fun hx => ⟨e x, hx, e.symm_apply_apply x⟩, fun ⟨y, hy, h⟩ => by rw [← h]; simpa using hy⟩
end HilbertGaloisRepresentation.TraceIdentityLemmas
namespace HilbertGaloisRepresentation
open TraceIdentityLemmas
set_option maxHeartbeats 1000000 in
theorem ti (hT : TIb) (hC : ParahoricSphericalComparison) (hG : GdT) (hL : TraceChangeOfLevel) (hB : HilbertGaloisRepresentation.TwistedShimuraCohomology.FixedPointsViaConstantTerm) (hS : HilbertGaloisRepresentation.TwistedShimuraCohomology.StSoft) (_ : HilbertGaloisRepresentation.TwistedShimuraCohomology.LocalRootEigenvalues.Loc) :
    TraceIdentityAtPlace := by
  intro d s l _ c w h h' M v σ D a ϖ cw hsp hfar hK hgd hl hσ hD ha hϖ hcw
  have hyp : HilbertGaloisRepresentation.TwistedShimuraCohomology.Hyp d.K d.E₀ c.A.B 2 c.A.C {s, conjPlace d.K s} := ⟨d.base, one_lt_two, c.A.dat, d.unr⟩
  obtain ⟨-, -, g3, -, g5, -⟩ := hG d s c.A c.t c.KH c.KA c.K' w h h' c.spl hsp hfar c.similitudeGroupFacts₂
  obtain ⟨ca, cp, S, hI, hpH, hpA, SH⟩ := g3 a ha
  replace SH := SH hgd
  obtain ⟨top, -, inc, cz, -⟩ := hS d.K d.E₀ c.A.B 2 c.A.C _ hyp
  have := c.similitudeGroupFacts₂.top
  have hw := (cz w 1 hsp one_ne_zero).1
  obtain ⟨-, -, -, hcc, -⟩ := inc w (c.A.ψ w h h') hw
  obtain ⟨ho, hcp⟩ := c.T.small_isOpen_isCompact c.K c.sm
  have hp : ∀ δ, HilbertGaloisRepresentation.TwistedShimuraCohomology.cwG (c.A.ψ w h h') δ = localProjection s w (c.t.eG δ).1 := fun δ => by
    have e : δ = jH c.t.eG (c.t.eG δ).1 * jA c.t.eG (c.t.eG δ).2 :=
      c.t.eG.injective (by rw [map_mul, map_jH_eq_pair_one, map_jA_eq_one_pair]; simp)
    conv_lhs => rw [e, map_mul]
    exact (congrArg₂ (· * ·) (hpH _) (hpA _)).trans (mul_one _)
  have hι : ∀ g, c.t.eG ((c.t.iH.comp a) g) = (a g, 1) := fun g => map_jH_eq_pair_one c.t.eG _
  let J : HilbertGaloisRepresentation.TwistedShimuraCohomology.PointReduction₂.Inc (C := c.A.C) (c.A.ψ w h h') := ⟨c.t.iH.comp a, hI, fun g δ hδ => c.t.eG.injective (by
    rw [map_mul, map_mul, hι]
    exact Prod.ext (S.comm g _ (by rw [← hp, hδ])).eq (by simp)), hw⟩
  have SK := HilbertGaloisRepresentation.TwistedShimuraCohomology.TwistedLocalHeckeLift.splitting_of_goodAt hK J.inc J.comm
  have hK1 : IsCompact (K1 c.t.eG c.KH c.KA : Set c.A.G) := cpt_comap _ c.t.cG.2 (c.isOpenIsCompact.2.prod c.pair.isOpenIsCompactNormal.2.1)
  have hfi := fin_idx ho hK1
  have hle : c.K ≤ K1 c.t.eG c.KH c.KA := c.le
  have hn := c.pair.isOpenIsCompactNormal.2.2
  have hi0 := hfi.index_ne_zero
  have hdn : ∀ φ, HFn (K1 c.t.eG c.KH c.KA) φ → HFn c.K φ := fun φ hφ =>
    (hL _ _ _ ℚ ℚ 1 1 hle hfi inferInstance (fun _ => rfl) φ hφ).1
  have hq : ((qw w : ℚ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 (UnitarySimilitudeShimura.D.residueCard_ne_zero₆ w))
  obtain ⟨descentField1, hpc, -, hpow⟩ := g5 _ cw hq hcw
  obtain ⟨b1, b2, b3, b4⟩ := hB d.K d.E₀ c.A.B 2 c.A.C _ c.A.I c.T c.K w _ M v hyp c.sm hsp hK
  obtain ⟨hU, hKill⟩ := b1 D hD.hf
  obtain ⟨κ, hκ, hTI⟩ := hT d s l c w h h' M v a S hsp hfar hK hgd ha
  refine ⟨κ / ((c.K.subgroupOf (K1 c.t.eG c.KH c.KA)).index : ℂ), div_ne_zero hκ (Nat.cast_ne_zero.2 hi0),
    fun φ hφ j => ?_⟩
  have hΦ := UnitarySimilitudeShimura.Hk.conv_heckeFunction hφ (SH.heckeFunction_lift hD.hf)
  set Φ := conv c.KH φ (UnitarySimilitudeShimura.LocalHeckeLift.up (localProjection s w) a c.KH D) with hΦd
  have hT1 := fun z g => hfn_K1_tn (e := c.t.eG) hn hΦ z g
  have hTK := fun z g => hdn _ (hT1 z g)
  have hKl : ∀ z g, M.Kills v (tn c.t.eG c.KA Φ z g) := fun z g => by
    have h1 := hdn _ (hfn_K1_tn (e := c.t.eG) hn hφ z g)
    have h2 := (b2 _ _ h1 hU).2 (hKill hD.kill)
    rwa [HilbertGaloisRepresentation.TwistedShimuraCohomology.TwistedLocalHeckeLift.heckeLift_eq_lift_localComponent hI, conv_tn_up SK SH hp hι hφ hD.hf h1] at h2
  set z := scD s (LocalAlgebraAt c.A.B s) (SymplecticTransfer.unif s) ^ j
  have hlef := (c.pair.hf.2.eventually_all (l := atTop)).2 fun g _ =>
    c.X.twistedLefschetz c.K w _ M v _ σ c.sm hl (hTK z g) hσ
  filter_upwards [hlef, (b4 _ (hTK 1 ((1 : c.A.LocalAlgebraUnits) : c.A.LocalAlgebraUnits ⧸ c.KA))).2, eventually_gt_atTop 0] with r h1 h2 h3
  obtain ⟨u, c', hu⟩ := b3 r
  obtain ⟨-, -, hcz, -⟩ := g5 _ _ (pow_ne_zero r hq) (hpow r)
  obtain ⟨-, c₀, -, hc₀, huq⟩ := cz w _ hsp (pow_ne_zero r hq)
  have e1 : c' = jH c.t.eG (cw ^ r) := (huq c' (by rw [inv_pow]; exact hu.1)).trans (huq _ hcz).symm
  subst e1
  obtain ⟨F₀, hF₀⟩ := h2 u _ hu
  obtain ⟨F, hF, hE, hX⟩ := extension_constantTerm_tensor J hK hcc ho hcp c.t.eG S SH hle hp hι hΦ hTK hu
    ((huq _ hcz).symm ▸ hc₀ : c.t.iH (cw ^ r) ∈ _) (pow_mem descentField1 r) hF₀
  refine ⟨fun g => (M.twistedOrdinaryFixedPointCount v fun m => HilbertGaloisRepresentation.TwistedShimuraCohomology.ct c.K _ (tn c.t.eG c.KA Φ z g) (m * u⁻¹)) /
    ((c.K.subgroupOf (K1 c.t.eG c.KH c.KA)).index : ℚ), fun g hg => ?_, ?_⟩
  · have hgr : σ⁻¹ ^ r ∈ Gal d.K := pow_mem (inv_mem hσ.1) r
    have h4 := h1 g hg
    rw [(b4 _ (hTK z g)).1 (hKl z g) r u _ hu] at h4
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, eq_div_iff (Nat.cast_ne_zero.2 hi0), ← h4, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hL _ _ _ _ _ (c.X.R i) _ hle hfi (c.X.fd i _ c.sm) (c.X.comm i _ hgr) _ (hT1 z g)).2, mul_assoc,
      mul_comm (trOn _ _)]
    congr 2
    refine UnitarySimilitudeShimura.D.trOn_congr fun x hx => ?_
    refine (hk_K1_tn_apply (c.X.R i) hn hΦ z g (UnitarySimilitudeShimura.Hk.mem_subgroupFixedVectors₂.2 fun k hk' => ?_)).symm
    rw [← Module.End.mul_apply, ← c.X.comm i _ hgr, Module.End.mul_apply, UnitarySimilitudeShimura.Hk.mem_subgroupFixedVectors₂.1 hx k hk']
  · have hz : scG s (SymplecticTransfer.unif s) ^ j ∈ Subgroup.center (GLw s 2) := pow_mem (Subgroup.mem_center_iff.2 fun g =>
      Units.ext (Matrix.scalar_commute _ (fun _ => Commute.all _ _) g.val).eq.symm) j
    have h5 := hTI F j _ hF (hX z)
    have h6 := hC (H2 d s) (GLw s 2) c.t.Δ' d.K w (localProjection s w) a S c.KH c.K' D φ F _ r _ ϖ cw cp ca c.isOpenIsCompact.1 c.isOpenIsCompact.2
      c.pair.oc'.1 c.pair.oc'.2 SH (fun L o k => fin2_map c.t.eΓ
        (c.similitudeGroupFacts₂.fin _ (o.preimage c.t.cΓ.1) (cpt_comap _ c.t.cΓ.2 k)).1) hD hφ (isComplexHeckeFunction_shift_center c.pair.hf' (inv_mem hz)) h3
      (HilbertGaloisRepresentation.TwistedShimuraCohomology.TwistedParahoricLevel.isDiagFirstEntryValuation_of J hu) descentField1 hpc hϖ hF fun l hl => by
        have := hE l hl
        simp only [hΦd, SH.conv_up_r hD.hf hφ hl] at this
        exact this
    have hρ : ρH d s = (rt _).comp (jH c.t.eΓ) := MonoidHom.ext fun x =>
      congrArg (rt _) (c.t.eΓ.injective ((c.t.Γ_H x).trans (map_jH_eq_pair_one c.t.eΓ x).symm))
    have h7 := (h5.trans (congrArg (κ * ·) h6)).trans
      (congrArg (κ * ·) (trace_eq_trace_on_automorphicForms c.t.eΓ (D2 d) c.KH Φ c.pair.hf' hz _ a _ _ _ _ r hρ))
    rw [div_mul_eq_mul_div, div_eq_inv_mul]
    refine Eq.trans ?_ (congrArg _ h7)
    rw [← fs_mul]
    refine finsum_congr fun g => ?_
    push_cast
    ring
end HilbertGaloisRepresentation
end
end
