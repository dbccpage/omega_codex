import Gln.Functoriality.SmallRank.AutomorphicForms.ThetaSeries.HeightFunction
import Gln.Functoriality.SmallRank.LFunctions.LocalSections.SphericalLine
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.UnipotentHaarMeasure
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.E6
open AdelicSymplecticBasics AdelicThetaCover LF AbstractUnfolding
section loc
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {χ : AddChar (Fv F v) Circle}
  {N : Mp n v χ} {P : Submodule ℂ (GL (Fin n) (Fv F v) → ℂ)} {f : N.G → GL (Fin n) (Fv F v) → ℂ} {b0 : ℝ}
theorem localFlatSection_eq_of_mem_maximalCompact (s : ℂ) {x : N.G} (hx : N.pr x ∈ Kv n v) : localFlatTwist N s f x = f x := by simp [localFlatTwist, localHeight_eq_one_of_mem_Kv hx]
theorem exists_level_localFlatSection (hf : IsSec N P 0 f) : ∃ J : Subgroup N.K', IsOpen (J : Set N.K') ∧
    ∀ k ∈ J, ∀ x, f (x * N.s k) = f x ∧ ∀ s, localFlatTwist N s f (x * N.s k) = localFlatTwist N s f x := by
  refine ⟨N.compactStabilizer f ⊓ (Kv n v).subgroupOf N.K', IsOpen.inter ((N.coe_compactStabilizer f).symm ▸ hf.2.2.2 : IsOpen (N.compactStabilizer f : Set N.K'))
    (isOpen_Kv.preimage continuous_subtype_val), fun k hk x => ?_⟩
  have h := (N.coe_compactStabilizer f).subset hk.1 x
  exact ⟨h, fun s => by rw [localFlatTwist, localFlatTwist, h, map_mul, N.projSection, localHeight_mul_of_mem_Kv _ (show k.1 ∈ Kv n v from hk.2)]⟩
theorem isSection_localFlatSection (hf : IsSec N P 0 f) (s : ℂ) : IsSec N P s (localFlatTwist N s f) := by
  obtain ⟨J, hJ, h⟩ := exists_level_localFlatSection hf
  refine ⟨fun x => P.smul_mem _ (hf.1 x), fun x => ?_, fun a b x => ?_,
    N.open_of_le hJ fun k hk x => (h k hk x).2 s⟩
  · rw [localFlatTwist, localFlatTwist, hf.2.1, map_mul, N.metaplectic_pr_zz_eq_one, one_mul, smul_neg]
  · have : ((‖a.val.det‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 a.det_ne_zero
    rw [localFlatTwist, localFlatTwist, hf.2.2.1, map_mul, map_mul, N.proj_auxMap_eq, N.proj_unipotentLift, localHeight_siegelParabolic_mul, rightTranslate_smul, smul_smul, smul_smul,
      Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (localHeight_pos₂ _).le, zero_add,
      Complex.cpow_add _ _ this]
    congr 1; ring
theorem holomorphic_localFlatSection (hf : IsSec N P 0 f) (hP : ∀ W ∈ P, ∃ C c D, WhittakerSupportBound₂ v b0 C c D W) :
    HolSec N P b0 1 fun s => localFlatTwist N s f := by
  obtain ⟨J, hJ, h⟩ := exists_level_localFlatSection hf
  refine ⟨fun s _ => by simpa using isSection_localFlatSection hf s, fun x a => ?_, ?_, fun ς _ => ?_⟩
  · refine Differentiable.differentiableOn ?_
    simp only [localFlatTwist, Pi.smul_apply, smul_eq_mul]
    exact (Differentiable.const_cpow differentiable_id (Or.inl (by exact_mod_cast (localHeight_pos₂ _).ne'))).mul_const _
  · have := N.open_of_le (f := fun x (s : {s : ℂ // b0 + 1 < (1 : ℤ) * s.re}) => localFlatTwist N s.1 f x) hJ
      fun k hk x => funext fun s => (h k hk x).2 s
    convert this using 1
    ext k
    exact ⟨fun h x => funext fun s => h s.1 s.2 x, fun h s hs x => congrFun (h x) ⟨s, hs⟩⟩
  · obtain ⟨T, -, h2⟩ := fin_lifts N hJ
    obtain ⟨C, c, D, -, hW⟩ := exists_common_whittakerSupportBound (b0 := b0) (ι := T) (W := fun t => f t.1) fun t => hP _ (hf.1 _)
    refine ⟨C, c, D, fun s _ x hx => ?_⟩
    obtain ⟨t, ht, j, hj, rfl⟩ := h2 x hx
    beta_reduce
    rw [localFlatSection_eq_of_mem_maximalCompact s hx, (h j hj t).1]; exact hW ⟨t, ht⟩
variable {𝔣 : Fam n v} {z : 𝔣.Z}
theorem mem_PP' {du : Bool} {W} (h : W ∈ PP du P) : ∃ W' ∈ P, W = fun a => W' (signedDualTwist du a) := by
  cases du
  · exact ⟨W, h, rfl⟩
  · obtain ⟨W', h, e⟩ := mem_dualWhittakerSpace.1 h
    exact ⟨W', h, e.symm⟩
theorem exists_WBd_of_le_whittakerModel (hF : StFlat N 𝔣) (h22 : WhittakerBoundGL 𝔣 χ) (hj : InJac 𝔣 χ) (ha : InAdm 𝔣) (he : InExpGL 𝔣)
    (hz : ∀ i, |(z i).re| ≤ b0) (hP : P ≤ 𝔣.FamilyWhittakerModel χ z) (du) : ∀ W ∈ PP du P, ∃ C c D, WhittakerSupportBound₂ v b0 C c D W := by
  intro W hW
  obtain ⟨Λ, hΛ⟩ := hj
  obtain ⟨W', h, rfl⟩ := mem_PP' hW
  obtain ⟨η, hη, rfl⟩ := (mem_whittakerModel_iff hΛ).1 (hP h)
  obtain ⟨ξ, hξ, rfl⟩ := hF.1 z η hη
  exact exists_WBd_of_flat h22 ha he hΛ du hξ hz
theorem whittakerSupportBound_of_spherical (hS : StSph N) (hd : DualCasselmanShalikaLaurent 𝔣 χ) (hB : InSchurBd n) (hD : InSchurDual n) (hj : InJac 𝔣 χ)
    (ha : InAdm 𝔣) (hc : CasselmanShalikaGL 𝔣 χ) (hG : 𝔣.Good χ) (hz : ∀ i, |(z i).re| ≤ b0) (hP : P ≤ 𝔣.FamilyWhittakerModel χ z) {du W}
    (hW : W ∈ PP du P) (hs : IsNormalizedSphericalGL W) : WhittakerSupportBound₂ v b0 1 0 (n * (n - 1) / 2) W := by
  obtain ⟨Λ, hΛ⟩ := hj
  obtain ⟨⟨x, hx, hx1⟩, ξ, hξ, hK, h0, hl, -⟩ := (hS hG.1).2 𝔣 hG.2 ha
  obtain ⟨⟨c0, e, -, hW0⟩, -⟩ := hc hG x hx Λ hΛ ξ hξ hK h0
  obtain ⟨W0, h1, h2⟩ := hW0 z
  have cs := (hd hG.1 hD).1 _ _ (y_ne hx1 z) h1
  have key : ∀ W ∈ P, IsNormalizedSphericalGL W → W = W0 := fun W hW hs => by
    obtain ⟨c, hc⟩ := sph_line hΛ (hl z) (hP hW) hs
    simp only [h2, ← mul_assoc] at hc
    have := hc 1
    rw [hs.1, cs.1.1, mul_one] at this
    funext a; rw [hc, ← this, one_mul]
  cases du
  · rw [key W hW hs]; exact WBd_of_isCasselmanShalika hB h1 _ (norm_y hx1 z) fun i => hz _
  · obtain ⟨W', h, rfl⟩ := mem_dualWhittakerSpace.1 hW
    have d := starGL_mem_integralGLSubgroup.2 (dSign_mem_integralGLSubgroup (n := n) (v := v))
    have e1 : ∀ a, W' a = dualWhittaker₂ W' (starGL (dSign n _) * starGL a) := fun a => by
      simp [dualWhittaker₂, starGL_mul, ← mul_assoc, dSign_sq]
    rw [key W' h ⟨?_, fun k hk => funext fun a => ?_⟩]
    · exact WBd_of_isCasselmanShalika hB cs.2 (fun i => -(z (𝔣.β.blk i)).re) (fun i => by
        rw [norm_inv, norm_y hx1, ← Real.rpow_neg (residueCard_pos₃ v).le]) fun i => by rw [abs_neg]; exact hz _
    · rw [e1, starGL_one, mul_one, ← hs.1]; simpa [rt] using congrFun (hs.2 _ d) 1
    · rw [rt, e1, e1 a, starGL_mul, ← mul_assoc]; exact congrFun (hs.2 _ (starGL_mem_integralGLSubgroup.2 hk)) _
end loc
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {κ : ℝ}
  {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n} {σ0 : Sigma0 F S0 n κ} {ℒ : LT S0 n} {M : Mps ψ n} {C : SemilocalMetaplecticCovers ψ n}
  {l : LeviMeasureData F S0 n} {ε : AdelicMetaplecticGroup C M → ℂ} {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)} {𝒰 : PMs S0 n} {du : Bool}
  {fv : LocalSectionTuple ψ M}
def flS (M : Mps ψ n) (fv : LocalSectionTuple ψ M) : LocalSectionFamilies M := fun v s => localFlatTwist (M v) s (fv v)
theorem exists_par (I : InputsEis ψ m σ0 ℒ M C l ε) (hρ : l.Cusp ρ) (h𝒰 : IsCompL ψ l ρ 𝒰) :
    ∃ (p : GenericLocalParameters ψ 𝒰) (b0 : ℝ), (∀ v i, |(p.z v i).re| ≤ b0) ∧
      ∀ v, (∃ W ∈ 𝒰 v, IsNormalizedSphericalGL W) → (p.fam v).Unr := by
  have : ∀ v : Pf F S0, ∃ (𝔣 : Fam n v.1) (z : 𝔣.Z), 𝒰 v ≤ 𝔣.FamilyWhittakerModel (ψ.loc v) z ∧
      ((∃ W ∈ 𝒰 v, IsNormalizedSphericalGL W) → 𝔣.Unr) := fun v => by
    obtain ⟨-, -, hg, hs, -⟩ := I.loc v
    by_cases h : ∃ W ∈ 𝒰 v, IsNormalizedSphericalGL W
    · obtain ⟨W, hW, h⟩ := h
      obtain ⟨𝔤, h1, z, h2⟩ := hs.2.1 _ (h𝒰.1 v).1 ⟨W, hW, fun e => by simpa [e] using h.1, h.2⟩
      exact ⟨𝔤, z, hg _ _ _ (h𝒰.1 v).1 (h𝒰.1 v).2 h2, fun _ => h1⟩
    · obtain ⟨𝔤, -, z, h2⟩ := hs.1 _ (h𝒰.1 v).1
      exact ⟨𝔤, z, hg _ _ _ (h𝒰.1 v).1 (h𝒰.1 v).2 h2, fun a => absurd a h⟩
  choose 𝔣 z h1 h2 using this
  let T := (show {v | ¬ _}.Finite from h𝒰.2.1).toFinset
  have p : ∀ v, 0 ≤ ∑ i, |(z v i).re| := fun v => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨⟨𝔣, z, h1⟩, 1 / 2 + ∑ v ∈ T, ∑ i, |(z v i).re|, fun v i => ?_, h2⟩
  by_cases h : ∃ W ∈ 𝒰 v, IsNormalizedSphericalGL W
  · exact (((I.flath ρ hρ).2 𝒰 h𝒰).2 v _ _ (h2 v h) (h1 v) h i).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun v _ => p v))
  · have a : |(z v i).re| ≤ ∑ i, |(z v i).re| :=
      Finset.single_le_sum (f := fun i => |(z v i).re|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have b := Finset.single_le_sum (f := fun v => ∑ i, |(z v i).re|) (fun v _ => p v)
      (show v ∈ T from (Set.Finite.mem_toFinset _).2 h)
    show |(z v i).re| ≤ _
    linarith
theorem globSec (P : TransferHypotheses₂ ψ m σ0 ℒ M) (I : InputsEis ψ m σ0 ℒ M C l ε) (L : LocAll ψ M)
    (hρ : l.Cusp ρ) (h𝒰 : IsCompL ψ l ρ 𝒰) (hf : LocSec ψ M 𝒰 du fv) :
    ∃ b0, GlobSec M (fun v => if du then dualP (𝒰 v) else 𝒰 v) b0 1 (flS M fv) := by
  obtain ⟨p, b0, hz, hu⟩ := exists_par I hρ h𝒰
  have J := fun v => (P.2.2.1.2.2.2.2.2 v).2 (p.fam v)
  refine ⟨b0, fun v => ⟨holomorphic_localFlatSection (hf.1 v) (exists_WBd_of_le_whittakerModel ((L v).1.2.2 _).1 ((L v).2.1.2 _).2 (J v).1 (J v).2.1
    (J v).2.2.1 (hz v) (p.le v) du), fun W hW => ?_⟩, ?_⟩
  · obtain ⟨W', h, rfl⟩ := mem_PP' (du := du) hW
    intro u hu a
    obtain ⟨u', h1, h2, h3⟩ := twd_unipotent_mul du hu
    beta_reduce
    rw [h3, (h𝒰.1 v).2 W' h u' h1, h2]
  filter_upwards [hf.2, h𝒰.2.1] with v h h'
  refine ⟨h.1, fv v 1, h.2.1, whittakerSupportBound_of_spherical (L v).1.2.1 ((L v).2.2.1 _).1 P.2.2.1.2.1 P.2.2.1.2.2.1 (J v).1
    (J v).2.1 (J v).2.2.2.2.1 ⟨h.1, hu v h'⟩ (hz v) (p.le v) (du := du) ((hf.1 v).1 1) h.2.1, fun s _ k => ?_⟩
  rw [flS, localFlatSection_eq_of_mem_maximalCompact s (by rw [Mp.projSection, ← ((M v).good h.1).1]; exact k.2), ← h.2.2 1 k, one_mul]
theorem fin_part (P : TransferHypotheses₂ ψ m σ0 ℒ M) (I : InputsEis ψ m σ0 ℒ M C l ε) (L : LocAll ψ M)
    (hwb : StWBdd ψ σ0 m) (h35 : ∀ b0, LocalL1NormBound ψ M b0) {σ 𝒲} (hσ : InT ψ m σ0 σ) (h𝒲 : IsComp ψ m σ 𝒲)
    (hρ : l.Cusp ρ) (h𝒰 : IsCompL ψ l ρ 𝒰) (hf : LocSec ψ M 𝒰 du fv) {W} (hW : IsPureWhittakerTensorSp 𝒲 W) {Φ} (hΦ : IsPureSchwartzTensor Φ)
    {c} (hc : IsIwasawaConstant (F := F) S0 n c) {β} (hβ : IsBruhatFunction₃ β) : ∃ X : ℝ, ∀ s : ℂ, X < s.re →
      (∀ v, iwasawaLOneNorm n v.1 (fun g => W v g * wPhi (M v) (Φ v) (localFlatTwist (M v) s (fv v)) g) < ⊤) ∧
      Multipliable (fun v => Zeta (M v) (W v) (Φ v) (localFlatTwist (M v) s (fv v))) ∧
      Continuous (wF M Φ (flS M fv) s) ∧
      Integrable (fun g => (β g : ℂ) * wF M Φ (flS M fv) s g) (haarAny _) ∧
      ∫ g, (β g : ℂ) * wF M Φ (flS M fv) s g * finprodLocalFunctions W g ∂haarAny _ =
        c.toReal * ∏' v, Zeta (M v) (W v) (Φ v) (localFlatTwist (M v) s (fv v)) := by
  obtain ⟨b0, hG⟩ := globSec P I L hρ h𝒰 hf
  refine ⟨b0 + n + 1, fun s hς => ?_⟩
  have hς' : b0 + 1 < s.re := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have es : ((1 : ℤ) : ℂ) * s.re + s.im * Complex.I = s := by simp
  have hs' : b0 + 1 < (1 : ℤ) * s.re := by simpa using hς'
  obtain ⟨T, hT⟩ := wF_good hG hΦ
  obtain ⟨T', hT'⟩ := sph_off hW.2
  obtain ⟨B, -, -, hB⟩ := h35 b0 _ 1 _ Φ s.re (.inl rfl) hς hG hΦ
  obtain ⟨hb, C', hC⟩ := hwb σ 𝒲 hσ h𝒲 W hW
  obtain ⟨K, hK, hL⟩ := wF_L1 P.1.adelicIwasawaIntegration₂ (h35 b0) (.inl rfl) hς hG hΦ
  have cF : Continuous (wF M Φ (flS M fv) s) := by
    have := (wF_cont hG hΦ (.inl rfl) hς').comp (Continuous.prodMk_right s.im)
    simpa only [Function.comp_def, es] using this
  have cW : ∀ v, Continuous (W v) := fun v =>
    ((h𝒲.1 v).1.2.2.1 _ (hW.1 v)).isLocallyConstant.continuous
  have cw : ∀ v, Continuous (wPhi (M v) (Φ v) (flS M fv v s)) := fun v => by
    have := (wPhi_cont (hG.1 v).1 (Φ v) (.inl rfl) hς').comp (Continuous.prodMk_right s.im)
    simpa only [Function.comp_def, es] using this
  have hi : Integrable (fun g => (β g : ℂ) * wF M Φ (flS M fv) s g) (haarAny _) :=
    ⟨((Complex.continuous_ofReal.comp hβ.1).mul cF).aestronglyMeasurable, by
      have := hL β hβ s.im
      rw [es] at this; exact this.trans_lt hK.lt_top⟩
  have h1 : ∀ v, iwasawaLOneNorm n v.1 (fun g => W v g * wPhi (M v) (Φ v) (flS M fv v s) g) ≠ ⊤ := fun v =>
    (hb v).elim fun C hC => ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hB v s (by simp)))) (nrm_mul hC)
  have ho := hT'.mul (hT s hs')
  have e : ∀ g, (β g : ℂ) * wF M Φ (flS M fv) s g * finprodLocalFunctions W g =
      β g * finprodLocalFunctions (fun v x => W v x * wPhi (M v) (Φ v) (flS M fv v s) x) g := fun g => by
    rw [hT'.fp_mul (hT s hs'), wF_eq]; ring
  have hi' := hi.mul_bdd (continuous_finprodLocalFunctions hT' cW).aestronglyMeasurable (ae_of_all _ hC)
  simp only [e] at hi' ⊢
  obtain ⟨i1, i2⟩ := hc.int hβ (continuous_finprodLocalFunctions ho fun v => (cW v).mul (cw v)).measurable
    (fun x hx g => finprod_congr fun v => by
      beta_reduce
      rw [spMap_mul, (h𝒲.1 v).2 _ (hW.1 v) _ (spMap_evf_mem_unipotentRadicalSp hx v),
        wPhi_N ((hG.1 v).1.1 s hs') (hG.1 v).2 _ (spMap_evf_mem_unipotentRadicalSp hx v),
        mul_mul_mul_comm, inv_mul_cancel₀ (Circle.coe_ne_zero _), one_mul]) hi'
  have hp := fp_int ho (fun v => (cW v).mul (cw v)) h1 i1
  exact ⟨fun v => (h1 v).lt_top, hp.multipliable, cF, hi, by rw [i2, ← hp.tprod_eq]; rfl⟩
theorem absDet_leviUnipotentRadical (u : LeviUnipotentRadical F S0 n) : abDet u.1 = 1 := by
  rw [abDet, (mem_adelicRadicalGL_iff.1 u.2).1.det, (mem_adelicRadicalGL_iff.1 u.2).2.det, semilocalAbs_one, finiteAdelicAbs_one, one_mul]
theorem sectionWhittakerValue_flatSection (s : ℂ) (f : AdelicMetaplecticGroup C M → ℂ) (x : AdelicMetaplecticGroup C M) :
    Wh C M l (fl C M s f) x = (AdelicIwasawaHeight (prH C M x) : ℂ) ^ s * Wh C M l f x := by
  simp only [Wh, WL, fl, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  have := adelicHeight_siegelParabolic_mul (u.1 * 1) (one_mem _) (prH C M x)
  rw [mul_one (mA _), mul_one u.1, absDet_leviUnipotentRadical, one_mul] at this
  simp only [metaplecticProjection_mul, metaplecticProjection_leviLift, mul_one, this]; ring
theorem exists_lift (g : GA F S0 n) : ∃ x : AdelicMetaplecticGroup C M, prH C M x = g ∧ x.1 = C.lift g.1 := by
  obtain ⟨x, hx⟩ := exists_Ghf (M := M) g.2
  exact ⟨(C.lift g.1, x), Prod.ext (semilocalCover_proj_lift _) hx, rfl⟩
theorem cpow_prod {ι : Type} (T : Finset ι) {a : ι → ℝ} (h : ∀ i, 0 ≤ a i) (s : ℂ) :
    ((∏ i ∈ T, a i : ℝ) : ℂ) ^ s = ∏ i ∈ T, (a i : ℂ) ^ s := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (h i) (Finset.prod_nonneg fun i _ => h i), ih]
theorem w_split {f FR} (hp : IsPureSection ψ M C l f FR fv) (hf : LocSec ψ M 𝒰 du fv) (ΦR) {Φ} (hΦ : IsPureSchwartzTensor Φ)
    (s : ℂ) (x : AdelicMetaplecticGroup C M) : ωH C M ΦR Φ x (eA n F) * Wh C M l (fl C M s f) x =
      (ωR C ΦR x.1 (eA n F) * (AdelicIwasawaHeight ((prH C M x).1, 1) : ℂ) ^ s * FR x.1) *
        wF M Φ (flS M fv) s (prH C M x).2 := by
  have ee : ∀ v : Pf F S0, (fun i => toV v.1 (eA n F i)) = eA n (Fv F v.1) := fun v =>
    funext fun i => by simp only [eA]; split_ifs <;> simp
  have ae : ∀ᶠ v in cofinite, ((M v).ω (x.2.1.2 v) (Φ v)).1 (eA n _) = 1 ∧ fv v (x.2.1.2 v) 1 = 1 ∧
      LocalIwasawaHeight (spMap (finiteAdeleEval v) (prH C M x).2) = 1 := by
    filter_upwards [hf.2, hΦ, ae_s x, eventually_localHeight_eq_one (prH C M x).2] with v h1 h2 ⟨k, h3⟩ h4
    refine ⟨?_, by rw [h3, ← one_mul ((M v).s k), h1.2.2, h1.2.1.1], h4⟩
    rw [h3, ((M v).good h1.1).2.2.2 k _ h2, h2, integralVectorIndicator, if_pos]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by simp only [eA]; split_ifs <;> simp
  let T := (show {v | ¬ _}.Finite from ae).toFinset
  have hT : ∀ v, v ∉ T → _ := fun v hv => not_not.1 fun h => hv ((Set.Finite.mem_toFinset _).2 h)
  have ew : ∀ v, wPhi (M v) (Φ v) (flS M fv v s) (spMap (finiteAdeleEval v) (prH C M x).2) =
      ((M v).ω (x.2.1.2 v) (Φ v)).1 (eA n _) *
        ((LocalIwasawaHeight (spMap (finiteAdeleEval v) (prH C M x).2) : ℂ) ^ s * fv v (x.2.1.2 v) 1) := fun v => by
    rw [← proj_finite_component_eq, flS, weilWhittakerProduct_proj _ _ (isSection_localFlatSection (hf.1 v) s).2.1]; rfl
  have fp : ∀ {X : Type} [CommMonoid X] (a : Pf F S0 → X), (∀ v, v ∉ T → a v = 1) →
      ∏ᶠ v, a v = ∏ v ∈ T, a v := fun a h =>
    finprod_eq_prod_of_mulSupport_subset _ fun v hv => by_contra fun hc => hv (h v hc)
  rw [sectionWhittakerValue_flatSection, hp, adelicHeight_eq_semilocal_mul_finprod, ωH, wF]
  simp only [ee, ew]
  rw [fp _ fun v hv => (hT v hv).1, fp _ fun v hv => (hT v hv).2.1, fp _ fun v hv => (hT v hv).2.2,
    fp _ fun v hv => by rw [(hT v hv).1, (hT v hv).2.1, (hT v hv).2.2]; simp,
    Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (adelicHeight_pos _).le
      (Finset.prod_nonneg fun v _ => (localHeight_pos₂ _).le), cpow_prod _ fun v => (localHeight_pos₂ _).le]
  simp only [Finset.prod_mul_distrib]; ring
theorem w_split' {f FR} (hp : IsPureSection ψ M C l f FR fv) (hf : LocSec ψ M 𝒰 du fv) (ΦR) {Φ} (hΦ : IsPureSchwartzTensor Φ)
    (s : ℂ) (g : GA F S0 n) : ∃ x : AdelicMetaplecticGroup C M, prH C M x = g ∧ ωH C M ΦR Φ x (eA n F) * Wh C M l (fl C M s f) x =
      (ωR C ΦR (C.lift g.1) (eA n F) * (AdelicIwasawaHeight (g.1, 1) : ℂ) ^ s * FR (C.lift g.1)) * wF M Φ (flS M fv) s g.2 := by
  obtain ⟨x, h1, h2⟩ := exists_lift (C := C) (M := M) g
  exact ⟨x, h1, by rw [w_split hp hf ΦR hΦ, h1, h2]⟩
end SymplecticTransfer.E6
