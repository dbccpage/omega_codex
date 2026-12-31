import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
import Gln.Functoriality.SmallRank.AutomorphicForms.StrongMultiplicityOne.ArchimedeanGroup
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathGeneralLinear.RestrictedProductLemma
import Gln.Functoriality.SmallRank.PadicGroups.GelfandKazhdan.WhittakerUniqueness
import Gln.Functoriality.SmallRank.PadicGroups.GelfandKazhdan.SphericalWhittaker
open NumberField Matrix Set Filter Topology MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.StrongMultiplicityOne₂
open SymplecticTransfer EisensteinContinuation.N
open AutomorphicRepresentationsGL (RP CP FiniteAdeles₄ GA Γ1 𝒩 scA aI tG pj finitePlaceEmbeddingGL ev)
open AutomorphicRepresentationsGL.Loc (cp Kf mem_Kf cp_jF_snd localComponent_finiteEmbedding_of_ne₂ gl_ext continuous_localComponent₂ eventually_localComponent_mem_integral₂ Kf_compact)
open AdelicSymplecticBasics (Pl Fv)
open FlathNumberField (AdeleRingProduct φK jG eR eC eV adelicMatrixHom₂)
open NumberFieldFlath (pjH)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def bx (m : Pl K → ℕ) : Set (GL (Fin n) (FiniteAdeles₄ K)) := {h | ∀ v, cp v h ∈ PrincipalCongruenceSubgroupGL v _ (m v)}
theorem isCompact_bx (m : Pl K → ℕ) : IsCompact (bx (n := n) m) := Kf_compact.of_isClosed_subset (by
    rw [bx, ofPred_forall]; exact isClosed_iInter fun v => (principalCongruenceSubgroupGL_compact _).isClosed.preimage (continuous_localComponent₂ v))
  fun g h => mem_Kf.2 fun v => principalCongruenceSubgroupGL_le₄ _ (h v)
variable (K n) in
def rpK : LocalHarmonicAnalysis.RestrictedProductData (Pl K) (fun v => GL (Fin n) (Fv K v)) (GL (Fin n) (FiniteAdeles₄ K)) where
  Kc v m := PrincipalCongruenceSubgroupGL v _ m
  CompactOpenSubgroupIsOpen _ := principalCongruenceSubgroupGL_open
  CompactOpenSubgroupIsCompact _ := principalCongruenceSubgroupGL_compact
  CompactOpenSubgroupBasis _ _ := exists_principalCongruenceSubgroupGL
  ev := cp
  ev_cont := continuous_localComponent₂
  emb v := (MonoidHom.snd _ _).comp (finitePlaceEmbeddingGL v)
  emb_cont v := continuous_snd.comp (NumberFieldFlath.continuous_finitePlaceEmbedding v)
  ev_emb := cp_jF_snd
  ev_ne v v' g h := localComponent_finiteEmbedding_of_ne₂ h g
  ext _ _ := gl_ext
  ae h := by simpa only [principalCongruenceSubgroupGL_zero] using eventually_localComponent_mem_integral₂ h
  box_cpt := isCompact_bx
  box_open m hm := by
    have e : bx m = (Kf K (Fin n) : Set _) ∩ ⋂ v ∈ {v | ¬ m v = 0}, cp v ⁻¹' (PrincipalCongruenceSubgroupGL v (Fin n) (m v) : Set (GL (Fin n) (Fv K v))) := by
      ext g; simp only [mem_inter_iff, mem_iInter]
      refine ⟨fun h => ⟨mem_Kf.2 fun v => principalCongruenceSubgroupGL_le₄ _ (h v), fun v _ => h v⟩, fun h v => ?_⟩
      by_cases hv : m v = 0
      · rw [hv, principalCongruenceSubgroupGL_zero]; exact mem_Kf.1 h.1 v
      · exact h.2 v hv
    exact (congrArg IsOpen e).mpr (NumberFieldFlath.Kf_open.inter (Set.Finite.isOpen_biInter hm fun v _ => (principalCongruenceSubgroupGL_open _).preimage (continuous_localComponent₂ v)))
  basis U hU := by
    obtain ⟨m, hm⟩ := exists_subset_nhds_of_isCompact (V := fun m : Pl K →₀ ℕ => bx (n := n) m)
      (directed_of_isDirected_le fun a b (h : a ≤ b) _ hg v => principalCongruenceSubgroupGL_anti (Finsupp.le_def.1 h v) (hg v)) (fun m => isCompact_bx m) (U := U) <| mem_nhdsSet_iff_forall.2 fun x hx => by
        obtain rfl : x = 1 := gl_ext fun v => by
          rw [map_one]
          refine Specializes.eq ?_
          rw [specializes_iff_pure, principalCongruenceSubgroupGL_basis.ge_iff]
          intro k _
          simpa using mem_iInter.1 hx (Finsupp.single v k) v
        exact hU
    exact ⟨m, m.hasFiniteSupport, hm⟩
theorem finiteAdelic_whittaker_functional_unique {Y : Type} [AddCommGroup Y] [Module ℂ Y] {τ : Representation ℂ (GL (Fin n) (FiniteAdeles₄ K)) Y} (a : Admis τ)
    (i : Irred τ) (u : IsUnitarizableSmooth τ) (Λ Λ' : Y →ₗ[ℂ] ℂ) (h : ∀ u, UniT u → ∀ y, Λ (τ u y) = (finiteAdeleAddChar (supA u.val) : ℂ) * Λ y)
    (h' : ∀ u, UniT u → ∀ y, Λ' (τ u y) = (finiteAdeleAddChar (supA u.val) : ℂ) * Λ' y) (h0 : Λ ≠ 0) : ∃ c : ℂ, Λ' = c • Λ := by
  have w : ∀ Λ : Y →ₗ[ℂ] ℂ, (∀ u, UniT u → ∀ y, Λ (τ u y) = (finiteAdeleAddChar (supA u.val) : ℂ) * Λ y) →
      (rpK K n).IsWhittakerAtEveryPlace (fun v => {u | UniT u}) (fun v u => psi v (supA u.val)) τ Λ := fun Λ h v u hu y => by
    have c : ∀ w a b, ev w ((finitePlaceEmbeddingGL v u).2.val a b) = (cp w (finitePlaceEmbeddingGL v u).2).val a b := fun _ _ _ => rfl
    show Λ (τ (finitePlaceEmbeddingGL v u).2 y) = (psi v (supA u.val) : ℂ) * Λ y
    rw [← finiteAdelicChar_update, show AutomorphicRepresentationsGL.upd v 0 (supA u.val) = supA (finitePlaceEmbeddingGL v u).2.val from AutomorphicRepresentationsGL.ext_ev fun w => by
      rw [← superdiagonalSum_map₂, show (finitePlaceEmbeddingGL v u).2.val.map (ev w) = (cp w (finitePlaceEmbeddingGL v u).2).val from rfl]
      by_cases e : w = v
      · subst e; rw [cp_jF_snd, AutomorphicRepresentationsGL.ev_update_self]
      · rw [localComponent_finiteEmbedding_of_ne₂ e, AutomorphicRepresentationsGL.ev_update_ne e]; simp]
    refine h _ (fun a b l => AutomorphicRepresentationsGL.ext_ev fun w => ?_) y
    rw [c, ← Matrix.map_apply (f := ev w), Matrix.map_one _ (map_zero _) (map_one _)]
    by_cases e : w = v
    · subst e; rw [cp_jF_snd]; exact hu a b l
    · rw [localComponent_finiteEmbedding_of_ne₂ e]; rfl
  exact (RestrictedProductData.restrictedProductWhittakerUniqueness_holds (rpK K n) _ _ (fun v => GelfandKazhdan.whittakerUniqueGL_holds v _ _ (psi_cont v) (psi_ne v)) (psi_unram.mono fun v hv 𝒲 h W a b c =>
    GelfandKazhdan.sphOneGL v n _ hv 𝒲 h.1 h.2 W a b fun k hk => c k (by rw [← principalCongruenceSubgroupGL_zero] at hk; exact hk)) Y τ a i u Λ (w Λ h) h0).1 Λ' (w Λ' h')
variable (K n) in
def eK [NeZero n] : Multiplicative ℝ × GG K n ≃ₜ* GA K (Fin n) where
  toFun z := scA (aI z.1.toAdd) * z.2.1
  invFun g := (.ofAdd (tG g), pj g)
  left_inv z := by
    have : tG (scA (aI z.1.toAdd) * z.2.1) = z.1.toAdd := by rw [AutomorphicRepresentationsGL.logNormDet_mul, AutomorphicRepresentationsGL.tG_scA_aI, AutomorphicRepresentationsGL.tG_eq_zero_of_mem_G1, add_zero]
    refine Prod.ext (congrArg Multiplicative.ofAdd this) (Subtype.ext (mul_left_cancel (a := scA (aI z.1.toAdd)) ?_))
    conv_lhs => rw [← this, AutomorphicRepresentationsGL.adelicScalar_mul_normOneProj]
  right_inv := AutomorphicRepresentationsGL.adelicScalar_mul_normOneProj
  map_mul' a b := by
    simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, AutomorphicRepresentationsGL.archimedeanScalarIdele_add, AutomorphicRepresentationsGL.adelicScalar_mul, Subgroup.coe_mul, mul_assoc]
    rw [← mul_assoc a.2.1, ← AutomorphicRepresentationsGL.adelicScalar_comm, mul_assoc]
  continuous_toFun := (AutomorphicRepresentationsGL.continuous_adelicScalar.comp (AutomorphicRepresentationsGL.continuous_archimedeanScalarIdele.comp (continuous_toAdd.comp continuous_fst))).mul
    (continuous_subtype_val.comp continuous_snd)
  continuous_invFun := (continuous_ofAdd.comp AutomorphicRepresentationsGL.continuous_logNormDet).prodMk AutomorphicRepresentationsGL.continuous_normOneProj
theorem uni {g : GA K (Fin n)} (h1 : IsArchimedeanUnitriangular g.1) (h2 : UniT g.2) : pjH g ∈ AdelicColumnRadical n K 1 ∧
    χK K (sA (pjH g)) = genericUnipotentCharacter g.1 * finiteAdeleAddChar (supA g.2.val) := by
  have u : UniT (jG g) := fun a b l => FlathNumberField.adeleRingProduct_ext (fun w => (h1.1 w a b l).trans (by simp [one_apply, apply_ite (eR w)]))
    (fun w => (h1.2 w a b l).trans (by simp [one_apply, apply_ite (eC w)]))
    ((h2 a b l).trans (by simp [one_apply, apply_ite Prod.snd]))
  have e : jH (pjH g) = jG g := by
    have := AutomorphicRepresentationsGL.normOneProj_coe (mk1 _ u.det)
    rw [show (mk1 _ u.det).1 = g from FlathNumberField.tG_jG_eq_self g] at this
    exact (congrArg jH this).trans (jH_mk1_eq_self _ _)
  refine ⟨mem_adelicColumnRadical.2 fun a b l => by
    rw [e]; exact (u a b (Fin.le_def.2 (by omega))).trans (by simp [one_apply, eq_comm]), ?_⟩
  rw [sA, e, χK_ap, trI, genericUnipotentCharacter, show (supA (jG g).val).2 = _ from (superdiagonalSum_map₂ (RingHom.snd (FlathNumberField.ArchimedeanCompletionProduct K) (FiniteAdeles₄ K)) _).symm,
    Finset.sum_congr rfl fun w _ => show (supA (jG g).val).1.1 w = _ from (superdiagonalSum_map₂ (eR w) _).symm,
    Finset.sum_congr rfl fun w _ => congrArg (fun z : ℂ => 2 * z.re)
      (show (supA (jG g).val).1.2 w = _ from (superdiagonalSum_map₂ (eC w) _).symm)]
  rfl
theorem cuspidal_of_mem_cuspidal_L2 {μ D Φ} (h : Φ ∈ C2 (Γ1 K (Fin n)) (𝒩 K (Fin n)) μ D) : HasVanishingConstantTerms₂ Φ := fun c hc => h.2.2.2 _ ⟨c, hc,
  Subgroup.ext fun u => by
  rw [mem_adelicUnipotentRadicalGL, Subgroup.mem_subgroupOf, AutomorphicRepresentationsGL.mem_adelicUnipotentRadical]
  refine ⟨fun h => ⟨fun w => h.map (eR w), fun w => h.map (eC w), h.map (RingHom.snd _ _)⟩, fun h a b hab => ?_⟩
  refine FlathNumberField.adeleRingProduct_ext (fun w => (h.1 w a b hab).trans ?_) (fun w => (h.2.1 w a b hab).trans ?_)
    ((h.2.2 a b hab).trans ?_) <;> simp only [Matrix.one_apply] <;> split_ifs <;> rfl⟩
theorem exSt [NeZero n] {μ : Measure (GG K n)} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D}
    (hD : IsFundamentalDomain (Γ1 K (Fin n)) D μ) : ∃ W, IsSeparatingEquivariantFunctional hD (eK K n) pjH W (· ∈ AdelicColumnRadical n K 1) (fun u => χK K (sA u))
      (𝒩 K (Fin n)) := by
  have q := qV (F := K) (n := n) 1
  have au : ∀ φ : C2S (Γ1 K (Fin n)) μ D ∅, Aut φ.1 := fun φ => ⟨φ.2.1, fun γ => φ.2.2.1 _ (mem_ΓL.2 ⟨γ, rfl⟩)⟩
  have it : ∀ φ : C2S (Γ1 K (Fin n)) μ D ∅, IntegrableOn (fun u : AdelicColumnRadical n K 1 => φ.1 (u.1 * 1) *
      starRingEnd ℂ (χK K (sA u.1))) (ColumnRadicalFundamentalDomain n K 1) (νV n K 1) := fun φ => q.integrableOn
    ((φ.2.1.comp (by fun_prop)).mul (Complex.continuous_conj.comp (χK_cont.comp (sA_cont.comp continuous_subtype_val))))
  let w : C2S (Γ1 K (Fin n)) μ D ∅ →ₗ[ℂ] ℂ :=
    { toFun := fun φ => AdelicPartialWhittaker (χK K) 1 φ.1 1
      map_add' := fun a b => by
        simp only [AdelicPartialWhittaker, Submodule.coe_add, Pi.add_apply, add_mul]; exact integral_add (it a) (it b)
      map_smul' := fun c a => by
        simp only [AdelicPartialWhittaker, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul, RingHom.id_apply] }
  obtain ⟨l, hl⟩ := (ambientHilbertEmbedding hD).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (EisensteinContinuation.N.hilbertEmbedding_injective _ hD))
  have e : ∀ φ, (w ∘ₗ l) (ambientHilbertEmbedding hD φ) = AdelicPartialWhittaker (χK K) 1 φ.1 1 := fun φ => congrArg w (LinearMap.congr_fun hl φ)
  have e' : ∀ g φ, (w ∘ₗ l) ((πB hD).ρ g (ambientHilbertEmbedding hD φ)) = AdelicPartialWhittaker (χK K) 1 φ.1 g := fun g φ =>
    (congrArg _ (π0_j _ hD g φ)).trans ((e _).trans (by simp only [AdelicPartialWhittaker, mul_one]; rfl))
  refine ⟨w ∘ₗ l, ⟨NumberFieldFlath.Γ1_fin, fun z => congrArg Prod.snd ((eK K n).symm_apply_apply z), NumberFieldFlath.locallyProfinite_GL_finiteAdeles, ?_,
    fun u hu φ => by rw [e', e, ← W_V psK (au φ) hu, mul_one]⟩, fun φ h z => Subtype.ext
      (W_inj psK (au φ) (cuspidal_of_mem_cuspidal_L2 h) NeZero.one_le (funext fun g => (e' g φ).symm.trans (z g)))⟩
  obtain ⟨Ω, o, hΩ⟩ := ConstantTermBlocks.SymplecticTransfer.IsQ.ae q
  refine ⟨_, o.image continuous_subtype_val, fun φ C h => ?_⟩
  rw [e]
  exact ConstantTermBlocks.SymplecticTransfer.IsQ.norm_le q (hΩ.mono fun u hu => by
    rw [norm_mul, Complex.norm_conj, χK_nrm, mul_one, mul_one]; exact h _ ⟨u, hu, rfl⟩)
end LocalHarmonicAnalysis.StrongMultiplicityOne₂
