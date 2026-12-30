import Gln.Functoriality.SmallRank.AutomorphicForms.FlathSymplectic.Lemmas
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathGeneralLinear.RestrictedProductLemma
import Gln.Functoriality.SmallRank.Adeles.ReductionTheory.SymplecticFiniteVolume
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormDecay.GeneralLinear
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.SplitCentre02
import Gln.Functoriality.SmallRank.Statements.MaassForms.GL2Hypotheses
section
open NumberField IsDedekindDomain Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal InnerProductSpace TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.RestrictedProductFlath
open SymplecticTransfer AdelicSymplecticBasics
open EisensteinContinuation.N ContinuousLinearMap HeckeIntegralRelation
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)}
section
variable {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
variable (F S0 ι) in
def restrictedProductGeneralLinear : RestrictedProductData (Pf F S0) (fun v => GL ι (Fv F v.1)) (GL ι (Af F S0)) where
  Kc v m := PrincipalCongruenceSubgroupGL v.1 ι m
  CompactOpenSubgroupIsOpen _ := principalCongruenceSubgroupGL_open
  CompactOpenSubgroupIsCompact _ := principalCongruenceSubgroupGL_compact
  CompactOpenSubgroupBasis _ _ := exists_principalCongruenceSubgroupGL
  ev v := GeneralLinearGroup.map (finiteAdeleEval v)
  ev_cont v := glMap_cont (continuous_finiteAdeleEval v)
  emb := embL
  emb_cont := continuous_finitePlaceEmbeddingGL
  ev_emb v g := (finitePlaceEmbeddingGL_spec v g).1
  ev_ne v v' g := (finitePlaceEmbeddingGL_spec v g).2 v'
  ext _ _ := finiteAdelicGL_ext
  ae h := by simpa only [principalCongruenceSubgroupGL_zero] using eventually_map_finiteAdeleEval_mem_integralGL h
  box_cpt := isCompact_adelicCongruenceGL
  box_open _ := isOpen_adelicCongruenceGL
  basis _ := exists_adelicCongruenceGL_subset_of_nhds_one
variable [Nonempty ι]
def tG (a : AdelicGL F S0 ι) : ℝ := Real.log (abDet a) / (Fintype.card (InfinitePlace F) * Fintype.card ι)
def realCentralElement (t : ℝ) : AdelicGL F S0 ι := (GeneralLinearGroup.scalar ι (eR F S0 t), 1)
theorem zG_map_add (s t : ℝ) : (realCentralElement (s + t) : AdelicGL F S0 ι) = realCentralElement s * realCentralElement t := by simp [realCentralElement, semilocalExp_add]
theorem splitCentre_mul_comm (t : ℝ) (a : AdelicGL F S0 ι) : realCentralElement t * a = a * realCentralElement t :=
  Prod.ext (GeneralLinearGroup.scalar_commute _ _) (by simp [realCentralElement])
theorem continuous_splitCentre : Continuous (realCentralElement : ℝ → AdelicGL F S0 ι) := by
  have : ∀ i j : ι, Continuous fun t : ℝ => (Matrix.scalar ι (eR F S0 t).val) i j := fun i j => by
    simp only [scalar_apply, diagonal_apply, eR]; split_ifs <;> fun_prop
  exact (cont_gl (fun i j => this i j) fun i j => (this i j).comp continuous_neg |>.congr fun t => by
    simp [← map_inv, eR]).prodMk continuous_const
def pG : AdelicGL F S0 ι →* G1 F S0 ι := MonoidHom.mk' (fun a => ⟨realCentralElement (-tG a) * a, mem_normOneAdelicGL_iff.2 (by
    rw [abDet_mul, realCentralElement, abDet_sc, tG, mul_neg, mul_div_cancel₀ _ dn_pos.ne']
    simp [finiteAdelicAbs_one, Real.exp_neg, Real.exp_log (abDet_pos a), (abDet_pos a).ne'])⟩) fun a b => Subtype.ext (by
  show realCentralElement (-tG (a * b)) * (a * b) = realCentralElement (-tG a) * a * (realCentralElement (-tG b) * b)
  rw [mul_assoc _ a, ← mul_assoc a, ← splitCentre_mul_comm, mul_assoc (realCentralElement _) a b, ← mul_assoc (realCentralElement (-tG a)), ← zG_map_add, tG, tG, tG, abDet_mul,
    Real.log_mul (abDet_pos a).ne' (abDet_pos b).ne', add_div, neg_add])
theorem normOneProjection_val₂ (a : AdelicGL F S0 ι) : (pG a).1 = realCentralElement (-tG a) * a := rfl
theorem continuous_normOneProjection₃ : Continuous (pG : AdelicGL F S0 ι → _) :=
  ((continuous_splitCentre.comp ((abDet_cont.log fun a => (abDet_pos a).ne').div_const _).neg).mul continuous_id).subtype_mk _
theorem pG_val_eq_self (g : G1 F S0 ι) : pG g.1 = g := Subtype.ext (by
  rw [normOneProjection_val₂, tG, mem_normOneAdelicGL_iff.1 g.2]; simp [realCentralElement, semilocalExp_zero])
def jR : GL ι (RR F S0) →* G1 F S0 ι := pG.comp (MonoidHom.inl _ _)
def finiteAdelicLiftGL : GL ι (Af F S0) →* G1 F S0 ι := pG.comp (MonoidHom.inr _ _)
theorem lift_iff {l : GL ι (Af F S0)} {g} : IsNormOneLift l g ↔ g = finiteAdelicLiftGL l := by
  have e : (finiteAdelicLiftGL l : G1 F S0 ι).1 = (GeneralLinearGroup.scalar ι (eR F S0 (-tl l)), l) := by
    show realCentralElement (-tG (1, l)) * (1, l) = _
    simp [realCentralElement, tG, tl, abDet, semilocalAbs_one]
  exact ⟨fun h => Subtype.ext (e ▸ Prod.ext (lift_eq h) h.1), fun h => by
    rw [h]; exact ⟨by rw [e], Real.exp (-tl l), Real.exp_pos _, by rw [e]; rfl⟩⟩
theorem flR : Fl (jR (F := F) (S0 := S0) (ι := ι)) finiteAdelicLiftGL where
  c1 := continuous_normOneProjection₃.comp (Continuous.prodMk_left 1)
  c2 := continuous_normOneProjection₃.comp (Continuous.prodMk_right 1)
  comm a b := by simp [jR, finiteAdelicLiftGL, ← map_mul]
  surj h := ⟨h.1.1, h.1.2, by simp [jR, finiteAdelicLiftGL, ← map_mul, pG_val_eq_self]⟩
  lg := (restrictedProductGeneralLinear F S0 ι).lgH
  nb J Jo := mem_of_superset ((Jo.preimage continuous_subtype_val.snd).mem_nhds J.one_mem)
    fun h hh => ⟨h.1.1, _, hh, by simp [jR, finiteAdelicLiftGL, ← map_mul, pG_val_eq_self]⟩
abbrev ΓS (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)) (ι : Type) [Fintype ι]
  [DecidableEq ι] [LinearOrder ι] := (ΓL F S0 ι).subgroupOf (G1 F S0 ι)
theorem Γ_fin (K : Set (G1 F S0 ι)) (hK : IsCompact K) : (K ∩ ΓS F S0 ι).Finite :=
  ((ΓL_inter (hK.image continuous_subtype_val)).preimage Subtype.val_injective.injOn).subset
    fun x hx => ⟨⟨x, hx.1, rfl⟩, hx.2⟩
instance (m : GeneralLinearMeasureData F S0 ι) : m.μ.IsHaarMeasure := m.haar
instance (m : GeneralLinearMeasureData F S0 ι) : m.μ.IsMulRightInvariant := unimodL m
variable {m : GeneralLinearMeasureData F S0 ι} {σ : Submodule ℂ (G1 F S0 ι → ℂ)}
abbrev piL (h : CuspRep (ΓS F S0 ι) (𝒩L F S0 ι) m.μ m.D σ) : URep (G1 F S0 ι) := hsURep h m.fd Γ_fin
theorem compactApproximateIdentity₂ (h : CuspRep (ΓS F S0 ι) (𝒩L F S0 ι) m.μ m.D σ) : CompactApproximateIdentity (ur (piL h)) m.μ :=
  compactApproximateIdentity_of_smoother h.1 m.fd Γ_fin (generalLinearFiniteVolume₂ F S0 ι m) (smL (e2Siegel F S0) ι m)
theorem specL (m : GeneralLinearMeasureData F S0 ι) : SpecAbs (ΓS F S0 ι) (𝒩L F S0 ι) m.μ m.D :=
  specAbs m.fd Γ_fin (generalLinearFiniteVolume₂ F S0 ι m) (smL (e2Siegel F S0) ι m)
theorem exists_smoothTensorDecomposition_cuspRep (h : CuspRep (ΓS F S0 ι) (𝒩L F S0 ι) m.μ m.D σ) :
    ∃ E ip, FlathSmoothTensorDecomposition flR.toGen2 (ur (piL h)) E ip :=
  exists_flathSmoothTensorDecomposition flR (piL h) (compactApproximateIdentity₂ h)
theorem exists_cuspFin_of_cuspRep (h : CuspRep (ΓS F S0 ι) (𝒩L F S0 ι) m.μ m.D σ) : ∃ ρ : CuspFin F S0 ι, ρ.m = m ∧ ρ.ρ = σ := by
  obtain ⟨E, ip, P⟩ := exists_smoothTensorDecomposition_cuspRep h
  obtain ⟨φ, h0, sm⟩ := exists_smooth h.1 m.fd flR.c2 flR.lg h.2.1
  obtain ⟨k, e, ι, s, hι⟩ := core h.1 m.fd flR.lg P φ sm
  obtain ⟨a, ha⟩ : ∃ a, ι a ≠ 0 := by
    by_contra! z
    exact h0 (Subtype.ext (by simp [← s, z]))
  exact ⟨{ m := m, ρ := σ, cusp := h, Y := _, π := _, smooth := P.adm.1, irr := P.irr, j := ι a
           j_mem := fun y => (hι a y).1, j_ne := ha
           j_eq := fun l g y e => by rw [lift_iff.1 e]; exact (hι a y).2.2 l }, rfl, rfl⟩
theorem cuspFin_iso_multiplicityRep (ρ : CuspFin F S0 ι) {E ip} (P : FlathSmoothTensorDecomposition flR.toGen2 (ur (piL ρ.cusp)) E ip) :
    AreIsomorphicRepresentations ρ.π (UnitaryMultiplicityRepresentation flR.toGen2 E (ur (piL ρ.cusp))) :=
  P.iso ρ.Y ρ.π ρ.smooth ρ.irr (jH ρ.cusp.1 ∘ₗ ρ.j.codRestrict _ ρ.j_mem) (fun e => ρ.j_ne (LinearMap.ext fun y =>
    congrArg Subtype.val (hilbertEmbedding_injective ρ.cusp.1 ρ.m.fd ((LinearMap.congr_fun e y).trans (map_zero _).symm)))) fun h y => by
    refine Eq.trans ?_ (π0_j ρ.cusp.1 ρ.m.fd _ _).symm
    exact congrArg (jH ρ.cusp.1) (Subtype.ext (ρ.j_eq h _ y (lift_iff.2 rfl)))
theorem cuspFin_local_decomposition (ρ : CuspFin F S0 ι) (v : Pf F S0) : ∃ c : LocComp ρ v, ∀ S : Finset ρ.Y, ∃ (k : ℕ)
    (ι' : Fin k → c.Y →ₗ[ℂ] ρ.Y) (q : Fin k → ρ.Y →ₗ[ℂ] c.Y),
    (∀ a g h x, EmbAt v g h → q a (ρ.π h x) = c.π g (q a x)) ∧ ∀ y ∈ S, ∑ a, ι' a (q a y) = y := by
  obtain ⟨E, ip, P⟩ := exists_smoothTensorDecomposition_cuspRep ρ.cusp
  obtain ⟨ipY, p1, p2, p3⟩ := unitz_of_rIso (cuspFin_iso_multiplicityRep ρ P) ⟨ip, P.pd.1, P.pd.2, P.inv⟩
  obtain ⟨⟨U, _, _, υ, u1, u2⟩, h2⟩ := smoothFlathProperty_holds _ _ _ _ ((restrictedProductGeneralLinear F S0 ι).fl2 v) _ ρ.π ipY (admissible_of_rIso (cuspFin_iso_multiplicityRep ρ P) P.adm)
    ρ.irr ⟨p1, p2⟩ p3
  obtain ⟨ipU, ipH, pk⟩ := h2 U υ u1 u2
  obtain ⟨T, hT, T0⟩ := (Submodule.ne_bot_iff _).1 u2
  refine ⟨{ Y := U, π := υ, smooth := pk.admU.1, irr := u1, j := T, j_ne := T0
            j_eq := fun g h y e => e.eq ▸ hT g y }, fun S => ?_⟩
  obtain ⟨k, ι', q, -, q1, -, -, q2⟩ := pk.split S
  exact ⟨k, fun a => (ι' a).1, q, fun a g h x e => e.eq ▸ q1 a g x, q2⟩
theorem memLp_two_of_continuous_of_bounded (m : GeneralLinearMeasureData F S0 ι) {f : G1 F S0 ι → ℂ} (c : Continuous f) (b : ∃ M, ∀ y, ‖f y‖ ≤ M) :
    MemLp f 2 (m.μ.restrict m.D) :=
  have : IsFiniteMeasure (m.μ.restrict m.D) := ⟨by simpa using generalLinearFiniteVolume₂ F S0 ι m⟩
  MemLp.of_bound c.aestronglyMeasurable b.choose (.of_forall b.choose_spec)
end
theorem flathLocalFactorGL_finitePart (n : ℕ) : FlathLocalFactorGL F S0 n := fun β ρ v => by
  classical
  choose c hc using fun i => cuspFin_local_decomposition (ρ i) v
  refine ⟨c, fun x hx => ?_⟩
  obtain ⟨s, hx'⟩ := fin_span x
  choose k ι q h1 h2 using fun i => hc i (s.image (· i))
  have key : ∑ a : ∀ i, Fin (k i), PiTensorProduct.map (fun i => ι i (a i)) (PiTensorProduct.map (fun i => q i (a i)) x) = x := by
    refine Submodule.span_induction ?_ (by simp) (fun a b _ _ p q => by simp only [map_add, Finset.sum_add_distrib, p, q])
      (fun c a _ p => by simp only [map_smul, ← Finset.smul_sum, p]) hx'
    rintro _ ⟨y, hy, rfl⟩
    simp only [PiTensorProduct.map_tprod]
    rw [← MultilinearMap.map_sum _ fun i a => ι i a (q i a (y i))]
    congr 1; funext i; exact h2 i _ (Finset.mem_image_of_mem _ hy)
  obtain ⟨a, ha⟩ : ∃ a : ∀ i, Fin (k i), PiTensorProduct.map (fun i => q i (a i)) x ≠ 0 := by
    by_contra! z
    exact hx (key.symm.trans (by simp [z]))
  refine ⟨_, ha, fun g h x' e => ?_⟩
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp, ← PiTensorProduct.map_comp]
  congr 2; funext i; exact LinearMap.ext fun y => h1 i _ _ _ y (e i)
theorem flathGL2_finitePart : MaassForm.FlathGL2 F S0 := fun ρ v => by
  obtain ⟨c, hc⟩ := cuspFin_local_decomposition ρ v
  refine ⟨c, fun x hx => ?_⟩
  obtain ⟨k, ι, q, h1, h2⟩ := hc {x}
  obtain ⟨a, ha⟩ : ∃ a, q a x ≠ 0 := by
    by_contra! z
    exact hx ((h2 x (Finset.mem_singleton_self _)).symm.trans (by simp [z]))
  exact ⟨q a, ha, h1 a⟩
theorem discrete_GL2_finitePart : MaassForm.GL2CuspidalDiscreteInnerProduct F S0 := fun φ h h0 => by
  obtain ⟨m⟩ := nonempty_LMeas F S0 (Fin 2)
  by_contra! z
  refine h0 (specL m φ ⟨h.1, h.2.2.1, memLp_two_of_continuous_of_bounded m h.1 h.2.1, h.2.2.2⟩ fun σ hσ ψ hψ => ?_)
  obtain ⟨ρ, rfl, rfl⟩ := exists_cuspFin_of_cuspRep hσ
  exact z ρ ψ hψ
theorem spec2 : MaassForm.GL2CuspidalSpectrumDiscrete F S0 := fun φ h h0 => by
  obtain ⟨ρ, ψ, hψ, ne⟩ := discrete_GL2_finitePart φ h h0
  obtain ⟨pr, hp⟩ := exists_equivariant_projection_lTwoClosure ρ.cusp.1 ρ.m.fd
  have c2 : ∀ f, MaassForm.IsBoundedCuspFormGL2 f → f ∈ C2 _ _ ρ.m.μ ρ.m.D := fun f hf => ⟨hf.1, hf.2.2.1, memLp_two_of_continuous_of_bounded ρ.m hf.1 hf.2.1, hf.2.2.2⟩
  obtain ⟨E, ip, P⟩ := exists_smoothTensorDecomposition_cuspRep ρ.cusp
  have sm : ∀ x, MaassForm.IsSmoothVectorGL2 (piL ρ.cusp) x → x ∈ OpenFixedVectors (ur (piL ρ.cusp)) finiteAdelicLiftGL := fun x hx =>
    mem_of_superset (hx.mem_nhds fun y hy => by rw [lift_iff.1 hy, map_one, map_one]; rfl) fun l hl => hl _ (lift_iff.2 rfl)
  refine ⟨ρ, ⟨piL ρ.cusp, pr, fun f y hf => (hp f (c2 f hf)).1 y, fun x hx s => ?_⟩,
    fun z => ne ((hp φ (c2 φ h)).2 z ψ hψ)⟩
  obtain ⟨q, q1, q2⟩ := fin1 P (cuspFin_iso_multiplicityRep ρ P) hx (sm x s)
  exact ⟨q, q1, fun x' l y s' hl => lift_iff.1 hl ▸ q2 x' (sm x' s') l⟩
end LocalHarmonicAnalysis.RestrictedProductFlath
end
end
section
open NumberField IsDedekindDomain Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal InnerProductSpace TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.RestrictedProductFlath
open SymplecticTransfer AdelicSymplecticBasics
open EisensteinContinuation.N ContinuousLinearMap HeckeIntegralRelation
section
variable {I : Type} [Fintype I] [DecidableEq I] {Hs : I → Type} [∀ i, Group (Hs i)] [∀ i, TopologicalSpace (Hs i)]
  {π : ∀ i, URep (Hs i)} {B : UnitaryContinuousRep (∀ i, Hs i)} {m : MultilinearMap ℂ (fun i => (π i).E) B.E}
  {G1 G2 : I → Type} [∀ i, Group (G1 i)] [∀ i, TopologicalSpace (G1 i)] [∀ i, Group (G2 i)]
  [∀ i, TopologicalSpace (G2 i)] [∀ i, IsTopologicalGroup (G2 i)] {j1 : ∀ i, G1 i →* Hs i} {j2 : ∀ i, G2 i →* Hs i}
theorem IsHilbertTensorProduct.fin2 (h : IsHilbertTensorProduct π B m) {f : ∀ i, Gen2 (j1 i) (j2 i)} (lg : ∀ i, HasCompactOpenSubgroupBasis (G2 i)) {Y : I → Type}
    [∀ i, AddCommGroup (Y i)] [∀ i, Module ℂ (Y i)] (τ : ∀ i, Representation ℂ (G2 i) (Y i))
    (P : ∀ i, ∃ E ip, FlathSmoothTensorDecomposition (f i) (ur (π i)) E ip ∧ AreIsomorphicRepresentations (τ i) (UnitaryMultiplicityRepresentation (f i) E (ur (π i)))) {x : B.E} (hx : x ≠ 0)
    (s : x ∈ OpenFixedVectors B (piJ j2)) : ∃ q : B.E →ₗ[ℂ] ⨂[ℂ] i, Y i, q x ≠ 0 ∧ ∀ x' ∈ OpenFixedVectors B (piJ j2), ∀ l,
      q (B.ρ (piJ j2 l) x') = PiTensorProduct.map (fun i => τ i (l i)) (q x') := by
  choose E ip P e he using P
  obtain ⟨q0, q1, q2⟩ := h.fin lg P (x := ⟨x, s⟩) fun z => hx (congrArg Subtype.val z)
  let c := PiTensorProduct.congr e
  obtain ⟨q, hq⟩ := LinearMap.exists_extend (c.symm.toLinearMap ∘ₗ q0)
  have hq' : ∀ x : OpenFixedVectors B (piJ j2), q x.1 = c.symm (q0 x) := LinearMap.congr_fun hq
  refine ⟨q, fun z => q1 ?_, fun x' s' l => ?_⟩
  · rw [hq' ⟨x, s⟩] at z
    exact c.symm.injective (z.trans c.symm.map_zero.symm)
  · rw [hq' ⟨x', s'⟩]
    refine (hq' (SmoothVectorRep _ _ l ⟨x', s'⟩)).trans (c.injective ?_)
    rw [q2, c.apply_symm_apply]
    obtain ⟨t, ht⟩ := c.surjective (q0 ⟨x', s'⟩)
    rw [← ht, c.symm_apply_apply]
    clear ht
    induction t using PiTensorProduct.induction_on with
    | smul_tprod r y => simp [c, he]
    | add a b p q => simp only [map_add, p, q]
end
theorem central {H : Type} [Group H] [TopologicalSpace H] (B : URep H) (y) (hy : y ∈ Subgroup.center H) :
    ∃ c : ℂ, ∀ x, B.ρ y x = c • x := WhittakerFunctionals.schur_op B ((ur B).L y) fun g x => by
  show (ur B).ρ y ((ur B).ρ g x) = (ur B).ρ g ((ur B).ρ y x)
  rw [← UnitaryContinuousRep.mul, ← UnitaryContinuousRep.mul, Subgroup.mem_center_iff.1 hy g]
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)}
theorem exists_m1 (ι : Type) [Fintype ι] [DecidableEq ι] [LinearOrder ι] : ∃ m : GeneralLinearMeasureData F S0 ι, m.μ m.D = 1 ∧
    MeasurableSet m.D ∧ ∀ ν, IsFundamentalDomain (ΓS F S0 ι) m.D ν := by
  obtain ⟨E, h1, h⟩ := exists_fd (ΓS F S0 ι)
  obtain ⟨⟨μ, hμ, -, -⟩⟩ := nonempty_LMeas F S0 ι
  have e0 : μ E ≠ 0 := (h _).measure_ne_zero (NeZero.ne _)
  have e1 : μ E ≠ ⊤ := (generalLinearFiniteVolume₂ F S0 ι ⟨μ, hμ, E, h _⟩).ne
  exact ⟨⟨(μ E)⁻¹ • μ, Measure.IsHaarMeasure.smul μ (ENNReal.inv_ne_zero.2 e1) (ENNReal.inv_ne_top.2 e0), E, h _⟩,
    by simp [ENNReal.inv_mul_cancel e0 e1], h1, h⟩
theorem exists_smoothTensorDecomposition_cuspFin {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] (ρ : CuspFin F S0 ι) :
    ∃ E ip, FlathSmoothTensorDecomposition flR.toGen2 (ur (piL ρ.cusp)) E ip ∧ AreIsomorphicRepresentations ρ.π (UnitaryMultiplicityRepresentation flR.toGen2 E (ur (piL ρ.cusp))) :=
  (exists_smoothTensorDecomposition_cuspRep ρ.cusp).imp fun E h => h.imp fun ip P => ⟨P, cuspFin_iso_multiplicityRep ρ P⟩
theorem mk_real {n : ℕ} {β : Blocks n} (ρ : ∀ i, CuspFin F S0 (β.B i)) {B : UnitaryContinuousRep (L1 F S0 β)} {M}
    (T : IsHilbertTensorProduct (fun i => piL (ρ i).cusp) B M) (x : B.E) (hx : x ≠ 0) (s : LSm (B.toURep T.nontriv T.irr) x) :
    ∃ q : B.E →ₗ[ℂ] ⨂[ℂ] i, (ρ i).Y, q x ≠ 0 ∧ ∀ x' (l : ∀ i, GL (β.B i) (Af F S0)) (y : L1 F S0 β),
      LSm (B.toURep T.nontriv T.irr) x' → (∀ i, IsNormOneLift (l i) (y i)) →
      q (B.ρ y x') = PiTensorProduct.map (fun i => (ρ i).π (l i)) (q x') := by
  have lf : ∀ {l} {y : L1 F S0 β}, (∀ i, IsNormOneLift (l i) (y i)) ↔ y = piJ (fun i => finiteAdelicLiftGL) l :=
    ⟨fun h => funext fun i => lift_iff.1 (h i), fun h i => lift_iff.2 (congrFun h i)⟩
  have sm : ∀ x, LSm (B.toURep T.nontriv T.irr) x → x ∈ OpenFixedVectors B (piJ fun i => finiteAdelicLiftGL) := fun x hx =>
    mem_of_superset (hx.mem_nhds fun y hy => by rw [lf.1 hy, map_one]; exact B.one x) fun l hl => hl _ (lf.2 rfl)
  obtain ⟨q, q1, q2⟩ := T.fin2 (fun i => flR.lg) (fun i => (ρ i).π) (fun i => exists_smoothTensorDecomposition_cuspFin (ρ i)) hx (sm x s)
  exact ⟨q, q1, fun x' l y s' hl => lf.1 hl ▸ q2 x' (sm x' s') l⟩
theorem e4Spec (n : ℕ) : E4Spec F S0 n := fun β f hf h0 => by
  choose m m1 m2 m3 using fun i => exists_m1 (F := F) (S0 := S0) (β.B i)
  obtain ⟨φ, p1, p2⟩ := find (Γ := fun i => ΓS F S0 (β.B i)) (𝒩 := fun i => 𝒩L F S0 (β.B i)) m1
    (fun i => specL (m i)) hf h0
  choose σ s1 s2 using p1
  choose ρ r1 r2 using fun i => exists_cuspFin_of_cuspRep (s1 i)
  obtain rfl : m = fun i => (ρ i).m := (funext r1).symm
  obtain rfl : σ = fun i => (ρ i).ρ := (funext r2).symm
  obtain ⟨B, M, pr, T, a1, a2, a3⟩ := realise m1 (fun i => (ρ i).m.fd) (fd_pi m2 m3 _) (fun i => Γ_fin)
    fun i => (ρ i).cusp
  exact ⟨ρ, ⟨B.toURep T.nontriv T.irr, pr, a1, a2, central _, mk_real ρ T⟩,
    fun z => p2 (a3 f (fun i => ⟨φ i, s2 i⟩) hf z)⟩
end LocalHarmonicAnalysis.RestrictedProductFlath
end
end
