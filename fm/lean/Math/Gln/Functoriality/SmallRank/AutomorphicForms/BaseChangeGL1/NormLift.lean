import Gln.Functoriality.SmallRank.AutomorphicForms.BaseChangeGL1.StrongMultiplicityOne
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.HasseNormTensor
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.CompatibleSystems
import Gln.Functoriality.SmallRank.AutomorphicForms.ArthurClozel.StrongLifting
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.GL1Characters
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.BaseChangeRankOne
open AutomorphicRepresentationsGL AdelicSymplecticBasics WeilDeligneTheory WeilDeligneTheory.F CharactersWithLocalConditions AutomorphyLiftingStatement
open AutomorphicComparison (Rp GLv ParabolicInducedSpace IsSubquotientRep Quo)
section loc
variable {x y : Pt}
def nmP (x y : Pt) (h : x.k ≤ y.k) : y.Kˣ →* x.Kˣ := letI := (incl h).toAlgebra; Units.map (nmL x.v y.v)
theorem ovP (h : x.IsLocalExtension y) : letI := (incl h.1).toAlgebra; y.v ∈ placesOver₃ y.k x.v :=
  letI := (incl h.1).toAlgebra; mem_placesOver_iff₃.2 (WeilDeligneTheory.F.liesOver_inclusion_of_le h)
theorem nmP_coe_eq_norm (h : x.IsLocalExtension y) (b) : (nmP x y h.1 b : x.K) = x.nm y b := by
  let _ := (incl h.1).toAlgebra
  obtain ⟨f, hf⟩ := exists_completion_hom_of_mem_plOv (ovP h)
  rw [WeilDeligneTheory.F.localNorm_eq₂ h.1 hf, ← localNorm_eq hf]; rfl
theorem continuous_nmP (h : x.IsLocalExtension y) : Continuous (nmP x y h.1) :=
  letI := (incl h.1).toAlgebra; Continuous.units_map _ (continuous_localNorm (ovP h))
theorem norm_nmP_eq_qv_zpow (h : x.IsLocalExtension y) {b : y.Kˣ} {j : ℤ} (e : ‖b.val‖ = SymplecticTransfer.qv y.v ^ j) :
    ‖(nmP x y h.1 b).val‖ = SymplecticTransfer.qv x.v ^ (relativeResidueDegree₂ x.k y.k x.P * j) := by
  obtain ⟨s, f, -, q, d, -⟩ := wlf.weil.sub x y h
  obtain ⟨w, rfl⟩ := wlf.rc.surj y b
  have hw : w.1 ∈ x.W := (s.le w.2).1
  have := (SymplecticTransfer.norm_of_val _ (wlf.rc.val y w)).symm.trans e
  rw [zpow_right_inj₀ (SymplecticTransfer.residueCard_pos₃ _) (SymplecticTransfer.one_lt_residueCard₇ _).ne'] at this
  rw [nmP_coe_eq_norm h, ← wlf.rc.norm x y h ⟨w, hw⟩ w rfl, SymplecticTransfer.norm_of_val _ (wlf.rc.val x _), d _ w.2, this,
    GaloisRepresentationBasics.relativeResidueDegree_eq_of_pow (k' := y.k) (f := f) (by rw [← q, Pt.q, h.2])]
theorem ur_norm_of_ur (h : x.IsLocalExtension y) {c : x.Kˣ →* ℂˣ} (u : IsUnramifiedLocalChar (v := x.v) c) : IsUnramifiedLocalChar (v := y.v) (c.comp (nmP x y h.1)) ∧
    c (nmP x y h.1 (SymplecticTransfer.unif y.v)) = c (SymplecticTransfer.unif x.v) ^ relativeResidueDegree₂ x.k y.k x.P :=
  ⟨fun b hb => u _ (by simpa using norm_nmP_eq_qv_zpow h (b := b) (j := 0) (by simpa using hb)),
    (u.val (k := relativeResidueDegree₂ x.k y.k x.P) (by
      simpa using norm_nmP_eq_qv_zpow h (j := -1) ((SymplecticTransfer.norm_unif _).trans (_root_.zpow_neg_one _).symm))).trans (zpow_natCast _ _)⟩
end loc
variable {k k' : Fld} [NumberField k] [NumberField k']
def heckeCharCompNorm (h : k ≤ k') (χ : Hecke k) : Hecke k' := letI := (incl h).toAlgebra; χ.nm k'
theorem lePt (h : k ≤ k') (P hP) : (ptk k P hP).IsLocalExtension (ptk k' P hP) := ⟨h, rfl⟩
theorem heckeCharCompNorm_loc (h : k ≤ k') (χ : Hecke k) (P hP) : (heckeCharCompNorm h χ).loc (ptk k' P hP).v =
    (χ.loc (ptk k P hP).v).comp (nmP (ptk k P hP) (ptk k' P hP) h) :=
  letI := (incl h).toAlgebra; MonoidHom.ext fun b => χ.hecke_norm_local (L := k') (ovP (lePt h P hP)) b
theorem eq_heckeCharCompNorm_of_weak_lift (h : k ≤ k') {χ : Hecke k} {χ' : Hecke k'} {B} (H : ∀ P hP, Off B P → ∃ (t t' : Fin 1 → ℂ) (ρ' : _),
    One ρ' (χ'.loc (ptk k' P hP).v) ∧ HeckeM (χ.cusp.loc (ptk k P hP).v) t ∧ HeckeM ρ' t' ∧
      (ms t).map (· ^ relativeResidueDegree₂ k k' P) = ms t') : χ' = heckeCharCompNorm h χ := by
  refine strong_multiplicity_one_heckeChar ((LB.PrimesOverFinset₂ k' B).eventually_cofinite_notMem.mono fun w hw => ?_)
  obtain ⟨t, t', ρ', o, a, b, e⟩ := H _ (ptV k' w).max (LB.not_mem_badPlaces_iff.1 hw)
  rw [← show (ptk k' _ (ptV k' w).max).v = w from IsDedekindDomain.HeightOneSpectrum.ext (ptV k' w).ov, heckeCharCompNorm_loc]
  obtain ⟨a1, a2⟩ := ((one_loc χ _).hecke (χ.loc_cont _) t).1 a
  obtain ⟨b1, b2⟩ := (o.hecke (χ'.loc_cont _) t').1 b
  have n := ur_norm_of_ur (lePt h _ (ptV k' w).max) a1
  refine b1.ext n.1 (Eq.trans (Units.ext ?_) n.2.symm)
  have e' : t' 0 = t 0 ^ relativeResidueDegree₂ k k' (ptV k' w).P := by simpa [ms] using e.symm
  exact b2.symm.trans (e'.trans ((congrArg (· ^ _) a2).trans (Units.val_pow_eq_pow_val _ _).symm))
theorem weakLift_iff_eq_heckeCharCompNorm (h : k ≤ k') {χ : Hecke k} {χ' : Hecke k'} : WLiftH χ.cusp ![χ'.cusp] ↔ χ' = heckeCharCompNorm h χ := by
  refine ⟨fun ⟨B, H⟩ => eq_heckeCharCompNorm_of_weak_lift h (B := B) fun P hP o => ?_, ?_⟩
  · obtain ⟨t, t', a, b, e⟩ := H P hP o
    exact ⟨t, t' 0, _, one_loc χ' _, a, b 0, e.trans (Fin.sum_univ_one _)⟩
  · rintro rfl
    obtain ⟨B, H⟩ := GaloisRepresentationBasics.cof_ae (k := k) inferInstance (unr_ae χ)
    refine ⟨B, fun P hP o => ?_⟩
    have u := H P hP o hP
    have n := ur_norm_of_ur (lePt h P hP) u
    refine ⟨fun _ => _, fun _ _ => (heckeCharCompNorm h χ).loc _ (SymplecticTransfer.unif (ptk k' P hP).v), ((one_loc χ _).hecke (χ.loc_cont _) _).2 ⟨u, rfl⟩, fun j => ?_, ?_⟩
    · rw [Subsingleton.elim j 0]
      exact ((one_loc (heckeCharCompNorm h χ) _).hecke (Hecke.loc_cont _ _) _).2 ⟨by rw [heckeCharCompNorm_loc]; exact n.1, rfl⟩
    · rw [heckeCharCompNorm_loc, Fin.sum_univ_one]
      exact Multiset.singleton_inj.2 ((congrArg Units.val n.2).trans (Units.val_pow_eq_pow_val _ _)).symm
section cj
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
def cjH (σ : K ≃+* K) (χ : Hecke K) : Hecke K :=
  ⟨χ.χ.comp (ideleConjHom σ), χ.cont.comp (continuous_ideleConj σ), fun a => (congrArg χ.χ (ideleConj_principal σ a)).trans (χ.triv _)⟩
theorem cusp_conj_eq_cjH_cusp (σ : K ≃+* K) (χ : Hecke K) : χ.cusp.cj σ = (cjH σ χ).cusp := Subtype.ext (by
  rw [ArthurClozelStrongLifting.cusp_conj_val]
  show Submodule.map _ (Submodule.span _ _) = Submodule.span _ _
  rw [Submodule.map_span, Set.image_singleton]
  congr 2; funext g; exact congrArg (fun x => (χ.χ x : ℂ)) (adelicDet_adelicTransport σ g))
theorem ecp_eq_ecp_fst_one (x : IdeleGroup₃ K) (τ) : embeddingComponent x τ = embeddingComponent (x.1, 1) τ := by
  rw [← mul_one (embeddingComponent (x.1, 1) τ), ← embeddingComponent_eq_one_of_fst_eq_one (x := (1, x.2)) rfl τ, ← embeddingComponent_mul, Prod.mk_mul_mk, mul_one, one_mul]
theorem ecp_cjI_eq_ecp_comp (σ : K ≃+* L) (x : IdeleGroup₃ K) (φ) : embeddingComponent (cjI σ x) φ = embeddingComponent x (φ.comp σ.toRingHom) := by
  have := inf_ind (p := fun x => embeddingComponent (cjI σ x) φ = embeddingComponent x (φ.comp σ.toRingHom))
    (isClosed_eq ((continuous_embeddingComponent φ).comp (continuous_ideleConj σ)) (continuous_embeddingComponent _)) (fun a => by
      rw [← ecp_eq_ecp_fst_one, ecp_eq_ecp_fst_one]
      refine Eq.trans ?_ (Units.ext ((congrArg (fun x => (embeddingComponent x φ : ℂ)) (ideleConj_principal σ a)).trans
        ((embeddingComponent_ratI _ _).trans (embeddingComponent_ratI a (φ.comp σ.toRingHom)).symm)))
      exact (ecp_eq_ecp_fst_one _ _).symm) x.1
  rw [ecp_eq_ecp_fst_one x, ← this, ecp_eq_ecp_fst_one, ecp_eq_ecp_fst_one (cjI σ (x.1, 1))]; rfl
variable [Algebra K L]
theorem continuous_ev_finiteAdeleNorm (v : AdelicSymplecticBasics.Pl K) : Continuous fun x : FiniteAdeles₄ L => ev v (finiteAdeleNorm₂ K x) :=
  continuous_finsetProd _ fun w hw => (continuous_localNorm hw).comp (ev_cont w)
theorem ideleNorm_conj (g : L ≃ₐ[K] L) (x : IdeleGroup₃ L) : nmI K (cjI g.toRingEquiv x) = nmI K x := by
  classical
  refine idele_ext_embeddingComponent (fun τ => ?_) ?_
  · rw [embeddingComponent_nmI, embeddingComponent_nmI]
    refine Fintype.prod_equiv ⟨fun φ => φ.comp g.toRingEquiv.toRingHom, fun φ => φ.comp g.symm.toRingEquiv.toRingHom,
      fun φ => by ext; simp, fun φ => by ext; simp⟩ _ _ fun φ => ?_
    rw [ecp_cjI_eq_ecp_comp]
    exact if_congr (iff_of_eq (congrArg (· = τ) (by ext; simp))) rfl rfl
  · rw [relativeIdeleNorm_finite, relativeIdeleNorm_finite]
    refine Units.ext (ext_ev fun v => congrFun (ring_ext ((continuous_ev_finiteAdeleNorm v).comp (continuous_finiteAdeleTransport (σ := g.toRingEquiv))) (continuous_ev_finiteAdeleNorm v) fun a => ?_) _)
    rw [Function.comp, finiteAdeleTransport_algebraMap, finiteAdeleNorm_algebraMap, finiteAdeleNorm_algebraMap]
    exact congrArg (fun z => ev v (algebraMap K _ z)) (Algebra.norm_eq_of_algEquiv g a)
end cj
variable {d : ℕ} {σ : k' ≃+* k'} {η : Hecke k}
def aut (C : CyclicExtensionNormCharacter k k' d σ η) : letI := (incl C.le).toAlgebra; k' ≃ₐ[k] k' :=
  letI := (incl C.le).toAlgebra; AlgEquiv.ofRingEquiv (f := σ) fun a => (C.fix _).2 a.2
theorem cjH_heckeCharCompNorm (C : CyclicExtensionNormCharacter k k' d σ η) (χ : Hecke k) : cjH σ (heckeCharCompNorm C.le χ) = heckeCharCompNorm C.le χ :=
  letI := (incl C.le).toAlgebra; Hecke.ext' fun x => congrArg (fun z => (χ.χ z : ℂ)) (ideleNorm_conj (aut C) x)
theorem unitary_heckeCharCompNorm (h : k ≤ k') {χ : Hecke k} (u : χ.cusp.Unitary) : (heckeCharCompNorm h χ).cusp.Unitary :=
  (Hecke.unitary_iff _).2 fun _ => χ.unitary_iff.1 u _
theorem cyc_gal (C : CyclicExtensionNormCharacter k k' d σ η) : letI := (incl C.le).toAlgebra
    IsGalois k k' ∧ (∀ x, x ∈ Subgroup.zpowers (aut C)) ∧ orderOf (aut C) = d ∧ AbG k k' ∧
      ClassFieldsTheory.IsCyclicQuotient₂ (Gal k) (Gal k') ∧ (Gal k').relIndex (Gal k) = d := by
  let _ := (incl C.le).toAlgebra
  have : FiniteDimensional k k' := Module.Finite.of_restrictScalars_finite ℚ k k'
  have fx : IntermediateField.fixedField (Subgroup.zpowers (aut C)) = ⊥ := eq_bot_iff.2 fun a ha =>
    IntermediateField.mem_bot.2 ⟨⟨a, (C.fix a).1 (ha ⟨_, Subgroup.mem_zpowers _⟩)⟩, rfl⟩
  have : IsGalois k k' := IsGalois.of_fixedField_eq_bot _ _ (eq_bot_iff.2 (fx ▸ IntermediateField.fixedField_le le_top))
  have hs : ∀ x, x ∈ Subgroup.zpowers (aut C) := fun x => by
    rw [← IntermediateField.fixingSubgroup_fixedField (Subgroup.zpowers (aut C)), fx,
      IntermediateField.fixingSubgroup_bot]; trivial
  have cy : IsCyclic (k' ≃ₐ[k] k') := ⟨_, hs⟩
  have o : orderOf (aut C) = d := C.ord ▸ (orderOf_injective (MulSemiringAction.toRingAut (k' ≃ₐ[k] k') k')
    (fun a b e => AlgEquiv.ext fun z => RingEquiv.congr_fun e z) (aut C)).symm
  obtain ⟨ρ, rs, rk⟩ := ClassFieldsTheory.I.res_hom (K := k) (M := k') (RingEquiv.refl k) (RingEquiv.refl k') fun _ => rfl
  refine ⟨this, hs, o, ⟨C.le, inferInstance, fun a ha b hb => ?_⟩, ?_, ?_⟩
  · have := (rk (⟨a, ha⟩ * ⟨b, hb⟩ * (⟨a, ha⟩ : Gal k)⁻¹ * (⟨b, hb⟩ : Gal k)⁻¹)).1 (by
      rw [map_mul, map_mul, map_mul, map_inv, map_inv]; exact ClassFieldsTheory.I.cyc_comm _ _)
    rwa [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_inv] at this
  · obtain ⟨s, e⟩ := rs (aut C)
    refine ⟨s, s.2, fun g hg => ?_⟩
    obtain ⟨n, hn⟩ := hs (ρ ⟨g, hg⟩)
    have := (rk ((s ^ n)⁻¹ * ⟨g, hg⟩)).1 (by rw [map_mul, map_inv, map_zpow, inv_mul_eq_one, e]; exact hn)
    rw [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_zpow] at this
    exact ⟨n, this⟩
  · rw [index_Gal C.le]
    exact (IsGalois.card_aut_eq_finrank _ _).symm.trans ((orderOf_eq_card_of_forall_mem_zpowers hs).symm.trans o)
theorem ker_eq (C : CyclicExtensionNormCharacter k k' d σ η) : η.χ.ker = ClassFieldsTheory.IdeleNormGroup k k' ∧ IsOpen (η.χ.ker : Set (IdeleGroup₃ k)) := by
  have := ClassFieldsTheory.normGroup_properties (ClassFieldsTheory.locUnr ClassFieldsTheory.herbrandQuotientProperties_holds) k k' inferInstance (ClassFieldsTheory.I.ab_over (cyc_gal C).2.2.2.1)
  have e : η.χ.ker = ClassFieldsTheory.IdeleNormGroup k k' := Subgroup.ext fun a => (C.ker a).trans (this.2 a).symm
  exact ⟨e, e ▸ this.1⟩
end LocalCoefficients.BaseChangeRankOne
namespace LocalCoefficients
open AutomorphicRepresentationsGL BaseChangeRankOne
theorem cuspidal_baseChange_rank_one : CuspidalBaseChangeRank 1 := fun k k' _ _ d σ η C _ π _ u _ => by
  obtain ⟨χ, rfl⟩ := exists_hecke π
  exact ⟨_, unitary_heckeCharCompNorm C.le u, (weakLift_iff_eq_heckeCharCompNorm C.le).2 rfl, unitaryIso_iff_eq_rankOne.2 (by rw [cusp_conj_eq_cjH_cusp, cjH_heckeCharCompNorm C])⟩
theorem BaseChangeRankOne.not_fix {k k' : CharactersWithLocalConditions.Fld} [NumberField k] [NumberField k'] {d σ η} (C : CyclicExtensionNormCharacter k k' d σ η) (p : d.Prime)
    (π : Cusp k (Fin 1)) : ¬ LocalHarmonicAnalysis.CuspIsometricEquivalent π (π.tw η) := fun h => by
  obtain ⟨χ, rfl⟩ := exists_hecke π
  have e := Hecke.hecke_cusp_injective ((unitaryIso_iff_eq_rankOne.1 h).trans (χ.cusp_tw η))
  obtain ⟨-, -, -, ab, c, i⟩ := cyc_gal C
  have := ClassFieldsTheory.firstInequality_holds k k' ab c
  rw [i, ← (ker_eq C).1, show η.χ.ker = ⊤ from eq_top_iff.2 fun a _ =>
    left_eq_mul.1 (congrArg (fun z : Hecke k => z.χ a) e), Subgroup.index_top] at this
  exact p.one_lt.not_ge this
theorem selfTwist_baseChange_rank_one : SelfTwistBaseChangeRank 1 := fun _ _ _ _ _ _ _ C p π _ _ h => (not_fix C p π h).elim
end LocalCoefficients
end
end
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.BaseChangeRankOne
open AutomorphicRepresentationsGL AdelicSymplecticBasics WeilDeligneTheory WeilDeligneTheory.F CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicRepresentationsGL.ShintaniLocalBaseChange
open AutomorphicComparison (Rp GLv ParabolicInducedSpace IsSubquotientRep Quo)
theorem algebraNorm_invariant_and_eq_prod_pow {A B : Type} [Field A] [Field B] [Algebra A B] [FiniteDimensional A B] (τ : B ≃+* B)
    (fix : ∀ b, τ b = b ↔ b ∈ (algebraMap A B).range) (x : B) : Algebra.norm A (τ x) = Algebra.norm A x ∧
    algebraMap A B (Algebra.norm A x) = ∏ i ∈ Finset.range (orderOf τ), (τ ^ i) x := by
  classical
  let g : B ≃ₐ[A] B := AlgEquiv.ofRingEquiv (f := τ) fun a => (fix _).2 ⟨a, rfl⟩
  have fx : IntermediateField.fixedField (Subgroup.zpowers g) = ⊥ := eq_bot_iff.2 fun a ha =>
    IntermediateField.mem_bot.2 ((fix a).1 (ha ⟨_, Subgroup.mem_zpowers _⟩))
  have : IsGalois A B := IsGalois.of_fixedField_eq_bot _ _ (eq_bot_iff.2 (fx ▸ IntermediateField.fixedField_le le_top))
  have hs : ∀ x, x ∈ Subgroup.zpowers g := fun x => by
    rw [← IntermediateField.fixingSubgroup_fixedField (Subgroup.zpowers g), fx,
      IntermediateField.fixingSubgroup_bot]; trivial
  have o : orderOf τ = orderOf g := orderOf_injective (MulSemiringAction.toRingAut (B ≃ₐ[A] B) B)
    (fun a b e => AlgEquiv.ext fun z => RingEquiv.congr_fun e z) g
  refine ⟨Algebra.norm_eq_of_algEquiv g x, ?_⟩
  rw [Algebra.norm_eq_prod_automorphisms, ← IsCyclic.image_range_card hs,
    ← orderOf_eq_card_of_forall_mem_zpowers hs, o, Finset.prod_image]
  · exact Finset.prod_congr rfl fun i _ =>
      RingEquiv.congr_fun (map_pow (MulSemiringAction.toRingAut (B ≃ₐ[A] B) B) g i) x
  · rw [Finset.coe_range]; exact pow_injOn_Iio_orderOf
theorem trF_iff_of_eq_smul {Y : Type} [AddCommGroup Y] [Module ℂ Y] (h : Module.finrank ℂ Y = 1) {A : Y →ₗ[ℂ] Y} {a : ℂˣ}
    (e : ∀ y, A y = (a : ℂ) • y) (b) : HasFiniteRankTrace A b ↔ (a : ℂ) = b := by
  have := Module.finite_of_finrank_eq_succ h
  have r : A.range = ⊤ := eq_top_iff.2 fun y _ => ⟨(a⁻¹ : ℂˣ).val • y, by rw [e, smul_smul]; simp⟩
  have : A.rangeRestrict ∘ₗ A.range.subtype = (a : ℂ) • LinearMap.id := LinearMap.ext fun y => Subtype.ext (e _)
  rw [HasFiniteRankTrace, this, map_smul, LinearMap.trace_id, r, finrank_top, h]
  simp only [Nat.cast_one, smul_eq_mul, mul_one, and_iff_right_iff_imp]
  exact fun _ => inferInstance
section
variable {K : Type} [Field K] [NumberField K] {v : AdelicSymplecticBasics.Pl K} {ρ : Rp (GLv (Fin 1) v)} {c : (Fv K v)ˣ →* ℂˣ}
theorem One.chV (h : One ρ c) (hc : Continuous c) (g b) : ChV ρ LinearMap.id g b ↔ (c g.det : ℂ) = b := by
  have o := (ker_open (ι := Fin 1) hc).mem_nhds (one_mem _)
  have fx : ∀ k ∈ (c.comp GeneralLinearGroup.det).ker, ∀ y, ρ.π k y = y := fun k hk y => by
    rw [h.act, show c k.det = 1 from hk, Units.val_one, one_smul]
  refine ⟨fun ⟨U, u, H⟩ => ?_, fun e => ⟨_, o, fun J _ _ s E hE => ?_⟩⟩
  · obtain ⟨m, hm⟩ := SymplecticTransfer.exists_principalCongruenceSubgroupGL (inter_mem u o)
    exact (trF_iff_of_eq_smul h.2 (h.act g) b).1 (H _ (SymplecticTransfer.principalCongruenceSubgroupGL_compact m) (SymplecticTransfer.principalCongruenceSubgroupGL_open m) (fun k hk => (hm k hk).1) LinearMap.id
      ⟨fun k hk y => ⟨fx k (hm k hk).2 y, fx k (hm k hk).2 y⟩, fun _ _ => rfl⟩)
  · exact (trF_iff_of_eq_smul h.2 (fun y => (congrArg (ρ.π g) (hE.2 y fun k hk => fx k (s hk) y)).trans (h.act g y)) b).2 e
theorem One.exists_bijective_linear_functional (h : One ρ c) : ∃ Λ : ρ.Y →ₗ[ℂ] ℂ, Function.Bijective Λ := by
  have := h.fd
  let e := LinearEquiv.ofFinrankEq ρ.Y ℂ (h.2.trans (Module.finrank_self ℂ).symm)
  exact ⟨e.toLinearMap, e.bijective⟩
theorem isWhittakerFunctional_rank_one (θ) (Λ : ρ.Y →ₗ[ℂ] ℂ) : WhF ρ θ Λ := fun u hu y => by
  obtain rfl : u = 1 := Units.ext (Matrix.ext fun i j => hu i j (Subsingleton.elim j i).le)
  rw [SymplecticTransfer.supA, Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
    if_neg fun q => q.lt.ne (Subsingleton.elim _ _)]
  simp
theorem One.ne (h : One ρ c) {Λ : ρ.Y →ₗ[ℂ] ℂ} (b : Function.Bijective Λ) : Λ ≠ 0 := fun e => by
  obtain ⟨y, hy⟩ := b.2 1
  simp [e] at hy
theorem One.gen (h : One ρ c) (ψ) : Generic ρ ψ := by
  obtain ⟨Λ, b⟩ := h.exists_bijective_linear_functional
  obtain ⟨y, hy⟩ := b.2 1
  exact ⟨_, ⟨Λ, isWhittakerFunctional_rank_one ψ Λ, y, rfl⟩, fun e => by simpa [hy] using congrFun e 1⟩
theorem One.un (h : One ρ c) : LocalHarmonicAnalysis.Ms.Un ρ.π ↔ ∀ x, ‖(c x : ℂ)‖ = 1 := by
  refine ⟨fun ⟨B, _, p, q⟩ x => ?_, fun H => ?_⟩
  · have := h.nt
    obtain ⟨y, y0⟩ := exists_ne (0 : ρ.Y)
    have := q (GeneralLinearGroup.scalar _ x) y y
    rw [h.act, det_scalar', Fintype.card_fin, pow_one, map_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply,
      smul_smul, smul_eq_mul, mul_left_eq_self₀, or_iff_left (mt (p y) y0), Complex.mul_conj'] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by exact_mod_cast this)
  · obtain ⟨Λ, b⟩ := h.exists_bijective_linear_functional
    refine ⟨LinearMap.mk₂'ₛₗ _ _ (fun y z => starRingEnd ℂ (Λ y) * Λ z) (by simp [add_mul]) (by simp [mul_assoc])
      (by simp [mul_add]) (by simp [mul_left_comm]), ?_, fun z e => ?_, fun g y y' => ?_⟩
    · exact ⟨fun y z => by simp [mul_comm], fun y => by
        simp only [LinearMap.mk₂'ₛₗ_apply, Complex.conj_mul']; norm_cast; positivity⟩
    · exact b.1 (by simpa using e)
    · simp only [LinearMap.mk₂'ₛₗ_apply, h.act, map_smul, smul_eq_mul, map_mul]
      rw [← mul_assoc, ← mul_assoc, Complex.mul_conj', H]; simp
end
variable {x y : Pt} {f : x.K →+* y.K} {τ : y.K ≃+* y.K}
theorem nmP_invariant_and_eq_prod_of_cyclic (C : Cyc x y f τ) (b : y.Kˣ) : nmP x y C.1.1 (Units.map τ.toMonoidHom b) = nmP x y C.1.1 b ∧
    f (nmP x y C.1.1 b) = ∏ i ∈ Finset.range (orderOf τ), (τ ^ i) b := by
  let _ := f.toAlgebra
  have := fin_ext C.1.1 C.2.1
  have e := fun b => (nmP_coe_eq_norm C.1 b).trans (localNorm_eq₂ C.1.1 ((isExt_iff C.1.1).1 C.2.1) b)
  exact ⟨Units.ext ((e _).trans ((algebraNorm_invariant_and_eq_prod_pow τ C.2.2 b).1.trans (e b).symm)), (congrArg f (e b)).trans (algebraNorm_invariant_and_eq_prod_pow τ C.2.2 b).2⟩
theorem det_Nm_eq_map_nmP_det (C : Cyc x y f τ) (g : GLv (Fin 1) y.v) :
    (ShintaniLocalBaseChange.BaseChangeNorm τ g).det = Units.map f.toMonoidHom (nmP x y C.1.1 g.det) := Units.ext (by
  refine Eq.trans ?_ (nmP_invariant_and_eq_prod_of_cyclic C _).2.symm
  rw [ShintaniLocalBaseChange.BaseChangeNorm, map_list_prod, List.map_map, ← Units.coeHom_apply, map_list_prod, List.map_map]
  refine Eq.trans (congrArg List.prod (List.map_congr_left fun i _ => ?_)) (Multiset.prod_coe _).symm
  exact congrArg Units.val (AutomorphicRepresentationsGL.det_map' (τ ^ i).toRingHom g))
theorem conj_iff (C : Cyc x y f τ) (g : GLv (Fin 1) y.v) (γ : GLv (Fin 1) x.v) :
    _root_.IsConj (GeneralLinearGroup.map f γ) (ShintaniLocalBaseChange.BaseChangeNorm τ g) ↔ γ.det = nmP x y C.1.1 g.det := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨a, ha⟩ := isConj_iff.1 h
    rw [comm1 a, mul_inv_cancel_right] at ha
    have := (AutomorphicRepresentationsGL.det_map' f γ).symm.trans ((congrArg _ ha).trans (det_Nm_eq_map_nmP_det C g))
    exact Units.map_injective f.injective this
  · rw [← scalar_det (ShintaniLocalBaseChange.BaseChangeNorm τ g), det_Nm_eq_map_nmP_det C, ← h, ← AutomorphicRepresentationsGL.det_map', scalar_det]
variable {ρ : Rp (GLv (Fin 1) x.v)} {R : Rp (GLv (Fin 1) y.v)} {c : x.Kˣ →* ℂˣ} {c' : y.Kˣ →* ℂˣ}
theorem lift_iff (C : Cyc x y f τ) (h : One ρ c) (hc : Continuous c) (h' : One R c') (hc' : Continuous c') :
    Lift x f τ ρ R ↔ c' = c.comp (nmP x y C.1.1) := by
  obtain ⟨Λ, b⟩ := h'.exists_bijective_linear_functional
  refine ⟨fun ⟨⟨I, hI⟩, H⟩ => MonoidHom.ext fun z => Units.ext ?_, fun e => ?_⟩
  · have it : IsGaloisIntertwiner τ R LinearMap.id := fun g w => by
      obtain ⟨w, rfl⟩ := I.surjective w
      refine Eq.trans ?_ (hI g w)
      exact (h'.act g _).trans ((map_smul I _ _).symm.trans (congrArg I (h'.act g w).symm))
    obtain ⟨θ, -, hθ⟩ := WeilDeligneTheory.trGood x y C.1 _ (wlf.psi.std x).2
    obtain ⟨a, p, q⟩ := H LinearMap.id ⟨it, _, θ, (wlf.psi.std x).2, hθ, Λ, h'.ne b, isWhittakerFunctional_rank_one _ _, rfl⟩
      (GeneralLinearGroup.scalar _ z) (GeneralLinearGroup.scalar _ (nmP x y C.1.1 z))
      (have : CharZero x.K := algebraRat.charZero _;
        (Polynomial.irreducible_of_degree_eq_one (by simp)).separable) ((conj_iff C _ _).2 (by simp [det_scalar']))
    have := ((h'.chV hc' _ _).1 p).trans ((h.chV hc _ _).1 q).symm
    simpa only [det_scalar', Fintype.card_fin, pow_one, MonoidHom.comp_apply] using this
  · subst e
    refine ⟨⟨LinearEquiv.refl _ _, fun g w => ?_⟩, fun I ⟨_, _, _, _, _, L, L0, _, LI⟩ g γ _ q => ?_⟩
    · rw [h'.act, h'.act, ShintaniLocalBaseChange.act, AutomorphicRepresentationsGL.det_map']
      exact congrArg (fun z => (c z : ℂ) • w) (nmP_invariant_and_eq_prod_of_cyclic C _).1.symm
    · have := h'.fd
      have inj : Function.Injective L := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (h'.2.trans (Module.finrank_self ℂ).symm)).2 (LinearMap.surjective L0)
      obtain rfl : I = LinearMap.id := LinearMap.ext fun w => inj (LinearMap.congr_fun LI w)
      exact ⟨_, (h'.chV hc' _ _).2 rfl, (h.chV hc _ _).2 (by rw [(conj_iff C _ _).1 q]; rfl)⟩
theorem parQ_comp_nmP_eq_resP (h : x.IsLocalExtension y) (hc : Continuous c) : parameterOfQuasicharacter y (c.comp (nmP x y h.1)) = resP x y 1 (parameterOfQuasicharacter x c) := by
  have o : WeilDeligneTheory.Ov x y 1 := ⟨h.1, one_mem _, by rw [one_smul, h.2]⟩
  rw [parameterOfQuasicharacter, parameterOfQuasicharacter, restrictParam_characterParam wlf.weil o ((wlf.rc.ch1 x _).2 ⟨_, hc, rfl⟩)]
  congr 1; funext g
  by_cases hg : g ∈ y.W
  · have h1 : g ∈ x.W := ((wlf.weil.sub x y h).1.le hg).1
    rw [restrictConjCharacter_of_mem hg, inv_one, one_mul, mul_one, chQ, chQ, subgroupExtendByZero_of_mem₂ _ hg, subgroupExtendByZero_of_mem₂ _ h1]
    exact congrArg (fun z => (c z : ℂ)) (Units.ext ((nmP_coe_eq_norm h _).trans (wlf.rc.norm x y h ⟨g, h1⟩ ⟨g, hg⟩ rfl).symm))
  · rw [restrictConjCharacter_of_not_mem hg, chQ, subgroupExtendByZero_of_not_mem _ hg]
theorem rec_one (S : SupercuspidalCorrespondenceExists) (h : One ρ c) (hc : Continuous c) : rec' x _ ρ = parameterOfQuasicharacter x c := by
  have R := (recs S).1 x
  rw [← R.gl1 _ hc]
  exact (R.iso _ _ (Equiv.refl _) _ _ ((one_chr c).good hc) ((one_chr c).iso h)).symm
end LocalCoefficients.BaseChangeRankOne
namespace LocalCoefficients
open AutomorphicRepresentationsGL BaseChangeRankOne
theorem henniart_local_cyclic_lift_rank_one (S : SupercuspidalCorrespondenceExists) : HenniartLocalCyclicLiftRank 1 := fun x y f τ C ρ _ u => by
  obtain ⟨c, hc, h⟩ := ex_one u.1
  have hc' : Continuous (c.comp (nmP x y C.1.1)) := hc.comp (continuous_nmP C.1)
  have h' := one_chr (ι := Fin 1) (v := y.v) (c.comp (nmP x y C.1.1))
  refine ⟨_, ⟨h'.good hc', h'.un.2 fun _ => h.un.1 u.2.1 _, _, (wlf.psi.std y).2, h'.gen _⟩,
    (lift_iff C h hc h' hc').2 rfl, fun R' u' l => ?_, by rw [rec_one S h' hc', rec_one S h hc, parQ_comp_nmP_eq_resP C.1 hc]⟩
  obtain ⟨c', a, b⟩ := ex_one u'.1
  exact ((lift_iff C h hc b a).1 l ▸ b).iso h'
end LocalCoefficients
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology Finset
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.Lift
open AutomorphicRepresentationsGL AdelicSymplecticBasics WeilDeligneTheory WeilDeligneTheory.F CharactersWithLocalConditions AutomorphyLiftingStatement LocalCoefficients.BaseChangeRankOne
section alg
variable {R : Type} [CommRing R] (s : R →+* R) (x t : R) (d : ℕ)
def cc : R := ∏ j ∈ range d, s^[j] x
def HilbertNinetyResolvent : R := ∑ i ∈ range d, cc s x i * s^[i] t
variable {s x t d}
theorem cc_succ : cc s x (d + 1) = x * s (cc s x d) := by
  simp [cc, prod_range_succ', Function.iterate_succ_apply', mul_comm, -Function.iterate_succ]
theorem h90 (h : cc s x d = 1) (ht : s^[d] t = t) : x * s (HilbertNinetyResolvent s x t d) = HilbertNinetyResolvent s x t d := by
  have := (sum_range_succ' (fun i => cc s x i * s^[i] t) d).symm.trans (sum_range_succ _ d)
  rw [h, ht, show cc s x 0 = 1 from prod_range_zero _] at this
  refine Eq.trans ?_ (add_right_cancel this)
  simp only [HilbertNinetyResolvent, map_sum, mul_sum, map_mul, cc_succ, Function.iterate_succ_apply', mul_assoc]
variable {R' : Type} [CommRing R'] {s' : R' →+* R'} (κ : R →+* R') (h : ∀ y, κ (s y) = s' (κ y))
include h
theorem map_iterate_of_semiconj₂ (j y) : κ (s^[j] y) = s'^[j] (κ y) := (Function.Semiconj.iterate_right h j) y
theorem cc_map : κ (cc s x d) = cc s' (κ x) d := by simp only [cc, map_prod, map_iterate_of_semiconj₂ κ h]
theorem map_YY_eq : κ (HilbertNinetyResolvent s x t d) = HilbertNinetyResolvent s' (κ x) (κ t) d := by simp only [HilbertNinetyResolvent, map_sum, map_mul, map_iterate_of_semiconj₂ κ h, cc_map κ h]
end alg
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
  {g : L ≃ₐ[K] L} (hg : ∀ x, x ∈ Subgroup.zpowers g)
theorem iterate_ringHom_eq_pow_apply (j a) : (g : L →+* L)^[j] a = (g ^ j) a := by rw [AlgEquiv.coe_pow]; rfl
theorem ne_Y {R F : Type} [CommRing R] [Field F] {s : R →+* R} (p : R →+* F) (i : L →+* R)
    (h : ∀ y, i ((g : L →+* L) y) = s (i y)) (x) :
    ∃ W : Submodule ℚ L, W ≠ ⊤ ∧ ∀ θ ∉ W, p (HilbertNinetyResolvent s x (i θ) (orderOf g)) ≠ 0 := by
  have := charZero_of_injective_ringHom (p.comp i).injective
  let f : L →+ F := ⟨⟨fun θ => p (HilbertNinetyResolvent s x (i θ) (orderOf g)), by simp [HilbertNinetyResolvent]⟩, fun a b => by
    simp [HilbertNinetyResolvent, ← map_iterate_of_semiconj₂ i h, mul_add, sum_add_distrib]⟩
  refine ⟨LinearMap.ker f.toRatLinearMap, fun e => ?_, fun θ n => n⟩
  let m : Fin (orderOf g) → (L →* F) := fun j => ((p.comp i).comp (g ^ j.val : L ≃ₐ[K] L)).toMonoidHom
  have := Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom L F).comp m fun a b e =>
    Fin.ext (pow_injOn_Iio_orderOf a.2 b.2 (AlgEquiv.ext fun z => (p.comp i).injective (DFunLike.congr_fun e z))))
    (fun j => p (cc s x j)) (funext fun θ => by
      have : f θ = 0 := (show θ ∈ LinearMap.ker f.toRatLinearMap from e ▸ trivial)
      rw [Pi.zero_apply, ← this]
      simp [f, m, HilbertNinetyResolvent, ← map_iterate_of_semiconj₂ i h, iterate_ringHom_eq_pow_apply, sum_range]) ⟨0, orderOf_pos g⟩
  simp [cc] at this
include hg
theorem prod_g {M : Type} [CommMonoid M] (F : (L ≃ₐ[K] L) → M) : ∏ j ∈ range (orderOf g), F (g ^ j) = ∏ h, F h :=
  prod_bij (fun j _ => g ^ j) (by simp) (fun a ha b hb e => pow_injOn_Iio_orderOf (mem_range.1 ha) (mem_range.1 hb) e)
    (fun h _ => by simpa using (mem_zpowers_iff_mem_range_orderOf).1 (hg h)) fun _ _ => rfl
theorem cc_fin (X : FiniteAdeles₄ L) (v) (w) (o : w ∈ placesOver₃ L v) : ∃ f : Fv K v →+* Fv L w,
    ev w (cc (afH g.toRingEquiv) X (orderOf g)) = f (ev v (finiteAdeleNorm₂ K X)) := by
  obtain ⟨f, hf⟩ := exists_completion_hom_of_mem_plOv o
  refine ⟨f, congrFun (ring_ext (f := fun X => ev w (cc (afH g.toRingEquiv) X (orderOf g)))
    ((ev_cont w).comp (continuous_finsetProd _ fun j _ => continuous_finiteAdeleTransport.iterate j)) (hf.1.comp (continuous_ev_finiteAdeleNorm v)) fun a => ?_) X⟩
  show _ = f (ev v (finiteAdeleNorm₂ K _))
  rw [← cc_map (s := (g : L →+* L)) (algebraMap L (FiniteAdeles₄ L)) fun y => (finiteAdeleTransport_algebraMap (σ := g.toRingEquiv) y).symm, finiteAdeleNorm_algebraMap, ev_alg, ev_alg]
  refine Eq.trans (congrArg _ ?_) (hf.2 _).symm
  simp only [cc, iterate_ringHom_eq_pow_apply]
  rw [prod_g hg fun h => h a, Algebra.norm_eq_prod_automorphisms]
def sI (g : L ≃ₐ[K] L) : ((L →+* ℂ) → ℂ) →+* ((L →+* ℂ) → ℂ) := RingHom.pi fun φ => Pi.evalRingHom _ (φ.comp g)
omit hg in
theorem iterate_sI_apply (j F φ) : (sI g)^[j] F φ = F (φ.comp (g ^ j : L ≃ₐ[K] L)) := by
  induction j generalizing φ with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', pow_succ']; exact ih _
theorem cc_inf (x : IdeleGroup₃ L) (φ) : cc (sI g) (fun φ => embeddingComponent x φ) (orderOf g) φ = embeddingComponent (nmI K x) (φ.comp (algebraMap K L)) := by
  rw [embeddingComponent_nmI, ← prod_filter, Units.coe_prod]
  simp only [cc, Finset.prod_apply, iterate_sI_apply]
  rw [prod_g hg fun h => (embeddingComponent x (φ.comp h) : ℂ)]
  refine prod_bij (fun h _ => φ.comp h) (fun h _ => mem_filter.2 ⟨mem_univ _, by ext; simp⟩)
    (fun a _ b _ e => AlgEquiv.ext fun z => φ.injective (DFunLike.congr_fun e z)) (fun ψ h => ?_) fun _ _ => rfl
  obtain ⟨σ, e⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq φ ψ (mem_filter.1 h).2.symm
  exact ⟨σ.symm, mem_univ _, e⟩
omit hg in
theorem plE_mem_plOv_iff {v w} : plE g.toRingEquiv w ∈ placesOver₃ L v ↔ w ∈ placesOver₃ (K := K) L v := by
  rw [mem_placesOver_iff₃, mem_placesOver_iff₃, show (plE g.toRingEquiv w).asIdeal.under (𝓞 K) = w.asIdeal.under (𝓞 K) from Ideal.ext fun x => by
    change RingOfIntegers.mapRingHom g.toRingEquiv.toRingHom (algebraMap _ _ x) ∈ w.asIdeal ↔ algebraMap _ _ x ∈ w.asIdeal
    rw [show RingOfIntegers.mapRingHom g.toRingEquiv.toRingHom (algebraMap _ _ x) = algebraMap _ _ x from
      RingOfIntegers.ext (g.commutes x)]]
theorem idelic_hilbertNinety_hecke_eq_one_of_norm_eq_one {χ : Hecke L} (inv : ∀ y, χ.χ (cjI g.toRingEquiv y) = χ.χ y) {x : IdeleGroup₃ L} (hx : nmI K x = 1) : χ.χ x = 1 := by
  obtain ⟨T₁, h₁⟩ := R.exists_finset_ideleComponent_mem_units₂ x
  let T := T₁ ∪ (Set.Finite.toFinset (unr_ae χ))
  let S := (T.image fun w : AdelicSymplecticBasics.Pl L => w.under (𝓞 K)).biUnion (placesOver₃ L)
  have sS : ∀ w, plE g.toRingEquiv w ∈ S ↔ w ∈ S := fun w => by simp only [S, mem_biUnion, plE_mem_plOv_iff]
  let iI : L →+* ((L →+* ℂ) → ℂ) := RingHom.pi fun φ => φ
  choose W₁ a₁ b₁ using fun w : S => ne_Y (g := g) (s := afH g.toRingEquiv) (ev w.1) (algebraMap L (FiniteAdeles₄ L))
    (fun y => (finiteAdeleTransport_algebraMap (σ := g.toRingEquiv) y).symm) x.2.val
  choose W₂ a₂ b₂ using fun φ : L →+* ℂ => ne_Y (g := g) (s := sI g) (Pi.evalRingHom _ φ) iI (fun _ => rfl) fun φ => embeddingComponent x φ
  obtain ⟨θ, hθ⟩ := (Set.ne_univ_iff_exists_notMem _).1 (Subspace.biUnion_ne_univ_of_top_notMem
    (s := univ.image W₁ ∪ univ.image W₂) (by simp [a₁, a₂]))
  simp only [Set.mem_iUnion, not_exists, mem_union, mem_image, mem_univ, true_and] at hθ
  have n₁ := fun w => b₁ w θ (hθ _ (.inl ⟨w, rfl⟩))
  have n₂ := fun φ => b₂ φ θ (hθ _ (.inr ⟨φ, rfl⟩))
  have gθ : (g : L →+* L)^[orderOf g] θ = θ := by rw [iterate_ringHom_eq_pow_apply, pow_orderOf_eq_one]; rfl
  have e₁ := h90 (s := afH g.toRingEquiv) (x := x.2.val) (t := algebraMap _ _ θ) (d := orderOf g) (ext_ev fun w => by
    obtain ⟨f, e⟩ := cc_fin hg x.2.val (w.under (𝓞 K)) w (mem_placesOver_iff₃.2 rfl)
    rw [e, show finiteAdeleNorm₂ K x.2.val = 1 from congrArg Units.val ((relativeIdeleNorm_finite x).symm.trans (congrArg Prod.snd hx))]; simp)
    (by rw [← map_iterate_of_semiconj₂ (s := (g : L →+* L)) (algebraMap L (FiniteAdeles₄ L)) fun y => (finiteAdeleTransport_algebraMap (σ := g.toRingEquiv) y).symm, gθ])
  have e₂ := h90 (s := sI g) (x := fun φ => embeddingComponent x φ) (t := iI θ) (d := orderOf g) (funext fun φ => by
    rw [cc_inf hg, hx, embeddingComponent_eq_one_of_fst_eq_one rfl]; rfl) (by rw [← map_iterate_of_semiconj₂ (s := (g : L →+* L)) iI fun _ => rfl, gθ])
  set Y₁ := HilbertNinetyResolvent (afH g.toRingEquiv) x.2.val (algebraMap _ _ θ) (orderOf g)
  let κ : ((L →+* ℂ) → ℂ) →+* ((L →+* ℂ) → ℂ) := RingHom.pi fun φ => (starRingEnd ℂ).comp (Pi.evalRingHom _ (conjugation₂ φ))
  have e₃ := map_YY_eq (s := sI g) (s' := sI g) (x := fun φ => embeddingComponent x φ) (t := iI θ) (d := orderOf g) κ fun _ => rfl
  rw [show κ (fun φ => embeddingComponent x φ) = fun φ => (embeddingComponent x φ : ℂ) from funext fun φ => by simp [κ, embeddingComponent_conj, unitsConj_val],
    show κ (iI θ) = iI θ from funext fun φ => Complex.conj_conj _] at e₃
  set Y₂ := HilbertNinetyResolvent (sI g) (fun φ => (embeddingComponent x φ : ℂ)) (iI θ) (orderOf g)
  obtain ⟨y₁, hy⟩ := exists_unit (E := L) (fun w => if w ∈ S then ev w Y₁ else 1)
    (fun w => by split_ifs with h; exacts [n₁ ⟨w, h⟩, one_ne_zero])
    (S.eventually_cofinite_notMem.mono fun w h => by simp [h])
  replace hy : ∀ w, ev w y₁.val = if w ∈ S then ev w Y₁ else 1 := hy
  obtain ⟨y, y2, rfl⟩ := exists_idele_embeddingComponent_eq (fun φ => Units.mk0 _ (n₂ φ)) (fun φ => Units.ext (by
    have := congrFun e₃ (conjugation₂ φ)
    simp only [κ, RingHom.pi_apply, RingHom.comp_apply, embeddingConj_embeddingConj] at this
    exact this.symm)) y₁
  let r := x * cjI g.toRingEquiv y * y⁻¹
  have r1 : r.1 = 1 := congrArg Prod.fst (idele_ext_embeddingComponent (x := r) (y := (1, r.2)) (fun φ => by
    have := embeddingComponent_mul r y φ
    rw [inv_mul_cancel_right, embeddingComponent_mul, ecp_cjI_eq_ecp_comp, y2, y2] at this
    rw [embeddingComponent_eq_one_of_fst_eq_one (x := (1, r.2)) rfl]
    exact mul_right_cancel (this.symm.trans ((Units.ext (congrFun e₂ φ)).trans (one_mul _).symm))) rfl)
  have r2 : ∀ w, (evI w r : Fv L w) * ev w y.2.val = ev w x.2.val * completionTransportEquiv g.toRingEquiv w (ev _ y.2.val) := fun w =>
    (map_mul (ev w) _ _).symm.trans ((congrArg (fun z : IdeleGroup₃ L => ev w z.2.val) (inv_mul_cancel_right _ y)).trans
      (map_mul (ev w) _ _))
  have := fin_prod χ ∅ r fun w _ => by
    have q := r2 w
    rw [hy, hy] at q
    by_cases h : w ∈ S
    · rw [if_pos h, if_pos ((sS w).2 h), ← ev_finiteAdeleTransport, ← map_mul, e₁, mul_left_eq_self₀] at q
      rw [show evI w r = 1 from Units.ext (q.resolve_right (n₁ ⟨w, h⟩)), map_one]
    · rw [if_neg h, if_neg (mt (sS w).1 h), map_one, mul_one, mul_one] at q
      have : w ∉ T := fun m => h (mem_biUnion.2 ⟨_, mem_image_of_mem _ m, mem_placesOver_iff₃.2 rfl⟩)
      simp only [T, mem_union, not_or, Set.Finite.mem_toFinset, Set.mem_compl_iff, not_not] at this
      refine this.2 _ (q ▸ ?_)
      exact (SymplecticTransfer.norm_of_val w (k := 0) ((mem_completionUnits_iff_valued.1 (h₁ w this.1)).trans (by simp))).trans (by simp)
  rw [← r1, prod_empty] at this
  simpa [r, inv] using (show χ.χ r = 1 from this)
end LocalCoefficients.Lift
end
end
section
open NumberField Matrix Filter Topology
open scoped ContDiff
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.BaseChangeRankOne
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.ShintaniLocalBaseChange
open SymplecticTransfer (rt)
section arch
variable {𝕜 : Type} [RCLike 𝕜] {c : 𝕜 →* ℂ} {M : Submodule ℂ (GL (Fin 1) 𝕜 → ℂ)}
def CharacterDetLine (c : 𝕜 →* ℂ) : Submodule ℂ (GL (Fin 1) 𝕜 → ℂ) := Submodule.span ℂ {⇑(charCompDet (n := 1) c)}
theorem cdet_prin_of_contDiffOn (sm : ContDiffOn ℝ ∞ c {x | x ≠ 0}) : ⇑(charCompDet (n := 1) c) ∈ AutomorphicRepresentationsGL.principalSeriesKFinite fun _ => ⇑c := by
  simpa using cdet_mul_mem_prin (n := 1) (χ := fun _ _ => 1) (f := 1) sm
    ⟨smoothG_const 1, BadulescuRenardClassification.finiteUnder_of_rightTranslate_mem (Submodule.span ℂ {1}) fun _ _ => Submodule.subset_span rfl, fun b g _ => by simp [rhoB]⟩
theorem span_prin_eq_Ln (sm : ContDiffOn ℝ ∞ c {x | x ≠ 0}) : Submodule.span ℂ (AutomorphicRepresentationsGL.principalSeriesKFinite fun _ : Fin 1 => ⇑c) = CharacterDetLine c := by
  refine le_antisymm (Submodule.span_le.2 fun f h => Submodule.mem_span_singleton.2 ⟨f 1, funext fun g => ?_⟩)
    (Submodule.span_mono (Set.singleton_subset_iff.2 (cdet_prin_of_contDiffOn sm)))
  have := h.2.2 g 1 fun a b (c : b < a) => absurd (Subsingleton.elim b a) c.ne
  simpa [rhoB, cdet_apply_eq_det, det_unique, mul_comm] using this.symm
theorem cdet_ne_zero₂ : ⇑(charCompDet (n := 1) c) ≠ 0 := fun e => by simpa using congrFun e 1
theorem irrGK_characterDetLine (sm : ContDiffOn ℝ ∞ c {x | x ≠ 0}) : IsIrreducibleAdmissibleLieKModule (CharacterDetLine c) :=
  ⟨span_prin_eq_Ln sm ▸ isGK_span_prin, (nonzero_span_atom _ cdet_ne_zero₂).1, fun _ h _ => (nonzero_span_atom _ cdet_ne_zero₂).le_iff.1 h,
    fun _ _ _ _ => ⟨CharacterDetLine c, inferInstanceAs (FiniteDimensional ℂ (Submodule.span ℂ {_})), fun _ a _ => a⟩⟩
theorem eq_characterDetLine_of_maps (sm : ContDiffOn ℝ ∞ c {x | x ≠ 0}) (h : IsIrreducibleAdmissibleLieKModule M) (m : Maps (MonoidHom.id _) M (CharacterDetLine c)) : M = CharacterDetLine c := by
  have i := irrGK_characterDetLine sm
  obtain ⟨s, hs⟩ := gl_one_identityMatrix_acts_by_scalar h
  obtain ⟨s', hs'⟩ := gl_one_identityMatrix_acts_by_scalar i
  obtain rfl := maps_eig m (lD _) (fun T t f hf => funext fun g => ((t f hf).2.2 _ g).deriv.symm) hs hs'
  refine ((i.2.2.1 M (fun f hf => Submodule.mem_span_singleton.2 ⟨f 1, funext fun g => ?_⟩) h.1).resolve_left h.2.1)
  have g0 := gl_one_entry_ne_zero₄ g
  let k := g * (matrixExpGL (diagonal fun _ => 1) (Real.log ‖g.val 0 0‖))⁻¹
  have e : g = k * matrixExpGL (diagonal fun _ => 1) (Real.log ‖g.val 0 0‖) := by simp [k]
  have hk : k ∈ UnitaryMaximalCompact 𝕜 (Fin 1) := mem_unitaryMaximalCompact.2 (by
    have := congrArg (fun x : GL (Fin 1) 𝕜 => ‖x.val 0 0‖) e
    simp only [Units.val_mul, mul_apply, Fin.sum_univ_one, expG_diagonal_val_zero_zero, ← unitExp_val, ue, Units.val_mk0,
      Real.exp_log (norm_pos_iff.2 g0), norm_mul, RCLike.norm_ofReal, abs_norm] at this
    rw [right_eq_mul₀ (norm_ne_zero_iff.2 g0)] at this
    ext i j
    simp [mul_apply, Subsingleton.elim i 0, Subsingleton.elim j 0, RCLike.conj_mul, this, Matrix.one_apply, Subsingleton.elim i j])
  obtain ⟨d, hd⟩ := gl_one_maximalCompact_acts_by_scalar h hk
  obtain ⟨d', hd'⟩ := gl_one_maximalCompact_acts_by_scalar i hk
  obtain rfl := maps_eig m (rt k) (fun T t f hf => (t f hf).2.1 k hk) hd hd'
  have q : ⇑(charCompDet (n := 1) c) ∈ CharacterDetLine c := Submodule.subset_span rfl
  have a := congrFun (hd f hf) 1
  have b := congrFun (hd' _ q) 1
  rw [rt, one_mul] at a b
  rw [Pi.smul_apply, e, ode (h.1 f hf).1 (hs f hf), ode (i.1 _ q).1 (hs' _ q), a, b]; simp; ring
theorem eq_characterDetLine_of_comp {H : Type} [Group H] {j : GL (Fin 1) 𝕜 →* H} {Φ : H → ℂ} (sm : ContDiffOn ℝ ∞ c {x | x ≠ 0})
    (e : ∀ g, Φ (j g) = charCompDet c g) (h : Comp j (Submodule.span ℂ {Φ}) M) : M = CharacterDetLine c := by
  obtain ⟨i, T, t, f, hf, f0⟩ := h
  have e' : LinearMap.funLeft ℂ ℂ j Φ = ⇑(charCompDet (n := 1) c) := funext e
  refine eq_characterDetLine_of_maps sm i ⟨LinearMap.funLeft ℂ ℂ j ∘ₗ T, fun f hf => ⟨?_, fun k hk => funext fun g => ?_, fun X g => ?_⟩,
    f, hf, ?_⟩
  · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (t f hf).1
    exact Submodule.mem_span_singleton.2 ⟨a, by rw [LinearMap.comp_apply, ← ha, map_smul, e']⟩
  · simp [(t f hf).2.1 k hk, rt]
  · simpa using (t f hf).2.2 X (j g)
  · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (t f hf).1
    rw [LinearMap.comp_apply, ← ha, map_smul, e']
    exact smul_ne_zero (by rintro rfl; exact f0 (by simp [← ha])) cdet_ne_zero₂
theorem ind_borel_one_eq_characterDetLine (sm : ContDiffOn ℝ ∞ c {x | x ≠ 0}) {M : Fin (AutomorphicRepresentationsGL.borel 1).r → Submodule ℂ (GL (Fin 1) 𝕜 → ℂ)}
    (o : ∀ i, Fin 1 ≃o (AutomorphicRepresentationsGL.borel 1).B i) (h : M default = CharacterDetLine c) : BadulescuRenardClassification.ind (AutomorphicRepresentationsGL.borel 1) (fun i => ⟨1, M i⟩) o = CharacterDetLine c := by
  obtain rfl : M = fun _ => CharacterDetLine c := funext fun i => by rw [Subsingleton.elim i default, h]
  refine le_antisymm (Submodule.span_le.2 fun f ⟨_, _, H⟩ => ?_) (Submodule.span_le.2 (Set.singleton_subset_iff.2
    (Submodule.subset_span ⟨(cdet_prin_of_contDiffOn sm).1, (cdet_prin_of_contDiffOn sm).2.1, fun k _ => ⟨_, Submodule.smul_mem _ (charCompDet c k)
      (Submodule.subset_span ⟨fun _ => charCompDet c, fun _ => Submodule.subset_span rfl, rfl⟩), fun l p q => ?_⟩⟩)))
  · obtain ⟨F, hF, H⟩ := H 1 (one_mem _)
    have : (fun p => F fun _ => p) ∈ CharacterDetLine c := by
      refine (Submodule.span_le (p := (CharacterDetLine c).comap (LinearMap.funLeft ℂ ℂ fun p _ => p))).2 ?_ hF
      rintro _ ⟨φ, hφ, rfl⟩
      have e : (fun p => ∏ i, φ i p) = φ default := funext fun p => Fintype.prod_unique fun i => φ i p
      exact (e ▸ hφ default : (fun p => ∏ i, φ i p) ∈ CharacterDetLine c)
    suffices e : f = fun p => F fun _ => p from (e ▸ this : f ∈ CharacterDetLine c)
    funext p
    have := H (fun _ => p) p ⟨fun _ _ h => (h.ne (Subsingleton.elim _ _)).elim, fun i a b => by
      rw [Subsingleton.elim (o i a).1 a, Subsingleton.elim (o i b).1 b]⟩
    simpa [borel_one_rho_eq_zero] using this
  · obtain rfl : p = l default := ext1 (by
      rw [← q.2 default 0 0, Subsingleton.elim (o default 0).1 0])
    simp [borel_one_rho_eq_zero, mul_comm]
theorem iso_rfl (h : IsGK M) : IsGKModuleIso M M :=
  ⟨LinearMap.id, fun f hf => ⟨hf, fun _ _ => rfl, hasDerivAt_lD_of_smoothG (h f hf).1⟩, Set.bijOn_id _⟩
end arch
variable {K : Type} [Field K] [NumberField K] {χ : Hecke K}
theorem real_component_eq_characterDetLine {w e u M} (h : ∀ y : ℝˣ, (χ.re w y : ℂ) = chR e u y) (c : Comp (jR w) χ.cusp.1 M) : M = CharacterDetLine (realCharHom e u) :=
  eq_characterDetLine_of_comp (contDiffOn_realCharHom e u) (fun g => by
    rw [← scalar_det g, hecke_det_realInclusion, h, scalar_det, cdet_apply_eq_det, realCharHom_apply]; rfl) c
theorem complex_component_eq_characterDetLine {w k u M} (h : ∀ y : ℂˣ, (χ.co w y : ℂ) = chC k u y) (c : Comp (jC w) χ.cusp.1 M) : M = CharacterDetLine (complexCharHom k u) :=
  eq_characterDetLine_of_comp (contDiffOn_complexCharHom k u) (fun g => by
    rw [← scalar_det g, hecke_det_complexInclusion, h, scalar_det, cdet_apply_eq_det]; rfl) c
theorem chR_normSq_eq_chC (e u) (z : ℂˣ) : chR e u (Complex.normSq z) = chC 0 u z := by
  have p : 0 < Complex.normSq z := Complex.normSq_pos.2 z.ne_zero
  rw [chR, chC, sign_pos p, abs_of_pos p, Complex.normSq_eq_norm_sq, Complex.cpow_def_of_ne_zero (by simp),
    Complex.cpow_def_of_ne_zero (by simp), ← Complex.ofReal_log (by positivity),
    ← Complex.ofReal_log (by positivity), Real.log_pow]
  simp; congr 1; ring
theorem heckeCharCompNorm_complex_component₂ {k k' : CharactersWithLocalConditions.Fld} [NumberField k] [NumberField k'] (h : k ≤ k') (χ : Hecke k) (w z) :
    (heckeCharCompNorm h χ).co w z = χ.χ (iE (w.1.embedding.comp (incl h)) z) := by
  let _ := (incl h).toAlgebra
  rw [co_eq, ← embeddingCases_complex (fun w => iR w (Units.map Complex.normSq.toMonoidHom z)) (fun w => iC w z) (fun w => iC w (uC z))]
  exact congrArg χ.χ (relativeIdeleNorm_embeddingInclusion _ z)
end LocalCoefficients.BaseChangeRankOne
namespace LocalCoefficients
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.ShintaniLocalBaseChange BaseChangeRankOne
theorem strongBaseChangeRank_one : StrongBaseChangeRank 1 := fun k k' _ _ d s σ η C _ π Q _ _ W => by
  obtain ⟨β, m, o, c, u⟩ := Q
  obtain rfl := blocks1 β
  obtain rfl := m1 o
  obtain ⟨χ, rfl⟩ := exists_hecke π
  obtain ⟨χ', e⟩ := exists_hecke (c default)
  have O : ∀ w, One (IC.loc ⟨_, _, o, c, u⟩ w) (χ'.loc w) := fun w =>
    ind_one (One.reidx _ (e ▸ one_loc χ' w)) (χ'.loc_cont w) (by simp)
  obtain ⟨B, W⟩ := W
  obtain rfl := eq_heckeCharCompNorm_of_weak_lift C.le (B := B) fun P hP f => let ⟨t, t', a⟩ := W P hP f; ⟨t, t', _, O _, a⟩
  let _ := (incl C.le).toAlgebra
  refine ⟨fun P hP f τ y _ => (lift_iff y (one_loc χ _) (χ.loc_cont _) (O _) (Hecke.loc_cont _ _)).2 (heckeCharCompNorm_loc ..),
    fun v w M X h a ⟨M', b, x⟩ => ?_, fun v w M X h a ⟨M', b, x⟩ => ?_, fun v w t M X ht h a ⟨M', b, x⟩ => ?_⟩
  · obtain ⟨ε, t, y, p⟩ := char_real _ (χ.re_cont v)
    have q := real_component_eq_characterDetLine (χ := heckeCharCompNorm C.le χ) (fun z => (congrArg (fun z => (χ.χ z : ℂ)) (relativeIdeleNorm_realInclusion w v h z)).trans (p z))
      (e ▸ (show Comp _ (c default).1 _ from b default))
    rw [x, ind_borel_one_eq_characterDetLine (contDiffOn_realCharHom _ _) o q, ← real_component_eq_characterDetLine p a]
    exact iso_rfl a.1.1
  · obtain ⟨ε, t, y, p⟩ := char_real _ (χ.re_cont v)
    have r : w.1.embedding.comp (incl C.le) = v.1.embedding := by
      have : InfinitePlace.mk (w.1.embedding.comp (incl C.le)) = v.1 := by
        rw [← h, ← InfinitePlace.comap_mk, InfinitePlace.mk_embedding]
      rw [← this]
      exact (InfinitePlace.embedding_mk_eq_of_isReal (InfinitePlace.isReal_mk_iff.1 (this ▸ v.2))).symm
    have q := complex_component_eq_characterDetLine (χ := heckeCharCompNorm C.le χ) (k := 0) (u := y + t * Complex.I) (fun z => by
      rw [heckeCharCompNorm_complex_component₂, r, iE, embeddingCases_real, ← re_eq, p]; exact chR_normSq_eq_chC _ _ z) (e ▸ (show Comp _ (c default).1 _ from b default))
    refine ⟨AutomorphicRepresentationsGL.borel 1, fun _ => (.inl (ε, t), y), fun _ => true, fun i => Fintype.card_unique, fun _ _ _ h => h, ?_, ?_⟩
    · have : realStandardModule (AutomorphicRepresentationsGL.borel 1) (fun _ => (.inl (ε, t), y)) 0 = M := by
        rw [real_component_eq_characterDetLine p a, ← span_prin_eq_Ln (contDiffOn_realCharHom _ _)]
        refine congrArg _ (Set.ext fun f => (and_iff_left fun a b _ _ h => (h.ne (Subsingleton.elim _ _)).elim).trans ?_)
        rw [show ⇑(realCharHom ε.toNat (y + t * Complex.I)) = chR _ _ from funext (realCharHom_apply _ _)]; rfl
      rw [this]; exact iso_rfl a.1.1
    · rw [x, ind_borel_one_eq_characterDetLine (contDiffOn_complexCharHom _ _) o q, ← span_prin_eq_Ln (contDiffOn_complexCharHom _ _)]
      exact iso_rfl isGK_span_prin
  · obtain ⟨j, y, -, p⟩ := χ.exists_complexParam_cusp locInf v
    have r : w.1.embedding.comp (incl C.le) = t.comp v.1.embedding := RingHom.ext fun z => (h z).symm
    rcases ht with rfl | rfl
    · have q := complex_component_eq_characterDetLine (χ := heckeCharCompNorm C.le χ) (k := j) (u := y) (fun z => by
        rw [heckeCharCompNorm_complex_component₂, r, RingHom.id_comp, iE, embeddingCases_complex, ← co_eq, p]) (e ▸ (show Comp _ (c default).1 _ from b default))
      have : (CharacterDetLine (complexCharHom j y)).map (LinearMap.funLeft ℂ ℂ (GeneralLinearGroup.map (RingHom.id ℂ))) = M := by
        rw [complex_component_eq_characterDetLine p a, CharacterDetLine, Submodule.map_span, Set.image_singleton]; rfl
      rw [x, ind_borel_one_eq_characterDetLine (contDiffOn_complexCharHom _ _) o q, this]
      exact iso_rfl a.1.1
    · have q := complex_component_eq_characterDetLine (χ := heckeCharCompNorm C.le χ) (k := -j) (u := y) (fun z => by
        rw [heckeCharCompNorm_complex_component₂, r, iE, embeddingCases_conj, ← co_eq, p, unitsConj_val, chC_conj _ _ z.ne_zero]) (e ▸ (show Comp _ (c default).1 _ from b default))
      have : (CharacterDetLine (complexCharHom (-j) y)).map (LinearMap.funLeft ℂ ℂ (GeneralLinearGroup.map (starRingEnd ℂ))) = M := by
        rw [complex_component_eq_characterDetLine p a, CharacterDetLine, Submodule.map_span, Set.image_singleton]
        congr 2; funext g
        have := chC_conj (-j) y g.det.ne_zero
        rw [neg_neg] at this
        exact (congrArg (fun z : ℂˣ => chC (-j) y z) (AutomorphicRepresentationsGL.det_map' _ g)).trans this
      rw [x, ind_borel_one_eq_characterDetLine (contDiffOn_complexCharHom _ _) o q, this]
      exact iso_rfl a.1.1
end LocalCoefficients
end
end
