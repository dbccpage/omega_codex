import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
import Gln.Functoriality.SmallRank.AutomorphicForms.ModelComparison.AdelicIsomorphism
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.AdelicTopology
section
open MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.CM
open SymplecticTransfer
variable {H H' : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]
  [IsTopologicalGroup H]
  [Group H'] [TopologicalSpace H'] [MeasurableSpace H'] [BorelSpace H'] [IsTopologicalGroup H']
def subgroupRestrictEquiv {G G' : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G'] (e : G ≃ₜ* G')
    {U : Subgroup G} {U' : Subgroup G'} (h : ∀ g, e g ∈ U' ↔ g ∈ U) : U ≃ₜ* U' where
  toFun u := ⟨e u, (h _).2 u.2⟩
  invFun u := ⟨e.symm u, (h _).1 (by simp)⟩
  left_inv u := by simp
  right_inv u := by simp
  map_mul' u v := Subtype.ext (map_mul e _ _)
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _
theorem mp_e (e : H ≃ₜ* H') (μ : Measure H') : MeasurePreserving e (μ.map e.symm) μ :=
  MeasurePreserving.symm e.symm.toHomeomorph.toMeasurableEquiv ⟨e.symm.continuous.measurable, rfl⟩
theorem fd_tr (e : H ≃ₜ* H') {Γ : Subgroup H} {Γ' : Subgroup H'} (h : ∀ g, e g ∈ Γ' ↔ g ∈ Γ)
    {μ : Measure H'} {D : Set H'} (fd : IsFundamentalDomain Γ' D μ) :
    IsFundamentalDomain Γ (e ⁻¹' D) (μ.map e.symm) :=
  fd.preimage_of_equiv (mp_e e μ).quasiMeasurePreserving (e := (subgroupRestrictEquiv e h).symm) (subgroupRestrictEquiv e h).symm.bijective
    fun γ g => by
      show e (e.symm γ * g) = γ * e g
      simp
theorem emb_e (e : H ≃ₜ* H') : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
theorem isSegmentQuotientFamily_transport (e : H ≃ₜ* H') {Γ U : Subgroup H} {Γ' U' : Subgroup H'} (h : ∀ g, e g ∈ Γ' ↔ g ∈ Γ)
    (hU : ∀ g, e g ∈ U' ↔ g ∈ U) {ν E} (q : IsQ Γ' U' ν E) :
    IsQ Γ U (ν.map (subgroupRestrictEquiv e hU).symm) (subgroupRestrictEquiv e hU ⁻¹' E) := by
  obtain ⟨a, b, c, C, hC, d⟩ := q
  refine ⟨ContinuousMulEquiv.isHaarMeasure_map _ _, fd_tr (subgroupRestrictEquiv e hU) (fun g => h g.1) b, ?_,
    subgroupRestrictEquiv e hU ⁻¹' C, (subgroupRestrictEquiv e hU).toHomeomorph.isCompact_preimage.2 hC, Set.preimage_mono d⟩
  rw [(mp_e _ ν).measure_preimage_emb (emb_e _), c]
theorem flip (e : H ≃ₜ* H') {Γ : Subgroup H} {Γ' : Subgroup H'} (h : ∀ g, e g ∈ Γ' ↔ g ∈ Γ) (g) :
    e.symm g ∈ Γ ↔ g ∈ Γ' := by rw [← h]; simp
theorem cusp_tr (e : H ≃ₜ* H') {Γ : Subgroup H} {Γ' : Subgroup H'} (h : ∀ g, e g ∈ Γ' ↔ g ∈ Γ)
    {𝒩 𝒩'} (hN : ∀ U ∈ 𝒩, ∃ U' ∈ 𝒩', ∀ g, e g ∈ U' ↔ g ∈ U) {φ : H' → ℂ} (c : Cuspidal Γ' 𝒩' φ) :
    Cuspidal Γ 𝒩 (φ ∘ e) := by
  intro U hU ν E q g
  obtain ⟨U', hU', r⟩ := hN U hU
  have := c U' hU' _ _ (isSegmentQuotientFamily_transport e.symm (flip e h) (flip e r) q) (e g)
  rw [← (mp_e (subgroupRestrictEquiv e.symm (flip e r)) ν).setIntegral_preimage_emb (emb_e _)]
  simpa [subgroupRestrictEquiv] using this
variable (e : H ≃ₜ* H') {Γ : Subgroup H} {Γ' : Subgroup H'} (h : ∀ g, e g ∈ Γ' ↔ g ∈ Γ)
  {𝒩 : Set (Subgroup H)} {𝒩' : Set (Subgroup H')} (hN : ∀ U ∈ 𝒩, ∃ U' ∈ 𝒩', ∀ g, e g ∈ U' ↔ g ∈ U)
  (hN' : ∀ U' ∈ 𝒩', ∃ U ∈ 𝒩, ∀ g, e g ∈ U' ↔ g ∈ U) {μ : Measure H'} {D : Set H'}
theorem mp_r : MeasurePreserving e ((μ.map e.symm).restrict (e ⁻¹' D)) (μ.restrict D) :=
  (mp_e e μ).restrict_preimage_emb (emb_e e) D
theorem nrm_tr (φ : H' → ℂ) :
    eLpNorm (φ ∘ e) 2 ((μ.map e.symm).restrict (e ⁻¹' D)) = eLpNorm φ 2 (μ.restrict D) := by
  rw [← (emb_e e).eLpNorm_map_measure, (mp_r e).map_eq]
include h hN hN' in
theorem c2_tr (φ : H' → ℂ) : φ ∘ e ∈ C2 Γ 𝒩 (μ.map e.symm) (e ⁻¹' D) ↔ φ ∈ C2 Γ' 𝒩' μ D := by
  have m : MemLp (φ ∘ e) 2 ((μ.map e.symm).restrict (e ⁻¹' D)) ↔ MemLp φ 2 (μ.restrict D) := by
    rw [← (emb_e e).memLp_map_measure_iff, (mp_r e).map_eq]
  constructor
  · rintro ⟨a, b, c, d⟩
    refine ⟨e.toHomeomorph.comp_continuous_iff'.1 a, fun γ hγ g => ?_, m.1 c, ?_⟩
    · simpa using b _ ((flip e h γ).2 hγ) (e.symm g)
    · have := cusp_tr e.symm (flip e h) (fun U' hU' =>
        let ⟨U, a, b⟩ := hN' U' hU'; ⟨U, a, flip e b⟩) d
      simpa [Function.comp_def] using this
  · rintro ⟨a, b, c, d⟩
    exact ⟨a.comp e.continuous, fun γ hγ g => by simpa using b _ ((h γ).2 hγ) (e g), m.2 c,
      cusp_tr e h hN d⟩
def pull : (H' → ℂ) ≃ₗ[ℂ] (H → ℂ) := LinearEquiv.funCongrLeft ℂ ℂ e.toEquiv
theorem pull_apply (φ) : pull e φ = φ ∘ e := rfl
theorem mem_pull {σ : Submodule ℂ (H' → ℂ)} {φ} : φ ∘ e ∈ σ.map (pull e).toLinearMap ↔ φ ∈ σ :=
  ⟨fun ⟨_, a, b⟩ => (pull e).injective b ▸ a, fun a => ⟨φ, a, rfl⟩⟩
include h hN hN' in
theorem ci_tr (σ : Submodule ℂ (H' → ℂ)) :
    ClosedInv Γ 𝒩 (μ.map e.symm) (e ⁻¹' D) (σ.map (pull e).toLinearMap) ↔ ClosedInv Γ' 𝒩' μ D σ := by
  have r (g) (φ : H' → ℂ) : rt g (φ ∘ e) = rt (e g) φ ∘ e := by ext; simp [rt]
  constructor
  · rintro ⟨a, b, c⟩
    refine ⟨fun φ hφ => (c2_tr e h hN hN' φ).1 (a ((mem_pull e).2 hφ)), fun g φ hφ => ?_,
      fun φ hφ d => (mem_pull e).1 (c _ ((c2_tr e h hN hN' φ).2 hφ) fun ε hε => ?_)⟩
    · have := b (e.symm g) _ ((mem_pull e).2 hφ)
      rw [r, e.apply_symm_apply] at this
      exact (mem_pull e).1 this
    · obtain ⟨φ', x, y⟩ := d ε hε
      exact ⟨_, (mem_pull e).2 x, (nrm_tr e (φ - φ')).trans_lt y⟩
  · rintro ⟨a, b, c⟩
    refine ⟨?_, ?_, fun φ hφ d => ?_⟩
    · rintro _ ⟨φ, hφ, rfl⟩
      exact (c2_tr e h hN hN' φ).2 (a hφ)
    · rintro g _ ⟨φ, hφ, rfl⟩
      exact ⟨_, b (e g) φ hφ, (r g φ).symm⟩
    · obtain ⟨φ, rfl⟩ := (pull e).surjective φ
      refine (mem_pull e).2 (c _ ((c2_tr e h hN hN' φ).1 hφ) fun ε hε => ?_)
      obtain ⟨_, ⟨φ', x, rfl⟩, y⟩ := d ε hε
      exact ⟨φ', x, (nrm_tr e (φ - φ')).symm.trans_lt y⟩
include h hN hN' in
theorem cuspRep_tr {σ : Submodule ℂ (H' → ℂ)} (c : CuspRep Γ' 𝒩' μ D σ) :
    CuspRep Γ 𝒩 (μ.map e.symm) (e ⁻¹' D) (σ.map (pull e).toLinearMap) := by
  refine ⟨(ci_tr e h hN hN' σ).2 c.1, fun z => c.2.1 (Submodule.map_eq_bot_iff.1 z), fun τ hτ ci => ?_⟩
  obtain ⟨τ, rfl⟩ : ∃ τ' : Submodule ℂ (H' → ℂ), τ'.map (pull e).toLinearMap = τ :=
    ⟨_, Submodule.map_comap_eq_of_surjective (pull e).surjective τ⟩
  rcases c.2.2 τ ((Submodule.map_le_map_iff_of_injective (pull e).injective _ _).1 hτ)
    ((ci_tr e h hN hN' τ).1 ci) with rfl | rfl
  · exact Or.inl (by simp)
  · exact Or.inr rfl
end AutomorphicRepresentationsGL.CM
end
end
section
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.CM
open AdelicSymplecticBasics (Pl Fv)
variable {K : Type} [Field K] [NumberField K] [IsTotallyReal K] (S0 : Finset (Pl K))
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (e : Fin n ≃ ι)
abbrev rx (A : Type) [CommRing A] : GL (Fin n) A →* GL ι A :=
  Units.map (Matrix.reindexAlgEquiv A A e).toMulEquiv.toMonoidHom
theorem reindexGL_apply {A : Type} [CommRing A] (g : GL (Fin n) A) (a b) :
    (rx e A g).val a b = g.val (e.symm a) (e.symm b) := rfl
theorem rx_surjective {A : Type} [CommRing A] : Function.Surjective (rx e A) := fun g =>
  ⟨Units.map (Matrix.reindexAlgEquiv A A e).symm.toMulEquiv.toMonoidHom g, by
    ext a b; simp [reindexGL_apply]⟩
theorem adelicGL_ext₄ {x y : SymplecticTransfer.AdelicGL K S0 ι} (h1 : ∀ a b, x.1.val a b = y.1.val a b)
    (h2 : ∀ a b v, SymplecticTransfer.finiteAdeleEval v (x.2.val a b) = SymplecticTransfer.finiteAdeleEval v (y.2.val a b)) : x = y :=
  Prod.ext (Units.ext (Matrix.ext h1)) (Units.ext (Matrix.ext fun a b => SymplecticTransfer.finiteAdelesAway_ext (h2 a b)))
theorem EE_ratG_eq_ratGL [LinearOrder ι] (γ) : AdelicGLEquiv S0 e (rationalToAdelicGL₄ K _ γ) = SymplecticTransfer.rationalToAdelicGL₃ (rx e K γ) :=
  adelicGL_ext₄ S0 (fun _ _ => rfl) fun _ _ _ => rfl
def pw (w : InfinitePlace K) : SymplecticTransfer.RR K S0 →+* ℝ := (Pi.evalRingHom (fun _ => ℝ) w).comp (RingHom.fst _ _)
def pv (v : S0) : SymplecticTransfer.RR K S0 →+* Fv K v.1 := (Pi.evalRingHom (fun v : S0 => Fv K v.1) v).comp (RingHom.snd _ _)
def rpE : InfinitePlace K ≃ RP K := ⟨rp, Subtype.val, fun _ => rfl, fun _ => rfl⟩
theorem det_re {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (M : Matrix ι ι A)
    (N : Matrix (Fin n) (Fin n) B) (h : ∀ a b, f (M a b) = N (e.symm a) (e.symm b)) : f M.det = N.det := by
  rw [f.map_det, ← det_submatrix_equiv_self e.symm]
  exact congrArg det (Matrix.ext h)
theorem abDet_EE_eq_abI_detA [LinearOrder ι] (g) : SymplecticTransfer.abDet (AdelicGLEquiv S0 e g) = abI (adelicDet g) := by
  classical
  have h1 (w) : (AdelicGLEquiv S0 e g).1.val.det.1 w = (g.1.1 (rp w)).val.det :=
    det_re e (pw S0 w) _ _ fun _ _ => rfl
  have h2 (v : S0) : (AdelicGLEquiv S0 e g).1.val.det.2 v = ev v.1 g.2.val.det := by
    rw [RingHom.map_det]
    exact det_re e (pv S0 v) _ _ fun _ _ => rfl
  have h3 (v : SymplecticTransfer.Pf K S0) : SymplecticTransfer.finiteAdeleEval v (AdelicGLEquiv S0 e g).2.val.det = ev v.1 g.2.val.det := by
    rw [(ev v.1).map_det]
    exact det_re e _ _ _ fun _ _ => rfl
  have fin := SymplecticTransfer.finiteAdelicAbs_fin (SymplecticTransfer.gl_det_isUnit (AdelicGLEquiv S0 e g).2)
  simp only [h3] at fin
  simp only [SymplecticTransfer.abDet, SymplecticTransfer.semilocalAbs, SymplecticTransfer.finiteAdelicAbs, abI, adelicDet, h1, h2, h3, GeneralLinearGroup.val_det_apply,
    Finset.univ_eq_empty, Finset.prod_empty, mul_one, mul_assoc]
  congr 1
  · exact rpE.prod_comp fun w => |(g.1.1 w).val.det|
  · set f := fun v : Pl K => ‖ev v g.2.val.det‖
    have a : ∏ v : S0, f v = ∏ᶠ v ∈ (S0 : Set (Pl K)), f v := by
      rw [finprod_mem_coe_finset, Finset.prod_coe_sort]
    have b : ∏ᶠ v : SymplecticTransfer.Pf K S0, f v = ∏ᶠ v ∈ (S0 : Set (Pl K))ᶜ, f v :=
      finprod_set_coe_eq_finprod_mem (f := f) (S0 : Set (Pl K))ᶜ
    rw [a, b, ← finprod_mem_union' disjoint_compl_right (S0.finite_toSet.inter_of_left _)
      ((fin.image Subtype.val).subset fun v hv => ⟨⟨v, hv.1⟩, hv.2, rfl⟩)]
    simp
theorem one_e {A : Type} [CommRing A] (a b : ι) :
    (1 : Matrix (Fin n) (Fin n) A) (e.symm a) (e.symm b) = (1 : Matrix ι ι A) a b := by simp [one_apply]
theorem map_one_ap {A B κ : Type} [CommRing A] [CommRing B] [DecidableEq κ] (f : A →+* B) (a b : κ) :
    f ((1 : Matrix κ κ A) a b) = (1 : Matrix κ κ B) a b := by simp [one_apply, apply_ite f]
theorem EE_snd_eq_one_of_snd_eq_one {g : GA K (Fin n)} (h : g.2 = 1) : (AdelicGLEquiv S0 e g).2 = 1 :=
  Units.ext (Matrix.ext fun a b => SymplecticTransfer.finiteAdelesAway_ext fun v => by
    rw [evf_EE_snd_val_apply, h, Units.val_one, Units.val_one, map_one_ap, map_one_ap, one_e])
open Classical in
theorem EE_jR_fst_val_apply (w) (g : GL (Fin n) ℝ) (a b) : (AdelicGLEquiv S0 e (jR w g)).1.val (e a) (e b) =
    (fun w' => if w' = w.1 then g.val a b else (1 : Matrix (Fin n) (Fin n) ℝ) a b,
      (1 : Matrix (Fin n) (Fin n) _) a b) := by
  rw [EE_fst_val_apply]
  refine Prod.ext (funext fun w' => ?_) (funext fun v => ?_)
  · by_cases h : w' = w.1
    · subst h; simp [jR, rp]
    · have : rp w' ≠ w := fun x => h (congrArg Subtype.val x)
      simp [jR, this, h]
  · simp only [Equiv.symm_apply_apply]
    exact (map_one_ap _ _ _).trans (map_one_ap (Pi.evalRingHom (fun v : S0 => Fv K v.1) v) _ _).symm
theorem EE_fst_eq_one_iff_mem_GS {g : GL (Fin n) (FiniteAdeles₄ K)} : (AdelicGLEquiv S0 e (1, g)).1 = 1 ↔ g ∈ FiniteAdelicGLAwayFrom S0 n := by
  simp only [FiniteAdelicGLAwayFrom, Subgroup.mem_iInf, MonoidHom.mem_ker]
  constructor
  · intro h v hv
    refine Units.ext (Matrix.ext fun a b => ?_)
    have := congrArg (fun x : GL ι (SymplecticTransfer.RR K S0) => (x.val (e a) (e b)).2 ⟨v, hv⟩) h
    simp only [EE_fst_val_apply, Equiv.symm_apply_apply] at this
    refine this.trans ?_
    exact (map_one_ap (pv S0 ⟨v, hv⟩) _ _).trans (by simp [one_apply])
  · intro h
    refine Units.ext (Matrix.ext fun a b => Prod.ext (funext fun w => ?_) (funext fun v => ?_))
    · exact (one_e e a b).trans (map_one_ap (pw S0 w) _ _).symm
    · have := congrArg (fun x : GL (Fin n) (Fv K v.1) => x.val (e.symm a) (e.symm b)) (h v.1 v.2)
      exact this.trans ((one_e e a b).trans
        (map_one_ap (pv S0 v) _ _).symm)
theorem EE_jF_fst_eq_one_and_embAt [LinearOrder ι] (v : SymplecticTransfer.Pf K S0) (g) :
    (AdelicGLEquiv S0 e (finitePlaceEmbeddingGL v.1 g)).1 = 1 ∧ SymplecticTransfer.EmbAt v (rx e _ g) (AdelicGLEquiv S0 e (finitePlaceEmbeddingGL v.1 g)).2 := by
  refine ⟨(EE_fst_eq_one_iff_mem_GS S0 e).2 ?_, ?_, fun v' h => ?_⟩
  · simp only [FiniteAdelicGLAwayFrom, Subgroup.mem_iInf, MonoidHom.mem_ker]
    exact fun w hw => Loc.localComponent_finiteEmbedding_of_ne₂ (fun x : w = v.1 => v.2 (x ▸ hw)) g
  · refine Units.ext (Matrix.ext fun a b => ?_)
    exact congrArg (fun x : GL (Fin n) (Fv K v.1) => x.val (e.symm a) (e.symm b)) (Loc.cp_jF_snd v.1 g)
  · refine Units.ext (Matrix.ext fun a b => ?_)
    exact (congrArg (fun x : GL (Fin n) (Fv K v'.1) => x.val (e.symm a) (e.symm b))
      (Loc.localComponent_finiteEmbedding_of_ne₂ (fun x => h (Subtype.ext x)) g)).trans (one_e e a b)
theorem adelicGLEquiv_scalarExp (t : ℝ) : (AdelicGLEquiv S0 e (Loc.aa t)).1.val = diagonal fun _ => ((fun _ => Real.exp t), 1) := by
  refine Matrix.ext fun a b => ?_
  rw [EE_fst_val_apply]
  by_cases h : a = b
  · subst h; simp [Loc.aa, scA, aI, GeneralLinearGroup.scalar]; rfl
  · simp [Loc.aa, scA, aI, GeneralLinearGroup.scalar, h]; exact ⟨rfl, rfl⟩
theorem EE_aa_snd_eq_one (t : ℝ) : (AdelicGLEquiv S0 e (Loc.aa t)).2 = 1 := EE_snd_eq_one_of_snd_eq_one S0 e (map_one (GeneralLinearGroup.scalar _))
theorem cl_iff {G G' : Type} [Group G] [Group G'] [TopologicalSpace G] [TopologicalSpace G'] (E : G ≃ₜ* G')
    {S : Set G} {S' : Set G'} (h : ∀ g, E g ∈ S' ↔ g ∈ S) (g : G) :
    E g ∈ Subgroup.closure S' ↔ g ∈ Subgroup.closure S := by
  have : S' = E.toMulEquiv.toMonoidHom '' S := Set.ext fun y => by
    obtain ⟨x, rfl⟩ := E.surjective y
    exact (h x).trans (E.injective.mem_set_image).symm
  rw [this, ← MonoidHom.map_closure]
  exact Subgroup.mem_map_iff_mem E.injective
theorem EE_mem_radL_iff_mem_radA [LinearOrder ι] (wt : ι → ℤ) (g) :
    AdelicGLEquiv S0 e g ∈ SymplecticTransfer.adelicUnipotentRadicalGL K S0 ι wt ↔ g ∈ adelicUnipotentRadical K _ (wt ∘ e) := by
  refine cl_iff _ (fun g => ?_) g
  simp only [Set.mem_setOf_eq]
  refine ⟨fun ⟨h1, h2⟩ => ⟨fun w a b h => ?_, isEmptyElim, fun a b h => ext_ev fun v => ?_⟩,
    fun ⟨h1, _, h2⟩ => ⟨fun a b h => Prod.ext (funext fun w => ?_) (funext fun v => ?_),
      fun a b h => SymplecticTransfer.finiteAdelesAway_ext fun v => ?_⟩⟩
  · have := congrArg (fun x => x.1 w.1) (h1 (e a) (e b) h)
    simpa [EE_fst_val_apply, rp, one_apply, apply_ite Prod.fst, ite_apply] using this
  · by_cases hv : v ∈ S0
    · have := congrArg (fun x => x.2 ⟨v, hv⟩) (h1 (e a) (e b) h)
      simpa [EE_fst_val_apply, rp, one_apply, apply_ite Prod.snd, ite_apply, apply_ite (ev v)] using this
    · have := congrArg (SymplecticTransfer.finiteAdeleEval ⟨v, hv⟩) (h2 (e a) (e b) h)
      rw [evf_EE_snd_val_apply S0 e g _ _ ⟨v, hv⟩] at this
      simpa [ one_apply, apply_ite (SymplecticTransfer.finiteAdeleEval _), apply_ite (ev v)] using this
  · simp [EE_fst_val_apply, h1 (rp w) (e.symm a) (e.symm b) (by simpa using h), one_apply, apply_ite Prod.fst, ite_apply]
  · simp [EE_fst_val_apply, h2 (e.symm a) (e.symm b) (by simpa using h), one_apply, apply_ite Prod.snd, ite_apply,
      apply_ite (ev _)]
  · simp [evf_EE_snd_val_apply, h2 (e.symm a) (e.symm b) (by simpa using h), one_apply, apply_ite (SymplecticTransfer.finiteAdeleEval _),
      apply_ite (ev _)]
variable [LinearOrder ι]
def AdelicGLNormOneEquiv : G1 K (Fin n) ≃ₜ* SymplecticTransfer.G1 K S0 ι :=
  subgroupRestrictEquiv (AdelicGLEquiv S0 e) (cl_iff _ fun g => by simp only [Set.mem_setOf_eq, abDet_EE_eq_abI_detA])
theorem EG_val_eq_EE (g) : (AdelicGLNormOneEquiv S0 e g).1 = AdelicGLEquiv S0 e g.1 := rfl
theorem EG_symm_val_eq_EE_symm (g : SymplecticTransfer.G1 K S0 ι) : ((AdelicGLNormOneEquiv S0 e).symm g).1 = (AdelicGLEquiv S0 e).symm g.1 := rfl
theorem EG_mem_subgroupOf_Gamma_iff (g) : AdelicGLNormOneEquiv S0 e g ∈ (SymplecticTransfer.ΓL K S0 ι).subgroupOf (SymplecticTransfer.G1 K S0 ι) ↔ g ∈ Γ1 K (Fin n) := by
  simp only [Γ1, Subgroup.mem_subgroupOf, SymplecticTransfer.mem_ΓL, MonoidHom.mem_range, EG_val_eq_EE]
  refine ⟨fun ⟨γ, h⟩ => ?_, fun ⟨γ, h⟩ => ⟨_, by rw [← h, EE_ratG_eq_ratGL]⟩⟩
  obtain ⟨γ, rfl⟩ := rx_surjective e γ
  exact ⟨γ, (AdelicGLEquiv S0 e).injective (by rw [EE_ratG_eq_ratGL, h])⟩
variable (o : Fin n ≃o ι)
theorem EG_mem_radL_subgroupOf_iff (c : Fin n) (g) : AdelicGLNormOneEquiv S0 o.toEquiv g ∈ (SymplecticTransfer.adelicUnipotentRadicalGL K S0 ι fun a => if a ≤ o c then 1 else 0).subgroupOf
    (SymplecticTransfer.G1 K S0 ι) ↔ g ∈ (adelicUnipotentRadical K _ fun a => if a ≤ c then 1 else 0).subgroupOf (G1 K (Fin n)) := by
  simp only [Subgroup.mem_subgroupOf, EG_val_eq_EE, EE_mem_radL_iff_mem_radA]
  simp [Function.comp_def]
theorem exists_EG_mem_iff_of_source_subgroup : ∀ U ∈ 𝒩 K (Fin n), ∃ U' ∈ SymplecticTransfer.𝒩L K S0 ι, ∀ g, AdelicGLNormOneEquiv S0 o.toEquiv g ∈ U' ↔ g ∈ U := by
  rintro _ ⟨c, ⟨b, h⟩, rfl⟩
  exact ⟨_, ⟨o c, ⟨o b, o.lt_iff_lt.2 h⟩, rfl⟩, EG_mem_radL_subgroupOf_iff S0 o c⟩
theorem exists_EG_mem_iff_of_target_subgroup : ∀ U' ∈ SymplecticTransfer.𝒩L K S0 ι, ∃ U ∈ 𝒩 K (Fin n), ∀ g, AdelicGLNormOneEquiv S0 o.toEquiv g ∈ U' ↔ g ∈ U := by
  rintro _ ⟨c, ⟨b, h⟩, rfl⟩
  obtain ⟨c, rfl⟩ := o.surjective c
  obtain ⟨b, rfl⟩ := o.surjective b
  exact ⟨_, ⟨c, ⟨b, o.lt_iff_lt.1 h⟩, rfl⟩, EG_mem_radL_subgroupOf_iff S0 o c⟩
end AutomorphicRepresentationsGL.CM
end
end
section
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.CM
open AdelicSymplecticBasics (Pl Fv)
open Loc (aa pr tau dg)
section tw
variable {K : Type} [Field K] [NumberField K] {n : ℕ} (hA : T.HeckeAbs) (hC : T.Cusps)
include hC in
theorem tw_val (π : Cusp K (Fin n)) (z : ℂ) :
    (π.twAbs z).1 = π.1.map (mulFn fun g => (abI (adelicDet g) : ℂ) ^ z) := by
  exact congrArg Subtype.val (dif_pos ((hC K n π).2.2.2.2.1 z))
include hC hA in
theorem tw_tw (π : Cusp K (Fin n)) (z z' : ℂ) : (π.twAbs z).twAbs z' = π.twAbs (z + z') := by
  refine Subtype.ext ?_
  rw [tw_val hC, tw_val hC, tw_val hC, ← Submodule.map_comp]
  congr 1
  ext f g
  simp [mulFn, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 (Loc.ideleNorm_pos₃ hA (adelicDet g)).ne'), mul_assoc,
    mul_left_comm]
include hC in
theorem tw_zero (π : Cusp K (Fin n)) : π.twAbs 0 = π := by
  refine Subtype.ext ?_
  rw [tw_val hC]
  convert Submodule.map_id π.1
  ext f g
  simp [mulFn]
include hA in
theorem ideleNorm_det_scalarExp (t : ℝ) : abI (adelicDet (aa t : GA K (Fin n))) = Real.exp (n * dg K * t) := by
  rw [aa, Loc.adelicDet_adelicScalar₂, Loc.ideleNorm_pow hA, Loc.ideleNorm_realExpIdele, ← Real.exp_nat_mul]; simp [mul_assoc]
include hC hA in
theorem cen_tw {π : Cusp K (Fin n)} {s : ℂ} (h : Cen π.1 s) (z : ℂ) :
    Cen (π.twAbs z).1 (s + n * dg K * z) := by
  rw [tw_val hC]
  rintro _ ⟨φ, hφ, rfl⟩ t g
  have := ideleNorm_det_scalarExp (K := K) (n := n) hA t
  simp only [mulFn, LinearMap.coe_mk, AddHom.coe_mk, h φ hφ, Loc.adelicDet_mul₂, Loc.ideleNorm_mul₄ hA, aa] at this ⊢
  rw [this, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (Real.exp_pos _).le (Loc.ideleNorm_nonneg _),
    Complex.ofReal_exp, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _), ← Complex.ofReal_exp,
    ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp, add_mul, Complex.exp_add]
  push_cast
  ring_nf
theorem pr_aa_eq_one (t : ℝ) : pr hA (aa t : GA K (Fin n)) = 1 := Subtype.ext (by
  show aa (-tau (aa t)) * aa t = 1
  rcases n.eq_zero_or_pos with rfl | h
  · exact Prod.ext (Prod.ext (funext fun _ => Units.ext (Subsingleton.elim _ _))
      (funext fun _ => Units.ext (Subsingleton.elim _ _))) (Units.ext (Subsingleton.elim _ _))
  · have := (Loc.fieldDegree_pos₃ (K := K)).ne'
    have : (n : ℝ) ≠ 0 := by positivity
    rw [← Loc.splitCentre_add, tau, ideleNorm_det_scalarExp hA, Real.log_exp, Fintype.card_fin, mul_div_cancel_left₀ _ (by positivity),
      neg_add_cancel, Loc.splitCentre_zero])
theorem apply_scalarExp_mul_of_central_zero {V : Submodule ℂ (GA K (Fin n) → ℂ)} (h : Cen V 0) {φ} (hφ : φ ∈ V) (t : ℝ) (g) :
    φ (aa t * g) = φ g := by simpa [aa] using h φ hφ t g
theorem apply_proj_of_central_zero {V : Submodule ℂ (GA K (Fin n) → ℂ)} (h : Cen V 0) {φ} (hφ : φ ∈ V) (g) :
    φ (pr hA g).1 = φ g := apply_scalarExp_mul_of_central_zero h hφ _ g
end tw
variable {K : Type} [Field K] [NumberField K] [IsTotallyReal K] {S0 : Finset (Pl K)}
variable {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {n : ℕ} (o : Fin n ≃o ι) (hA : T.HeckeAbs)
instance : BorelSpace (G1 K (Fin n)) := ⟨rfl⟩
def pE : GA K (Fin n) →* SymplecticTransfer.G1 K S0 ι := (AdelicGLNormOneEquiv S0 o.toEquiv).toMulEquiv.toMonoidHom.comp (pr hA)
def ext : (SymplecticTransfer.G1 K S0 ι → ℂ) →ₗ[ℂ] (GA K (Fin n) → ℂ) := LinearMap.funLeft ℂ ℂ (pE o hA)
theorem extend_rightTranslate₂ (h) (φ : SymplecticTransfer.G1 K S0 ι → ℂ) : ext o hA (SymplecticTransfer.rt (pE o hA h) φ) = SymplecticTransfer.rt h (ext o hA φ) := by
  ext g; simp [ext, SymplecticTransfer.rt, LinearMap.funLeft]
theorem pE_EE_symm (g : SymplecticTransfer.G1 K S0 ι) : pE o hA ((AdelicGLEquiv S0 o.toEquiv).symm g.1) = g := by
  show AdelicGLNormOneEquiv S0 o.toEquiv (pr hA ((AdelicGLNormOneEquiv S0 o.toEquiv).symm g).1) = g
  rw [Loc.pr_coe_G1]; simp
theorem ext_symm (φ : SymplecticTransfer.G1 K S0 ι → ℂ) (g) : ext o hA φ ((AdelicGLEquiv S0 o.toEquiv).symm g.1) = φ g :=
  congrArg φ (pE_EE_symm o hA g)
theorem ext_inj : Function.Injective (ext (S0 := S0) o hA) := fun φ ψ h => funext fun g => by
  rw [← ext_symm o hA φ, h, ext_symm]
theorem extend_scalarExp_mul (φ : SymplecticTransfer.G1 K S0 ι → ℂ) (t g) : ext o hA φ (aa t * g) = ext o hA φ g := by
  simp [ext, LinearMap.funLeft, pE, pr_aa_eq_one]
theorem eq_ext {φ : GA K (Fin n) → ℂ} (h : ∀ t g, φ (aa t * g) = φ g) :
    ext o hA (fun g : SymplecticTransfer.G1 K S0 ι => φ ((AdelicGLEquiv S0 o.toEquiv).symm g.1)) = φ := by
  ext g
  show φ ((AdelicGLEquiv S0 o.toEquiv).symm (AdelicGLEquiv S0 o.toEquiv (pr hA g).1)) = _
  rw [ContinuousMulEquiv.symm_apply_apply]; exact h _ g
theorem cen_ext (σ : Submodule ℂ (SymplecticTransfer.G1 K S0 ι → ℂ)) : Cen (σ.map (ext o hA)) 0 := by
  rintro _ ⟨φ, -, rfl⟩ t g
  simpa [aa] using extend_scalarExp_mul o hA φ t g
def C0 (ρ : SymplecticTransfer.CuspFin K S0 ι) : Cusp K (Fin n) := ⟨ρ.ρ.map (ext o hA), ⟨0, cen_ext o hA _⟩,
  ρ.m.μ.map (AdelicGLNormOneEquiv S0 o.toEquiv).symm, AdelicGLNormOneEquiv S0 o.toEquiv ⁻¹' ρ.m.D,
  have := ρ.m.haar; ContinuousMulEquiv.isHaarMeasure_map _ _, fd_tr _ (EG_mem_subgroupOf_Gamma_iff S0 _) ρ.m.fd, by
    convert cuspRep_tr _ (EG_mem_subgroupOf_Gamma_iff S0 _) (exists_EG_mem_iff_of_source_subgroup S0 o) (exists_EG_mem_iff_of_target_subgroup S0 o) ρ.cusp using 1
    rw [← Submodule.map_comp]
    congr 1
    ext φ g
    exact congrArg (fun x => φ (AdelicGLNormOneEquiv S0 o.toEquiv x)) (Loc.pr_coe_G1 hA g)⟩
theorem lift_proj_of_archimedean_eq_one {g : GA K (Fin n)} (h : (AdelicGLEquiv S0 o.toEquiv g).1 = 1) :
    SymplecticTransfer.IsNormOneLift (AdelicGLEquiv S0 o.toEquiv g).2 (pE o hA g) := by
  have : (pE (S0 := S0) o hA g).1 = AdelicGLEquiv S0 o.toEquiv (aa (-tau g)) * AdelicGLEquiv S0 o.toEquiv g := map_mul _ _ _
  refine ⟨by rw [this, Prod.snd_mul, EE_aa_snd_eq_one, one_mul], _, Real.exp_pos (-tau g), ?_⟩
  rw [this, Prod.fst_mul, h, mul_one, adelicGLEquiv_scalarExp]
theorem continuous_reindexGL₆ {A : Type} [CommRing A] [TopologicalSpace A] (e : Fin n ≃ ι) : Continuous (rx e A) :=
  Units.continuous_map (continuous_matrix fun a b => continuous_id.matrix_elem _ _)
theorem good_comp {G G' : Type} [Group G] [Group G'] [TopologicalSpace G] [TopologicalSpace G'] (f : G →* G')
    (hc : Continuous f) (hs : Function.Surjective f) {ρ : AutomorphicComparison.Rp G'} (h : ρ.Good) :
    AutomorphicComparison.Rp.Good ⟨ρ.Y, ρ.π.comp f⟩ :=
  ⟨fun y => (h.1 y).preimage hc, h.2.1, fun W hW => h.2.2 W fun g => by
    obtain ⟨g, rfl⟩ := hs g; exact hW g⟩
theorem C0_loc (ρ : SymplecticTransfer.CuspFin K S0 ι) (v) (c : SymplecticTransfer.LocComp ρ v) :
    (C0 o hA ρ).IsLoc v.1 (reidx o.toEquiv (AutomorphicComparison.localComponentRep c)) := by
  refine ⟨good_comp _ (continuous_reindexGL₆ _) (rx_surjective _) (ρ := AutomorphicComparison.localComponentRep c) ⟨c.smooth, c.irr⟩,
    (ext o hA) ∘ₗ ρ.j ∘ₗ c.j, fun h => ?_, fun y => ⟨_, ρ.j_mem _, rfl⟩, fun g y => ?_⟩
  · have i : LinearMap.ker ρ.j = ⊥ := (ρ.irr.2 _ fun l y hy => by
      have := lift_proj_of_archimedean_eq_one o hA (g := (AdelicGLEquiv S0 o.toEquiv).symm (1, l))
        (congrArg Prod.fst ((AdelicGLEquiv S0 o.toEquiv).apply_symm_apply _))
      simp only [ContinuousMulEquiv.apply_symm_apply] at this
      rw [LinearMap.mem_ker] at hy ⊢
      rw [ρ.j_eq _ _ _ this, hy]; rfl).resolve_right fun h => ρ.j_ne (LinearMap.ker_eq_top.1 h)
    refine c.j_ne (LinearMap.ext fun y => LinearMap.ker_eq_bot.1 i (ext_inj o hA ?_))
    exact (LinearMap.congr_fun h y).trans (by simp; rfl)
  · obtain ⟨a, b⟩ := EE_jF_fst_eq_one_and_embAt S0 o.toEquiv v g
    exact (congrArg (ext o hA) ((congrArg ρ.j (c.j_eq _ _ y b)).trans
      (ρ.j_eq _ _ _ (lift_proj_of_archimedean_eq_one o hA a)))).trans (extend_rightTranslate₂ o hA _ _)
theorem fst_of {g : GA K (Fin n)} (e : Fin n ≃ ι) (h : (AdelicGLEquiv S0 e g).1 = 1) : g.1 = 1 := by
  refine Prod.ext (funext fun w => Units.ext (Matrix.ext fun a b => ?_)) (Subsingleton.elim _ _)
  have := congrArg (fun x : GL ι (SymplecticTransfer.RR K S0) => (x.val (e a) (e b)).1 w.1) h
  simpa [EE_fst_val_apply, rp, one_apply, apply_ite Prod.fst, ite_apply] using this
theorem eq_inr (e : Fin n ≃ ι) (l) : (1, ((AdelicGLEquiv S0 e).symm (1, l)).2) = (AdelicGLEquiv S0 e).symm (1, l) :=
  Prod.ext (fst_of e (congrArg Prod.fst ((AdelicGLEquiv S0 e).apply_symm_apply _))).symm rfl
def finiteAdelicGLToAwayFrom (e : Fin n ≃ ι) : GL ι (SymplecticTransfer.Af K S0) →* FiniteAdelicGLAwayFrom S0 n :=
  ((MonoidHom.snd _ _).comp ((AdelicGLEquiv S0 e).symm.toMulEquiv.toMonoidHom.comp (MonoidHom.inr _ _))).codRestrict _
    fun l => (EE_fst_eq_one_iff_mem_GS S0 e).1 (by
      show (AdelicGLEquiv S0 e (1, ((AdelicGLEquiv S0 e).symm (1, l)).2)).1 = 1
      rw [eq_inr]; simp)
theorem C0_surj (π : Cusp K (Fin n)) (hF : FlathDecomposition π) (h0 : Cen π.1 0) :
    ∃ ρ : SymplecticTransfer.CuspFin K S0 ι, C0 o hA ρ = π := by
  obtain ⟨-, μ, D, hμ, hD, hσ⟩ := π.2
  obtain ⟨r, hr, j, j0, jm, je⟩ := hF.part S0
  let e := o.toEquiv
  have g := good_comp (finiteAdelicGLToAwayFrom e) (((continuous_snd.comp (AdelicGLEquiv S0 e).symm.continuous).comp
    (Continuous.prodMk_right 1)).subtype_mk _) (fun g => ⟨(AdelicGLEquiv S0 e (1, g.1)).2, Subtype.ext (by
      show ((AdelicGLEquiv S0 e).symm (1, (AdelicGLEquiv S0 e (1, g.1)).2)).2 = _
      rw [← (EE_fst_eq_one_iff_mem_GS S0 e).2 g.2]; simp)⟩) hr
  let R : (GA K (Fin n) → ℂ) →ₗ[ℂ] (SymplecticTransfer.G1 K S0 ι → ℂ) := LinearMap.funLeft ℂ ℂ fun g => (AdelicGLEquiv S0 e).symm g.1
  have eR (φ) (h : φ ∈ π.1) : ext o hA (R φ) = φ := eq_ext o hA (apply_scalarExp_mul_of_central_zero h0 h)
  refine ⟨{ m := ⟨μ.map (AdelicGLNormOneEquiv S0 e).symm.symm, ContinuousMulEquiv.isHaarMeasure_map _ _,
              (AdelicGLNormOneEquiv S0 e).symm ⁻¹' D, fd_tr _ (flip _ (EG_mem_subgroupOf_Gamma_iff S0 e)) hD⟩
            ρ := π.1.map R
            cusp := ?_
            Y := r.Y
            π := r.π.comp (finiteAdelicGLToAwayFrom e)
            smooth := g.1
            irr := g.2
            j := R ∘ₗ j
            j_mem := fun y => ⟨_, (jm y).1, rfl⟩
            j_ne := fun h => j0 (LinearMap.ext fun y => ?_)
            j_eq := ?_ }, Subtype.ext ?_⟩
  · have := cuspRep_tr (AdelicGLNormOneEquiv S0 e).symm (flip _ (EG_mem_subgroupOf_Gamma_iff S0 e))
      (fun U hU => let ⟨U', a, b⟩ := exists_EG_mem_iff_of_target_subgroup S0 o U hU; ⟨U', a, flip _ b⟩)
      (fun U hU => let ⟨U', a, b⟩ := exists_EG_mem_iff_of_source_subgroup S0 o U hU; ⟨U', a, flip _ b⟩) hσ
    rw [← Submodule.map_comp] at this
    exact this
  · rw [← eR _ (jm y).1, show R (j y) = 0 from LinearMap.congr_fun h y]; rfl
  · rintro l x y ⟨a, t, ht, b⟩
    have : x.1 = AdelicGLEquiv S0 e (aa (Real.log t)) * (1, l) := Prod.ext (Units.ext (by
      rw [b, Prod.fst_mul, mul_one, adelicGLEquiv_scalarExp, Real.exp_log ht])) (by rw [Prod.snd_mul, EE_aa_snd_eq_one, one_mul, a])
    ext z
    show j (r.π (finiteAdelicGLToAwayFrom e l) y) ((AdelicGLEquiv S0 e).symm z.1) = j y ((AdelicGLEquiv S0 e).symm (z.1 * x.1))
    rw [je, this, map_mul, map_mul, ContinuousMulEquiv.symm_apply_apply, ← mul_assoc, Loc.mul_splitCentre_comm, mul_assoc,
      apply_scalarExp_mul_of_central_zero h0 (jm y).1, ← eq_inr]
    rfl
  · show (π.1.map R).map _ = _
    ext φ
    exact ⟨fun ⟨_, ⟨ψ, a, rfl⟩, b⟩ => b ▸ (eR ψ a).symm ▸ a, fun a => ⟨_, ⟨φ, a, rfl⟩, eR φ a⟩⟩
def TwistedCuspForm₂ (ρ : SymplecticTransfer.CuspFin K S0 ι) (t : ℝ) : Cusp K (Fin n) := (C0 o hA ρ).twAbs (t * Complex.I)
theorem CC_zero (hC : T.Cusps) (ρ : SymplecticTransfer.CuspFin K S0 ι) : TwistedCuspForm₂ o hA ρ 0 = C0 o hA ρ := by
  simp [TwistedCuspForm₂, tw_zero hC]
theorem CC_unit (hC : T.Cusps) (ρ : SymplecticTransfer.CuspFin K S0 ι) (t) : (TwistedCuspForm₂ o hA ρ t).Unitary :=
  ⟨_, by simp, cen_tw hA hC (π := C0 o hA ρ) (cen_ext o hA _) _⟩
theorem CC_surj (hF : FlathTheorem) (hC : T.Cusps) (hn : 0 < n) (π : Cusp K (Fin n)) (h : π.Unitary) :
    ∃ (ρ : SymplecticTransfer.CuspFin K S0 ι) (t : ℝ), TwistedCuspForm₂ o hA ρ t = π := by
  obtain ⟨s, hs, h⟩ := h
  have := (Loc.fieldDegree_pos₃ (K := K)).ne'
  have : (n : ℝ) ≠ 0 := by positivity
  obtain ⟨ρ, e⟩ := C0_surj (S0 := S0) o hA (π.twAbs (-((s.im / (n * dg K) : ℝ) * Complex.I))) (hF _ _ _) (by
    convert cen_tw hA hC h _
    rw [mul_neg, ← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      mul_div_cancel₀ _ (by positivity)]
    apply Complex.ext <;> simp [hs])
  exact ⟨ρ, _, by rw [TwistedCuspForm₂, e, tw_tw hA hC, neg_add_cancel, tw_zero hC]⟩
end AutomorphicRepresentationsGL.CM
namespace AutomorphicRepresentationsGL
open CM
theorem cmp (hF : FlathTheorem) (hC : T.Cusps) (hA : T.HeckeAbs) : T.Cmp := fun K _ _ _ S0 ι _ _ _ n o =>
  ⟨AdelicGLEquiv S0 o.toEquiv, TwistedCuspForm₂ o hA, EE_ratG_eq_ratGL S0 _, abDet_EE_eq_abI_detA S0 _, fun w g => ⟨EE_snd_eq_one_of_snd_eq_one S0 _ rfl, EE_jR_fst_val_apply S0 _ w g⟩,
    EE_jF_fst_eq_one_and_embAt S0 _, fun ρ t => by
      rw [CC_zero o hA hC]
      refine ⟨CC_unit o hA hC ρ t, rfl, cen_ext o hA _, fun φ => ⟨?_, fun ⟨a, φ', b, c⟩ => ⟨φ', b, ?_⟩⟩,
        C0_loc o hA ρ⟩
      · rintro ⟨φ', a, rfl⟩
        refine ⟨?_, φ', a, fun g => (ext_symm o hA φ' g).symm⟩
        have := cen_ext o hA (Submodule.span ℂ {φ'})
        rwa [Submodule.map_span, Set.image_singleton] at this
      · rw [funext c]; exact eq_ext o hA (apply_scalarExp_mul_of_central_zero a (Submodule.mem_span_singleton_self φ)),
    CC_surj o hA hF hC⟩
end AutomorphicRepresentationsGL
end
end
section
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.CM
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
theorem good_iso {G : Type} [Group G] [TopologicalSpace G] {ρ ρ' : Rp G} (h : IsIsomorphicRep ρ ρ') (g : ρ'.Good) :
    ρ.Good := by
  obtain ⟨e, h⟩ := h
  refine ⟨fun y => ?_, have := g.2.1; e.symm.injective.nontrivial, fun W hW => ?_⟩
  · convert g.1 (e y) using 3
    rw [← h, e.injective.eq_iff]
  · rcases g.2.2 (W.map e.toLinearMap) (by
      rintro x _ ⟨y, a, rfl⟩; exact ⟨_, hW x y a, h x y⟩) with a | a
    · exact Or.inl (Submodule.map_eq_bot_iff.1 a)
    · exact Or.inr (Submodule.map_eq_top_iff.1 a)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (e : Fin n ≃ ι)
theorem good_reidx {A : Type} [CommRing A] [TopologicalSpace A] {ρ : Rp (GL ι A)} (h : (reidx e ρ).Good) :
    ρ.Good := by
  let r : GL ι A →* GL (Fin n) A := Units.map (Matrix.reindexAlgEquiv A A e).symm.toMulEquiv.toMonoidHom
  have c : Continuous r := Units.continuous_map (continuous_matrix fun a b => continuous_id.matrix_elem _ _)
  have i (g) : rx e A (r g) = g := by ext a b; simp [reindexGL_apply, r]
  refine ⟨fun y => ?_, h.2.1, fun W hW => h.2.2 W fun g => hW _⟩
  have : {g | ρ.π g y = y} = r ⁻¹' {g | ρ.π (rx e A g) y = y} := Set.ext fun g => by simp [i]
  rw [this]; exact (h.1 y).preimage c
theorem iso_tw {F : Type} [Field F] [NumberField F] {v : Pl F} {ρ : Rp (GLv ι v)} {ρ' : Rp (GLv (Fin n) v)}
    (h : IsIsomorphicRep (reidx e ρ) ρ') (z : ℂ) : IsIsomorphicRep (reidx e (ρ.tw z)) (ρ'.tw z) := by
  obtain ⟨f, h⟩ := h
  refine ⟨f, fun g y => ?_⟩
  show f ((‖(rx e _ g).val.det‖ : ℂ) ^ z • (reidx e ρ).π g y) = (‖g.val.det‖ : ℂ) ^ z • ρ'.π g (f y)
  rw [map_smul, show (rx e _ g).val.det = g.val.det from det_submatrix_equiv_self e.symm _]
  exact congrArg _ (h g y)
theorem iso_trans {G : Type} [Group G] {a b c : Rp G} (h : IsIsomorphicRep a b) (h' : IsIsomorphicRep b c) : IsIsomorphicRep a c :=
  let ⟨e, h⟩ := h; let ⟨f, h'⟩ := h'; ⟨e.trans f, fun g y => by simp [h, h']⟩
end AutomorphicRepresentationsGL.CM
namespace AutomorphicRepresentationsGL
open CM SymmetricPowerDeduction
variable [Fact CharCusp]
def unitaryCuspFormOf (hA : T.HeckeAbs) {K : Type} [Field K] [NumberField K] [IsTotallyReal K] {S0 : Finset (AdelicSymplecticBasics.Pl K)}
    {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] (ρ : SymplecticTransfer.CuspFin K S0 ι) (t : ℝ) : UC K :=
  (UC.one K).or (TwistedCuspForm₂ (monoEquivOfFin ι rfl) hA ρ t)
theorem unitaryCuspFormOf_eq (hA : T.HeckeAbs) (hC : T.Cusps) {K : Type} [Field K] [NumberField K] [IsTotallyReal K]
    {S0 : Finset (AdelicSymplecticBasics.Pl K)} {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    (ρ : SymplecticTransfer.CuspFin K S0 ι) (t : ℝ) {n : ℕ} (o : Fin n ≃o ι) : (unitaryCuspFormOf hA ρ t).1 = ⟨n, TwistedCuspForm₂ o hA ρ t⟩ := by
  obtain rfl : Fintype.card ι = n := by simpa using (Fintype.card_congr o.toEquiv).symm
  rw [Subsingleton.elim o (monoEquivOfFin ι rfl)]
  exact congrArg Subtype.val (dif_pos ⟨Fintype.card_pos, CC_unit _ hA hC ρ t⟩)
def cuspFormDictionary₂ (hF : FlathTheorem) (hC : T.Cusps) (hA : T.HeckeAbs) (hH : LocalLanglandsGL) (hL : T.LocalComponentsAdmissible) {X : GaloisHodgeTateData}
    (R : AutomorphicComparison.LLC (world X)) (hR : ∀ (K : TotallyRealSubfield) (v : TotallyRealFieldFinitePlace K) (ι : Type) [Fintype ι] [DecidableEq ι]
      (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv ι v)), R.rec' ρ = rec' (WeilDeligneTheory.pt K v) ι ρ) (K : TotallyRealSubfield) (S0 : Finset (TotallyRealFieldFinitePlace K)) :
    AutomorphicComparison.CuspFormDictionary₃ R K S0 where
  cusp ρ t := unitaryCuspFormOf hA ρ t
  rank ρ t _ := congrArg Sigma.fst (unitaryCuspFormOf_eq hA hC ρ t (monoEquivOfFin _ rfl))
  par := fun {ι} _ _ _ ρ t v c _ => by
    let o := monoEquivOfFin ι rfl
    have e := unitaryCuspFormOf_eq hA hC ρ t o
    have I : IsRec (WeilDeligneTheory.pt K v.1) (rec' _) := (Classical.epsilon_spec hH).1 _
    have a := hL _ _ (C0 o hA ρ) v.1
    have b := iso_tw _ (a.2.2.1 _ (C0_loc o hA ρ v c)) (t * Complex.I)
    have d := a.2.2.2.2.1 (t * Complex.I)
    rw [hR]
    show Cusp.par (WeilDeligneTheory.pt K v.1) (unitaryCuspFormOf hA ρ t).1.2 = _
    rw [e]
    exact (I.iso _ _ o.toEquiv _ _ (good_reidx _ (good_iso b d.1))
      (iso_trans b ((hL _ _ _ _).2.2.1 _ d))).symm
  surj := fun {ι} _ _ _ π h => by
    obtain ⟨⟨n, π⟩, h0, hu⟩ := π
    obtain rfl : Fintype.card ι = n := h
    have : Nonempty ι := Fintype.card_pos_iff.1 h0
    obtain ⟨ρ, t, e⟩ := CC_surj (S0 := S0) (monoEquivOfFin ι rfl) hA hF hC h0 π hu
    exact ⟨ρ, t, Subtype.ext ((unitaryCuspFormOf_eq hA hC ρ t _).trans (by rw [e]))⟩
end AutomorphicRepresentationsGL
end
end
