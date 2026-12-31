import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.KFiniteVectors
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
section
open NumberField Set Filter Topology Function MeasureTheory Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.NumberFieldFlath
open SymplecticTransfer AutomorphicRepresentationsGL LocalHarmonicAnalysis.GlobalFlathSymplectic
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL.Loc (Kf mem_Kf cp cp_jF_snd localComponent_finiteEmbedding_of_ne₂ finiteEmbedding_fst gl_ext continuous_localComponent₂ eventually_localComponent_mem_integral₂ Kf_compact)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {π : Cusp K (Fin n)}
theorem tp : Tp K n := ⟨locallyProfinite_GL_finiteAdeles, Kf_open⟩
def cA (v : Pl K) : AutomorphicRepresentationsGL.GA K (Fin n) →* GL (Fin n) (Fv K v) := (cp v).comp (MonoidHom.snd _ _)
theorem adelicGL_ext₃ {a b : AutomorphicRepresentationsGL.GA K (Fin n)} (h : a.1 = b.1) (h' : ∀ v, cA v a = cA v b) : a = b := Prod.ext h (gl_ext h')
theorem cA_jF_eq_self (v : Pl K) (g : GL (Fin n) (Fv K v)) : cA v (finitePlaceEmbeddingGL v g) = g := cp_jF_snd v g
theorem cA_jF_eq_one_of_ne {v w : Pl K} (h : w ≠ v) (g : GL (Fin n) (Fv K v)) : cA w (finitePlaceEmbeddingGL v g) = 1 := localComponent_finiteEmbedding_of_ne₂ h g
theorem mem_adelicCompact_iff_components {g : AutomorphicRepresentationsGL.GA K (Fin n)} : g ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n ↔ g.1 ∈ ArchimedeanMaximalCompactGL K n ∧ ∀ v, cA v g ∈ IntegralGLSubgroup v (Fin n) := by
  rw [mem_KA', Loc.mem_Kf]; rfl
theorem jF_mem_KA_of_integral {v : Pl K} {k} (h : k ∈ IntegralGLSubgroup v (Fin n)) : finitePlaceEmbeddingGL v k ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n := mem_adelicCompact_iff_components.2 ⟨one_mem _, fun w => by
  by_cases e : w = v
  · subst e; rwa [cA_jF_eq_self]
  · rw [cA_jF_eq_one_of_ne e]; exact one_mem _⟩
theorem isLocalProductRight_finitePlace (v : Pl K) : Fl (cA (n := n) v).ker.subtype (finitePlaceEmbeddingGL v) where
  c1 := continuous_subtype_val
  c2 := continuous_finitePlaceEmbedding v
  comm a b := adelicGL_ext₃ (by simp [finiteEmbedding_fst]) fun w => by
    by_cases e : w = v
    · subst e; simp [show cA w a.1 = 1 from a.2]
    · simp [cA_jF_eq_one_of_ne e]
  surj h := ⟨⟨h * (finitePlaceEmbeddingGL v (cA v h))⁻¹, by simp [MonoidHom.mem_ker, cA_jF_eq_self]⟩, cA v h, by simp⟩
  lg U hU := let ⟨m, h⟩ := exists_principalCongruenceSubgroupGL hU; ⟨PrincipalCongruenceSubgroupGL v _ m, principalCongruenceSubgroupGL_open m, principalCongruenceSubgroupGL_compact m, h⟩
  nb J hJ := mem_of_superset ((hJ.preimage ((continuous_localComponent₂ v).comp continuous_snd)).mem_nhds (by simp)) fun h a =>
    ⟨⟨h * (finitePlaceEmbeddingGL v (cA v h))⁻¹, by simp [MonoidHom.mem_ker, cA_jF_eq_self]⟩, cA v h, a, by simp⟩
theorem ex_S (S : Finset (Pl K)) (h : AutomorphicRepresentationsGL.GA K (Fin n)) : ∃ a : AutomorphicRepresentationsGL.GA K (Fin n), a.1 = 1 ∧ (∀ v ∈ S, cA v a = cA v h) ∧
    ∀ v ∉ S, cA v a = 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, rfl, by simp, by simp⟩
  | insert v S hv ih =>
    obtain ⟨a, h1, h2, h3⟩ := ih
    refine ⟨finitePlaceEmbeddingGL v (cA v h) * a, by simp [finiteEmbedding_fst, h1], fun w hw => ?_, fun w hw => ?_⟩
    · rcases Finset.mem_insert.1 hw with rfl | e
      · simp [cA_jF_eq_self, h3 _ hv]
      · rw [map_mul, cA_jF_eq_one_of_ne (by rintro rfl; exact hv e), h2 w e, one_mul]
    · rw [Finset.mem_insert, not_or] at hw
      rw [map_mul, cA_jF_eq_one_of_ne hw.1, h3 w hw.2, one_mul]
def SupportedAtSubgroup (S : Finset (Pl K)) (n : ℕ) : Subgroup (AutomorphicRepresentationsGL.GA K (Fin n)) := ⨅ v ∉ S, (cA v).ker
theorem mem_supportedAtSubgroup {S : Finset (Pl K)} {g} : g ∈ SupportedAtSubgroup S n ↔ ∀ v ∉ S, cA v g = 1 := by simp [SupportedAtSubgroup, Subgroup.mem_iInf]
theorem mem_trivialAtSubgroup_iff₂ {S : Finset (Pl K)} {g} : g ∈ AutomorphicRepresentationsGL.FiniteAdelicGLAwayFrom S n ↔ ∀ v ∈ S, cp v g = 1 := by simp [AutomorphicRepresentationsGL.FiniteAdelicGLAwayFrom, Subgroup.mem_iInf]
theorem isClosed_trivialAtSubgroup (S : Finset (Pl K)) : IsClosed (AutomorphicRepresentationsGL.FiniteAdelicGLAwayFrom S n : Set (GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K))) := by
  rw [show (AutomorphicRepresentationsGL.FiniteAdelicGLAwayFrom S n : Set (GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K))) = ⋂ v ∈ S, cp v ⁻¹' {1} from Set.ext fun g => by simp [mem_trivialAtSubgroup_iff₂]]
  exact isClosed_biInter fun v _ => isClosed_singleton.preimage (continuous_localComponent₂ v)
def jS (S : Finset (Pl K)) : AutomorphicRepresentationsGL.FiniteAdelicGLAwayFrom S n →* AutomorphicRepresentationsGL.GA K (Fin n) := (MonoidHom.inr _ _).comp (Subgroup.subtype _)
theorem dec_S (S : Finset (Pl K)) (h : AutomorphicRepresentationsGL.GA K (Fin n)) : ∃ (a : SupportedAtSubgroup S n) (b : AutomorphicRepresentationsGL.FiniteAdelicGLAwayFrom S n), h = a.1 * jS S b ∧
    (∀ v ∉ S, cp v b.1 = cA v h) ∧ a.1.1 = h.1 ∧ ∀ v ∈ S, cA v a.1 = cA v h := by
  obtain ⟨a, h1, h2, h3⟩ := ex_S S h
  refine ⟨⟨(h.1, a.2), mem_supportedAtSubgroup.2 h3⟩, ⟨a.2⁻¹ * h.2, mem_trivialAtSubgroup_iff₂.2 fun v hv => ?_⟩, by simp [jS], fun v hv => ?_, rfl, h2⟩
  · rw [map_mul, map_inv, show cp v a.2 = cp v h.2 from h2 v hv, inv_mul_cancel]
  · rw [map_mul, map_inv, show cp v a.2 = 1 from h3 v hv, inv_one, one_mul]; rfl
theorem flS (S : Finset (Pl K)) : Fl (SupportedAtSubgroup S n).subtype (jS S) where
  c1 := continuous_subtype_val
  c2 := (Continuous.prodMk_right 1).comp continuous_subtype_val
  comm a b := adelicGL_ext₃ (by simp [jS]) fun w => by
    by_cases e : w ∈ S
    · simp [show cA w (jS S b) = 1 from mem_trivialAtSubgroup_iff₂.1 b.2 w e]
    · simp [mem_supportedAtSubgroup.1 a.2 w e]
  surj h := let ⟨a, b, e, _⟩ := dec_S S h; ⟨a, b, e⟩
  lg U hU := by
    obtain ⟨V, hV, s⟩ := (mem_nhds_induced _ _ _).1 hU
    obtain ⟨J, a, b, c⟩ := locallyProfinite_GL_finiteAdeles V hV
    exact ⟨J.subgroupOf _, a.preimage continuous_subtype_val,
      (isClosed_trivialAtSubgroup S).isClosedEmbedding_subtypeVal.isCompact_preimage b, fun x hx => s (c hx)⟩
  nb J hJ := by
    obtain ⟨V, hV, s⟩ := (mem_nhds_induced _ _ _).1 (hJ.mem_nhds J.one_mem)
    have c : ∀ S : Finset (Pl K), ∀ U ∈ 𝓝 (1 : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)), ∀ᶠ h in 𝓝 (1 : AutomorphicRepresentationsGL.GA K (Fin n)),
        ∀ a : AutomorphicRepresentationsGL.GA K (Fin n), (∀ v ∈ S, cA v a = cA v h) → (∀ v ∉ S, cA v a = 1) → a.2 ∈ U := fun S => by
      classical
      induction S using Finset.induction_on with
      | empty =>
        refine fun U hU => .of_forall fun h a _ e => ?_
        rw [show a.2 = 1 from gl_ext fun v => (e v (by simp)).trans (map_one _).symm]; exact mem_of_mem_nhds hU
      | insert v S hv ih =>
        intro U hU
        obtain ⟨W, hW, w⟩ := exists_nhds_one_split hU
        filter_upwards [ih W hW, ((continuous_snd.comp ((continuous_finitePlaceEmbedding v).comp ((continuous_localComponent₂ v).comp continuous_snd))).tendsto'
          1 1 (by simp)).eventually hW] with h h1 h2 a a1 a2
        have := w _ h2 _ (h1 ((finitePlaceEmbeddingGL v (cA v h))⁻¹ * a) (fun u hu => by
          rw [map_mul, map_inv, cA_jF_eq_one_of_ne (by rintro rfl; exact hv hu), a1 u (Finset.mem_insert_of_mem hu)]; simp)
          fun u hu => by
            by_cases e : u = v
            · subst e; simp [cA_jF_eq_self, a1 u (Finset.mem_insert_self _ _)]
            · rw [map_mul, map_inv, cA_jF_eq_one_of_ne e, a2 u (by simp [e, hu])]; simp)
        simpa [cA] using this
    obtain ⟨W', hW', w'⟩ := exists_nhds_one_split hV
    filter_upwards [c S _ (inv_mem_nhds_one _ hW'), (continuous_snd.tendsto' (1 : AutomorphicRepresentationsGL.GA K (Fin n)) 1 rfl).eventually hW']
      with h h1 h2
    obtain ⟨a, b, e, -, -, e3⟩ := dec_S S h
    refine ⟨a, b, s ?_, e⟩
    have := w' _ (Set.mem_inv.1 (h1 a.1 e3 (mem_supportedAtSubgroup.1 a.2))) _ h2
    rwa [show h.2 = a.1.2 * b.1 from congrArg Prod.snd e, inv_mul_cancel_left] at this
theorem ev_J {J : Subgroup (GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K))} (Jo : IsOpen (J : Set (GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)))) :
    ∀ᶠ v in cofinite, ∀ k ∈ IntegralGLSubgroup v (Fin n), (finitePlaceEmbeddingGL v k).2 ∈ J := by
  obtain ⟨S, hS⟩ := (Kf_compact.diff Jo).elim_finite_subfamily_closed (fun v : Pl K => cp v ⁻¹' {1})
    (fun v => isClosed_singleton.preimage (continuous_localComponent₂ v)) (Set.disjoint_left.2 fun g a b => a.2 (by
      rw [show g = 1 from gl_ext fun v => (mem_iInter.1 b v).trans (map_one _).symm]; exact J.one_mem))
  filter_upwards [S.eventually_cofinite_notMem] with v hv k hk
  by_contra c
  exact Set.eq_empty_iff_forall_notMem.1 hS.inter_eq (finitePlaceEmbeddingGL v k).2 ⟨⟨(mem_KA'.1 (jF_mem_KA_of_integral hk)).2, c⟩, mem_iInter₂.2 fun w hw =>
    localComponent_finiteEmbedding_of_ne₂ (fun e : w = v => hv (e ▸ hw)) k⟩
theorem flath (π : Cusp K (Fin n)) : AutomorphicRepresentationsGL.FlathDecomposition π := by
  classical
  obtain ⟨D⟩ := dat π
  have V := fun v => D.split tp (isLocalProductRight_finitePlace v) {a | a.1 ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n} (IntegralGLSubgroup v _) integralGLSubgroup_open integralGLSubgroup_compact (fun _ h => h)
    (fun _ => jF_mem_KA_of_integral) fun k hk => ⟨⟨k * (finitePlaceEmbeddingGL v (cA v k))⁻¹, by simp [MonoidHom.mem_ker, cA_jF_eq_self]⟩,
      mul_mem hk (inv_mem (jF_mem_KA_of_integral ((mem_adelicCompact_iff_components.1 hk).2 v))), cA v k, (mem_adelicCompact_iff_components.1 hk).2 v, by simp⟩
  obtain ⟨φ, h1, h0⟩ := D.ex tp
  have h0' : φ.1 ≠ 0 := fun e => h0 (Subtype.ext e)
  refine ⟨⟨φ.1, h1, h0'⟩, fun v => (V v).1, fun w => ?_, fun w => ?_, ?_, fun S => ?_⟩
  · refine D.arch tp ((MonoidHom.inl _ _).comp (MonoidHom.mulSingle (fun _ => GL (Fin n) ℝ) w))
      ((Pi.evalMonoidHom _ w).comp (MonoidHom.fst _ _)) (continuous_fst.comp (continuous_realPlaceEmbedding₂ w))
      ((continuous_apply w).comp continuous_fst) (by simp)
      (fun a b h => Prod.ext (funext fun u => ?_) (by simp)) (fun k hk => ⟨fun u _ => ?_, one_mem _⟩)
      (fun k hk => hk.1 w trivial) (e := (Fintype.card (Fin n) * dK K : ℝ)⁻¹) fun g => ?_
    · by_cases e : u = w
      · subst e; simp [show b.1 u = 1 from h]
      · simp [e]
    · by_cases e : u = w
      · subst e; simpa using hk
      · simp [e]
    · rw [tG, ideleNorm_eq_prod, div_eq_inv_mul, Finset.prod_eq_single w (fun u _ e => by simp [adelicDet, e]) (by simp)]
      simp [adelicDet, finiteIdelicNorm_one]
  · refine D.arch tp ((MonoidHom.inr _ _).comp (MonoidHom.mulSingle (fun _ => GL (Fin n) ℂ) w))
      ((Pi.evalMonoidHom _ w).comp (MonoidHom.snd _ _)) (continuous_fst.comp (continuous_complexPlaceEmbedding w))
      ((continuous_apply w).comp continuous_snd) (by simp)
      (fun a b h => Prod.ext (by simp) (funext fun u => ?_)) (fun k hk => ⟨one_mem _, fun u _ => ?_⟩)
      (fun k hk => hk.2 w trivial) (e := (Fintype.card (Fin n) * dK K : ℝ)⁻¹ * 2) fun g => ?_
    · by_cases e : u = w
      · subst e; simp [show b.2 u = 1 from h]
      · simp [e]
    · by_cases e : u = w
      · subst e; simpa using hk
      · simp [e]
    · rw [tG, ideleNorm_eq_prod, div_eq_inv_mul, Finset.prod_eq_single (s := Finset.univ) w (fun u _ e => by simp [adelicDet, e]) (by simp)]
      simp [adelicDet, finiteIdelicNorm_one, mul_assoc]
  · have sm := D.sm (flI tp) (Kf_open.mem_nhds (one_mem _)) (fun b hb => mem_KA'.2 ⟨one_mem _, hb⟩) ((D.fin_iff φ).1 h1)
    obtain ⟨J, Jo, -, hJ⟩ := locallyProfinite_GL_finiteAdeles _ sm
    have : ∀ᶠ v in cofinite, ∀ k ∈ IntegralGLSubgroup v (Fin n), (finitePlaceEmbeddingGL v k).2 ∈ J := ev_J Jo
    filter_upwards [this] with v hv ρ ⟨a, j, b1, b2, b3⟩
    exact (V v).2 ρ j a b1 b2 b3 (D.i φ) (fun e => h0 (D.inj (e.trans (map_zero _).symm))) fun k hk => hJ (hv k hk)
  · obtain ⟨ρ, a, -, b⟩ := (D.split tp (flS S) {a | a.1 ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n} ((Kf K _).subgroupOf _)
      (Kf_open.preimage continuous_subtype_val) ((isClosed_trivialAtSubgroup S).isClosedEmbedding_subtypeVal.isCompact_preimage Kf_compact)
      (fun _ h => h) (fun b hb => mem_KA'.2 ⟨one_mem _, hb⟩) fun k hk => by
        obtain ⟨a, b, e, e1, e2, e3⟩ := dec_S S k
        refine ⟨a, mem_adelicCompact_iff_components.2 ⟨e2 ▸ (mem_adelicCompact_iff_components.1 hk).1, fun v => ?_⟩, b, Loc.mem_Kf.2 fun v => show cp v b.1 ∈ _ from ?_, e⟩ <;> by_cases c : v ∈ S
        · rw [e3 v c]; exact (mem_adelicCompact_iff_components.1 hk).2 v
        · rw [mem_supportedAtSubgroup.1 a.2 v c]; exact one_mem _
        · exact (mem_trivialAtSubgroup_iff₂.1 b.2 v c).symm ▸ one_mem _
        · exact (e1 v c).symm ▸ (mem_adelicCompact_iff_components.1 hk).2 v).1
    by_contra! c
    refine h0' ((Submodule.span_le (p := ⊥)).2 ?_ (b h1))
    rintro _ ⟨j, c1, c2, y, rfl⟩
    by_contra z
    obtain ⟨g, y', e⟩ := c ρ a j (by rintro rfl; exact z rfl) c1
    exact e (c2 g y')
end LocalHarmonicAnalysis.NumberFieldFlath
theorem LocalHarmonicAnalysis.flathAll : AutomorphicRepresentationsGL.FlathTheorem := fun _ _ _ _ π => LocalHarmonicAnalysis.NumberFieldFlath.flath π
end
end
section
open Set Filter Topology Function MeasureTheory Matrix
open scoped ComplexConjugate InnerProductSpace ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanFlathFactors
open SymplecticTransfer WhittakerFunctionals LocalHarmonicAnalysis.HarishChandraAdmissibility AutomorphicRepresentationsGL LocalHarmonicAnalysis.GlobalFlathSymplectic ContinuousLinearMap
open AutomorphicRepresentationsGL.Loc (mem_adelicMaximalCompact isCompact_adelicMaximalCompact₄ Kf mem_Kf cp isCompact_unitaryMaximalCompact expG_add expG_zero continuous_expG lD)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {π : Cusp K (Fin n)} (D : Dat π) {𝕜 : Type} [RCLike 𝕜]
def Tw (M : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)) : Prop := ∃ (σ : URep (GL (Fin n) 𝕜)) (a : σ.E) (s : ℂ), a ≠ 0 ∧
  M = LinearMap.range (cf σ (fun g => Complex.exp (s * Real.log ‖g.val.det‖)) a)
include D in
set_option maxHeartbeats 2000000 in
theorem arch (T : Tp K n) (j0 : GL (Fin n) 𝕜 →* ArchimedeanGeneralLinear K n) (p : ArchimedeanGeneralLinear K n →* GL (Fin n) 𝕜) (cj : Continuous j0)
    (cp : Continuous p) (pj : ∀ a, p (j0 a) = a) (cm : ∀ a b, p b = 1 → j0 a * b = b * j0 a)
    (k1 : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), j0 k ∈ ArchimedeanMaximalCompactGL K n) (k2 : ∀ k ∈ ArchimedeanMaximalCompactGL K n, p k ∈ UnitaryMaximalCompact 𝕜 (Fin n)) {e : ℝ}
    (he : ∀ g, tG ((j0 g, 1) : AutomorphicRepresentationsGL.GA K (Fin n)) = e * Real.log ‖g.val.det‖) :
    ∃ M, Tw M ∧ IsIrreducibleAdmissibleLieKModule M ∧ π.fin ⊆ Submodule.span ℂ {φ | ∃ T, IsGKModuleMap ((MonoidHom.inl _ _).comp j0) M π.1 T ∧
      (∀ f ∈ M, T f ∈ π.fin) ∧ φ ∈ M.map T} := by
  set j : GL (Fin n) 𝕜 →* AutomorphicRepresentationsGL.GA K (Fin n) := (MonoidHom.inl _ _).comp j0 with hj
  have jK : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), j k ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n := fun k hk => mem_KA'.2 ⟨k1 k hk, one_mem _⟩
  obtain ⟨A, hA⟩ : ∃ A : URep (GL (Fin n) 𝕜), BoundedIntertwiners A (ur D.E) j ≠ ⊥ := by
    obtain ⟨E, ip, hE, P⟩ := D.pk (flI T)
    obtain ⟨B, S, b, s1, s2, -⟩ := factor (archimedeanMatrixGroup K n).cpt (adm_of (archimedeanMatrixGroup K n)) E j0 cj _ isCompact_unitaryMaximalCompact (ArchimedeanMaximalCompactGL K n ⊓ p.ker)
      ((archimedeanMatrixGroup K n).cpt.inter_right (isClosed_singleton.preimage cp)) (fun a b => cm a b.1 b.2.2) fun k hk =>
        ⟨p k, k2 k hk, (j0 (p k))⁻¹ * k, Subgroup.mem_inf.2 ⟨mul_mem (inv_mem (k1 _ (k2 k hk))) hk,
          by simp [MonoidHom.mem_ker, pj]⟩, by simp⟩
    obtain ⟨y, hy, y0⟩ := (Submodule.ne_bot_iff _).1 hE
    refine ⟨B, (Submodule.ne_bot_iff _).2 ⟨y ∘L S, fun g u => (congrArg y (s1 g u)).trans (hy.1 _ _), fun z => ?_⟩⟩
    have := P.inner_eq ⟨y, hy⟩ ⟨y, hy⟩ (S b) (S b)
    rw [show y (S b) = 0 from DFunLike.congr_fun z b, inner_zero_left, eq_comm, mul_eq_zero, inner_self_eq_zero] at this
    refine s2 (this.resolve_left fun h => ?_)
    simpa [h] using P.pd.1 ⟨y, hy⟩ fun e => y0 (congrArg Subtype.val e)
  let C : Subgroup (AutomorphicRepresentationsGL.GA K (Fin n)) := (p.comp (MonoidHom.fst _ _)).ker
  have dec : ∀ k : AutomorphicRepresentationsGL.GA K (Fin n), (j (p k.1))⁻¹ * k ∈ C := fun k => by simp [C, hj, MonoidHom.mem_ker, pj]
  have cmm : ∀ a (b : C), j a * b.1 = b.1 * j a := fun a b => Prod.ext (cm a b.1.1 b.2) (by simp [hj])
  obtain ⟨B, Φ, h1, h2⟩ := multiplicitySpaceIrreducible_holds _ C j C.subtype ⟨(Continuous.prodMk_left 1).comp cj, continuous_subtype_val, cmm,
    fun k => ⟨p k.1, ⟨_, dec k⟩, by simp⟩⟩ D.E A hA
  let χ : GL (Fin n) 𝕜 → ℂ := fun g => Complex.exp (D.s * tG (j g))
  have hχ : Ch χ := ⟨⟨fun x => Complex.exp (D.s * (e * Real.log ‖(of x).det‖ : ℝ)), fun x hx =>
      (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp x (contDiffAt_const.mul
        ((Loc.contDiff_det_matrixOf.contDiffAt.norm 𝕜 hx).log (norm_ne_zero_iff.2 hx))))).cexp.contDiffWithinAt,
      fun g => congrArg (fun t : ℝ => Complex.exp (D.s * t)) (he g)⟩,
    fun a b => by simp only [χ, map_mul, logNormDet_mul, ← Complex.exp_add]; push_cast; ring_nf,
    fun k hk => by simp [χ, tG_eq_zero_of_mem_KA (jK k hk)]⟩
  have := A.nontriv
  obtain ⟨a0, ha⟩ := exists_ne (0 : A.E)
  obtain ⟨s, hs⟩ := (cf A χ a0).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (matrixCoefficient_injective A hχ ha))
  have hs' : ∀ u, s (cf A χ a0 u) = u := DFunLike.congr_fun hs
  refine ⟨_, ⟨A, a0, D.s * e, ha, by congr 2; funext g; simp only [χ, hj]; erw [he g]; push_cast; ring_nf⟩,
    irrGK_range_coefficient A hχ ha, fun φ hφ => ?_⟩
  have kx := (D.fin_iff ⟨φ, hφ.1⟩).1 hφ
  have eφ := D.rp_i_eq_self ⟨φ, hφ.1⟩
  generalize D.i ⟨φ, hφ.1⟩ = x at kx eφ
  set U := Submodule.span ℂ ((fun k => D.E.ρ k x) '' AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n)
  have : FiniteDimensional ℂ U := kx
  let L : U →ₗ[ℂ] (UnitaryMaximalCompact 𝕜 (Fin n) → ℂ) := LinearMap.pi fun k => (innerₛₗ ℂ (D.E.ρ (j k) x)) ∘ₗ U.subtype
  obtain ⟨W, fd, hW⟩ := exists_finiteDimensional_of_inner_mem (generalLinearMatrixGroup₂ 𝕜 n) A (LinearMap.range L)
  let W0 := Submodule.span ℂ (Set.range fun b => adjoint (Φ b).1 x)
  have ad : ∀ b g y, adjoint (Φ b).1 (D.E.ρ (j g) y) = A.ρ g (adjoint (Φ b).1 y) := fun b g => adj_tw _ _ _ ((Φ b).2 g)
  have : FiniteDimensional ℂ W0 := Submodule.finiteDimensional_of_le (S₂ := W) (Submodule.span_le.2 (by
    rintro _ ⟨b, rfl⟩
    refine hW _ fun y => ⟨U.orthogonalProjectionOnto ((Φ b).1 y), funext fun k => ?_⟩
    show ⟪_, U.starProjection _⟫_ℂ = _
    rw [← ad, adjoint_inner_left, ← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.2 (show D.E.ρ (j k) x ∈ U from Submodule.subset_span ⟨_, jK _ k.2, rfl⟩)]))
  have WV : W0 ≤ KFiniteVectorSpace A := Submodule.span_le.2 (by
    rintro _ ⟨b, rfl⟩
    exact kx.map (π' := ur A) (adjoint (Φ b).1).toLinearMap fun k hk => ⟨_, jK k hk, (ad b k x).symm⟩)
  let u := stdOrthonormalBasis ℂ W0
  have nm : ∀ b (a : A.E), ‖(Φ b).1 a‖ = ‖a‖ * ‖b‖ := fun b a => by
    have := congrArg norm (h2 b b a a)
    simp only [inner_self_eq_norm_sq_to_K, norm_mul, norm_pow, norm_algebraMap', norm_norm] at this
    rw [← pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero, this]; ring
  let β : A.E → B.E →L[ℂ] D.E.E := fun a => LinearMap.mkContinuous
    { toFun := fun b => (Φ b).1 a, map_add' := fun _ _ => by simp, map_smul' := fun _ _ => by simp } ‖a‖ fun b => (nm b a).le
  have ex : x = ∑ i, (Φ (adjoint (β (u i).1) x)).1 (u i).1 := by
    obtain ⟨S, hS, S0⟩ := (Submodule.ne_bot_iff _).1 hA
    obtain ⟨a, ha⟩ := DFunLike.ne_iff.1 S0
    refine sub_eq_zero.1 (total D.E {y | ∃ b a, y = (Φ b).1 a} ?_ ⟨Φ.symm ⟨S, hS⟩, a, by simp⟩ ha ?_)
    · rintro g _ ⟨b, a, rfl⟩
      refine Submodule.subset_span ⟨B.ρ ⟨_, dec g⟩ b, A.ρ (p g.1) a, ?_⟩
      rw [(Φ _).2, h1, ← (ur D.E).mul]; simp
    · rintro _ ⟨b, a, rfl⟩
      have := congrArg (fun y : W0 => ⟪a, y.1⟫_ℂ) (u.sum_repr' ⟨_, Submodule.subset_span ⟨b, rfl⟩⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul, inner_sum, inner_smul_right, Submodule.coe_inner,
        adjoint_inner_right] at this
      rw [inner_sub_right, inner_sum, ← this, sub_eq_zero]
      exact Finset.sum_congr rfl fun i _ => by rw [h2, adjoint_inner_right]; rfl
  rw [show φ = ∑ i, (D.rp ((Φ (adjoint (β (u i).1) x)).1 (u i).1)).1 by
    rw [← Submodule.coe_sum, ← map_sum, ← ex, eφ]]
  refine Submodule.sum_mem _ fun i _ => Submodule.subset_span ?_
  have kc : IsKFiniteVector₂ (ur B) {b | b.1 ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n} (adjoint (β (u i).1) x) := kx.map (π' := ur B) (adjoint (β (u i).1)).toLinearMap
    fun k hk => ⟨k.1, hk, (adj_tw (β (u i).1) (B.ρ k) (D.E.ρ k.1) (fun b => h1 k b _) _).symm⟩
  generalize adjoint (β (u i).1) x = c at kc
  have kf : ∀ v : KFiniteVectorSpace A, IsKFiniteVector₂ (ur D.E) (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) ((Φ c).1 v.1) := fun v => by
    set Z := Submodule.span ℂ ((fun k => B.ρ k c) '' {b | b.1 ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n})
    have : FiniteDimensional ℂ Z := kc
    have : FiniteDimensional ℂ (sp A v.1) := v.2
    let b2 : Z →ₗ[ℂ] sp A v.1 →ₗ[ℂ] D.E.E := LinearMap.mk₂ ℂ (fun b a => (Φ b.1).1 a.1) (fun _ _ _ => by simp)
      (fun _ _ _ => by simp) (fun _ _ _ => by simp) fun _ _ _ => by simp
    refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range (TensorProduct.lift b2)) (Submodule.span_le.2 ?_)
    rintro _ ⟨k, hk, rfl⟩
    have m := k2 _ (mem_KA'.1 hk).1
    refine ⟨(⟨_, Submodule.subset_span ⟨⟨_, dec k⟩, mul_mem (inv_mem (jK _ m)) hk, rfl⟩⟩ : Z) ⊗ₜ
      ⟨_, kSpan_invariant A _ _ m _ (mem_kSpan_self A _)⟩, ?_⟩
    show (Φ (B.ρ _ c)).1 (A.ρ _ v.1) = D.E.ρ k _
    rw [(Φ _).2, h1, ← (ur D.E).mul]; simp
  let T' : (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] (AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) :=
    π.1.subtype ∘ₗ D.rp ∘ₗ (Φ c).1.toLinearMap ∘ₗ (KFiniteVectorSpace A).subtype ∘ₗ s
  have eT : ∀ v, T' (cf A χ a0 v) = (D.rp ((Φ c).1 v.1)).1 := fun v => by simp [T', hs']
  have eI : ∀ v : KFiniteVectorSpace A, D.i (D.rp ((Φ c).1 v.1)) = (Φ c).1 v.1 := fun v => D.inclusion_representative_of_kFinite T (kf v)
  have hι : ∀ g y, (Φ c).1 (A.ρ g y) = D.E.ρ (j g) ((Φ c).1 y) := (Φ c).2
  clear_value T'
  generalize (Φ c).1 = ι at eT eI hι kf
  refine ⟨T', ?_, ?_, _, ⟨⟨_, WV (u i).2⟩, rfl⟩, eT _⟩
  · rintro _ ⟨v, rfl⟩
    refine ⟨by rw [eT]; exact (D.rp _).2, fun k hk => ?_, fun X g => ?_⟩
    · rw [rt_cf_eq_cf_kV A hχ a0 hk, eT, eT]
      refine congrArg Subtype.val (D.inj (a₂ := ⟨_, π.rinv _ _ (D.rp (ι v.1)).2⟩) ?_)
      exact (eI _).trans ((hι k v.1).trans ((congrArg _ (eI v).symm).trans (D.i_K (jK k hk) _).symm))
    · rw [show lieDerivativeAlong _ X _ = _ from lD_cf_eq_cf_DL_add A hχ a0 X v, eT, eT]
      refine D.hasDerivAt_pointwise (γ := fun t => j (matrixExpGL X t)) (((Continuous.prodMk_left 1).comp cj).comp (continuous_expG X))
        (by simp [expG_zero]) (fun t => ?_) g
      rw [eI, eI]
      exact der A hχ ι (fun g => D.E.ρ (j g)) hι X v t
  · rintro _ ⟨v, rfl⟩
    rw [eT]
    exact (D.fin_iff _).2 ((eI v).symm ▸ kf v)
theorem flR (π : Cusp K (Fin n)) (w) : ∃ M, Tw M ∧ IsIrreducibleAdmissibleLieKModule M ∧ π.fin ⊆ Submodule.span ℂ {φ | ∃ T, IsGKModuleMap (jR w) M π.1 T ∧
    (∀ f ∈ M, T f ∈ π.fin) ∧ φ ∈ M.map T} := by
  classical
  obtain ⟨D⟩ := dat π
  refine arch D tp ((MonoidHom.inl _ _).comp (MonoidHom.mulSingle (fun _ => GL (Fin n) ℝ) w))
    ((Pi.evalMonoidHom _ w).comp (MonoidHom.fst _ _)) (continuous_fst.comp (continuous_realPlaceEmbedding₂ w))
    ((continuous_apply w).comp continuous_fst) (by simp)
    (fun a b h => Prod.ext (funext fun u => ?_) (by simp)) (fun k hk => ⟨fun u _ => ?_, one_mem _⟩)
    (fun k hk => hk.1 w trivial) (e := (Fintype.card (Fin n) * dK K : ℝ)⁻¹) fun g => ?_
  · by_cases e : u = w
    · subst e; simp [show b.1 u = 1 from h]
    · simp [e]
  · by_cases e : u = w
    · subst e; simpa using hk
    · simp [e]
  · rw [tG, ideleNorm_eq_prod, div_eq_inv_mul, Finset.prod_eq_single w (fun u _ e => by simp [adelicDet, e]) (by simp)]
    simp [adelicDet, finiteIdelicNorm_one]
theorem flC (π : Cusp K (Fin n)) (w) : ∃ M, Tw M ∧ IsIrreducibleAdmissibleLieKModule M ∧ π.fin ⊆ Submodule.span ℂ {φ | ∃ T, IsGKModuleMap (jC w) M π.1 T ∧
    (∀ f ∈ M, T f ∈ π.fin) ∧ φ ∈ M.map T} := by
  classical
  obtain ⟨D⟩ := dat π
  refine arch D tp ((MonoidHom.inr _ _).comp (MonoidHom.mulSingle (fun _ => GL (Fin n) ℂ) w))
    ((Pi.evalMonoidHom _ w).comp (MonoidHom.snd _ _)) (continuous_fst.comp (continuous_complexPlaceEmbedding w))
    ((continuous_apply w).comp continuous_snd) (by simp)
    (fun a b h => Prod.ext (by simp) (funext fun u => ?_)) (fun k hk => ⟨one_mem _, fun u _ => ?_⟩)
    (fun k hk => hk.2 w trivial) (e := (Fintype.card (Fin n) * dK K : ℝ)⁻¹ * 2) fun g => ?_
  · by_cases e : u = w
    · subst e; simp [show b.2 u = 1 from h]
    · simp [e]
  · by_cases e : u = w
    · subst e; simpa using hk
    · simp [e]
  · rw [tG, ideleNorm_eq_prod, div_eq_inv_mul, Finset.prod_eq_single (s := Finset.univ) w (fun u _ e => by simp [adelicDet, e]) (by simp)]
    simp [adelicDet, finiteIdelicNorm_one, mul_assoc]
end LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanFlathFactors
end
end
