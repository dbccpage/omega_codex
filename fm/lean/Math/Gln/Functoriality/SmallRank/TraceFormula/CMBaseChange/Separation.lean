import Gln.Functoriality.SmallRank.TraceFormula.CMBaseChange.SpectralStatements
import Gln.Functoriality.SmallRank.TraceFormula.SpectralSeparation.LocalComponents
import Gln.Functoriality.SmallRank.TraceFormula.SpectralComparison.TraceIdentity
import Gln.Functoriality.SmallRank.TraceFormula.SpectralComparison.Statement
section
open scoped NumberField Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter Matrix NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP rationalToAdelicGL₄ scA aI finitePlaceEmbeddingGL Cusp IsIsomorphicRep Fixes HeckeM)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.R.CMSeparation
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison LocalHarmonicAnalysis SymplecticTransfer TensorTestFunction SimpleTraceFormula.Sep JacquetLanglandsIdentity ApproxIdentitySeparation
theorem exists_irreducible_totallyDisconnected_factor {H G G' : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [Group G] [TopologicalSpace G]
    [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] [MeasurableSpace H] [OpensMeasurableSpace H]
    {j : G →* H} {j' : G' →* H} (f : LocalHarmonicAnalysis.Fl j j') (π : LocalHarmonicAnalysis.UnitaryContinuousRep H) {Z : Submodule ℂ π.E} (hZ : π.IrrSub Z)
    (μ : Measure H) [IsFiniteMeasureOnCompacts μ] (c : LocalHarmonicAnalysis.CompactApproximateIdentity (π.sub hZ.1) μ) :
    ∃ X : SymplecticTransfer.URep G', Has X π j' Z := by
  obtain ⟨A, hA⟩ := (LocalHarmonicAnalysis.unitaryFlathProperty_holds G G' j j' f hZ.irreducibleSubrep μ c).1
  obtain ⟨T, hT, h0⟩ := (Submodule.ne_bot_iff _).1 hA
  have h1 : BoundedIntertwiners A (ur hZ.irreducibleSubrep) j ≠ ⊥ := (Submodule.ne_bot_iff _).2 ⟨T, hT.1, h0⟩
  have := A.nontriv
  obtain ⟨a, a0⟩ := exists_ne (0 : A.E)
  have hM := intertwinerValues_irreducible f.toGen2 hZ.irreducibleSubrep h1 a0
  refine ⟨hM.irreducibleSubrep, Z.subtypeL ∘L (MEv A (ur hZ.irreducibleSubrep) j a).subtypeL, fun g u => rfl, fun e => hM.2.1 ?_, fun u => (u.1).2⟩
  refine eq_bot_iff.2 fun x hx => ?_
  have := DFunLike.congr_fun e ⟨x, hx⟩
  exact Subtype.ext this
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] {σ : L ≃ₐ[F] L} {m n : ℕ}
  {T N : Finset (Pl F)} {wI : RP F ≃ CP L} (b : CMBaseChangeDatum σ m n T N wI)
theorem eF_j0_eq (g) : b.eF (j0 b g) = ((g, 1), 1) := b.eF.apply_symm_apply _
theorem eL_jL_eq_mulSingle₂ (k g) : b.eL (cmSplitFactorEmbedding b k g) = ((Pi.mulSingle k g, 1), 1) := b.eL.apply_symm_apply _
theorem j0_cont : Continuous (j0 b) :=
  b.eF.symm.continuous.comp ((continuous_id.prodMk continuous_const).prodMk continuous_const)
theorem continuous_jL (k) : Continuous (cmSplitFactorEmbedding b k) := b.eL.symm.continuous.comp
  (((continuous_mulSingle (A := fun _ : Fin (m + 1) => CMLocalGLProduct n T) k).prodMk continuous_const).prodMk continuous_const)
theorem j0_loc (d : Disjoint T N) (u : T) (g) : j0 b (Pi.mulSingle u g) = finitePlaceEmbeddingGL u.1 g := b.eF.injective (by
  rw [eF_j0_eq]
  refine Prod.ext (Prod.ext (funext fun w => ?_)
    (funext fun w => ((b.F_N _ w).trans (Glob.cp_jF_of_ne (fun e : w.1 = u.1 =>
      Finset.disjoint_left.1 d u.2 (e ▸ w.2)) g)).symm)) (Prod.ext (S_one fun w hw => (b.F_S _ w hw).trans
      (Glob.cp_jF_of_ne (fun e : w = u.1 => hw (e ▸ Finset.mem_union_left _ u.2)) g)).symm
      ((b.F_inf _).trans (by simp [AutomorphicRepresentationsGL.Loc.finiteEmbedding_fst])).symm)
  rw [b.F_T]
  by_cases h : w = u
  · subst h; rw [Glob.cp_jF_self₂]; exact Pi.mulSingle_eq_same _ _
  · rw [Glob.cp_jF_of_ne (fun e => h (Subtype.ext e))]; exact Pi.mulSingle_eq_of_ne h _)
theorem jL_mulSingle_eq_jF_map (inj : Function.Injective (cmPlacesAbove b)) (rg : ∀ x, x ∈ Set.range (cmPlacesAbove b) ↔ x ∈ b.SL)
    (k) (u : T) (g) : cmSplitFactorEmbedding b k (Pi.mulSingle u g) = finitePlaceEmbeddingGL (b.wT u k) (GeneralLinearGroup.map (b.ιT u k).toRingHom g) :=
  b.eL.injective (by
  rw [eL_jL_eq_mulSingle₂]
  refine Prod.ext (Prod.ext (funext fun k' => funext fun w => ?_) (funext fun w => ((b.L_N _ w).trans (Glob.cp_jF_of_ne (fun e => ?_) _)).symm))
    (Prod.ext (S_one fun w hw => (b.L_S _ w hw).trans (Glob.cp_jF_of_ne (fun e => hw ((rg _).1 ⟨.inl (k, u), e.symm⟩)) _)).symm
      ((b.L_inf _).trans (by simp [AutomorphicRepresentationsGL.Loc.finiteEmbedding_fst])).symm)
  · refine map_inj (b.ιT w k').toRingHom (.trans ?_ (b.L_T _ w k'))
    by_cases h : (k', w) = (k, u)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      simp only at *
      rw [Glob.cp_jF_self₂, Pi.mulSingle_eq_same]
      exact congrArg _ (Pi.mulSingle_eq_same _ _)
    · rw [Glob.cp_jF_of_ne fun e : b.wT w k' = b.wT u k => h (Sum.inl.inj (inj (a₁ := .inl (k', w)) (a₂ := .inl (k, u)) e))]
      show GeneralLinearGroup.map _ ((Pi.mulSingle (M := fun _ => CMLocalGLProduct n T) k (Pi.mulSingle u g) k') w) = 1
      by_cases h1 : k' = k
      · subst h1
        rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne fun e => h (by rw [e]), map_one]
      · rw [Pi.mulSingle_eq_of_ne h1]; exact map_one _
  · cases inj (a₁ := .inr w) (a₂ := .inl (k, u)) e)
theorem cjE_jL_succ (k g) : AutomorphicRepresentationsGL.cjE σ.toRingEquiv (cmSplitFactorEmbedding b (k + 1) g) = cmSplitFactorEmbedding b k g := b.eL.injective (by
  rw [b.cj, eL_jL_eq_mulSingle₂, eL_jL_eq_mulSingle₂]
  have h1 : (cmSplitFactorEmbedding b (k + 1) g).1 = 1 := (b.L_inf _).symm.trans (by rw [eL_jL_eq_mulSingle₂]; rfl)
  refine Prod.ext (Prod.ext (funext fun i => ?_) (funext fun u => map_one _)) (Prod.ext (map_one _) ?_)
  · by_cases h : i = k
    · subst h; exact (Pi.mulSingle_eq_same _ _).trans (Pi.mulSingle_eq_same (M := fun _ => CMLocalGLProduct n T) _ _).symm
    · exact (Pi.mulSingle_eq_of_ne (fun e => h (add_right_cancel e)) _).trans
        (Pi.mulSingle_eq_of_ne (M := fun _ => CMLocalGLProduct n T) h _).symm
  · show θR L n _ = 1
    rw [h1, map_one])
def ev (v : T) : CMLocalGLProduct n T →* GLv (Fin n) v.1 := Pi.evalMonoidHom _ v
def rt (v : T) : CMLocalGLProduct n T →* (ev (n := n) v).ker where
  toFun g := ⟨Function.update g v 1, Function.update_self ..⟩
  map_one' := Subtype.ext (Function.update_eq_self _ _)
  map_mul' a b := Subtype.ext (by
    show _ = Function.update a v 1 * Function.update b v 1
    rw [← Function.update_mul, one_mul])
theorem localRetraction_val (v : T) (g : (ev (n := n) v).ker) : rt v g.1 = g :=
  Subtype.ext (Function.update_eq_self_iff.2 g.2.symm)
theorem localRetraction_comm (v : T) {a : CMLocalGLProduct n T} (h : rt v a = 1) (g : (ev (n := n) v).ker) : Commute a g.1 := by
  refine funext fun u => ?_
  by_cases e : u = v
  · subst e; simp [show g.1 u = 1 from g.2]
  · have : a u = 1 := (Function.update_of_ne e _ _).symm.trans (congrFun (congrArg (·.1) h) u)
    simp [this]
theorem continuous_rt₂ (v : T) : Continuous (rt (n := n) v) :=
  (continuous_id.update v continuous_const).subtype_mk _
def pF (v : T) : GA F (Fin n) →* (ev (n := n) v).ker :=
  (rt v).comp ((MonoidHom.fst _ _).comp ((MonoidHom.fst _ _).comp b.eF.toMulEquiv.toMonoidHom))
def pL (v : T) (k : Fin (m + 1)) : GA L (Fin n) →* (ev (n := n) v).ker := (rt v).comp ((Pi.evalMonoidHom _ k).comp
  ((MonoidHom.fst _ _).comp ((MonoidHom.fst _ _).comp b.eL.toMulEquiv.toMonoidHom)))
abbrev iF (v : T) : (ev (n := n) v).ker →* GA F (Fin n) := (j0 b).comp (Subgroup.subtype _)
abbrev iL (v : T) (k : Fin (m + 1)) : (ev (n := n) v).ker →* GA L (Fin n) := (cmSplitFactorEmbedding b k).comp (Subgroup.subtype _)
theorem baseProjection_baseInclusion₂ (v : T) (g) : pF b v (iF b v g) = g := (congrArg (fun x => rt v x.1.1) (eF_j0_eq b g.1)).trans (localRetraction_val v g)
theorem commute_iF_of_pF_eq_one (v : T) (k : GA F (Fin n)) (g) (h : pF b v k = 1) : Commute k (iF b v g) := b.eF.injective (by
  rw [map_mul, map_mul, show b.eF (iF b v g) = _ from eF_j0_eq b g.1]
  exact Prod.ext (Prod.ext (localRetraction_comm v h g).eq (by simp)) (by simp))
theorem gen2_iF_ker_pF (v : T) : Gen2 (iF b v) (pF b v).ker.subtype :=
  gen_ker _ _ ((j0_cont b).comp continuous_subtype_val) (baseProjection_baseInclusion₂ b v) (commute_iF_of_pF_eq_one b v)
theorem gen2_iL_ker_pL (v : T) (k) : Gen2 (iL b v k) (pL b v k).ker.subtype :=
  gen_ker _ _ ((continuous_jL b k).comp continuous_subtype_val) (fun g => (congrArg (fun x => rt v (x.1.1 k)) (eL_jL_eq_mulSingle₂ b k g.1)).trans
    ((congrArg (rt v) (Pi.mulSingle_eq_same (M := fun _ => CMLocalGLProduct n T) k _)).trans (localRetraction_val v g))) fun x g h => b.eL.injective (by
    rw [map_mul, map_mul, show b.eL (iL b v k g) = _ from eL_jL_eq_mulSingle₂ b k g.1]
    refine Prod.ext (Prod.ext (funext fun i => ?_) (by simp)) (by simp)
    by_cases e : i = k
    · subst e
      have : Commute ((b.eL x).1.1 i) g.1 := localRetraction_comm v h g
      simpa using this.eq
    · simp [Pi.mulSingle_eq_of_ne e])
theorem localGroup_components (v : T) : HasCompactOpenSubgroupBasis (ev (n := n) v).ker := fun U hU => by
  have kc : IsClosed ((ev (n := n) v).ker : Set (CMLocalGLProduct n T)) := isClosed_singleton.preimage (continuous_apply v)
  obtain ⟨U', hU', e⟩ := mem_nhds_induced Subtype.val (1 : (ev (n := n) v).ker) U |>.1 hU
  obtain ⟨J, Jo, Jc, JU⟩ := lGrp_pi_of_lGrp (fun _ => lGrp_GLv) U' hU'
  exact ⟨J.subgroupOf _, Jo.preimage continuous_subtype_val, kc.isClosedEmbedding_subtypeVal.isCompact_preimage Jc,
    fun x hx => e (JU hx)⟩
theorem flF (v : T) : Fl (pF b v).ker.subtype (iF b v) := by
  have pc : Continuous (pF b v) := (continuous_rt₂ v).comp b.eF.continuous.fst.fst
  have g := gen2_iF_ker_pF b v
  refine ⟨⟨g.c2, g.c1, fun a c => (g.comm c a).symm, fun h => ?_⟩, localGroup_components v, fun J o => ?_⟩
  · obtain ⟨a, c, e⟩ := g.surj h
    exact ⟨c, a, e.trans (g.comm a c)⟩
  · have m : ∀ h, h * (iF b v (pF b v h))⁻¹ ∈ (pF b v).ker := fun h => by
      rw [MonoidHom.mem_ker, map_mul, map_inv, baseProjection_baseInclusion₂, mul_inv_cancel]
    exact mem_of_superset ((o.preimage pc).mem_nhds (by simp [J.one_mem])) fun h hh =>
      ⟨⟨_, m h⟩, pF b v h, hh, by simp⟩
end UnitaryWhittaker.R.CMSeparation
end
end
section
open scoped NumberField Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter Matrix NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP rationalToAdelicGL₄ scA aI finitePlaceEmbeddingGL Cusp IsIsomorphicRep Fixes HeckeM)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.R.CMSeparation
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison LocalHarmonicAnalysis SymplecticTransfer TensorTestFunction SimpleTraceFormula.Sep JacquetLanglandsIdentity ApproxIdentitySeparation
theorem two' {H H' G G'' : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [Group H'] [TopologicalSpace H']
    [IsTopologicalGroup H'] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group G''] [TopologicalSpace G'']
    [IsTopologicalGroup G''] {m : ℕ} {Λ : Fin (m + 1) → Subgroup H} {j : Fin (m + 1) → G →* H}
    (f : ∀ k, Gen2 (j k) (Λ k).subtype) {i : G →* H'} {i' : G'' →* H'} (f' : Gen2 i i') {π : UnitaryContinuousRep H} {π' : UnitaryContinuousRep H'} (dc : π.Disc)
    (dc' : π'.Disc) (X : URep G) (I R : π.E →L[ℂ] π.E) (hI : ∀ k g y, I (π.ρ (j k g) y) = π.ρ (j (k + 1) g) (I y))
    (hR : ∀ B, (∀ h, Commute (π.L h) B) → Commute R B) (T' : π'.E →L[ℂ] π'.E) (t : G → ℂ) (C : ℂ)
    (tr : ∀ g, HasTr (π.L (j 0 g) * (I * R)) (C * t g) ∧ HasTr (π'.L (i g) * T') (t g)) :
    ∃ (y : ℂ) (Q : π.E →L[ℂ] π.E) (P : π'.E →L[ℂ] π'.E), HasTr (I * R * Q) (C * y) ∧ HasTr (P * T') y ∧
      (∀ Z, π.IrrSub Z → ∀ y ∈ Z, ((∀ k, Has X π (j k) Z) → Q y = y) ∧ ((¬ ∀ k, Has X π (j k) Z) → Q y = 0)) ∧
      ∀ Z, π'.IrrSub Z → ∀ y ∈ Z, (Has X π' i Z → P y = y) ∧ (¬ Has X π' i Z → P y = 0) := by
  obtain ⟨a, a1, a2⟩ := exists_common_trace_isotypicProj_mul X (π.comp _ (f 0).c1) (π'.comp _ f'.c1) (I * R) (C • T') (fun g => C * t g) fun g =>
    ⟨(tr g).1, by rw [mul_smul_comm]; exact tr_smul C (tr g).2⟩
  obtain ⟨y, y1, -⟩ := exists_common_trace_isotypicProj_mul X (π'.comp _ f'.c1) (π'.comp _ f'.c1) T' T' t fun g => ⟨(tr g).2, (tr g).2⟩
  have ay : a = C * y := uniq a2 (by rw [mul_smul_comm]; exact tr_smul C y1)
  subst ay
  have h₀ := (tr 1).1
  rw [map_one, show π.L 1 = 1 from ContinuousLinearMap.ext π.one, one_mul] at h₀
  obtain ⟨Q, q1, q2, q3⟩ := all_P (fun k => IsotypicProjection₂ X (π.comp _ (f k).c1)) (I * R)
    (fun k k' => commute_isotypicProj_of_commute_action X (π.comp _ (f k').c1) _ fun g => (commute_isotypicProjection (f k) X _).symm)
    (fun k => ContinuousLinearMap.ext fun y => isotypicProj_eq_self X (isotypicProj_mem X (π.comp _ (f k).c1) y)) (fun k => ContinuousLinearMap.ext fun y =>
      (isotypicProj_intertwiner_apply X (π := π.comp _ (f k).c1) (π' := π.comp _ (f (k + 1)).c1) I (hI k) _).trans
        (congrArg I (congrArg (· y) (hR _ (commute_isotypicProjection (f k) X)).eq).symm)) h₀ a1
  refine ⟨y, Q, _, q1, y1, fun Z hZ y hy => ⟨fun q => q3 _ fun k => isotypicProjection_eq_self (f k) dc X hZ (q k) hy, fun q => ?_⟩,
    fun Z hZ y hy => ⟨fun q => isotypicProjection_eq_self f' dc' X hZ q hy, fun q => isotypicProjection_eq_zero f' dc' X hZ q hy⟩⟩
  obtain ⟨k, q⟩ := not_forall.1 q
  rw [← q2 k, mul_apply_eq_comp, isotypicProjection_eq_zero (f k) dc X hZ q hy, map_zero]
set_option maxHeartbeats 600000 in
theorem _root_.UnitaryWhittaker.R.cmSeparationExpansion_of_cmPlaceDictionary (dict : CMPlaceDictionary) (ew : TraceCuspidalExpansion) : CMSeparationExpansion := by
  intro F L _ _ _ _ _ _ _ _ σ m n wI hp hd ho hn hW c sF sL I hc hI T N b v τ ok t
  have hc' : 0 < ((m : ℝ) + 1) * c := by positivity
  obtain ⟨inj, rg, -⟩ := dict F L σ m n wI hp hd ho hn hW c sF sL I hc hI T N b ok
  have dj : Disjoint T N := Finset.disjoint_left.2 fun u a a' => ok.2.1 u a' (ok.1 u a)
  have hZ := irr sF hn hc' t
  obtain ⟨X, hX⟩ := exists_irreducible_totallyDisconnected_factor (flF b v) sF.π hZ sF.μ (CuspidalSpectrum.compactApproximateIdentity_sub (compactApproximateIdentity₂ sF hn hc') hZ.1)
  have mk : ∀ u : T, u ≠ v → ∀ g, (Pi.mulSingle u g : CMLocalGLProduct n T) ∈ (ev (n := n) v).ker := fun u h g =>
    Pi.mulSingle_eq_of_ne (M := fun u : T => GLv (Fin n) u.1) h.symm g
  have dF := (compactApproximateIdentity₂ sF hn hc').disc
  have dL := (compactApproximateIdentity₂ sL hn hc).disc
  refine ⟨fun τ' => Has X sF.π (iF b v) (sF.Z τ'), fun P => ∀ k, Has X sL.π (iL b v k) (sL.Z P), hX,
    fun τ' t' a u hu => ?_, fun P t' a k u hu => ?_, fun φ f C xF xL tr f1 l1 => ?_⟩
  · exact (transfer sF sF hn hc' hc' (gen2_iF_ker_pF b v) X t t' hX a).1 u u (MonoidHom.id _) continuous_id Function.surjective_id fun g =>
      ⟨⟨_, mk u hu g⟩, j0_loc b dj u g, j0_loc b dj u g⟩
  · exact (transfer sF sL hn hc' hc (gen2_iF_ker_pF b v) X t t' hX (a k)).1 u _ _ (Units.continuous_map (continuous_matrix fun i j =>
      (b.ιT_ext u k).1.1.comp (continuous_id.matrix_elem i j))) (fun g => ⟨GeneralLinearGroup.map (b.ιT u k).symm.toRingHom g,
        Units.ext (Matrix.ext fun i j => (b.ιT u k).apply_symm_apply _)⟩) fun g =>
      ⟨⟨_, mk u hu g⟩, j0_loc b dj u g, jL_mulSingle_eq_jF_map b inj rg k u g⟩
  choose x hx using tr
  obtain ⟨y, Q, P, q1, a2, q, p⟩ := two' (gen2_iL_ker_pL b v) (gen2_iF_ker_pF b v) dL dF X (cl I) (sL.R φ) (fun k g y =>
    (congrArg (fun h => I (sL.π.ρ h y)) (cjE_jL_succ b k g.1).symm).trans (hI.int _ y)) (fun B h => op_comm sL.π h φ)
    (sF.R f) (fun g => x g.1 g.2) C fun g => hx g.1 g.2
  refine ⟨y, ?_, ?_⟩
  · obtain ⟨e, e1, e2, -, e3⟩ := ew L n c sL hn hc _ _ q1
    refine (congrArg (HasSum · _) (funext fun R => ?_)).mpr e3
    · by_cases h : Triv c R
      · have i := irr sL hn hc h
        by_cases r : ∀ k, Has X sL.π (iL b v k) (sL.Z R)
        · rw [if_pos ⟨h, r⟩]
          refine uniq (l1 R h) ((congrArg (HasTr · _) (ContinuousLinearMap.ext fun y => ?_)).mp (e1 R h))
          simp only [mul_apply_eq_comp]
          rw [(q _ i _ (p_mem sL hn hc R y)).1 r]
        · rw [if_neg fun z => r z.2]
          refine uniq tr_zero ((congrArg (HasTr · _) (ContinuousLinearMap.ext fun y => ?_)).mp (e1 R h))
          simp only [mul_apply_eq_comp]
          rw [(q _ i _ (p_mem sL hn hc R y)).2 r]; simp
      · rw [if_neg fun z => h z.1, e2 R h]
  · obtain ⟨e, e1, e2, -, e3⟩ := ew F n _ sF hn hc' _ _ a2
    refine (congrArg (HasSum · _) (funext fun R => ?_)).mpr e3
    · by_cases h : Triv ((m + 1) * c) R
      · have i := irr sF hn hc' h
        by_cases r : Has X sF.π (iF b v) (sF.Z R)
        · rw [if_pos ⟨h, r⟩]
          refine uniq (f1 R h) ((congrArg (HasTr · _) (ContinuousLinearMap.ext fun y => ?_)).mp (e1 R h))
          simp only [mul_apply_eq_comp]
          rw [(p _ i _ (op_mem' _ i.1 f (p_mem sF hn hc' R y))).1 r]
        · rw [if_neg fun z => r z.2]
          refine uniq tr_zero ((congrArg (HasTr · _) (ContinuousLinearMap.ext fun y => ?_)).mp (e1 R h))
          simp only [mul_apply_eq_comp]
          rw [(p _ i _ (op_mem' _ i.1 f (p_mem sF hn hc' R y))).2 r]; simp
      · rw [if_neg fun z => h z.1, e2 R h]
end UnitaryWhittaker.R.CMSeparation
end
end
section
open scoped NumberField Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter Matrix NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP rationalToAdelicGL₄ scA aI finitePlaceEmbeddingGL Cusp IsIsomorphicRep Fixes HeckeM)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.R.CMSeparation
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison LocalHarmonicAnalysis SymplecticTransfer TensorTestFunction SimpleTraceFormulaKernel ApproxIdentitySeparation
section
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
instance lgS' (S : Finset (Pl F)) : LG (FiniteAdelicGLAwayFrom₂ n S) := Soft.locallyCompactGroup_glAwayFromS S
theorem localCompactVolume_pos₂ (u : Pl F) : 0 < kv n u :=
  ENNReal.toReal_pos ((integralGLSubgroup_open).measure_pos _ ⟨1, Subgroup.one_mem _⟩).ne' (integralGLSubgroup_compact).measure_lt_top.ne
theorem productCompactVolume_pos {S : Finset (Pl F)} (μ : Measure (FiniteAdelicGLAwayFrom₂ n S)) [μ.IsHaarMeasure] : 0 < kS μ := by
  have l := (soft F n).one_locConstCompact S
  have op : IsOpen {g : FiniteAdelicGLAwayFrom₂ n S | one S g = 1} := l.1.isOpen_fiber 1
  have cl : IsClosed {g : FiniteAdelicGLAwayFrom₂ n S | one S g = 1} := l.1.isClosed_fiber 1
  have cp' : IsCompact {g : FiniteAdelicGLAwayFrom₂ n S | one S g = 1} := l.2.of_isClosed_subset cl fun g hg =>
    subset_tsupport _ (show one S g ≠ 0 by rw [show one S g = 1 from hg]; exact one_ne_zero)
  refine ENNReal.toReal_pos (op.measure_pos _ ⟨1, ?_⟩).ne' cp'.measure_lt_top.ne
  exact if_pos fun w => by simp
theorem ex_s {H A S I : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H] [Group A] [TopologicalSpace A]
    [MeasurableSpace A] [LG A] [Group S] [TopologicalSpace S] [MeasurableSpace S] [LG S] [Group I] [TopologicalSpace I]
    [MeasurableSpace I] [LG I] (e : H ≃ₜ* A × (S × I)) (μ : Measure H) [IsTwoSidedHaarMeasure μ] (a : Measure A) [IsTwoSidedHaarMeasure a] (s₀ : Measure S) [IsTwoSidedHaarMeasure s₀]
    (i : Measure I) [IsTwoSidedHaarMeasure i] : ∃ s : Measure S, s.IsHaarMeasure ∧ μ.map e = a.prod (s.prod i) := by
  obtain ⟨c, c0, h⟩ := ex_prod e μ a (s₀.prod i)
  have : NeZero c := ⟨c0⟩
  exact ⟨c • s₀, inferInstance, by rw [h, Measure.prod_smul_left]⟩
theorem one_iff {S : Finset (Pl F)} {R : Set (Pl F)} (h : ∀ x, x ∈ R ↔ x ∈ S) (g : FiniteAdelicGLAwayFrom₂ n S) (y : GF F n)
    (e : ∀ x ∉ S, cp x g.1 = cp x y) : one S g = 1 ↔ ∀ x ∉ R, cp x y ∈ SymplecticTransfer.IntegralGLSubgroup x (Fin n) := by
  rw [← one_eq h g y e]
  split_ifs with c
  · exact ⟨fun _ => c, fun _ => rfl⟩
  · exact ⟨fun h => absurd h zero_ne_one, fun h => absurd h c⟩
variable (F n) in
def Ωo : Set (ArchimedeanGL₄ F n) := (exists_compact_mem_nhds (1 : ArchimedeanGL₄ F n)).choose
theorem Ωo_pos : 0 < (mI F n).real (Ωo F n) :=
  have h := (exists_compact_mem_nhds (1 : ArchimedeanGL₄ F n)).choose_spec
  ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds _ h.2).ne' h.1.measure_lt_top.ne
variable (F n) in
def CMIntegralNeighbourhood : Set (GA F (Fin n)) := {y | y.1 ∈ Ωo F n ∧ ∀ x, cp x y.2 ∈ SymplecticTransfer.IntegralGLSubgroup x (Fin n)}
def vF (μ : Measure (GA F (Fin n))) : ℝ := μ.real (CMIntegralNeighbourhood F n) / (mI F n).real (Ωo F n)
end
section
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] {σ : L ≃ₐ[F] L} {m n : ℕ}
  {T N : Finset (Pl F)} {wI : RP F ≃ CP L} (b : CMBaseChangeDatum σ m n T N wI)
def CMIntegralGLProduct (T : Finset (Pl F)) : Set (CMLocalGLProduct n T) := Set.pi Set.univ fun u => (SymplecticTransfer.IntegralGLSubgroup u.1 (Fin n) : Set _)
theorem K_iff {u : Pl F} {w : Pl L} (ι : Fv F u ≃+* Fv L w) (hι : ∀ a, ‖ι a‖ = ‖a‖) (g : GLv (Fin n) u) :
    GeneralLinearGroup.map ι.toRingHom g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n) ↔ g ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin n) := by
  rw [← ((loct_holds₂ F L n u w ι hι).2.2.1)]
  exact ⟨fun ⟨a, ha, e⟩ => map_inj _ e ▸ ha, fun h => ⟨g, h, rfl⟩⟩
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
theorem vF_eq_prod_kv_mul_kS {μ : Measure (GA F (Fin n))} {s : Measure (FiniteAdelicGLAwayFrom₂ n (T ∪ N))} [s.IsHaarMeasure]
    (hm : μ.map b.eF = ((Measure.pi fun u : T => mv n u.1).prod (Measure.pi fun u : N => mv n u.1)).prod (s.prod (mI F n))) :
    vF μ = (∏ u : T, kv n u.1) * (∏ u : N, kv n u.1) * kS s := by
  have e : CMIntegralNeighbourhood F n = b.eF ⁻¹' ((CMIntegralGLProduct T ×ˢ Set.pi Set.univ fun u : N => (SymplecticTransfer.IntegralGLSubgroup u.1 (Fin n) : Set _)) ×ˢ
      ({g | one (T ∪ N) g = 1} ×ˢ Ωo F n)) := by
    ext y
    have h1 := one_iff (R := ((T ∪ N : Finset _) : Set _)) (fun x => Iff.rfl) (b.eF y).2.1 y.2 (b.F_S y)
    simp only [CMIntegralNeighbourhood, CMIntegralGLProduct, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_imp_iff, b.F_T, b.F_N,
      b.F_inf, h1, SetLike.mem_coe]
    refine ⟨fun h => ⟨⟨fun u => h.2 _, fun u => h.2 _⟩, fun x _ => h.2 x, h.1⟩, fun h => ⟨h.2.2, fun x => ?_⟩⟩
    by_cases hx : x ∈ T
    · exact h.1.1 ⟨x, hx⟩
    by_cases hy : x ∈ N
    · exact h.1.2 ⟨x, hy⟩
    · exact h.2.1 x (by simp [hx, hy])
  have h2 : ∀ S, μ (b.eF ⁻¹' S) = (μ.map b.eF) S := fun S => ((me b.eF).map_apply S).symm
  have o := Ωo_pos (F := F) (n := n)
  have i1 : SigmaFinite s := Measure.IsHaarMeasure.sigmaFinite _
  have i2 : SigmaFinite (mI F n) := inferInstance
  have i3 : SFinite (s.prod (mI F n)) := inferInstance
  rw [vF, div_eq_iff o.ne', Measure.real, e, h2, hm, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, CMIntegralGLProduct, Measure.pi_pi,
    Measure.pi_pi, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_prod,
    ENNReal.toReal_prod]
  simp only [kv, kS, Measure.real]; ring
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
theorem vF_eq_prod_kv_pow_mul_kS (rg : ∀ x, x ∈ Set.range (cmPlacesAbove b) ↔ x ∈ b.SL) {μ : Measure (GA L (Fin n))} {s : Measure (FiniteAdelicGLAwayFrom₂ n b.SL)} [s.IsHaarMeasure]
    (hm : μ.map b.eL = ((Measure.pi fun _ : Fin (m + 1) => Measure.pi fun u : T => mv n u.1).prod
      (Measure.pi fun u : N => mv n (b.w u))).prod (s.prod (mI L n))) :
    vF μ = (∏ u : T, kv n u.1) ^ (m + 1) * (∏ u : N, kv n (b.w u)) * kS s := by
  have e : CMIntegralNeighbourhood L n = b.eL ⁻¹' (((Set.pi Set.univ fun _ : Fin (m + 1) => CMIntegralGLProduct T) ×ˢ
      Set.pi Set.univ fun u : N => (SymplecticTransfer.IntegralGLSubgroup (b.w u) (Fin n) : Set _)) ×ˢ ({g | one b.SL g = 1} ×ˢ Ωo L n)) := by
    ext y
    have h1 := one_iff (R := (b.SL : Set _)) (fun x => Iff.rfl) (b.eL y).2.1 y.2 (b.L_S y)
    have h3 : ∀ (u : T) k, (b.eL y).1.1 k u ∈ SymplecticTransfer.IntegralGLSubgroup u.1 (Fin n) ↔ cp (b.wT u k) y.2 ∈ SymplecticTransfer.IntegralGLSubgroup _ (Fin n) := fun u k => by
      rw [b.L_T]; exact (K_iff _ (b.ιT_ext u k).2.1 _).symm
    simp only [CMIntegralNeighbourhood, CMIntegralGLProduct, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_imp_iff, b.L_N,
      b.L_inf, h1, h3, SetLike.mem_coe]
    refine ⟨fun h => ⟨⟨fun k u => h.2 _, fun u => h.2 _⟩, fun x _ => h.2 x, h.1⟩, fun h => ⟨h.2.2, fun x => ?_⟩⟩
    by_cases hx : x ∈ b.SL
    · obtain ⟨p | u, rfl⟩ := (rg x).2 hx
      · exact h.1.1 p.1 p.2
      · exact h.1.2 u
    · exact h.2.1 x hx
  have h2 : ∀ S, μ (b.eL ⁻¹' S) = (μ.map b.eL) S := fun S => ((me b.eL).map_apply S).symm
  have o := Ωo_pos (F := L) (n := n)
  have i1 : SigmaFinite s := Measure.IsHaarMeasure.sigmaFinite _
  have i2 : SigmaFinite (mI L n) := inferInstance
  have i3 : SFinite (s.prod (mI L n)) := inferInstance
  rw [vF, div_eq_iff o.ne', Measure.real, e, h2, hm, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Measure.pi_pi,
    Measure.pi_pi, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_prod,
    ENNReal.toReal_prod]
  simp only [CMIntegralGLProduct, Measure.pi_pi, ENNReal.toReal_prod, kv, kS, Measure.real, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring
end
end UnitaryWhittaker.R.CMSeparation
end
end
section
open scoped NumberField Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter Matrix NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP rationalToAdelicGL₄ scA aI finitePlaceEmbeddingGL Cusp IsIsomorphicRep Fixes HeckeM)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.R.CMSeparation
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison LocalHarmonicAnalysis SymplecticTransfer TensorTestFunction SimpleTraceFormulaKernel ApproxIdentitySeparation
section
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] {σ : L ≃ₐ[F] L} {m n : ℕ}
  {T N : Finset (Pl F)} {wI : RP F ≃ CP L} (b : CMBaseChangeDatum σ m n T N wI)
  {U : ∀ u : Pl F, Subgroup (GLv (Fin n) u)} {v : T} {t : SimpleSupercuspidalType v.1 n}
def CMProductTestFunction (φ₀ : Fin (m + 1) → CMLocalGLProduct n T → ℂ) (φ : ∀ u : N, GLv (Fin n) (b.w u) → ℂ) (A : ArchimedeanGL₄ L n → ℂ) (y : GA L (Fin n)) : ℂ :=
  (∏ k, φ₀ k ((b.eL y).1.1 k)) * (∏ u, φ u ((b.eL y).1.2 u)) * (one b.SL (b.eL y).2.1 * A y.1)
def GFf (φ₀ : CMLocalGLProduct n T → ℂ) (f : ∀ u : N, GLv (Fin n) u.1 → ℂ) (B : ArchimedeanGL₄ F n → ℂ) (y : GA F (Fin n)) : ℂ :=
  φ₀ (b.eF y).1.1 * (∏ u, f u ((b.eF y).1.2 u)) * (one (T ∪ N) (b.eF y).2.1 * B y.1)
theorem TfL (rg : ∀ x, x ∈ Set.range (cmPlacesAbove b) ↔ x ∈ b.SL) (A κ φ) :
    ProductTestFunction₃ (cmPlacesAbove b) A (fL b U v t κ φ) = CMProductTestFunction b (fun k => piTensorFunction (fT U v t (κ k))) φ A := funext fun y => by
  rw [ProductTestFunction₃, CMProductTestFunction, one_eq rg (b.eL y).2.1 y.2 (b.L_S y), Fintype.prod_sum_type, Fintype.prod_prod_type]
  have e1 : ∏ k, ∏ u, fL b U v t κ φ (.inl (k, u)) (cp (cmPlacesAbove b (.inl (k, u))) y.2) =
      ∏ k, piTensorFunction (fT U v t (κ k)) ((b.eL y).1.1 k) := Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun u _ => by
    show fT U v t (κ k) u (GeneralLinearGroup.map _ (cp (b.wT u k) y.2)) = _
    rw [b.L_T]
    exact congrArg _ (Units.ext (Matrix.ext fun i j => (b.ιT u k).symm_apply_apply _))
  have e2 : ∏ u, fL b U v t κ φ (.inr u) (cp (cmPlacesAbove b (.inr u)) y.2) = ∏ u, φ u ((b.eL y).1.2 u) :=
    Finset.prod_congr rfl fun u _ => congrArg (φ u) (b.L_N y u).symm
  rw [e1, e2]; ring
theorem TfF (B z f) : ProductTestFunction₃ (wF T N) B (fF U v t z f) = GFf b (piTensorFunction (fT U v t z)) f B := funext fun y => by
  rw [ProductTestFunction₃, GFf, one_eq (S := T ∪ N) (fun x => ?_) (b.eF y).2.1 y.2 (b.F_S y), Fintype.prod_sum_type]
  · have e1 : ∏ u : T, fF U v t z f (.inl u) (cp (wF T N (.inl u)) y.2) = piTensorFunction (fT U v t z) (b.eF y).1.1 :=
      Finset.prod_congr rfl fun u _ => by
        show fT U v t z u _ = _
        rw [b.F_T]; rfl
    have e2 : ∏ u : N, fF U v t z f (.inr u) (cp (wF T N (.inr u)) y.2) = ∏ u, f u ((b.eF y).1.2 u) :=
      Finset.prod_congr rfl fun u _ => by
        show f u _ = _
        rw [b.F_N]; rfl
    rw [e1, e2]; ring
  · rw [Finset.mem_union]
    exact ⟨by rintro ⟨a | a, rfl⟩; exacts [.inl a.2, .inr a.2], fun h => h.elim (fun a => ⟨.inl ⟨x, a⟩, rfl⟩)
      fun a => ⟨.inr ⟨x, a⟩, rfl⟩⟩
theorem jL_fst_eq_one (k g) : (cmSplitFactorEmbedding b k g).1 = 1 := (b.L_inf _).symm.trans (by rw [eL_jL_eq_mulSingle₂]; rfl)
theorem j0_fst (g) : (j0 b g).1 = 1 := (b.F_inf _).symm.trans (by rw [eF_j0_eq]; rfl)
theorem cmProductTestFunction_jL_inv_mul (φ₀ φ A k g) : (fun y => CMProductTestFunction b φ₀ φ A ((cmSplitFactorEmbedding b k g)⁻¹ * y)) =
    CMProductTestFunction b (Function.update φ₀ k fun x => φ₀ k (g⁻¹ * x)) φ A := funext fun y => by
  simp only [CMProductTestFunction, map_mul, map_inv, eL_jL_eq_mulSingle₂, Prod.inv_mk, Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, jL_fst_eq_one, inv_one, one_mul]
  congr 2
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : i = k
  · subst h; simp
  · simp [h]
theorem GFf_j0_inv_mul (φ₀ f B g) : (fun y => GFf b φ₀ f B ((j0 b g)⁻¹ * y)) = GFf b (fun x => φ₀ (g⁻¹ * x)) f B := funext fun y => by
  simp only [GFf, map_mul, map_inv, eF_j0_eq, Prod.inv_mk, Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, j0_fst, inv_one, one_mul]
end
section
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {T N : Finset (Pl F)} {U : ∀ u : Pl F, Subgroup (GLv (Fin n) u)}
  {v : T} {t : SimpleSupercuspidalType v.1 n}
def rv (U : ∀ u : Pl F, Subgroup (GLv (Fin n) u)) (v : T) (t : SimpleSupercuspidalType v.1 n) (u : T) : ℝ :=
  (mv n u.1).real (if u.1 = v.1 then (Function.update U v.1 t.J u.1 : Set _) else U u.1)
theorem cv_fT_fT_eq_rv_mul_fT_add (hn : 0 < n) (co : ∀ u, IsCompactOpenSubgroup₄ (U u)) (u : T) (z z' x) :
    cv (mv n u.1) (fT U v t z u) (fT U v t z' u) x = rv U v t u * fT U v t (z + z') u x := by
  by_cases h : u = v
  · subst h
    simp only [fT_apply_self, rv, if_true, Function.update_self]
    exact (((simpleSupercuspidal_types F _ n (mv n _) hn).2 t).2.1 z).2.2 z' x
  · have h' : u.1 ≠ v.1 := fun e => h (Subtype.ext e)
    simp only [fT_apply_of_ne _ h, rv, if_neg h']
    exact cv_dcf_dcf_eq_measureReal_mul (co _) x
end
end UnitaryWhittaker.R.CMSeparation
end
end
section
open scoped NumberField Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter Matrix NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP rationalToAdelicGL₄ scA aI finitePlaceEmbeddingGL Cusp IsIsomorphicRep Fixes HeckeM)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.R.CMSeparation
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison LocalHarmonicAnalysis SymplecticTransfer TensorTestFunction SimpleTraceFormulaKernel ApproxIdentitySeparation
theorem key {m : ℕ} {T N : Type} [Fintype T] [Fintype N] (ρ kt : T → ℝ) (kn kw : N → ℝ) (sF sL : ℝ) (k0 : ∀ u, kt u ≠ 0)
    (n0 : ∀ u, kn u ≠ 0) (w0 : ∀ u, kw u ≠ 0) (f0 : sF ≠ 0) :
    ((∏ u, kt u) ^ (m + 1) * (∏ u, kw u) * sL) / ((∏ u, kt u) * (∏ u, kn u) * sF) * (∏ u, (ρ u / kt u) ^ m) *
      (∏ u, (kn u / kw u)) = sL / sF * ∏ u, ρ u ^ m := by
  have a0 : ∏ u, kt u ≠ 0 := Finset.prod_ne_zero_iff.2 fun u _ => k0 u
  have b0 : ∏ u, kn u ≠ 0 := Finset.prod_ne_zero_iff.2 fun u _ => n0 u
  have c0 : ∏ u, kw u ≠ 0 := Finset.prod_ne_zero_iff.2 fun u _ => w0 u
  simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow]
  field_simp
  ring
theorem _root_.UnitaryWhittaker.R.tri : TTri := by
  intro gc hD ad F L _ _ _ _ _ _ _ _ σ m n wI hp hd ho hn hW c sF sL I hc hI
  obtain ⟨C₀, C0, G⟩ := gc F L σ m n wI hp hd ho hn hW
  have hc' : 0 < ((m : ℝ) + 1) * c := by positivity
  refine ⟨if vF sF.μ ≠ 0 ∧ vF sL.μ ≠ 0 then C₀ * (vF sL.μ / vF sF.μ : ℝ) else 1, ?_, fun T N b v t U A B ok co sA sB oAB κ φ f a cop mt g gv => ?_⟩
  · split_ifs with h
    · exact mul_ne_zero C0 (by exact_mod_cast div_ne_zero h.2 h.1)
    · exact one_ne_zero
  obtain ⟨hw, rg, -⟩ := hD F L σ m n wI hp hd ho hn hW c sF sL I hc hI T N b ok
  have dj : Disjoint T N := Finset.disjoint_left.2 fun u x y => ok.2.1 u y (ok.1 u x)
  have hwF : Function.Injective (wF T N) := Function.Injective.sumElim Subtype.val_injective Subtype.val_injective
    fun a b e => Finset.disjoint_left.1 dj a.2 (by have : a.1 = b.1 := e; rw [this]; exact b.2)
  let m₀ : Measure (CMLocalGLProduct n T) := Measure.pi fun u : T => mv n u.1
  have : IsTwoSidedHaarMeasure (Measure.haar : Measure (FiniteAdelicGLAwayFrom₂ n (T ∪ N))) := Soft.isTwoSidedHaarMeasure_glAwayFromS _ _
  have : IsTwoSidedHaarMeasure (Measure.haar : Measure (FiniteAdelicGLAwayFrom₂ n b.SL)) := Soft.isTwoSidedHaarMeasure_glAwayFromS _ _
  obtain ⟨s₁, i1, eF⟩ := ex_s b.eF sF.μ (m₀.prod (Measure.pi fun u : N => mv n u.1)) Measure.haar (mI F n)
  obtain ⟨s₂, i2, eL⟩ := ex_s b.eL sL.μ ((Measure.pi fun _ => m₀).prod (Measure.pi fun u : N => mv n (b.w u))) Measure.haar (mI L n)
  have vf := vF_eq_prod_kv_mul_kS b eF
  have vl := vF_eq_prod_kv_pow_mul_kS b rg eL
  have k1 := (productCompactVolume_pos s₁).ne'
  have k2 := (productCompactVolume_pos s₂).ne'
  have kt : ∀ u : T, kv n u.1 ≠ 0 := fun u => (localCompactVolume_pos₂ u.1).ne'
  have kn : ∀ u : N, kv n u.1 ≠ 0 := fun u => (localCompactVolume_pos₂ u.1).ne'
  have kw : ∀ u : N, kv n (b.w u) ≠ 0 := fun u => (localCompactVolume_pos₂ _).ne'
  have pT : ∏ u : T, kv n u.1 ≠ 0 := Finset.prod_ne_zero_iff.2 fun u _ => kt u
  have pN : ∏ u : N, kv n u.1 ≠ 0 := Finset.prod_ne_zero_iff.2 fun u _ => kn u
  have pW : ∏ u : N, kv n (b.w u) ≠ 0 := Finset.prod_ne_zero_iff.2 fun u _ => kw u
  rw [if_pos ⟨by rw [vf]; exact mul_ne_zero (mul_ne_zero pT pN) k1,
    by rw [vl]; exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ pT) pW) k2⟩]
  have LT := fun u k => loct_holds₂ F L n _ _ (b.ιT u k) (b.ιT_ext u k).2.1
  have aL := (ad L n c sL hn hc).2 _ _ A hw sA (fL b U v t κ φ) (by
    rintro (p | u)
    exacts [((LT _ _).1 _).1 (lcc_fT hn co _ _), (mt u).1]) ⟨.inl (0, v), ((LT v 0).1 _).2 (lcc_fT hn co _ v) (cuspLoc_fT hn _)⟩
  have aF := (ad F n _ sF hn hc').2 _ _ B hwF sB (fF U v t (∑ k, κ k) f) (by
    rintro (p | u)
    exacts [lcc_fT hn co _ _, (mt u).2.1]) ⟨.inl v, cuspLoc_fT hn _⟩
  have fF' := ((soft F n).fd hn _ hc' sF.μ inferInstance).2 _ sF.hD
  have iF := ((twistedKernelTraceFormula_of_traceCalculus traceCalculus_holds _ _ sF.μ sF.D _ sF.hD fF' ((soft F n).disc hn _ hc') (.refl _)
    ⟨Measure.map_id, fun _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩).choose_spec.2 _ aF).1
  refine ⟨_, ?_, hasTrace_translate_mul_op sF.hD fF' ((soft F n).disc hn _ hc') aF iF _⟩
  have h1 := hasTrace_twisted_kernel sL.hD (((soft L n).fd hn c hc sL.μ inferInstance).2 _ sL.hD) ((soft L n).disc hn c hc)
    ((soft L n).aut hn c hc sL.μ inferInstance σ.toRingEquiv) hI aL (cmSplitFactorEmbedding b 0 g)
  have e1 : AutomorphicRepresentationsGL.cjE σ.toRingEquiv (cmSplitFactorEmbedding b 0 g) = cmSplitFactorEmbedding b (Fin.last m) g := by rw [← cjE_jL_succ b (Fin.last m), Fin.last_add_one]
  let ψ : Fin (m + 1) → CMLocalGLProduct n T → ℂ := fun k => piTensorFunction (fT U v t (κ k))
  have cψ : ∀ k, IsContinuousCompactSupport₉ (ψ k) := fun k =>
    cc_ox_of_forall_cc (f := fT U v t (κ k)) fun u => ⟨(lcc_fT hn co _ u).1.continuous, (lcc_fT hn co _ u).2⟩
  have sψ : ∀ k y, ψ k y ≠ 0 → (t.g ^ κ k)⁻¹ * y v ∈ t.J := fun k y x => by
    have := Finset.prod_ne_zero_iff.1 x v (Finset.mem_univ _)
    rw [fT_apply_self] at this
    exact not_not.1 fun z => this (if_neg z)
  have h2 := G T N b ok.2.2 c sF.μ sL.μ sF.D sL.D m₀ _ _ s₁ s₂ hc inferInstance (fun _ => inferInstance)
    (fun _ => inferInstance) i1 i2 eF eL sF.hD sL.hD v
    (Function.update ψ (Fin.last m) fun x => ψ (Fin.last m) (g⁻¹ * x)) φ f a A B (fun k => by
      by_cases x : k = Fin.last m
      · subst x; rw [Function.update_self]
        exact ⟨(cψ _).1.comp (by fun_prop), (cψ _).2.comp_homeomorph (Homeomorph.mulLeft g⁻¹)⟩
      · rw [Function.update_of_ne x]; exact cψ k) (fun y hy => by
      have := cos_prod t (Pi.evalMonoidHom (fun u : T => GLv (Fin n) u.1) v) _ κ y fun k => by
        have := hy k
        by_cases x : k = Fin.last m
        · subst x; rw [Function.update_self] at this
          simpa [gv] using sψ _ _ this
        · rw [Function.update_of_ne x] at this; exact sψ _ _ this
      simpa using t.ell _ cop _ this) mt sA sB oAB
  have e2 : cvF m₀ m ψ = fun x => (∏ u, (rv U v t u : ℂ) ^ m) * piTensorFunction (fT U v t (∑ k, κ k)) x := by
    simp only [ψ, m₀]
    rw [iterConvolution_pi_tensor]
    ext x
    simp only [piTensorFunction, fun u => iterConvolution_graded_eq_pow_mul (fun z => fT U v t z u) _ (cv_fT_fT_eq_rv_mul_fT_add hn co u), Finset.prod_mul_distrib]
  rw [e1] at h1
  rw [TfL b rg, TfF b, GFf_j0_inv_mul] at *
  rw [cmProductTestFunction_jL_inv_mul] at h1
  convert h1 using 1
  refine .trans ?_ h2.symm
  rw [cvF_left, e2]
  simp only [AutomorphicKernel, GFf, mul_assoc (∏ u, (rv U v t u : ℂ) ^ m), tsum_mul_left, integral_const_mul]
  have K := key (m := m) (rv U v t) (fun u : T => kv n u.1) (fun u : N => kv n u.1) (fun u : N => kv n (b.w u)) (kS s₁) (kS s₂)
    kt kn kw k1
  rw [← vf, ← vl] at K
  have K' := congrArg (fun z : ℝ => (z : ℂ)) K
  rw [← mul_assoc _ (∏ u, (rv U v t u : ℂ) ^ m)]
  congr 1
  simp only [rv] at K' ⊢
  push_cast at K' ⊢
  linear_combination (C₀ * ∏ u, a u) * K'
end UnitaryWhittaker.R.CMSeparation
end
end
section
namespace UnitaryWhittaker.R
theorem tri' : TTri := tri
theorem sepx' : CMPlaceDictionary → TraceCuspidalExpansion → CMSeparationExpansion := cmSeparationExpansion_of_cmPlaceDictionary
end UnitaryWhittaker.R
end
