import Gln.Functoriality.SmallRank.TraceFormula.QuadraticBaseChange.SpectralStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.TraceFormula.SpectralSeparation.LocalComponents
import Gln.Functoriality.SmallRank.TraceFormula.SpectralComparison.TraceIdentity
import Gln.Functoriality.SmallRank.TraceFormula.SpectralComparison.Statement
import Mathlib
import Gln.Functoriality.SmallRank.TraceFormula.SpectralComparison.SatakeComparison
import Gln.Functoriality.SmallRank.TraceFormula.QuadraticBaseChange.InductionStep
section
open scoped NumberField Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter Matrix NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP rationalToAdelicGL₄ scA aI finitePlaceEmbeddingGL Cusp IsIsomorphicRep Fixes HeckeM)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
noncomputable section
namespace UnitaryWhittaker.M.QuadraticSeparation
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison LocalHarmonicAnalysis SymplecticTransfer TensorTestFunction SimpleTraceFormula.Sep JacquetLanglandsIdentity ApproxIdentitySeparation
theorem exists_irreducible_of_totallyDisconnected_factor {H G G' : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [Group G] [TopologicalSpace G]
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
  {T N : Finset (Pl F)} {wI : ArchimedeanGL₄ F n →* ArchimedeanGL₄ L n} (b : QuadraticBaseChangeDatum₂ σ m n T N wI)
theorem baseSplitting_splitEmbedding (g) : b.eF (j0 b g) = ((g, 1), 1) := b.eF.apply_symm_apply _
theorem extSplitting_splitEmbedding (k g) : b.eL (quadraticSplitFactorEmbedding b k g) = ((Pi.mulSingle k g, 1), 1) := b.eL.apply_symm_apply _
theorem j0_cont : Continuous (j0 b) :=
  b.eF.symm.continuous.comp ((continuous_id.prodMk continuous_const).prodMk continuous_const)
theorem continuous_extSplitEmbedding (k) : Continuous (quadraticSplitFactorEmbedding b k) := b.eL.symm.continuous.comp
  (((continuous_mulSingle (A := fun _ : Fin (m + 1) => QuadraticLocalGLProduct n T) k).prodMk continuous_const).prodMk continuous_const)
theorem j0_loc (d : Disjoint T N) (u : T) (g) : j0 b (Pi.mulSingle u g) = finitePlaceEmbeddingGL u.1 g := b.eF.injective (by
  rw [baseSplitting_splitEmbedding]
  refine Prod.ext (Prod.ext (funext fun w => ?_)
    (funext fun w => ((b.F_N _ w).trans (Glob.cp_jF_of_ne (fun e : w.1 = u.1 =>
      Finset.disjoint_left.1 d u.2 (e ▸ w.2)) g)).symm)) (Prod.ext (S_one fun w hw => (b.F_S _ w hw).trans
      (Glob.cp_jF_of_ne (fun e : w = u.1 => hw (e ▸ Finset.mem_union_left _ u.2)) g)).symm
      ((b.F_inf _).trans (by simp [AutomorphicRepresentationsGL.Loc.finiteEmbedding_fst])).symm)
  rw [b.F_T]
  by_cases h : w = u
  · subst h; rw [Glob.cp_jF_self₂]; exact Pi.mulSingle_eq_same _ _
  · rw [Glob.cp_jF_of_ne (fun e => h (Subtype.ext e))]; exact Pi.mulSingle_eq_of_ne h _)
theorem extSplitEmbedding_mulSingle (inj : Function.Injective (quadraticPlacesAbove b)) (rg : ∀ x, x ∈ Set.range (quadraticPlacesAbove b) ↔ x ∈ b.SL)
    (k) (u : T) (g) : quadraticSplitFactorEmbedding b k (Pi.mulSingle u g) = finitePlaceEmbeddingGL (b.wT u k) (GeneralLinearGroup.map (b.ιT u k).toRingHom g) :=
  b.eL.injective (by
  rw [extSplitting_splitEmbedding]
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
      show GeneralLinearGroup.map _ ((Pi.mulSingle (M := fun _ => QuadraticLocalGLProduct n T) k (Pi.mulSingle u g) k') w) = 1
      by_cases h1 : k' = k
      · subst h1
        rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne fun e => h (by rw [e]), map_one]
      · rw [Pi.mulSingle_eq_of_ne h1]; exact map_one _
  · cases inj (a₁ := .inr w) (a₂ := .inl (k, u)) e)
theorem galoisConj_extSplitEmbedding_succ (k g) : AutomorphicRepresentationsGL.cjE σ.toRingEquiv (quadraticSplitFactorEmbedding b (k + 1) g) = quadraticSplitFactorEmbedding b k g := b.eL.injective (by
  rw [b.cj, extSplitting_splitEmbedding, extSplitting_splitEmbedding]
  have h1 : (quadraticSplitFactorEmbedding b (k + 1) g).1 = 1 := (b.L_inf _).symm.trans (by rw [extSplitting_splitEmbedding]; rfl)
  refine Prod.ext (Prod.ext (funext fun i => ?_) (funext fun u => map_one _)) (Prod.ext (map_one _) ?_)
  · by_cases h : i = k
    · subst h; exact (Pi.mulSingle_eq_same _ _).trans (Pi.mulSingle_eq_same (M := fun _ => QuadraticLocalGLProduct n T) _ _).symm
    · exact (Pi.mulSingle_eq_of_ne (fun e => h (add_right_cancel e)) _).trans
        (Pi.mulSingle_eq_of_ne (M := fun _ => QuadraticLocalGLProduct n T) h _).symm
  · show θM σ n _ = 1
    rw [h1, map_one])
def ev (v : T) : QuadraticLocalGLProduct n T →* GLv (Fin n) v.1 := Pi.evalMonoidHom _ v
def rt (v : T) : QuadraticLocalGLProduct n T →* (ev (n := n) v).ker where
  toFun g := ⟨Function.update g v 1, Function.update_self ..⟩
  map_one' := Subtype.ext (Function.update_eq_self _ _)
  map_mul' a b := Subtype.ext (by
    show _ = Function.update a v 1 * Function.update b v 1
    rw [← Function.update_mul, one_mul])
theorem localRetraction_apply_val (v : T) (g : (ev (n := n) v).ker) : rt v g.1 = g :=
  Subtype.ext (Function.update_eq_self_iff.2 g.2.symm)
theorem commute_of_localRetraction_eq_one (v : T) {a : QuadraticLocalGLProduct n T} (h : rt v a = 1) (g : (ev (n := n) v).ker) : Commute a g.1 := by
  refine funext fun u => ?_
  by_cases e : u = v
  · subst e; simp [show g.1 u = 1 from g.2]
  · have : a u = 1 := (Function.update_of_ne e _ _).symm.trans (congrFun (congrArg (·.1) h) u)
    simp [this]
theorem continuous_localRetraction (v : T) : Continuous (rt (n := n) v) :=
  (continuous_id.update v continuous_const).subtype_mk _
def pF (v : T) : GA F (Fin n) →* (ev (n := n) v).ker :=
  (rt v).comp ((MonoidHom.fst _ _).comp ((MonoidHom.fst _ _).comp b.eF.toMulEquiv.toMonoidHom))
def pL (v : T) (k : Fin (m + 1)) : GA L (Fin n) →* (ev (n := n) v).ker := (rt v).comp ((Pi.evalMonoidHom _ k).comp
  ((MonoidHom.fst _ _).comp ((MonoidHom.fst _ _).comp b.eL.toMulEquiv.toMonoidHom)))
abbrev iF (v : T) : (ev (n := n) v).ker →* GA F (Fin n) := (j0 b).comp (Subgroup.subtype _)
abbrev iL (v : T) (k : Fin (m + 1)) : (ev (n := n) v).ker →* GA L (Fin n) := (quadraticSplitFactorEmbedding b k).comp (Subgroup.subtype _)
theorem baseProjection_baseInclusion (v : T) (g) : pF b v (iF b v g) = g := (congrArg (fun x => rt v x.1.1) (baseSplitting_splitEmbedding b g.1)).trans (localRetraction_apply_val v g)
theorem commute_baseInclusion_of_projection_eq_one (v : T) (k : GA F (Fin n)) (g) (h : pF b v k = 1) : Commute k (iF b v g) := b.eF.injective (by
  rw [map_mul, map_mul, show b.eF (iF b v g) = _ from baseSplitting_splitEmbedding b g.1]
  exact Prod.ext (Prod.ext (commute_of_localRetraction_eq_one v h g).eq (by simp)) (by simp))
theorem baseInclusion_generates_with_ker (v : T) : Gen2 (iF b v) (pF b v).ker.subtype :=
  gen_ker _ _ ((j0_cont b).comp continuous_subtype_val) (baseProjection_baseInclusion b v) (commute_baseInclusion_of_projection_eq_one b v)
theorem extInclusion_generates_with_ker (v : T) (k) : Gen2 (iL b v k) (pL b v k).ker.subtype :=
  gen_ker _ _ ((continuous_extSplitEmbedding b k).comp continuous_subtype_val) (fun g => (congrArg (fun x => rt v (x.1.1 k)) (extSplitting_splitEmbedding b k g.1)).trans
    ((congrArg (rt v) (Pi.mulSingle_eq_same (M := fun _ => QuadraticLocalGLProduct n T) k _)).trans (localRetraction_apply_val v g))) fun x g h => b.eL.injective (by
    rw [map_mul, map_mul, show b.eL (iL b v k g) = _ from extSplitting_splitEmbedding b k g.1]
    refine Prod.ext (Prod.ext (funext fun i => ?_) (by simp)) (by simp)
    by_cases e : i = k
    · subst e
      have : Commute ((b.eL x).1.1 i) g.1 := commute_of_localRetraction_eq_one v h g
      simpa using this.eq
    · simp [Pi.mulSingle_eq_of_ne e])
theorem localGroup_components (v : T) : HasCompactOpenSubgroupBasis (ev (n := n) v).ker := fun U hU => by
  have kc : IsClosed ((ev (n := n) v).ker : Set (QuadraticLocalGLProduct n T)) := isClosed_singleton.preimage (continuous_apply v)
  obtain ⟨U', hU', e⟩ := mem_nhds_induced Subtype.val (1 : (ev (n := n) v).ker) U |>.1 hU
  obtain ⟨J, Jo, Jc, JU⟩ := lGrp_pi_of_lGrp (fun _ => lGrp_GLv) U' hU'
  exact ⟨J.subgroupOf _, Jo.preimage continuous_subtype_val, kc.isClosedEmbedding_subtypeVal.isCompact_preimage Jc,
    fun x hx => e (JU hx)⟩
theorem flF (v : T) : Fl (pF b v).ker.subtype (iF b v) := by
  have pc : Continuous (pF b v) := (continuous_localRetraction v).comp b.eF.continuous.fst.fst
  have g := baseInclusion_generates_with_ker b v
  refine ⟨⟨g.c2, g.c1, fun a c => (g.comm c a).symm, fun h => ?_⟩, localGroup_components v, fun J o => ?_⟩
  · obtain ⟨a, c, e⟩ := g.surj h
    exact ⟨c, a, e.trans (g.comm a c)⟩
  · have m : ∀ h, h * (iF b v (pF b v h))⁻¹ ∈ (pF b v).ker := fun h => by
      rw [MonoidHom.mem_ker, map_mul, map_inv, baseProjection_baseInclusion, mul_inv_cancel]
    exact mem_of_superset ((o.preimage pc).mem_nhds (by simp [J.one_mem])) fun h hh =>
      ⟨⟨_, m h⟩, pF b v h, hh, by simp⟩
end UnitaryWhittaker.M.QuadraticSeparation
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
set_option autoImplicit false
noncomputable section
namespace UnitaryWhittaker.M.QuadraticSeparation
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
theorem _root_.UnitaryWhittaker.M.quadraticSeparationExpansion_of_traceCuspidalExpansion (dict : QuadraticPlaceDictionary) (ew : UnitaryWhittaker.R.TraceCuspidalExpansion) : QuadraticSeparationExpansion := by
  intro F L _ _ _ _ _ _ _ σ m n wI hp hd ho hn hW c sF sL I hc hI T N b v τ ok t
  have hc' : 0 < ((m : ℝ) + 1) * c := by positivity
  obtain ⟨inj, rg, -⟩ := dict F L σ m n wI hp hd ho hn hW c sF sL I hc hI T N b ok
  have dj : Disjoint T N := Finset.disjoint_left.2 fun u a a' => ok.2.1 u a' (ok.1 u a)
  have hZ := irr sF hn hc' t
  obtain ⟨X, hX⟩ := exists_irreducible_of_totallyDisconnected_factor (flF b v) sF.π hZ sF.μ (CuspidalSpectrum.compactApproximateIdentity_sub (compactApproximateIdentity₂ sF hn hc') hZ.1)
  have mk : ∀ u : T, u ≠ v → ∀ g, (Pi.mulSingle u g : QuadraticLocalGLProduct n T) ∈ (ev (n := n) v).ker := fun u h g =>
    Pi.mulSingle_eq_of_ne (M := fun u : T => GLv (Fin n) u.1) h.symm g
  have dF := (compactApproximateIdentity₂ sF hn hc').disc
  have dL := (compactApproximateIdentity₂ sL hn hc).disc
  refine ⟨fun τ' => Has X sF.π (iF b v) (sF.Z τ'), fun P => ∀ k, Has X sL.π (iL b v k) (sL.Z P), hX,
    fun τ' t' a u hu => ?_, fun P t' a k u hu => ?_, fun φ f C xF xL tr f1 l1 => ?_⟩
  · exact (transfer sF sF hn hc' hc' (baseInclusion_generates_with_ker b v) X t t' hX a).1 u u (MonoidHom.id _) continuous_id Function.surjective_id fun g =>
      ⟨⟨_, mk u hu g⟩, j0_loc b dj u g, j0_loc b dj u g⟩
  · exact (transfer sF sL hn hc' hc (baseInclusion_generates_with_ker b v) X t t' hX (a k)).1 u _ _ (Units.continuous_map (continuous_matrix fun i j =>
      (b.ιT_ext u k).1.1.comp (continuous_id.matrix_elem i j))) (fun g => ⟨GeneralLinearGroup.map (b.ιT u k).symm.toRingHom g,
        Units.ext (Matrix.ext fun i j => (b.ιT u k).apply_symm_apply _)⟩) fun g =>
      ⟨⟨_, mk u hu g⟩, j0_loc b dj u g, extSplitEmbedding_mulSingle b inj rg k u g⟩
  choose x hx using tr
  obtain ⟨y, Q, P, q1, a2, q, p⟩ := two' (extInclusion_generates_with_ker b v) (baseInclusion_generates_with_ker b v) dL dF X (cl I) (sL.R φ) (fun k g y =>
    (congrArg (fun h => I (sL.π.ρ h y)) (galoisConj_extSplitEmbedding_succ b k g.1).symm).trans (hI.int _ y)) (fun B h => op_comm sL.π h φ)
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
end UnitaryWhittaker.M.QuadraticSeparation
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
set_option autoImplicit false
noncomputable section
namespace UnitaryWhittaker.M.QuadraticSeparation
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison LocalHarmonicAnalysis SymplecticTransfer TensorTestFunction SimpleTraceFormulaKernel ApproxIdentitySeparation
section
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
instance lgS' (S : Finset (Pl F)) : LG (FiniteAdelicGLAwayFrom₂ n S) := Soft.locallyCompactGroup_glAwayFromS S
theorem localCompactVolume_pos (u : Pl F) : 0 < kv n u :=
  ENNReal.toReal_pos ((integralGLSubgroup_open).measure_pos _ ⟨1, Subgroup.one_mem _⟩).ne' (integralGLSubgroup_compact).measure_lt_top.ne
theorem awayCompactVolume_pos {S : Finset (Pl F)} (μ : Measure (FiniteAdelicGLAwayFrom₂ n S)) [μ.IsHaarMeasure] : 0 < kS μ := by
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
def QuadraticIntegralNeighbourhood : Set (GA F (Fin n)) := {y | y.1 ∈ Ωo F n ∧ ∀ x, cp x y.2 ∈ SymplecticTransfer.IntegralGLSubgroup x (Fin n)}
def vF (μ : Measure (GA F (Fin n))) : ℝ := μ.real (QuadraticIntegralNeighbourhood F n) / (mI F n).real (Ωo F n)
end
section
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] {σ : L ≃ₐ[F] L} {m n : ℕ}
  {T N : Finset (Pl F)} {wI : ArchimedeanGL₄ F n →* ArchimedeanGL₄ L n} (b : QuadraticBaseChangeDatum₂ σ m n T N wI)
def QuadraticIntegralGLProduct (T : Finset (Pl F)) : Set (QuadraticLocalGLProduct n T) := Set.pi Set.univ fun u => (SymplecticTransfer.IntegralGLSubgroup u.1 (Fin n) : Set _)
theorem K_iff {u : Pl F} {w : Pl L} (ι : Fv F u ≃+* Fv L w) (hι : ∀ a, ‖ι a‖ = ‖a‖) (g : GLv (Fin n) u) :
    GeneralLinearGroup.map ι.toRingHom g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n) ↔ g ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin n) := by
  rw [← ((loct_holds₂ F L n u w ι hι).2.2.1)]
  exact ⟨fun ⟨a, ha, e⟩ => map_inj _ e ▸ ha, fun h => ⟨g, h, rfl⟩⟩
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem base_volume_eq_prod_local {μ : Measure (GA F (Fin n))} {s : Measure (FiniteAdelicGLAwayFrom₂ n (T ∪ N))} [s.IsHaarMeasure]
    (hm : μ.map b.eF = ((Measure.pi fun u : T => mv n u.1).prod (Measure.pi fun u : N => mv n u.1)).prod (s.prod (mI F n))) :
    vF μ = (∏ u : T, kv n u.1) * (∏ u : N, kv n u.1) * kS s := by
  have e : QuadraticIntegralNeighbourhood F n = b.eF ⁻¹' ((QuadraticIntegralGLProduct T ×ˢ Set.pi Set.univ fun u : N => (SymplecticTransfer.IntegralGLSubgroup u.1 (Fin n) : Set _)) ×ˢ
      ({g | one (T ∪ N) g = 1} ×ˢ Ωo F n)) := by
    ext y
    have h1 := one_iff (R := ((T ∪ N : Finset _) : Set _)) (fun x => Iff.rfl) (b.eF y).2.1 y.2 (b.F_S y)
    simp only [QuadraticIntegralNeighbourhood, QuadraticIntegralGLProduct, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_imp_iff, b.F_T, b.F_N,
      b.F_inf, h1, SetLike.mem_coe]
    refine ⟨fun h => ⟨⟨fun u => h.2 _, fun u => h.2 _⟩, fun x _ => h.2 x, h.1⟩, fun h => ⟨h.2.2, fun x => ?_⟩⟩
    by_cases hx : x ∈ T
    · exact h.1.1 ⟨x, hx⟩
    by_cases hy : x ∈ N
    · exact h.1.2 ⟨x, hy⟩
    · exact h.2.1 x (by simp [hx, hy])
  have h2 : ∀ S, μ (b.eF ⁻¹' S) = (μ.map b.eF) S := fun S => ((me b.eF).map_apply S).symm
  have o := Ωo_pos (F := F) (n := n)
  have i1 : SigmaFinite s := inferInstance
  have i2 : SigmaFinite (mI F n) := inferInstance
  have i3 : SFinite (s.prod (mI F n)) := inferInstance
  rw [vF, div_eq_iff o.ne', Measure.real, e, h2, hm, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, QuadraticIntegralGLProduct, Measure.pi_pi,
    Measure.pi_pi, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_prod,
    ENNReal.toReal_prod]
  simp only [kv, kS, Measure.real]; ring
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem ext_volume_eq_prod_local (rg : ∀ x, x ∈ Set.range (quadraticPlacesAbove b) ↔ x ∈ b.SL) {μ : Measure (GA L (Fin n))} {s : Measure (FiniteAdelicGLAwayFrom₂ n b.SL)} [s.IsHaarMeasure]
    (hm : μ.map b.eL = ((Measure.pi fun _ : Fin (m + 1) => Measure.pi fun u : T => mv n u.1).prod
      (Measure.pi fun u : N => mv n (b.w u))).prod (s.prod (mI L n))) :
    vF μ = (∏ u : T, kv n u.1) ^ (m + 1) * (∏ u : N, kv n (b.w u)) * kS s := by
  have e : QuadraticIntegralNeighbourhood L n = b.eL ⁻¹' (((Set.pi Set.univ fun _ : Fin (m + 1) => QuadraticIntegralGLProduct T) ×ˢ
      Set.pi Set.univ fun u : N => (SymplecticTransfer.IntegralGLSubgroup (b.w u) (Fin n) : Set _)) ×ˢ ({g | one b.SL g = 1} ×ˢ Ωo L n)) := by
    ext y
    have h1 := one_iff (R := (b.SL : Set _)) (fun x => Iff.rfl) (b.eL y).2.1 y.2 (b.L_S y)
    have h3 : ∀ (u : T) k, (b.eL y).1.1 k u ∈ SymplecticTransfer.IntegralGLSubgroup u.1 (Fin n) ↔ cp (b.wT u k) y.2 ∈ SymplecticTransfer.IntegralGLSubgroup _ (Fin n) := fun u k => by
      rw [b.L_T]; exact (K_iff _ (b.ιT_ext u k).2.1 _).symm
    simp only [QuadraticIntegralNeighbourhood, QuadraticIntegralGLProduct, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_imp_iff, b.L_N,
      b.L_inf, h1, h3, SetLike.mem_coe]
    refine ⟨fun h => ⟨⟨fun k u => h.2 _, fun u => h.2 _⟩, fun x _ => h.2 x, h.1⟩, fun h => ⟨h.2.2, fun x => ?_⟩⟩
    by_cases hx : x ∈ b.SL
    · obtain ⟨p | u, rfl⟩ := (rg x).2 hx
      · exact h.1.1 p.1 p.2
      · exact h.1.2 u
    · exact h.2.1 x hx
  have h2 : ∀ S, μ (b.eL ⁻¹' S) = (μ.map b.eL) S := fun S => ((me b.eL).map_apply S).symm
  have o := Ωo_pos (F := L) (n := n)
  have i1 : SigmaFinite s := inferInstance
  have i2 : SigmaFinite (mI L n) := inferInstance
  have i3 : SFinite (s.prod (mI L n)) := inferInstance
  rw [vF, div_eq_iff o.ne', Measure.real, e, h2, hm, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Measure.pi_pi,
    Measure.pi_pi, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_prod,
    ENNReal.toReal_prod]
  simp only [QuadraticIntegralGLProduct, Measure.pi_pi, ENNReal.toReal_prod, kv, kS, Measure.real, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring
end
end UnitaryWhittaker.M.QuadraticSeparation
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
set_option autoImplicit false
noncomputable section
namespace UnitaryWhittaker.M.QuadraticSeparation
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison LocalHarmonicAnalysis SymplecticTransfer TensorTestFunction SimpleTraceFormulaKernel ApproxIdentitySeparation
section
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] {σ : L ≃ₐ[F] L} {m n : ℕ}
  {T N : Finset (Pl F)} {wI : ArchimedeanGL₄ F n →* ArchimedeanGL₄ L n} (b : QuadraticBaseChangeDatum₂ σ m n T N wI)
  {U : ∀ u : Pl F, Subgroup (GLv (Fin n) u)} {v : T} {t : SimpleSupercuspidalType v.1 n}
def QuadraticProductTestFunction (φ₀ : Fin (m + 1) → QuadraticLocalGLProduct n T → ℂ) (φ : ∀ u : N, GLv (Fin n) (b.w u) → ℂ) (A : ArchimedeanGL₄ L n → ℂ) (y : GA L (Fin n)) : ℂ :=
  (∏ k, φ₀ k ((b.eL y).1.1 k)) * (∏ u, φ u ((b.eL y).1.2 u)) * (one b.SL (b.eL y).2.1 * A y.1)
def GFf (φ₀ : QuadraticLocalGLProduct n T → ℂ) (f : ∀ u : N, GLv (Fin n) u.1 → ℂ) (B : ArchimedeanGL₄ F n → ℂ) (y : GA F (Fin n)) : ℂ :=
  φ₀ (b.eF y).1.1 * (∏ u, f u ((b.eF y).1.2 u)) * (one (T ∪ N) (b.eF y).2.1 * B y.1)
theorem TfL (rg : ∀ x, x ∈ Set.range (quadraticPlacesAbove b) ↔ x ∈ b.SL) (A κ φ) :
    ProductTestFunction₃ (quadraticPlacesAbove b) A (fL b U v t κ φ) = QuadraticProductTestFunction b (fun k => piTensorFunction (fT U v t (κ k))) φ A := funext fun y => by
  rw [ProductTestFunction₃, QuadraticProductTestFunction, one_eq rg (b.eL y).2.1 y.2 (b.L_S y), Fintype.prod_sum_type, Fintype.prod_prod_type]
  have e1 : ∏ k, ∏ u, fL b U v t κ φ (.inl (k, u)) (cp (quadraticPlacesAbove b (.inl (k, u))) y.2) =
      ∏ k, piTensorFunction (fT U v t (κ k)) ((b.eL y).1.1 k) := Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun u _ => by
    show fT U v t (κ k) u (GeneralLinearGroup.map _ (cp (b.wT u k) y.2)) = _
    rw [b.L_T]
    exact congrArg _ (Units.ext (Matrix.ext fun i j => (b.ιT u k).symm_apply_apply _))
  have e2 : ∏ u, fL b U v t κ φ (.inr u) (cp (quadraticPlacesAbove b (.inr u)) y.2) = ∏ u, φ u ((b.eL y).1.2 u) :=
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
theorem extSplitEmbedding_fst (k g) : (quadraticSplitFactorEmbedding b k g).1 = 1 := (b.L_inf _).symm.trans (by rw [extSplitting_splitEmbedding]; rfl)
theorem j0_fst (g) : (j0 b g).1 = 1 := (b.F_inf _).symm.trans (by rw [baseSplitting_splitEmbedding]; rfl)
theorem quadraticProductTestFunction_left_translate (φ₀ φ A k g) : (fun y => QuadraticProductTestFunction b φ₀ φ A ((quadraticSplitFactorEmbedding b k g)⁻¹ * y)) =
    QuadraticProductTestFunction b (Function.update φ₀ k fun x => φ₀ k (g⁻¹ * x)) φ A := funext fun y => by
  simp only [QuadraticProductTestFunction, map_mul, map_inv, extSplitting_splitEmbedding, Prod.inv_mk, Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, extSplitEmbedding_fst, inv_one, one_mul]
  congr 2
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : i = k
  · subst h; simp
  · simp [h]
theorem baseProductTestFunction_left_translate (φ₀ f B g) : (fun y => GFf b φ₀ f B ((j0 b g)⁻¹ * y)) = GFf b (fun x => φ₀ (g⁻¹ * x)) f B := funext fun y => by
  simp only [GFf, map_mul, map_inv, baseSplitting_splitEmbedding, Prod.inv_mk, Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, j0_fst, inv_one, one_mul]
end
section
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {T N : Finset (Pl F)} {U : ∀ u : Pl F, Subgroup (GLv (Fin n) u)}
  {v : T} {t : SimpleSupercuspidalType v.1 n}
def rv (U : ∀ u : Pl F, Subgroup (GLv (Fin n) u)) (v : T) (t : SimpleSupercuspidalType v.1 n) (u : T) : ℝ :=
  (mv n u.1).real (if u.1 = v.1 then (Function.update U v.1 t.J u.1 : Set _) else U u.1)
theorem localTestFunction_conv_eq_mul_add (hn : 0 < n) (co : ∀ u, IsCompactOpenSubgroup₄ (U u)) (u : T) (z z' x) :
    cv (mv n u.1) (fT U v t z u) (fT U v t z' u) x = rv U v t u * fT U v t (z + z') u x := by
  by_cases h : u = v
  · subst h
    simp only [fT_apply_self, rv, if_true, Function.update_self]
    exact (((simpleSupercuspidal_types F _ n (mv n _) hn).2 t).2.1 z).2.2 z' x
  · have h' : u.1 ≠ v.1 := fun e => h (Subtype.ext e)
    simp only [fT_apply_of_ne _ h, rv, if_neg h']
    exact cv_dcf_dcf_eq_measureReal_mul (co _) x
end
end UnitaryWhittaker.M.QuadraticSeparation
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
set_option autoImplicit false
noncomputable section
namespace UnitaryWhittaker.M.QuadraticSeparation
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
theorem _root_.UnitaryWhittaker.M.tri : TTri := by
  intro gc hD ad F L _ _ _ _ _ _ _ σ m n wI hp hd ho hn hW c sF sL I hc hI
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
  let m₀ : Measure (QuadraticLocalGLProduct n T) := Measure.pi fun u : T => mv n u.1
  have : IsTwoSidedHaarMeasure (Measure.haar : Measure (FiniteAdelicGLAwayFrom₂ n (T ∪ N))) := Soft.isTwoSidedHaarMeasure_glAwayFromS _ _
  have : IsTwoSidedHaarMeasure (Measure.haar : Measure (FiniteAdelicGLAwayFrom₂ n b.SL)) := Soft.isTwoSidedHaarMeasure_glAwayFromS _ _
  obtain ⟨s₁, i1, eF⟩ := ex_s b.eF sF.μ (m₀.prod (Measure.pi fun u : N => mv n u.1)) Measure.haar (mI F n)
  obtain ⟨s₂, i2, eL⟩ := ex_s b.eL sL.μ ((Measure.pi fun _ => m₀).prod (Measure.pi fun u : N => mv n (b.w u))) Measure.haar (mI L n)
  have vf := base_volume_eq_prod_local b eF
  have vl := ext_volume_eq_prod_local b rg eL
  have k1 := (awayCompactVolume_pos s₁).ne'
  have k2 := (awayCompactVolume_pos s₂).ne'
  have kt : ∀ u : T, kv n u.1 ≠ 0 := fun u => (localCompactVolume_pos u.1).ne'
  have kn : ∀ u : N, kv n u.1 ≠ 0 := fun u => (localCompactVolume_pos u.1).ne'
  have kw : ∀ u : N, kv n (b.w u) ≠ 0 := fun u => (localCompactVolume_pos _).ne'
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
    ((soft L n).aut hn c hc sL.μ inferInstance σ.toRingEquiv) hI aL (quadraticSplitFactorEmbedding b 0 g)
  have e1 : AutomorphicRepresentationsGL.cjE σ.toRingEquiv (quadraticSplitFactorEmbedding b 0 g) = quadraticSplitFactorEmbedding b (Fin.last m) g := by rw [← galoisConj_extSplitEmbedding_succ b (Fin.last m), Fin.last_add_one]
  let ψ : Fin (m + 1) → QuadraticLocalGLProduct n T → ℂ := fun k => piTensorFunction (fT U v t (κ k))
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
    simp only [piTensorFunction, fun u => iterConvolution_graded_eq_pow_mul (fun z => fT U v t z u) _ (localTestFunction_conv_eq_mul_add hn co u), Finset.prod_mul_distrib]
  rw [e1] at h1
  rw [TfL b rg, TfF b, baseProductTestFunction_left_translate] at *
  rw [quadraticProductTestFunction_left_translate] at h1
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
end UnitaryWhittaker.M.QuadraticSeparation
end
end
section
set_option autoImplicit false
namespace UnitaryWhittaker.M
theorem tri' : TTri := tri
theorem sepx' : QuadraticPlaceDictionary → UnitaryWhittaker.R.TraceCuspidalExpansion → QuadraticSeparationExpansion := quadraticSeparationExpansion_of_traceCuspidalExpansion
end UnitaryWhittaker.M
end
section
open scoped Topology Classical
open Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
noncomputable section
namespace UnitaryWhittaker.M.QuadraticTanneryLimit
variable {I A B : Type}
theorem tan {𝓕 : Filter I} {a : A → ℝ} (ha : Summable a) (a0 : ∀ x, 0 ≤ a x) {g : I → Set A} {u : I → A → ℂ}
    (hu : ∀ i, ∀ x ∈ g i, ‖u i x‖ ≤ a x) :
    Tendsto (fun i => ∑' x, if x ∈ g i ∧ ¬ ∃ᶠ j in 𝓕, x ∈ g j then u i x else 0) 𝓕 (𝓝 0) := by
  have := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓕)
    (f := fun i x => if x ∈ g i ∧ ¬ ∃ᶠ j in 𝓕, x ∈ g j then u i x else 0) (g := fun _ => (0 : ℂ)) (bound := a) ha ?_ ?_
  · simpa using this
  · intro x
    by_cases h : ∃ᶠ j in 𝓕, x ∈ g j
    · simpa [h] using tendsto_const_nhds
    · have e : ∀ᶠ i in 𝓕, x ∉ g i := not_frequently.1 h
      refine tendsto_const_nhds.congr' (e.mono fun i hi => ?_)
      simp [hi]
  · refine Eventually.of_forall fun i x => ?_
    show ‖if x ∈ g i ∧ ¬ ∃ᶠ j in 𝓕, x ∈ g j then u i x else 0‖ ≤ a x
    split_ifs with h
    · exact hu i x h.1
    · simpa using a0 x
theorem split {f : A → ℂ} (hf : Summable f) (p : A → Prop) :
    ∑' x, f x = (∑' x, if p x then f x else 0) + ∑' x, if ¬ p x then f x else 0 := by
  have s1 : Summable fun x => if p x then f x else 0 := Summable.of_norm_bounded hf.norm fun x => by
    split_ifs <;> simp
  have s2 : Summable fun x => if ¬ p x then f x else 0 := Summable.of_norm_bounded hf.norm fun x => by
    split_ifs <;> simp
  rw [← s1.tsum_add s2]
  exact tsum_congr fun x => by by_cases h : p x <;> simp [h]
theorem split2 {g : Set A} {U : A → ℂ} {z : ℂ} (p : A → Prop) (h : HasSum (fun x => if x ∈ g then U x else 0) z) :
    z = (∑' x, if x ∈ g ∧ p x then U x else 0) + ∑' x, if x ∈ g ∧ ¬ p x then U x else 0 := by
  rw [← h.tsum_eq, split h.summable p]
  congr 1
  · exact tsum_congr fun x => by by_cases a : p x <;> by_cases b : x ∈ g <;> simp [a, b]
  · exact tsum_congr fun x => by by_cases a : p x <;> by_cases b : x ∈ g <;> simp [a, b]
theorem quadratic_base_sum_eq_stable_add_remainder {𝓕 : Filter I} {a : A → ℝ} {g : I → Set A} {lF : I → A → ℂ} {l : ℂ}
    (e : ∀ x, (∃ᶠ j in 𝓕, x ∈ g j) → ∀ i, x ∈ g i → lF i x = l) (s : ℤ) {i : I} {y : ℂ}
    (h : HasSum (fun x => if x ∈ g i then (a x : ℂ) * lF i x ^ s else 0) y) :
    y = ((∑' x, if x ∈ g i ∧ (∃ᶠ j in 𝓕, x ∈ g j) then a x else 0 : ℝ) : ℂ) * l ^ s +
      ∑' x, if x ∈ g i ∧ ¬ ∃ᶠ j in 𝓕, x ∈ g j then (a x : ℂ) * lF i x ^ s else 0 := by
  rw [split2 (fun x => ∃ᶠ j in 𝓕, x ∈ g j) h, Complex.ofReal_tsum, ← tsum_mul_right]
  congr 1
  refine tsum_congr fun x => ?_
  by_cases f : ∃ᶠ j in 𝓕, x ∈ g j
  · by_cases m : x ∈ g i
    · simp [f, m, e x f i m]
    · simp [m]
  · simp [f]
theorem sum_pi_single_fin_succ {m : ℕ} (k : Fin (m + 1)) (e : ℤ) : ∑ j, (Pi.single k e : Fin (m + 1) → ℤ) j = e := by simp
theorem prod_zpow_pi_single_fin_succ {m : ℕ} (f : Fin (m + 1) → ℂ) (k : Fin (m + 1)) (e : ℤ) :
    ∏ j, f j ^ (Pi.single k e : Fin (m + 1) → ℤ) j = f k ^ e := by
  rw [Finset.prod_eq_single k (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]; simp
theorem lim {𝓕 : Filter I} [𝓕.NeBot] {m n : ℕ} (ho : Odd n) {aF : A → ℝ} {aL : B → ℂ} (sF : Summable aF)
    (sL : Summable fun P => ‖aL P‖) (nF : ∀ x, 0 ≤ aF x) {τ : A} (pτ : 0 < aF τ) {C : ℂ} (C0 : C ≠ 0)
    {gF : I → Set A} {gL : I → Set B} {lF : I → A → ℂ} {lL : I → B → Fin (m + 1) → ℂ} {l : ℂ} (hl : ‖l‖ = 1)
    (hτ : ∀ i, τ ∈ gF i) (nlF : ∀ i, ∀ x ∈ gF i, ‖lF i x‖ = 1) (nlL : ∀ i, ∀ P ∈ gL i, ∀ k, ‖lL i P k‖ = 1)
    (eF : ∀ x, (∃ᶠ j in 𝓕, x ∈ gF j) → ∀ i, x ∈ gF i → lF i x = l)
    (uL : ∀ P P', (∃ᶠ j in 𝓕, P ∈ gL j) → (∃ᶠ j in 𝓕, P' ∈ gL j) → P = P')
    (Id : ∀ i (κ : Fin (m + 1) → ℤ), IsCoprime (∑ k, κ k) (n : ℤ) → ∃ y,
      HasSum (fun P => if P ∈ gL i then aL P * ∏ k, lL i P k ^ κ k else 0) (C * y) ∧
      HasSum (fun x => if x ∈ gF i then (aF x : ℂ) * lF i x ^ ∑ k, κ k else 0) y) :
    ∃ P, (∃ᶠ j in 𝓕, P ∈ gL j) ∧ ∀ k, Tendsto (fun i => lL i P k) (𝓕 ⊓ 𝓟 {i | P ∈ gL i}) (𝓝 l) := by
  obtain ⟨S, hS⟩ : ∃ S : I → ℝ, S = fun i => ∑' x, if x ∈ gF i ∧ (∃ᶠ j in 𝓕, x ∈ gF j) then aF x else 0 := ⟨_, rfl⟩
  have S0 : ∀ i, aF τ ≤ S i := fun i => by
    have hf : ∃ᶠ j in 𝓕, τ ∈ gF j := Frequently.of_forall hτ
    have sm : Summable fun x => if x ∈ gF i ∧ (∃ᶠ j in 𝓕, x ∈ gF j) then aF x else 0 :=
      Summable.of_nonneg_of_le (fun x => by split_ifs; exacts [nF x, le_rfl])
        (fun x => by split_ifs; exacts [le_rfl, nF x]) sF
    have := sm.le_tsum τ (fun x _ => by split_ifs; exacts [nF x, le_rfl])
    rw [if_pos ⟨hτ i, hf⟩] at this
    rw [hS]; exact this
  have key : ∀ κ : Fin (m + 1) → ℤ, IsCoprime (∑ k, κ k) (n : ℤ) → ∃ ε : I → ℂ, Tendsto ε 𝓕 (𝓝 0) ∧ ∀ i,
      (∑' P, if P ∈ gL i ∧ (∃ᶠ j in 𝓕, P ∈ gL j) then aL P * ∏ k, lL i P k ^ κ k else 0) =
        C * S i * l ^ (∑ k, κ k) + ε i := fun κ hκ => by
    have t1 := tan (𝓕 := 𝓕) sF nF (g := gF) (u := fun i x => (aF x : ℂ) * lF i x ^ ∑ k, κ k) fun i x hx => by
      rw [norm_mul, norm_zpow, nlF i x hx, one_zpow, mul_one, Complex.norm_real, Real.norm_of_nonneg (nF x)]
    have t2 := tan (𝓕 := 𝓕) sL (fun _ => norm_nonneg _) (g := gL) (u := fun i P => aL P * ∏ k, lL i P k ^ κ k) fun i P hP => by
      rw [norm_mul, norm_prod, Finset.prod_eq_one (fun k _ => by rw [norm_zpow, nlL i P hP k, one_zpow]), mul_one]
    have t3 := (t1.const_mul C).sub t2
    simp only [mul_zero, sub_zero] at t3
    refine ⟨_, t3, fun i => ?_⟩
    obtain ⟨y, h1, h2⟩ := Id i κ hκ
    have e1 := split2 (fun P => ∃ᶠ j in 𝓕, P ∈ gL j) h1
    have e2 := quadratic_base_sum_eq_stable_add_remainder eF _ h2
    rw [hS]
    simp only at e1 ⊢
    rw [e2] at e1
    linear_combination -e1
  have nz : (0 : ℝ) < ‖C‖ * aF τ := mul_pos (norm_pos_iff.2 C0) pτ
  have hC : ∀ i, ‖C‖ * aF τ ≤ ‖C‖ * S i := fun i => mul_le_mul_of_nonneg_left (S0 i) (norm_nonneg _)
  have ex : ∃ P, ∃ᶠ j in 𝓕, P ∈ gL j := by
    by_contra hne
    obtain ⟨ε, t, e⟩ := key (Pi.single 0 1) (by rw [sum_pi_single_fin_succ]; exact isCoprime_one_left)
    have small := (t.norm.eventually (gt_mem_nhds (by simpa using nz : ‖(0 : ℂ)‖ < ‖C‖ * aF τ))).exists
    obtain ⟨i, hi⟩ := small
    have z : (∑' P, if P ∈ gL i ∧ (∃ᶠ j in 𝓕, P ∈ gL j) then aL P * ∏ k, lL i P k ^ (Pi.single 0 1 : Fin (m + 1) → ℤ) k else 0) = 0 := by
      refine (tsum_congr fun P => if_neg fun h => ?_).trans tsum_zero
      exact hne ⟨P, h.2⟩
    have e' := e i
    rw [z, sum_pi_single_fin_succ, zpow_one] at e'
    have : ‖C * S i * l‖ = ‖ε i‖ := by
      rw [eq_neg_of_add_eq_zero_left e'.symm, norm_neg]
    rw [norm_mul, norm_mul, hl, mul_one, Complex.norm_real, Real.norm_of_nonneg (pτ.le.trans (S0 i))] at this
    linarith [hC i]
  obtain ⟨P₀, f₀⟩ := ex
  have W : ∀ (κ : Fin (m + 1) → ℤ) i, P₀ ∈ gL i →
      (∑' P, if P ∈ gL i ∧ (∃ᶠ j in 𝓕, P ∈ gL j) then aL P * ∏ k, lL i P k ^ κ k else 0) =
        aL P₀ * ∏ k, lL i P₀ k ^ κ k := fun κ i hi => by
    rw [tsum_eq_single P₀ (fun P hP => if_neg fun h => hP (uL P P₀ h.2 f₀))]
    exact if_pos ⟨hi, f₀⟩
  refine ⟨P₀, f₀, fun k => ?_⟩
  obtain ⟨r, hr⟩ := ho
  obtain ⟨ε₁, t1, e1⟩ := key (Pi.single k 1) (by rw [sum_pi_single_fin_succ]; exact isCoprime_one_left)
  obtain ⟨ε₂, t2, e2⟩ := key (Pi.single k 2) (by
    rw [sum_pi_single_fin_succ]
    exact ⟨-r, 1, by rw [hr]; push_cast; ring⟩)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have bd : Tendsto (fun i => (‖ε₁ i‖ + ‖ε₂ i‖) / (‖C‖ * aF τ)) (𝓕 ⊓ 𝓟 {i | P₀ ∈ gL i}) (𝓝 0) := by
    have := ((t1.norm.add t2.norm).div_const (‖C‖ * aF τ)).mono_left (inf_le_left (b := 𝓟 {i | P₀ ∈ gL i}))
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ bd
  rw [eventually_inf_principal]
  refine Eventually.of_forall fun i hi => ?_
  have a1 := e1 i
  have a2 := e2 i
  rw [W _ i hi, prod_zpow_pi_single_fin_succ, sum_pi_single_fin_succ, zpow_one, zpow_one] at a1
  rw [W _ i hi, prod_zpow_pi_single_fin_succ, sum_pi_single_fin_succ] at a2
  obtain ⟨x, hx⟩ : ∃ x, x = lL i P₀ k := ⟨_, rfl⟩
  rw [← hx] at a1 a2
  have x2 : x ^ (2 : ℤ) = x * x := by rw [zpow_ofNat, sq]
  have l2 : l ^ (2 : ℤ) = l * l := by rw [zpow_ofNat, sq]
  rw [x2, l2] at a2
  have id : C * S i * l * (x - l) = ε₂ i - ε₁ i * x := by linear_combination x * a2 - x * a2 + a2 - x * a1
  have nx : ‖x‖ = 1 := hx ▸ nlL i P₀ hi k
  have nn := congrArg norm id
  rw [norm_mul, norm_mul, norm_mul, hl, mul_one, Complex.norm_real, Real.norm_of_nonneg (pτ.le.trans (S0 i))] at nn
  have tr : ‖ε₂ i - ε₁ i * x‖ ≤ ‖ε₁ i‖ + ‖ε₂ i‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, nx, mul_one, add_comm]
  rw [le_div_iff₀ nz, ← hx]
  calc ‖x - l‖ * (‖C‖ * aF τ) ≤ ‖x - l‖ * (‖C‖ * S i) := mul_le_mul_of_nonneg_left (hC i) (norm_nonneg _)
    _ = ‖ε₂ i - ε₁ i * x‖ := by rw [← nn]; ring
    _ ≤ _ := tr
end UnitaryWhittaker.M.QuadraticTanneryLimit
end
end
section
open scoped NumberField Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter Matrix NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL Cusp IsIsomorphicRep Fixes HeckeM)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
namespace UnitaryWhittaker.M.QuadraticTanneryLimit
open AutomorphicTensorProduct CharactersWithLocalConditions WeilDeligneTheory SimpleTraceFormula SimpleTraceFormula.SpectralComparison SimpleTraceFormula.SpectralComparison.BaseChangeLocalConclusion
def At {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] {σ : L ≃ₐ[F] L} {m n : ℕ}
    {wI : ArchimedeanGL₄ F n →* ArchimedeanGL₄ L n} (c : ℝ) (τ : Cusp F (Fin n)) (v : Pl F) (t : SimpleSupercuspidalType v n) (S₀ : Finset (Pl F)) (α : Pl F → Fin n → ℂ)
    (aF : Cusp F (Fin n) → ℝ) (aL : Cusp L (Fin n) → ℂ) (C : ℂ) (T N : Finset (Pl F)) (hv : v ∈ T) (b : QuadraticBaseChangeDatum₂ σ m n T N wI) : Prop :=
  ∃ (gF : Set (Cusp F (Fin n))) (gL : Set (Cusp L (Fin n))) (lF : Cusp F (Fin n) → ℂ) (lL : Cusp L (Fin n) → Fin (m + 1) → ℂ),
    τ ∈ gF ∧
    (∀ τ' ∈ gF, Triv ((m + 1) * c) τ' ∧ t.In (τ'.loc v) (lF τ') ∧ ‖lF τ'‖ = 1 ∧ (∀ u ∈ T, u ≠ v → IsIsomorphicRep (τ.loc u) (τ'.loc u)) ∧
      ∀ u ∈ N, u ∉ S₀ → ∃ β, HeckeM (τ'.loc u) β ∧ AutomorphicRepresentationsGL.ms (fun i => β i ^ (m + 1)) = AutomorphicRepresentationsGL.ms fun i => α u i ^ (m + 1)) ∧
    (∀ P ∈ gL, Triv c P ∧ (∀ k, t.In (pb (P.loc (b.wT ⟨v, hv⟩ k)) (b.ιT ⟨v, hv⟩ k)) (lL P k) ∧ ‖lL P k‖ = 1) ∧
      (∀ (u : T) k, u.1 ≠ v → IsIsomorphicRep (τ.loc u.1) (pb (P.loc (b.wT u k)) (b.ιT u k))) ∧
      ∀ u : N, u.1 ∉ S₀ → HeckeM (P.loc (b.w u)) fun i => α u.1 i ^ (m + 1)) ∧
    ∀ κ : Fin (m + 1) → ℤ, IsCoprime (∑ k, κ k) n → ∃ y,
      HasSum (fun P => if P ∈ gL then aL P * ∏ k, lL P k ^ κ k else 0) (C * y) ∧
      HasSum (fun τ' => if τ' ∈ gF then aF τ' * lF τ' ^ ∑ k, κ k else 0) y
variable {k k' : Fld} [NumberField k] [NumberField k'] {n m : ℕ}
variable [Algebra k k'] {h : k ≤ k'}
theorem heckeParameter_relation_of_cases (hG : BaseChangeAndInduction.Glob) (hE : BaseChangeAndInduction.LocalExponentBounds) (hn : 0 < n) (τ τ' : Cusp k (Fin n)) (uτ : τ.Unitary) (uτ' : τ'.Unitary)
    {w : Pl k'} {α : Fin n → ℂ} (hα : HeckeM (τ.loc (und h w)) α)
    (hb : ∀ i j, ‖α i‖ < SymplecticTransfer.qv (und h w) * ‖α j‖)
    (c : IsIsomorphicRep (τ.loc (und h w)) (τ'.loc (und h w)) ∨ (fd h w = m + 1 ∧ ∃ β, HeckeM (τ'.loc (und h w)) β ∧
      AutomorphicRepresentationsGL.ms (fun i => β i ^ (m + 1)) = AutomorphicRepresentationsGL.ms fun i => α i ^ (m + 1))) : SatakePowersAgree h τ τ' w := by
  rcases c with c | ⟨f, β, hβ, e⟩
  · exact eqF (m := m) hG hE hn τ τ' uτ uτ' hα hb (.inl c)
  · have mβ : ∀ i, ∃ j, ‖β i‖ = ‖α j‖ := fun i => by
      have : β i ^ (m + 1) ∈ AutomorphicRepresentationsGL.ms fun i => α i ^ (m + 1) := by
        rw [← e]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val _)
      obtain ⟨j, -, hj⟩ := Multiset.mem_map.1 this
      exact ⟨j, (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (Nat.succ_ne_zero m)).1 (by
        rw [← norm_pow, ← norm_pow, hj])⟩
    have q0 := SymplecticTransfer.residueCard_pos₃ (und h w)
    show (sat (τ.loc (und h w))).map (· ^ fd h w) = (sat (τ'.loc (und h w))).map (· ^ fd h w)
    rw [sat_eq hG hE hn τ uτ _ hα (isUnlinkedParameter_of_norm_lt q0 hb), sat_eq hG hE hn τ' uτ' _ hβ (isUnlinkedParameter_of_norm_lt q0 fun i j => by
      obtain ⟨a, ha⟩ := mβ i
      obtain ⟨b, hb'⟩ := mβ j
      rw [ha, hb']; exact hb a b), f, Multiset.map_map, Multiset.map_map]
    exact e.symm
theorem in_tr {v : Pl k} {t : SimpleSupercuspidalType v n} (P : Cusp k' (Fin n))
    (lf3 : ∀ (x : Pl k') (u : Pl k) (ι ι' : Fv k u →+* Fv k' x), IsExt ι → IsExt ι' → ι = ι') {x x' : Pl k'} (e : x = x')
    (ι : Fv k v ≃+* Fv k' x) (ι' : Fv k v ≃+* Fv k' x') (c : IsExt ι.toRingHom) (c' : IsExt ι'.toRingHom) {y : ℂ}
    (i : t.In (pb (P.loc x) ι) y) : t.In (pb (P.loc x') ι') y := by
  subst e
  have e := lf3 _ _ _ _ c c'
  have : ι = ι' := RingEquiv.ext fun a => DFunLike.congr_fun e a
  rwa [← this]
end UnitaryWhittaker.M.QuadraticTanneryLimit
end
end
section
open scoped NumberField Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter Matrix NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL Cusp IsIsomorphicRep Fixes HeckeM)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
namespace UnitaryWhittaker.M.QuadraticTanneryLimit
open AutomorphicTensorProduct CharactersWithLocalConditions WeilDeligneTheory SimpleTraceFormula SimpleTraceFormula.SpectralComparison SimpleTraceFormula.SpectralComparison.BaseChangeLocalConclusion
variable {k k' : Fld} [NumberField k] [NumberField k'] {n m : ℕ}
variable [Algebra k k'] {h : k ≤ k'}
theorem core (E : ExtensionPlaceProperties h m) (hG : BaseChangeAndInduction.Glob) (hE : BaseChangeAndInduction.LocalExponentBounds) (hn : 0 < n) (ho : Odd n) {σ : k' ≃ₐ[k] k'} {wI : ArchimedeanGL₄ k n →* ArchimedeanGL₄ k' n}
    {c : ℝ} (hc : 0 < c) {τ : Cusp k (Fin n)} (uτ : τ.Unitary) {v : Pl k} {t : SimpleSupercuspidalType v n} {l : ℂ} (hi : t.In (τ.loc v) l)
    {S₀ : Finset (Pl k)} {α : Pl k → Fin n → ℂ} (hvS : v ∈ S₀) (hsv : Splits k' v)
    (hS : ∀ u ∉ S₀, Unram k' u ∧ HeckeM (τ.loc u) (α u) ∧ ∀ i j, ‖α u i‖ < SymplecticTransfer.qv u * ‖α u j‖)
    (bex : ∀ T N : Finset (Pl k), (∀ u ∈ T, Splits k' u) → (∀ u ∈ N, ¬ Splits k' u) → Nonempty (QuadraticBaseChangeDatum₂ σ m n T N wI))
    (lw : ∀ (T N : Finset (Pl k)) (b : QuadraticBaseChangeDatum₂ σ m n T N wI) (u : T) (k₁ : Fin (m + 1)), AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso (b.ιT u k₁))
    (lf3 : ∀ (x : Pl k') (u : Pl k) (ι ι' : Fv k u →+* Fv k' x), IsExt ι → IsExt ι' → ι = ι')
    (hFib : ∀ τ' : Cusp k (Fin n), τ'.Unitary → (∀ᶠ w in cofinite, SatakePowersAgree h τ τ' w) → IsIsomorphicRep (τ.loc v) (τ'.loc v))
    (hUq : ∀ P P' : Cusp k' (Fin n), P.Unitary → P'.Unitary → (∀ᶠ w in cofinite, IsSatakeBaseChangeAt h τ P w) →
      (∀ᶠ w in cofinite, IsSatakeBaseChangeAt h τ P' w) → P = P')
    {aF : Cusp k (Fin n) → ℝ} {aL : Cusp k' (Fin n) → ℂ} {C : ℂ} (C0 : C ≠ 0) (sF : Summable aF)
    (sL : Summable fun P => ‖aL P‖) (nF : ∀ x, 0 ≤ aF x) (pτ : 0 < aF τ)
    (H : ∀ (T N : Finset (Pl k)) (hv : v ∈ T) (b : QuadraticBaseChangeDatum₂ σ m n T N wI), S₀ ⊆ T ∪ N → (∀ u ∈ T, Splits k' u) →
      (∀ u ∈ N, ¬ Splits k' u) → At c τ v t S₀ α aF aL C T N hv b) :
    ∃ P : Cusp k' (Fin n), Triv c P ∧ (∀ᶠ w in cofinite, IsSatakeBaseChangeAt h τ P w) ∧ ∀ X : Finset (Pl k),
      ∃ (T N : Finset (Pl k)) (b : QuadraticBaseChangeDatum₂ σ m n T N wI), X ⊆ T ∪ N ∧ (∀ u ∈ N, ¬ Splits k' u) ∧
      ∀ (u : Pl k) (hu : u ∈ T) (k₁ : Fin (m + 1)), IsIsomorphicRep (τ.loc u) (pb (P.loc (b.wT ⟨u, hu⟩ k₁)) (b.ιT ⟨u, hu⟩ k₁)) := by
  have Y : ∀ X : Finset (Pl k), ∃ (T N : Finset (Pl k)) (hv : v ∈ T) (b : QuadraticBaseChangeDatum₂ σ m n T N wI), X ⊆ T ∪ N ∧ S₀ ⊆ T ∪ N ∧
      (∀ u ∈ T, Splits k' u) ∧ (∀ u ∈ N, ¬ Splits k' u) ∧ At c τ v t S₀ α aF aL C T N hv b := fun X => by
    obtain ⟨X', hX'⟩ : ∃ X', X' = S₀ ∪ X := ⟨_, rfl⟩
    obtain ⟨T, hT⟩ : ∃ T, T = X'.filter (Splits k') := ⟨_, rfl⟩
    obtain ⟨N, hN⟩ : ∃ N, N = X'.filter fun u => ¬ Splits k' u := ⟨_, rfl⟩
    have hTN : T ∪ N = X' := by rw [hT, hN]; exact Finset.filter_union_filter_not_eq _ _
    have hv : v ∈ T := by rw [hT, Finset.mem_filter, hX']; exact ⟨Finset.mem_union_left _ hvS, hsv⟩
    have sT : ∀ u ∈ T, Splits k' u := fun u hu => by rw [hT, Finset.mem_filter] at hu; exact hu.2
    have sN : ∀ u ∈ N, ¬ Splits k' u := fun u hu => by rw [hN, Finset.mem_filter] at hu; exact hu.2
    obtain ⟨b⟩ := bex T N sT sN
    have s1 : S₀ ⊆ T ∪ N := by rw [hTN, hX']; exact Finset.subset_union_left
    have s2 : X ⊆ T ∪ N := by rw [hTN, hX']; exact Finset.subset_union_right
    exact ⟨T, N, hv, b, s2, s1, sT, sN, H T N hv b s1 sT sN⟩
  choose T N hv b hX hX₀ sT sN Hat using Y
  unfold At at Hat
  choose gF gL lF lL hτ hgF hgL Id using Hat
  have c1 : ((m : ℝ) + 1) * c ≠ 0 := by positivity
  have uF : ∀ X, ∀ x ∈ gF X, x.Unitary := fun X x hx => unit_of_triv c1 (hgF X x hx).1
  have uL : ∀ X, ∀ x ∈ gL X, x.Unitary := fun X x hx => unit_of_triv hc.ne' (hgL X x hx).1
  have mem : ∀ X u, u ∈ X → (Splits k' u → u ∈ T X) ∧ (¬ Splits k' u → u ∈ N X) := fun X u hu =>
    ⟨fun sp => (Finset.mem_union.1 (hX X hu)).resolve_right fun y => sN X u y sp,
      fun sp => (Finset.mem_union.1 (hX X hu)).resolve_left fun y => sp (sT X u y)⟩
  have stF : ∀ X, ∀ x ∈ gF X, ∀ w, und h w ∈ X → und h w ∉ S₀ → SatakePowersAgree h τ x w := fun X x hx w hu a => by
    obtain ⟨-, -, -, rT, rN⟩ := hgF X x hx
    obtain ⟨hU, hα, hb⟩ := hS _ a
    refine heckeParameter_relation_of_cases (m := m) hG hE hn τ x uτ (uF X x hx) hα hb ?_
    by_cases sp : Splits k' (und h w)
    · exact .inl (rT _ ((mem X _ hu).1 sp) fun e => a (e ▸ hvS))
    · exact .inr ⟨fd_N E rfl hU sp, rN _ ((mem X _ hu).2 sp) a⟩
  have stL : ∀ X, ∀ x ∈ gL X, ∀ u ∈ X, u ∉ S₀ → ∀ w, und h w = u → IsSatakeBaseChangeAt h τ x w := fun X x hx u hu a w hw => by
    obtain ⟨-, -, rT, rN⟩ := hgL X x hx
    obtain ⟨hU, hα, hb⟩ := hS _ a
    by_cases sp : Splits k' u
    · have hm := (mem X _ hu).1 sp
      obtain ⟨ι, hι⟩ := (E.ext u w).2 hw
      obtain ⟨k₁, hk, -⟩ := (b X).wT_all ⟨u, hm⟩ w ι hι
      subst hk
      obtain ⟨s1, -⟩ := hα
      exact eqL_T' E hG hE hn τ x uτ hw ((b X).ιT ⟨u, hm⟩ k₁) (lw _ _ (b X) _ _) s1
        (rT ⟨u, hm⟩ k₁ fun e => a (by have e' : u = v := e; rw [e']; exact hvS))
    · have hm := (mem X _ hu).2 sp
      obtain ⟨ι, hι⟩ := (E.ext u w).2 hw
      have e := (b X).w_uniq ⟨u, hm⟩ w ι hι
      have r := rN ⟨u, hm⟩ a
      rw [← e] at r
      subst hw
      exact eqL_N E hG hE hn τ x uτ (uL X x hx) hα hb (fd_N E rfl hU sp) r
  have gF' : ∀ x, (∃ᶠ X in atTop, x ∈ gF X) → ∀ᶠ w in cofinite, SatakePowersAgree h τ x w := fun x f => by
    by_contra g
    obtain ⟨w, nq, hw⟩ := wit h g S₀
    obtain ⟨X, hXg, hx⟩ := frequently_atTop.1 f {und h w}
    exact nq (stF X x hx w (hXg (Finset.mem_singleton_self _)) hw)
  have gL' : ∀ x, (∃ᶠ X in atTop, x ∈ gL X) → ∀ᶠ w in cofinite, IsSatakeBaseChangeAt h τ x w := fun x f => by
    by_contra g
    obtain ⟨w, nq, hw⟩ := wit h g S₀
    obtain ⟨X, hXg, hx⟩ := frequently_atTop.1 f {und h w}
    exact nq (stL X x hx _ (hXg (Finset.mem_singleton_self _)) hw w rfl)
  have gv := (hG k n τ v hn).1
  obtain ⟨l0, -, riso⟩ := simpleSupercuspidalType_param_unique hn t gv hi
  have eF : ∀ x, (∃ᶠ X in atTop, x ∈ gF X) → ∀ X, x ∈ gF X → lF X x = l := fun x f X hx =>
    (simpleSupercuspidalType_param_unique hn t (hG k n x v hn).1 (in_iso (hFib x (uF X x hx) (gF' x f)) hi)).2.1 _ (hgF X x hx).2.1
  have hl : ‖l‖ = 1 := by
    rw [← eF τ (Frequently.of_forall hτ) ∅ (hτ ∅)]
    exact (hgF ∅ τ (hτ ∅)).2.2.1
  have uq : ∀ P P', (∃ᶠ X in atTop, P ∈ gL X) → (∃ᶠ X in atTop, P' ∈ gL X) → P = P' := fun P P' f f' => by
    obtain ⟨X, hx⟩ := f.exists
    obtain ⟨X', hx'⟩ := f'.exists
    exact hUq P P' (uL X P hx) (uL X' P' hx') (gL' P f) (gL' P' f')
  obtain ⟨P, f₀, tend⟩ := lim (𝓕 := atTop) ho sF sL nF pτ C0 hl hτ (fun X x hx => (hgF X x hx).2.2.1)
    (fun X P hP k₁ => ((hgL X P hP).2.1 k₁).2) eF uq Id
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Set ℂ, Λ = ⋃ k₁, {y | t.In (pb (P.loc ((b ∅).wT ⟨v, hv ∅⟩ k₁)) ((b ∅).ιT ⟨v, hv ∅⟩ k₁)) y} := ⟨_, rfl⟩
  have fin : Λ.Finite := by
    rw [hΛ]
    refine Set.finite_iUnion fun k₁ => Set.Subsingleton.finite fun y hy y' hy' => ?_
    exact (simpleSupercuspidalType_param_unique hn t ((lw _ _ (b ∅) ⟨v, hv ∅⟩ k₁).good (hG k' n P _ hn).1) hy).2.1 _ hy' |>.symm
  have inΛ : ∀ X, P ∈ gL X → ∀ k₁, lL X P k₁ ∈ Λ := fun X hP k₁ => by
    have i := ((hgL X P hP).2.1 k₁).1
    have ie := ((b X).ιT_ext ⟨v, hv X⟩ k₁).1
    obtain ⟨k₂, e, -⟩ := (b ∅).wT_all ⟨v, hv ∅⟩ _ _ ie
    rw [hΛ]
    exact Set.mem_iUnion.2 ⟨k₂, in_tr P lf3 e _ _ ie ((b ∅).ιT_ext ⟨v, hv ∅⟩ k₂).1 i⟩
  have ev : ∀ Z : Finset (Pl k), ∃ X, Z ≤ X ∧ P ∈ gL X ∧ ∀ k₁, lL X P k₁ = l := fun Z => by
    haveI : (atTop ⊓ 𝓟 {X | P ∈ gL X}).NeBot := frequently_mem_iff_neBot.1 f₀
    have fc : (Λ \ {l}).Finite := fin.subset Set.sdiff_subset
    have e1 : ∀ᶠ X in atTop ⊓ 𝓟 {X | P ∈ gL X}, ∀ k₁, lL X P k₁ ∈ (Λ \ {l})ᶜ :=
      eventually_all.2 fun k₁ => (tend k₁).eventually (fc.isClosed.isOpen_compl.mem_nhds (by simp))
    have e2 : ∀ᶠ X in atTop ⊓ 𝓟 {X | P ∈ gL X}, P ∈ gL X := eventually_inf_principal.2 (Eventually.of_forall fun _ h => h)
    have e3 : ∀ᶠ X in atTop ⊓ 𝓟 {X | P ∈ gL X}, Z ≤ X := (eventually_ge_atTop Z).filter_mono inf_le_left
    obtain ⟨X, a, b', d⟩ := (e1.and (e2.and e3)).exists
    refine ⟨X, d, b', fun k₁ => ?_⟩
    by_contra ne
    exact a k₁ ⟨inΛ X b' k₁, ne⟩
  obtain ⟨X₀, -, h0, -⟩ := ev ∅
  refine ⟨P, (hgL X₀ P h0).1, gL' P f₀, fun Z => ?_⟩
  obtain ⟨X, hz, hP, hlv⟩ := ev Z
  refine ⟨T X, N X, b X, hz.trans (hX X), sN X, fun u hu k₁ => ?_⟩
  by_cases e : u = v
  · subst e
    refine riso _ ((lw _ _ (b X) ⟨u, hu⟩ k₁).good (hG k' n P _ hn).1) ?_
    rw [← hlv k₁]
    exact ((hgL X P hP).2.1 k₁).1
  · exact (hgL X P hP).2.2.1 ⟨u, hu⟩ k₁ e
end UnitaryWhittaker.M.QuadraticTanneryLimit
end
end
section
open scoped NumberField Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter Matrix NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL Cusp IsIsomorphicRep Fixes HeckeM)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
namespace UnitaryWhittaker.M
open AutomorphicTensorProduct CharactersWithLocalConditions WeilDeligneTheory SimpleTraceFormula SimpleTraceFormula.SpectralComparison SimpleTraceFormula.SpectralComparison.BaseChangeLocalConclusion QuadraticTanneryLimit
theorem quadraticBaseChangeOfStep_holds : QuadraticBaseChangeOfStep := fun hSM hG hE hW hLF hFIB hETA hGX hyp288 k k' _ _ d s σ η C hd d2 tc n hn τ v t l ho uτ sp hi => by
  letI := (AutomorphicRepresentationsGL.incl C.le).toAlgebra
  haveI : IsTotallyComplex k' := tc
  subst d2
  obtain ⟨g1, fr, ⟨σ', hσ, oσ⟩, hext, hsp, hq, hη⟩ := hETA k k' 2 s σ η C hd
  haveI := g1
  obtain ⟨wI, hwI⟩ := hW k k' fr n
  obtain ⟨-, -, lf3, lf4, lf5, lf6⟩ := hLF k k' σ' 1 n wI rfl fr oσ hn hwI
  have E : ExtensionPlaceProperties C.le 1 := ⟨hext, hq, lf5⟩
  obtain ⟨c, c0, tc'⟩ := exists_triv uτ (d := ((1 : ℕ) : ℝ) + 1) (by positivity)
  have f1 : {u | ¬ (τ.loc u).Sph}.Finite := Filter.eventually_cofinite.1 (hG k n τ v hn).2.2.2.2.2.2.2.2.2.2.2.2
  have f2 : {u | ¬ Unram k' u}.Finite := Filter.eventually_cofinite.1 lf4
  obtain ⟨S₀, hS₀⟩ : ∃ S₀ : Finset (Pl k), S₀ = insert v (f1.toFinset ∪ f2.toFinset) := ⟨_, rfl⟩
  have hvS : v ∈ S₀ := by rw [hS₀]; exact Finset.mem_insert_self _ _
  have m1 : ∀ u ∉ S₀, (τ.loc u).Sph ∧ Unram k' u := fun u hu => by
    rw [hS₀] at hu
    simp only [Finset.mem_insert, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_or, not_not] at hu
    exact hu.2
  have ha : ∀ u, ∃ a : Fin n → ℂ, u ∉ S₀ → HeckeM (τ.loc u) a ∧ ∀ i j, ‖a i‖ < SymplecticTransfer.qv u * ‖a j‖ := fun u => by
    by_cases x : u ∈ S₀
    · exact ⟨0, fun y => (y x).elim⟩
    · obtain ⟨a, a1, -, a2⟩ := glob_ex hG hE hn τ uτ u (m1 u x).1
      exact ⟨a, fun _ => ⟨a1, a2⟩⟩
  choose α hα using ha
  have hS : ∀ u ∉ S₀, Unram k' u ∧ HeckeM (τ.loc u) (α u) ∧ ∀ i j, ‖α u i‖ < SymplecticTransfer.qv u * ‖α u j‖ :=
    fun u hu => ⟨(m1 u hu).2, hα u hu⟩
  have hsv : Splits k' v := (hsp v).1 sp
  obtain ⟨aF, aL, C₁, C0, sF, sL, nF, pτ, H⟩ := hyp288 k k' σ' 1 n wI rfl fr oσ hn hwI (hGX k) (hGX k') c τ v t l S₀ α c0 tc' hi hvS hS
  have hFib : ∀ τ' : Cusp k (Fin n), τ'.Unitary → (∀ᶠ w in cofinite, SatakePowersAgree C.le τ τ' w) → IsIsomorphicRep (τ.loc v) (τ'.loc v) := fun τ' u' e => by
    obtain ⟨j, hj⟩ := hFIB k k' 2 s σ η C hd n τ τ' hn uτ u' e
    exact loc_twist η j (fun x => hη v x hsv) hj
  have hUq : ∀ P P' : Cusp k' (Fin n), P.Unitary → P'.Unitary → (∀ᶠ w in cofinite, IsSatakeBaseChangeAt C.le τ P w) →
      (∀ᶠ w in cofinite, IsSatakeBaseChangeAt C.le τ P' w) → P = P' := fun P P' u u' e e' =>
    LocalDegreesAndTwists.cuspForm_isobaric_injective (h := hn) (h' := hn) (Multiset.singleton_inj.1 (hSM k' {cf P hn} {cf P' hn} (by simpa [AutomorphicTensorProduct.Unit] using u)
      (by simpa [AutomorphicTensorProduct.Unit] using u') ((e.and e').mono fun w x => by
        simp only [satI, Multiset.singleton_bind]; exact x.1.trans x.2.symm)))
  obtain ⟨P, t0, q0, R⟩ := core (σ := σ') (wI := wI) E hG hE hn ho c0 uτ hi hvS hsv hS (fun T N a b => lf6 T N a b)
    (fun T N b u k₁ => ⟨(b.ιT_ext u k₁).2.1, (b.ιT_ext u k₁).2.2.symm⟩) lf3 hFib hUq C0 sF sL nF pτ H
  have uP : P.Unitary := unit_of_triv c0.ne' t0
  refine ⟨P, uP, q0.mono fun w x => by simpa [satI] using x, fun u w e hs => ?_⟩
  obtain ⟨T, N, b, hX, sN, R'⟩ := R {u}
  have ie : IsExt e.toRingHom := hs
  have su : Splits k' u := ⟨w, e.toRingHom, ie, e.surjective⟩
  have hu : u ∈ T := (Finset.mem_union.1 (hX (Finset.mem_singleton_self u))).resolve_right fun x => sN u x su
  obtain ⟨k₁, hk, -⟩ := b.wT_all ⟨u, hu⟩ w e.toRingHom ie
  subst hk
  have ee : e.toRingHom = (b.ιT ⟨u, hu⟩ k₁).toRingHom := lf3 _ u _ _ ie (b.ιT_ext _ _).1
  have e2 : e = b.ιT ⟨u, hu⟩ k₁ := RingEquiv.ext fun x => DFunLike.congr_fun ee x
  rw [e2]
  exact R' u hu k₁
end UnitaryWhittaker.M
end
end
section
set_option autoImplicit false
namespace UnitaryWhittaker.M
theorem step : TStepG := QuadraticInductionStep.step
theorem tTri_holds : TTri := tri
theorem separation_of_traceCuspidalExpansion : QuadraticPlaceDictionary → UnitaryWhittaker.R.TraceCuspidalExpansion → QuadraticSeparationExpansion := quadraticSeparationExpansion_of_traceCuspidalExpansion
theorem endg_holds : QuadraticBaseChangeOfStep := quadraticBaseChangeOfStep_holds
end UnitaryWhittaker.M
end
