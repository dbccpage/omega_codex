import Gln.Functoriality.SmallRank.TraceFormula.JacquetLanglands.ApproximateIdentities
import Gln.Functoriality.SmallRank.TraceFormula.SpectralComparison.Statement
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.Basic
open scoped NumberField Topology Classical
open MeasureTheory Filter Matrix NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL Cusp IsIsomorphicRep)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.ApproxIdentitySeparation
open LocalHarmonicAnalysis SymplecticTransfer TensorTestFunction SpectralComparison
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] {σ : L ≃ₐ[F] L} {m n : ℕ}
  {T N : Finset (Pl F)} (b : BaseChangeDecomposition σ m n T N)
theorem baseSplitting_embedding (g) : b.eF (j0 b g) = ((g, 1), 1) := b.eF.apply_symm_apply _
theorem extensionSplitting_embedding (k g) : b.eL (splitFactorInclusion b k g) = ((Pi.mulSingle k g, 1), 1) := b.eL.apply_symm_apply _
theorem j0_cont : Continuous (j0 b) :=
  b.eF.symm.continuous.comp ((continuous_id.prodMk continuous_const).prodMk continuous_const)
theorem continuous_extensionEmbedding (k) : Continuous (splitFactorInclusion b k) := b.eL.symm.continuous.comp
  (((continuous_mulSingle (A := fun _ : Fin (m + 1) => G0 n T) k).prodMk continuous_const).prodMk continuous_const)
theorem S_one {K : Type} [Field K] [NumberField K] {S : Finset (Pl K)} {x : FiniteAdelicGLAwayFrom₂ n S} (h : ∀ w ∉ S, cp w x.1 = 1) : x = 1 :=
  Subtype.ext ((soft K n).ext _ _ fun w => by
    by_cases hw : w ∈ S
    · rw [Glob.component_awayFrom_eq_one _ hw, Glob.component_awayFrom_eq_one _ hw]
    · rw [h w hw]; exact (map_one _).symm)
theorem j0_inf (a : ArchimedeanGL₄ F n) : j0 b (a, 1) = (a, 1) := b.eF.injective (by
  rw [baseSplitting_embedding]
  exact Prod.ext (Prod.ext (Prod.ext (b.F_inf (a, 1)).symm (funext fun u => ((b.F_T _ u).trans (map_one _)).symm))
    (funext fun u => ((b.F_N _ u).trans (map_one _)).symm)) (S_one fun w hw => (b.F_S _ w hw).trans (map_one _)).symm)
theorem j0_loc (d : Disjoint T N) (u : T) (g) : j0 b (1, Pi.mulSingle u g) = finitePlaceEmbeddingGL u.1 g := b.eF.injective (by
  rw [baseSplitting_embedding]
  refine Prod.ext (Prod.ext (Prod.ext ((b.F_inf _).trans (by simp [AutomorphicRepresentationsGL.Loc.finiteEmbedding_fst])).symm (funext fun w => ?_))
    (funext fun w => ((b.F_N _ w).trans (Glob.cp_jF_of_ne (fun e : w.1 = u.1 =>
      Finset.disjoint_left.1 d u.2 (e ▸ w.2)) g)).symm)) (S_one fun w hw => (b.F_S _ w hw).trans
      (Glob.cp_jF_of_ne (fun e : w = u.1 => hw (e ▸ Finset.mem_union_left _ u.2)) g)).symm
  rw [b.F_T]
  by_cases h : w = u
  · subst h; rw [Glob.cp_jF_self₂]; exact Pi.mulSingle_eq_same _ _
  · rw [Glob.cp_jF_of_ne (fun e => h (Subtype.ext e))]; exact Pi.mulSingle_eq_of_ne h _)
theorem map_inj {A B : Type} [Field A] [Field B] (f : A →+* B) :
    Function.Injective (GeneralLinearGroup.map (n := Fin n) f) := fun _ _ h =>
  Units.ext (Matrix.ext fun i j => f.injective (congrArg (fun g : GL (Fin n) B => g.val i j) h))
theorem extensionEmbedding_mulSingle [IsTotallyComplex F] (inj : Function.Injective (placesAboveIndexed b)) (rg : ∀ x, x ∈ Set.range (placesAboveIndexed b) ↔ x ∈ b.SL)
    (k) (u : T) (g) : splitFactorInclusion b k (1, Pi.mulSingle u g) = finitePlaceEmbeddingGL (b.wT u k) (GeneralLinearGroup.map (b.ιT u k).toRingHom g) :=
  b.eL.injective (by
  rw [extensionSplitting_embedding]
  have : IsEmpty (AutomorphicRepresentationsGL.RP F) := ⟨fun w => (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1)) w.2⟩
  refine Prod.ext (Prod.ext (funext fun k' => Prod.ext (Prod.ext (Subsingleton.elim _ _) (funext fun p => ?_))
    (funext fun w => ?_)) (funext fun w => ((b.L_N _ w).trans (Glob.cp_jF_of_ne (fun e => ?_) _)).symm))
    (S_one fun w hw => (b.L_S _ w hw).trans (Glob.cp_jF_of_ne (fun e => hw ((rg _).1 ⟨.inl (k, u), e.symm⟩)) _)).symm
  · refine map_inj (b.κ (p, k')) (.trans ?_ (b.L_inf _ (p, k')))
    have : (Pi.mulSingle (M := fun _ => G0 n T) k (1, Pi.mulSingle u g) k').1 = 1 := by
      by_cases h : k' = k
      · subst h; rw [Pi.mulSingle_eq_same]
      · rw [Pi.mulSingle_eq_of_ne h]; rfl
    simp [this, AutomorphicRepresentationsGL.Loc.finiteEmbedding_fst]
  · refine map_inj (b.ιT w k').toRingHom (.trans ?_ (b.L_T _ w k'))
    by_cases h : (k', w) = (k, u)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      simp only at *
      rw [Glob.cp_jF_self₂, Pi.mulSingle_eq_same]
      exact congrArg _ (Pi.mulSingle_eq_same _ _)
    · rw [Glob.cp_jF_of_ne fun e : b.wT w k' = b.wT u k => h (Sum.inl.inj (inj (a₁ := .inl (k', w)) (a₂ := .inl (k, u)) e))]
      show GeneralLinearGroup.map _ ((Pi.mulSingle (M := fun _ => G0 n T) k (1, Pi.mulSingle u g) k').2 w) = 1
      by_cases h1 : k' = k
      · subst h1
        rw [Pi.mulSingle_eq_same]
        show GeneralLinearGroup.map _ (Pi.mulSingle (M := fun u : T => GLv (Fin n) u.1) u g w) = 1
        rw [Pi.mulSingle_eq_of_ne fun e => h (by rw [e]), map_one]
      · rw [Pi.mulSingle_eq_of_ne h1]; exact map_one _
  · cases inj (a₁ := .inr w) (a₂ := .inl (k, u)) e)
theorem galoisConj_extensionEmbedding_succ (k g) : AutomorphicRepresentationsGL.cjE σ.toRingEquiv (splitFactorInclusion b (k + 1) g) = splitFactorInclusion b k g := b.eL.injective (by
  rw [b.cj, extensionSplitting_embedding, extensionSplitting_embedding]
  refine Prod.ext (Prod.ext (funext fun i => ?_) (funext fun u => map_one _)) (map_one _)
  by_cases h : i = k
  · subst h; exact (Pi.mulSingle_eq_same _ _).trans (Pi.mulSingle_eq_same (M := fun _ => G0 n T) _ _).symm
  · exact (Pi.mulSingle_eq_of_ne (fun e => h (add_right_cancel e)) _).trans
      (Pi.mulSingle_eq_of_ne (M := fun _ => G0 n T) h _).symm)
def ev (v : T) : G0 n T →* GLv (Fin n) v.1 := (Pi.evalMonoidHom _ v).comp (MonoidHom.snd _ _)
def rt (v : T) : G0 n T →* (ev (n := n) v).ker where
  toFun g := ⟨(g.1, Function.update g.2 v 1), Function.update_self ..⟩
  map_one' := Subtype.ext (Prod.ext rfl (Function.update_eq_self _ _))
  map_mul' a b := Subtype.ext (Prod.ext rfl (by
    show _ = Function.update a.2 v 1 * Function.update b.2 v 1
    rw [← Function.update_mul, one_mul]; rfl))
theorem componentRetraction_val (v : T) (g : (ev (n := n) v).ker) : rt v g.1 = g :=
  Subtype.ext (Prod.ext rfl (Function.update_eq_self_iff.2 g.2.symm))
theorem commute_of_componentRetraction_eq_one (v : T) {a : G0 n T} (h : rt v a = 1) (g : (ev (n := n) v).ker) : Commute a g.1 := by
  have h1 : a.1 = 1 := congrArg (·.1.1) h
  refine Prod.ext (by simp [h1]) (funext fun u => ?_)
  by_cases e : u = v
  · subst e; simp [show g.1.2 u = 1 from g.2]
  · have : a.2 u = 1 := (Function.update_of_ne e _ _).symm.trans (congrFun (congrArg (·.1.2) h) u)
    simp [this]
theorem continuous_componentRetraction (v : T) : Continuous (rt (n := n) v) :=
  (continuous_fst.prodMk (continuous_snd.update v continuous_const)).subtype_mk _
def pF (v : T) : GA F (Fin n) →* (ev (n := n) v).ker :=
  (rt v).comp ((MonoidHom.fst _ _).comp ((MonoidHom.fst _ _).comp b.eF.toMulEquiv.toMonoidHom))
def pL (v : T) (k : Fin (m + 1)) : GA L (Fin n) →* (ev (n := n) v).ker := (rt v).comp ((Pi.evalMonoidHom _ k).comp
  ((MonoidHom.fst _ _).comp ((MonoidHom.fst _ _).comp b.eL.toMulEquiv.toMonoidHom)))
abbrev iF (v : T) : (ev (n := n) v).ker →* GA F (Fin n) := (j0 b).comp (Subgroup.subtype _)
abbrev iL (v : T) (k : Fin (m + 1)) : (ev (n := n) v).ker →* GA L (Fin n) := (splitFactorInclusion b k).comp (Subgroup.subtype _)
theorem baseProj_baseInclusion (v : T) (g) : pF b v (iF b v g) = g := (congrArg (fun x => rt v x.1.1) (baseSplitting_embedding b g.1)).trans (componentRetraction_val v g)
theorem commute_baseInclusion_of_baseProj_eq_one (v : T) (k : GA F (Fin n)) (g) (h : pF b v k = 1) : Commute k (iF b v g) := b.eF.injective (by
  rw [map_mul, map_mul, show b.eF (iF b v g) = _ from baseSplitting_embedding b g.1]
  exact Prod.ext (Prod.ext (commute_of_componentRetraction_eq_one v h g).eq (by simp)) (by simp))
theorem generates_baseInclusion_ker_baseProj (v : T) : Gen2 (iF b v) (pF b v).ker.subtype :=
  gen_ker _ _ ((j0_cont b).comp continuous_subtype_val) (baseProj_baseInclusion b v) (commute_baseInclusion_of_baseProj_eq_one b v)
theorem generates_extensionInclusion_ker_proj (v : T) (k) : Gen2 (iL b v k) (pL b v k).ker.subtype :=
  gen_ker _ _ ((continuous_extensionEmbedding b k).comp continuous_subtype_val) (fun g => (congrArg (fun x => rt v (x.1.1 k)) (extensionSplitting_embedding b k g.1)).trans
    ((congrArg (rt v) (Pi.mulSingle_eq_same (M := fun _ => G0 n T) k _)).trans (componentRetraction_val v g))) fun x g h => b.eL.injective (by
    rw [map_mul, map_mul, show b.eL (iL b v k g) = _ from extensionSplitting_embedding b k g.1]
    refine Prod.ext (Prod.ext (funext fun i => ?_) (by simp)) (by simp)
    by_cases e : i = k
    · subst e
      have : Commute ((b.eL x).1.1 i) g.1 := commute_of_componentRetraction_eq_one v h g
      simpa using this.eq
    · simp [Pi.mulSingle_eq_of_ne e])
theorem flF (v : T) : Fl (iF b v) (pF b v).ker.subtype := by
  have pc : Continuous (pF b v) := (continuous_componentRetraction v).comp b.eF.continuous.fst.fst
  have kc : IsClosed ((pF b v).ker : Set (GA F (Fin n))) := isClosed_singleton.preimage pc
  refine ⟨generates_baseInclusion_ker_baseProj b v, fun U hU => ?_, fun J o => ?_⟩
  · rw [nhds_induced] at hU
    obtain ⟨V, hV, hVU⟩ := hU
    obtain ⟨V₁, h₁, V₂, h₂, s⟩ := mem_nhds_prod_iff.1 hV
    obtain ⟨J, o, k, sJ⟩ := (soft F n).tdF V₂ h₂
    have k1 : ∀ x : (pF b v).ker, x.1.1 = 1 := fun x => (b.F_inf x.1).symm.trans (congrArg (·.1.1) x.2)
    refine ⟨J.comap ((MonoidHom.snd _ _).comp (Subgroup.subtype _)), o.preimage continuous_subtype_val.snd, ?_,
      fun x hx => hVU (s ⟨by rw [k1 x]; exact mem_of_mem_nhds h₁, sJ hx⟩)⟩
    refine (congrArg IsCompact (Set.ext fun x => ?_)).mp
      (kc.isClosedEmbedding_subtypeVal.isCompact_preimage ((isCompact_singleton (x := (1 : ArchimedeanGL₄ F n))).prod k))
    exact ⟨fun h => (Set.mem_prod.1 h).2, fun h => Set.mem_prod.2 ⟨k1 x, h⟩⟩
  · have m : ∀ h, (iF b v (pF b v h))⁻¹ * h ∈ (pF b v).ker := fun h => by
      rw [MonoidHom.mem_ker, map_mul, map_inv, baseProj_baseInclusion, inv_mul_cancel]
    have c : Continuous fun h => (⟨_, m h⟩ : (pF b v).ker) :=
      ((((generates_baseInclusion_ker_baseProj b v).c1.comp pc).inv).mul continuous_id).subtype_mk _
    refine mem_of_superset ((o.preimage c).mem_nhds ?_) fun h hh => ⟨pF b v h, _, hh, (mul_inv_cancel_left _ _).symm⟩
    convert J.one_mem using 1
    exact Iff.of_eq (congrArg (· ∈ J) (Subtype.ext (by simp)))
end SimpleTraceFormula.ApproxIdentitySeparation
