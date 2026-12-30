import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.ParameterOperations
import Gln.Functoriality.Statements.Statements.CompletedLFunctions.ModelDefs
import Gln.Functoriality.SmallRank.LFunctions.SatoTate.ParameterWeights
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.SatakeParameters
section
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace CompletedLFunctionTheory
namespace Du
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
variable [Fact CharCusp]
theorem one_loc (x : Pt) :
    (Hecke.one x.k).cusp.IsLoc x.v (twC (AutomorphicRepresentationsGL.triv _) ((1 : x.Kˣ →* ℂˣ).comp GeneralLinearGroup.det)) := by
  refine ⟨⟨fun y => by
    simp only [twC, AutomorphicRepresentationsGL.triv]
    convert isOpen_univ using 1
    ext h
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.comp_apply, MonoidHom.one_apply,
      Units.val_one, one_smul]
    rfl, (inferInstance : Nontrivial ℂ), fun V _ => ?_⟩,
    LinearMap.toSpanSingleton ℂ _ 1, fun e => ?_, fun y => ?_, fun g y => ?_⟩
  · exact (isSimpleModule_iff_finrank_eq_one.2 (Module.finrank_self ℂ)).eq_bot_or_eq_top V
  · have : (1 : ℂ) • (1 : ℂ) = 0 := congrFun (DFunLike.congr_fun e (1 : ℂ)) 1
    simp at this
  · exact Submodule.mem_span_singleton.2 ⟨y, rfl⟩
  · funext h; simp [twC, AutomorphicRepresentationsGL.triv, SymplecticTransfer.rt]
theorem one_par (S : SupercuspidalCorrespondenceExists) (x : Pt) : (Hecke.one x.k).cusp.par x = {((locOf x).one, 0)} :=
  (LocalCoefficients.Det.par_eq S (one_loc x)).trans ((LocalCoefficients.Det.rec_iso S (ρ' := AutomorphicRepresentationsGL.triv _) (one_loc x).1
    ⟨LinearEquiv.refl ℂ ℂ, fun g y => one_smul ℂ y⟩).trans (Lc.rec_triv LocalCoefficients.wlf (LocalCoefficients.Det.locP S) (by simp)))
end Du
end CompletedLFunctionTheory
end
end
section
open NumberField IsDedekindDomain Complex Filter
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CompletedLFunctionTheory
namespace Du
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open CharactersWithLocalConditions (Fld)
open WeilDeligneTheory (ptV)
open SymmetricPowerDeduction.Loc (tenP dualP)
open AdmissibleField.In (tenC)
open AutomorphicRepComparison (famC)
variable {k : Fld} [NumberField k]
theorem fam_ext {φ ψ : TotallyRealAndCMFunctoriality.Fam k} (a : φ.fin = ψ.fin) (b : φ.re = ψ.re) (c : φ.co = ψ.co) : φ = ψ := by
  cases φ; cases ψ; simp_all
theorem neg_tenC_eq_tenC_neg (a b : Multiset (ℤ × ℂ)) :
    (tenC a b).map (fun p => (-p.1, -p.2)) = tenC (a.map fun p => (-p.1, -p.2)) (b.map fun p => (-p.1, -p.2)) := by
  simp only [tenC, Multiset.map_bind, Multiset.bind_map, Multiset.map_map, Function.comp]
  refine Multiset.bind_congr fun x _ => Multiset.map_congr rfl fun y _ => ?_
  simp [add_comm]
theorem tenC_zero (a : Multiset (ℤ × ℂ)) : tenC a {(0, 0)} = a := by
  simp only [tenC, Multiset.map_singleton, Multiset.bind_singleton, Multiset.map_singleton]
  simp [Prod.mk_zero_zero]
theorem dual_tensor₂ (φ ψ : TotallyRealAndCMFunctoriality.Fam k) : dualF (tenF φ ψ) = tenF (dualF φ) (dualF ψ) := by
  refine fam_ext (funext fun v => ?_) (funext fun w => ?_) (funext fun w => ?_)
  · exact (LocalCoefficients.wlf.laws (ptV k v)).dual_tensorParameter _ _
  · exact WeilDeligneTheory.laws_real.dual_tensorParameter _ _
  · exact neg_tenC_eq_tenC_neg _ _
theorem dual_dual (φ : TotallyRealAndCMFunctoriality.Fam k) : dualF (dualF φ) = φ := by
  refine fam_ext (funext fun v => ?_) (funext fun w => ?_) (funext fun w => ?_)
  · exact (LocalCoefficients.wlf.laws (ptV k v)).dualParameter_dualParameter _
  · exact WeilDeligneTheory.laws_real.dualParameter_dualParameter _
  · simp [dualF, Multiset.map_map, Function.comp]
theorem fam_dual (S : SupercuspidalCorrespondenceExists) {n} (π : Cusp k (Fin n)) : famC π.dual = dualF (famC π) := by
  refine fam_ext (funext fun v => ?_) (funext fun w => ?_) (funext fun w => ?_)
  · exact (LocalCoefficients.Det.parOps S n (ptV k v) π).1
  · exact ((LocalCoefficients.locInf k n π).1 w).2.1
  · exact ((LocalCoefficients.locInf k n π).2 w).2.1
theorem du_dual {n m} (π : Cusp k (Fin n)) (π' : Cusp k (Fin m)) (t : ℝ) :
    RankinSelbergTheory.Du π π' t ↔ RankinSelbergTheory.Du π.dual π'.dual (-t) := by
  have e : (((-t : ℝ) : ℂ) * I) = -(t * I) := by push_cast; ring
  constructor
  · rintro ⟨rfl, h⟩
    refine ⟨rfl, ?_⟩
    rw [e, ← twAbs_dual, h]
  · rintro ⟨rfl, h⟩
    refine ⟨rfl, ?_⟩
    rw [e, ← twAbs_dual] at h
    have := congrArg Cusp.dual h
    simpa [Cusp.dual_dual] using this
theorem tw_inj {n} (hn : 0 < n) (π : Cusp k (Fin n)) {t t' : ℝ} (h : π.twAbs (t * I) = π.twAbs (t' * I)) : t = t' := by
  obtain ⟨s, hs⟩ := (π.twAbs (t * I)).2.1
  have h2 := (π.twAbs (t * I)).cen_twAbs ((t' - t : ℝ) * I) hs
  rw [twAbs_add, show (t * I + ((t' - t : ℝ) : ℂ) * I) = t' * I by push_cast; ring, ← h] at h2
  have := (π.twAbs (t * I)).cen_unique hs h2
  have d := (dK_pos (K := k)).ne'
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hd : t' - t = 0 := by
    simpa [d, hn.ne', sub_eq_zero] using this
  linarith
theorem dual_twist_parameter_unique {n m} (hn : 0 < n) (π : Cusp k (Fin n)) (π' : Cusp k (Fin m)) {t t' : ℝ}
    (h : RankinSelbergTheory.Du π π' t) (h' : RankinSelbergTheory.Du π π' t') : t = t' := by
  obtain ⟨rfl, h⟩ := h
  obtain ⟨_, h'⟩ := h'
  exact tw_inj hn π' (h.trans h'.symm)
section one
variable [Fact CharCusp]
theorem one_parC (w) : (Hecke.one k).cusp.parC w = {(0, 0)} :=
  Hecke.complexParam_cusp_eq LocalCoefficients.locInf _ w 0 0 fun z => by simp [Hecke.co, Hecke.one, chC]
theorem ten_one (S : SupercuspidalCorrespondenceExists) (φ : TotallyRealAndCMFunctoriality.Fam k) : tenF φ (famC (Hecke.one k).cusp) = φ := by
  refine fam_ext (funext fun v => ?_) (funext fun w => ?_) (funext fun w => ?_)
  · exact (congrArg (tenP (φ.fin v)) (one_par S (ptV k v))).trans ((LocalCoefficients.wlf.laws (ptV k v)).tensorParameter_one _)
  · show tenP (l := WeilDeligneTheory.locR) (φ.re w) ((Hecke.one k).cusp.parR w) = _
    rw [ArtinSatoTate.Wt.one_parR']
    exact WeilDeligneTheory.laws_real.tensorParameter_one _
  · show tenC (φ.co w) ((Hecke.one k).cusp.parC w) = _
    rw [one_parC, tenC_zero]
theorem one_satR (v) : ((Hecke.one k).cusp.loc v).Sph ∧ RamanujanSelberg.satR (Hecke.one k).cusp v = {1} := by
  have h := AutomorphicTensorProduct.one_sat (k := k) BaseChangeAndInduction.Main.glob v
  refine ⟨h.1, ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, hs, -, -, -⟩ := BaseChangeAndInduction.Main.glob k 1 (Hecke.one k).cusp v one_pos
  obtain ⟨α, hα, -⟩ := (hs h.1).1
  have ex : ∃ t, ∃ α, HeckeM ((Hecke.one k).cusp.loc v) α ∧ t = ms α := ⟨_, _, hα, rfl⟩
  obtain ⟨β, hβ, e⟩ := Classical.epsilon_spec ex
  exact e.trans ((AutomorphicTensorProduct.sat_of_hecke hβ).symm.trans h.2)
end one
end Du
end CompletedLFunctionTheory
end
end
section
open NumberField IsDedekindDomain Complex Filter
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CompletedLFunctionTheory
open CompletedLFunctionResults (pol)
open AutomorphicRepComparison (famC)
namespace Du
theorem diffPol (p : Multiset ℂ) : Differentiable ℂ (pol p) := by
  induction p using Multiset.induction_on with
  | empty =>
    have : pol 0 = fun _ => 1 := by funext s; simp [pol]
    rw [this]; exact differentiable_const _
  | cons a p ih =>
    have : pol (a ::ₘ p) = fun s => (s - a) * pol p s := by funext s; simp [pol]
    rw [this]; exact (differentiable_id.sub_const a).mul ih
end Du
theorem duD : DuD := fun S k _ => by
  have : Fact AutomorphicRepresentationsGL.CharCusp := ⟨LocalCoefficients.gl1.1⟩
  refine ⟨fun φ ψ => ⟨Du.dual_tensor₂ φ ψ, Du.dual_dual φ⟩, fun n π => ⟨Du.fam_dual S π, fun u => u.dual⟩,
    fun n m π π' t hn => ⟨Du.du_dual π π' t, fun h t' h' => Du.dual_twist_parameter_unique hn π π' h h'⟩,
    (AutomorphicRepresentationsGL.Hecke.one k).cusp, AutomorphicTensorProduct.one_unit, Du.ten_one S, Du.one_satR⟩
theorem pairI : RankinSelbergPairReduction := fun S GA GX F0 E D Sh Ic k _ n m π π' hn hm u u' => by
  obtain ⟨D1, D2, D3, -⟩ := D S k
  have ed : dualF (tenF (famC π) (famC π')) = tenF (famC π.dual) (famC π'.dual) := by
    rw [(D1 _ _).1, (D2 _ π).1, (D2 _ π').1]
  have ud := (D2 _ π).2 u
  have ud' := (D2 _ π').2 u'
  have hE := E S k n m π π' hn hm u u'
  have hE' := E S k n m π.dual π'.dual hn hm ud ud'
  obtain ⟨e1, hF⟩ := F0 S GA GX k n m π π' hn hm u u'
  obtain ⟨a, B, ha, hB, hS⟩ := Sh k _ e1
  have he : ∀ c, (∀ᶠ v in cofinite, eF c (tenF (famC π) (famC π')) v = 1) ∧
      ∀ s, eG c (tenF (famC π) (famC π')) s = a * (B : ℂ) ^ s := fun c =>
    ⟨(Ic k n m π π' hn hm u u' e1 c).1, fun s => by rw [(Ic k n m π π' hn hm u u' e1 c).2, hS]⟩
  refine ⟨fun nd => ?_, fun t dt => ?_⟩
  · obtain ⟨f, hf⟩ := hE.1 nd
    obtain ⟨f', hf'⟩ := hE'.1 fun t h => nd (-t) (((D3 n m π π' (-t) hn).1).2 (by simpa using h))
    rw [← ed] at hf'
    refine ⟨f, f', a, B, hf, by simpa using hf', ha, hB, he, fun s => ?_⟩
    have key := hF 1 _ _ f f' (Du.diffPol _) (Du.diffPol _) hf.1 hf'.1 hf.2.2.1 hf'.2.2.1 s
    rw [hS] at key
    simpa [pol] using key
  · obtain ⟨f, hf⟩ := hE.2 t dt
    obtain ⟨f', hf'⟩ := hE'.2 (-t) (((D3 n m π π' t hn).1).1 dt)
    rw [← ed] at hf'
    refine ⟨f, f', a, B, hf, by simpa using hf', ha, hB, he, fun s => ?_⟩
    have key := hF 1 _ _ f f' (Du.diffPol _) (Du.diffPol _) hf.1 hf'.1 hf.2.2.1 hf'.2.2.1 s
    rw [hS] at key
    have c : ∀ x : ℝ, (({x} : Multiset ℝ) >>= fun a => pure (a : ℂ)) = ({(x : ℂ)} : Multiset ℂ) := fun x => by
      simp [Multiset.bind_def, Multiset.pure_def]
    simp only [pol, c, Multiset.map_singleton, Multiset.prod_singleton] at key ⊢
    push_cast at key ⊢
    linear_combination -key
end CompletedLFunctionTheory
end
end
