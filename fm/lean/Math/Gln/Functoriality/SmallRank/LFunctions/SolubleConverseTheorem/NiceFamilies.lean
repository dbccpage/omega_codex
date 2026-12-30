import Gln.Functoriality.SmallRank.LFunctions.SolubleConverseTheorem.Statement
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.ConverseTheorem
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.Basic
import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.Telescoping
import Gln.Functoriality.SmallRank.LFunctions.UnitaryNonvanishing.LogEulerProduct
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.EulerProduct
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.ParameterOperations
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.EulerProduct
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.Niceness
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.DensityTheorem
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.CentralCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.MixedSignaturePlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.MeromorphicStrip
section
open NumberField Filter Complex
open scoped Classical Pointwise Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.Cv.CvG
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SymmetricPowerDeduction.Loc
section
variable {K : Fld} [NumberField K]
theorem isEntireWithFunctionalEquation_congr {ψ : LocalParameterFamily K} {c g g'} (h : IsEntireWithFunctionalEquation₂ ψ c g) (e : MeromorphicEq g g') : IsEntireWithFunctionalEquation₂ ψ c g' := by
  obtain ⟨E, Ed, a, b, a', b', p, q, f⟩ := h
  exact ⟨E, Ed, a, b, a', b', p, q, f.trans (((MeromorphicEq.rfl.mul e).mul MeromorphicEq.rfl).mul MeromorphicEq.rfl)⟩
theorem isEntireWithFunctionalEquation_zero : IsEntireWithFunctionalEquation₂ (0 : LocalParameterFamily K) 1 fun _ => 1 := by
  refine ⟨fun _ => 1, fun _ => 1, differentiable_const _, AutomorphicTensorProduct.TensorLocalData.poly_one, differentiable_const _, AutomorphicTensorProduct.TensorLocalData.poly_one, fun s _ => ?_,
    Eventually.of_forall fun v s => by simp [epsPsi], MeromorphicEq.of_eq fun s => by simp [epsPsi]⟩
  simpa [ParameterLFactorInv, dualP] using hasProd_one
theorem fin_sup {ι : Type} {f : ι → ℂ} (h : ∀ᶠ v in cofinite, f v = 1) : (Function.mulSupport f).Finite :=
  Filter.eventually_cofinite.1 h
theorem isEntireWithFunctionalEquation_add {ψ ψ' : LocalParameterFamily K} {g g'} (h : IsEntireWithFunctionalEquation₂ ψ 1 g) (h' : IsEntireWithFunctionalEquation₂ ψ' 1 g') : IsEntireWithFunctionalEquation₂ (ψ + ψ') 1 fun s => g s * g' s := by
  obtain ⟨E, Ed, a, b, a', b', p, q, f⟩ := h
  obtain ⟨E1, Ed1, a1, b1, a1', b1', p1, q1, f1⟩ := h'
  have ea : ∀ v s, epsPsi _ (ψv v) ((ψ + ψ') v) s = epsPsi _ (ψv v) (ψ v) s * epsPsi _ (ψv v) (ψ' v) s := fun v s => by
    simp [epsPsi]
  refine ⟨fun s => E s * E1 s, fun s => Ed s * Ed1 s, a.mul a1, AutomorphicTensorProduct.TensorLocalData.poly_mul b b1, a'.mul a1', AutomorphicTensorProduct.TensorLocalData.poly_mul b' b1',
    fun s hs => ⟨?_, ?_⟩, (q.and q1).mono fun v h s => by rw [ea, h.1, h.2, one_mul], (f.mul f1).trans (MeromorphicEq.of_eq fun s => ?_)⟩
  · convert (p s hs).1.mul (p1 s hs).1 using 2 with v
    simp [ParameterLFactorInv, mul_comm]
  · convert (p s hs).2.mul (p1 s hs).2 using 2 with v
    simp [ParameterLFactorInv, dualP, mul_comm]
  · simp only [ea]
    rw [finprod_mul_distrib (fin_sup (q.mono fun v h => h s)) (fin_sup (q1.mono fun v h => h s))]
    ring
end
theorem prod_bd {α : Type} (M : Multiset α) (f : α → ℂ) {r : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1) (h : ∀ a ∈ M, ‖f a - 1‖ ≤ r) :
    ‖(M.map f).prod - 1‖ ≤ (3 ^ M.card - 1) * r := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    have i := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
    have j := h a (Multiset.mem_cons_self _ _)
    have o : (1 : ℝ) ≤ 3 ^ M.card := one_le_pow₀ (by norm_num)
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ]
    generalize (M.map f).prod = y at i
    generalize (3 : ℝ) ^ M.card = t at i o
    have e : f a * y - 1 = (f a - 1) * (y - 1) + (f a - 1) + (y - 1) := by ring
    have m : ‖f a - 1‖ * ‖y - 1‖ ≤ 1 * ((t - 1) * r) := mul_le_mul (j.trans r1) i (norm_nonneg _) zero_le_one
    rw [e]
    refine norm_add₃_le.trans ?_
    rw [norm_mul]
    nlinarith
theorem inv_bd {x : ℂ} {r : ℝ} (h : ‖x‖ ≤ r) (r1 : r ≤ 1 / 2) : ‖(1 - x)⁻¹ - 1‖ ≤ 2 * r := by
  have a : 1 / 2 ≤ ‖1 - x‖ := by
    have := norm_sub_norm_le (1 : ℂ) x
    rw [norm_one] at this; linarith
  have n : 1 - x ≠ 0 := fun e => by rw [e, norm_zero] at a; linarith
  rw [show (1 - x)⁻¹ - 1 = x / (1 - x) by field_simp; ring, norm_div, div_le_iff₀ (by linarith)]
  nlinarith [norm_nonneg x]
theorem q_bd {q : ℝ} (h : 2 ≤ q) : q ^ (-(3 / 2 : ℝ)) ≤ 1 / 2 := by
  calc q ^ (-(3 / 2 : ℝ)) ≤ q ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    _ ≤ 1 / 2 := by rw [Real.rpow_neg_one, one_div]; exact inv_anti₀ two_pos h
theorem norm_lFactor_sub_one_le (x : Pt) (a : IrrF x × ℝ) (h : |a.2| < 1 / 2) {s : ℂ} (hs : 2 ≤ s.re) :
    ‖((locOf x).Linv a.1 (s + a.2))⁻¹ - 1‖ ≤ 2 * (x.q : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have q2 : (2 : ℝ) ≤ x.q := by exact_mod_cast (LocalCoefficients.wlf.weil.phi x).2.2.1
  show ‖(if IsUnramifiedIrreducible a.1.1 then 1 - a.1.1.1 (Phi x.k x.P) * (x.q : ℂ) ^ (-(s + a.2 + (a.1.2 : ℂ) / 2)) else 1)⁻¹ - 1‖ ≤ _
  split_ifs with u
  · refine inv_bd ?_ (q_bd q2)
    have e : ‖a.1.1.1 (Phi x.k x.P)‖ = 1 := ((LocalCoefficients.wlf.laws x).unr_dim (a.1.1, 0) ⟨rfl, u⟩).2
    rw [norm_mul, e, one_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
    have := (abs_lt.1 h).1
    have : (0 : ℝ) ≤ a.1.2 := Nat.cast_nonneg _
    simp; linarith
  · simp; positivity
section
variable {K : Fld} [NumberField K]
theorem mult {ψ : LocalParameterFamily K} {n : ℕ} (h : ∀ v, LocalLanglandsCorrespondence.SmP (ψ v)) (hc : ∀ v, (ψ v).card ≤ n) {s : ℂ} (hs : 2 ≤ s.re) :
    Multipliable fun v => (ParameterLFactorInv (l := locOf _) (ψ v) s)⁻¹ := by
  have S : Summable fun v => ‖(ParameterLFactorInv (l := locOf _) (ψ v) s)⁻¹ - 1‖ := by
    refine ((UnitaryConverseTheorem.EulerProductLogSums.sum_q (K := K) (s := 3 / 2) (by norm_num)).mul_left (3 ^ n * 2)).of_nonneg_of_le (fun _ => norm_nonneg _) fun v => ?_
    have eq : ((ptV K v).q : ℝ) = SymplecticTransfer.qv v := congrArg Nat.cast (LocalCoefficients.wlf.weil.phi (ptV K v)).2.2.2
    have q2 : (2 : ℝ) ≤ (ptV K v).q := by exact_mod_cast (LocalCoefficients.wlf.weil.phi _).2.2.1
    have b := q_bd q2
    have p0 : 0 ≤ ((ptV K v).q : ℝ) ^ (-(3 / 2 : ℝ)) := by positivity
    rw [ParameterLFactorInv, ← Multiset.prod_map_inv, ← eq]
    refine (prod_bd _ _ (by positivity) (by linarith) fun a ha => norm_lFactor_sub_one_le _ a (h v a ha) hs).trans ?_
    have : (3 : ℝ) ^ (ψ v).card ≤ 3 ^ n := pow_le_pow_right₀ (by norm_num) (hc v)
    nlinarith
  simpa using multipliable_one_add_of_summable S
theorem smallParameter_dual {x : Pt} {φ : Par x} (h : LocalLanglandsCorrespondence.SmP φ) : LocalLanglandsCorrespondence.SmP (dualP (l := locOf x) φ) := fun a ha => by
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha
  simpa using h b hb
theorem card_le {x : Pt} (φ : Par x) : φ.card ≤ parameterDim (l := locOf x) φ := by
  have := Multiset.card_nsmul_le_sum (s := φ.map fun a => (locOf x).dim a.1) (a := 1) fun b hb => by
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hb
    exact ((LocalCoefficients.wlf.laws x).len_pos _).trans ((LocalCoefficients.wlf.laws x).len_le _)
  simpa [parameterDim] using this
theorem dim_dual {x : Pt} (φ : Par x) : parameterDim (l := locOf x) (dualP φ) = parameterDim (l := locOf x) φ := by
  simp [parameterDim, dualP, (LocalCoefficients.wlf.laws x).dim_dual]
theorem hp_fin {ι : Type} {f : ι → ℂ} (h : ∀ᶠ v in cofinite, f v = 1) : HasProd f (∏ᶠ v, f v) := by
  rw [finprod_eq_prod _ (fin_sup h)]
  exact hasProd_prod_of_ne_finset_one fun b hb => by simpa using hb
variable {F : Fld} [NumberField F]
theorem desc (hI : LocalFactorInductivity) (h : F ≤ K) (n : ℕ) : ∃ c : ℂ, c ≠ 0 ∧ ∀ (ψ : LocalParameterFamily K) (g : ℂ → ℂ), (∀ v, LocalLanglandsCorrespondence.SmP (ψ v)) →
    (∀ v, parameterDim (l := locOf _) (ψ v) = n) → (∀ᶠ v in cofinite, ∀ s, epsPsi _ (ψv v) (ψ v) s = 1) → IsEntireWithFunctionalEquation₂ (indFin h ψ) 1 g → IsEntireWithFunctionalEquation₂ ψ c g := by
  obtain ⟨lam, l0, l1, H⟩ := hI F K h
  refine ⟨∏ᶠ v, lam v ^ n, finprod_induction (· ≠ 0) one_ne_zero (fun _ _ => mul_ne_zero) fun v => pow_ne_zero _ (l0 v),
    fun ψ g sm dn e1 ⟨E, Ed, a, b, a', b', p, q, f⟩ => ?_⟩
  have key : ∀ (φ : LocalParameterFamily K) s x, (∀ v, LocalLanglandsCorrespondence.SmP (φ v)) → (∀ v, parameterDim (l := locOf _) (φ v) = n) → 2 ≤ s.re →
      HasProd (fun v => (ParameterLFactorInv (l := locOf _) (indFin h φ v) s)⁻¹) x → HasProd (fun v => (ParameterLFactorInv (l := locOf _) (φ v) s)⁻¹) x :=
    fun φ s x sm dn hs hx => by
      have m := (mult sm (fun v => (card_le _).trans (dn v).le) hs).hasProd
      have g := BaseChangeAndInduction.Ai.hasProd_group (und h) (ov h) (fun w v => BaseChangeAndInduction.mem_placesOver₆) m
      have e := g.unique (a₂ := x) (by
        convert hx using 2 with v
        rw [((H φ n v dn).2 s).1, Finset.prod_inv_distrib])
      rwa [e] at m
  refine ⟨E, Ed, a, b, a', b', fun s hs => ⟨key _ s _ sm dn hs (p s hs).1, key (fun w => dualP (l := locOf _) (ψ w)) s _
    (fun v => smallParameter_dual (sm v)) (fun v => (dim_dual _).trans (dn v)) hs ?_⟩, e1, f.trans (MeromorphicEq.of_eq fun s => ?_)⟩
  · simpa only [fun v => (H ψ n v dn).1] using (p s hs).2
  · have g1 := BaseChangeAndInduction.Ai.hasProd_group (und h) (ov h) (fun w v => BaseChangeAndInduction.mem_placesOver₆) (hp_fin (e1.mono fun v h => h s))
    have g2 := (hp_fin (f := fun v => lam v ^ n) (l1.mono fun v h => by rw [h, one_pow])).mul g1
    have g3 := hp_fin (q.mono fun v h => h s)
    simp only [← fun v => ((H ψ n v dn).2 s).2] at g2
    rw [g3.unique g2]
    ring
end
end SolubleTowers.Cv.CvG
end
end
section
set_option backward.isDefEq.respectTransparency false in
open NumberField IsDedekindDomain Matrix CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL in
theorem SolubleTowers.Cv.CvG.one_loc [Fact CharCusp] (x : Pt) :
    (Hecke.one x.k).cusp.IsLoc x.v (twC (AutomorphicRepresentationsGL.triv _) ((1 : x.Kˣ →* ℂˣ).comp GeneralLinearGroup.det)) := by
  refine ⟨⟨fun y => by
    convert isOpen_univ using 1
    exact Set.eq_univ_of_forall fun g => one_smul ℂ y, (inferInstance : Nontrivial ℂ), fun V _ => ?_⟩,
    LinearMap.toSpanSingleton ℂ _ 1, fun e => ?_, fun y => ?_, fun g y => ?_⟩
  · exact (isSimpleModule_iff_finrank_eq_one.2 (Module.finrank_self ℂ)).eq_bot_or_eq_top V
  · have : (1 : ℂ) • (1 : ℂ) = 0 := congrFun (DFunLike.congr_fun e (1 : ℂ)) 1
    simp at this
  · exact Submodule.mem_span_singleton.2 ⟨y, rfl⟩
  · funext h; simp [twC, AutomorphicRepresentationsGL.triv, SymplecticTransfer.rt]
open NumberField Filter Complex
open scoped Classical Pointwise Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.Cv.CvG
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
open Matrix
open TotallyRealFunctoriality.InductionCentralCharacter (pE parametersMinusHalfWeight sm pl)
section
variable (S : SupercuspidalCorrespondenceExists)
include S
theorem one_par [Fact CharCusp] (x : Pt) : (Hecke.one x.k).cusp.par x = {((trivialIrreducibleWeilCharacter x.k x.P, 0), 0)} :=
  (LocalCoefficients.Det.par_eq S (one_loc x)).trans ((LocalCoefficients.Det.rec_iso S (ρ' := AutomorphicRepresentationsGL.triv _) (one_loc x).1
    ⟨LinearEquiv.refl ℂ ℂ, fun g y => one_smul ℂ y⟩).trans (Lc.rec_triv LocalCoefficients.wlf (LocalCoefficients.Det.locP S) (by simp)))
theorem tw_one [Fact CharCusp] (x : Pt) (z : ℂ) : ((Hecke.one x.k).cusp.twAbs z).par x = {Lc.un x z} := by
  obtain ⟨a1, -, -, -, a5, -⟩ := LocalCoefficients.locF_holds _ 1 (Hecke.one x.k).cusp x.v
  refine (LocalCoefficients.Det.par_eq S (a5 z)).trans ((Lc.rec_tw LocalCoefficients.wlf (LocalCoefficients.Det.locP S) a1.1 z).trans ?_)
  exact congrArg (Lc.twP z) (one_par S x)
omit S in
theorem parameterLFactorInv_dual₃ (x : Pt) {z : ℂ} (hz : z.re = 0) : ParameterLFactorInv (dualP (l := locOf x) {Lc.un x z}) z = 0 := by
  obtain ⟨⟨h0, h1⟩, h2⟩ := (LocalCoefficients.wlf.laws x).unr_dual _ (Lc.unramified_unramifiedPoint (x := x) z)
  have z2 : (Lc.un x z).2 = 0 := by simp [Lc.un, Lc.tw1, hz]
  have ea : (locOf x).ev (Lc.un x z).1 = (x.q : ℂ) ^ (-z) := by
    have := Lc.satake_unramifiedPoint (x := x) z
    rwa [z2, Complex.ofReal_zero, neg_zero, Complex.cpow_zero, mul_one] at this
  have e : ∀ w, (locOf x).Linv ((locOf x).dual (Lc.un x z).1) w =
      1 - (locOf x).ev ((locOf x).dual (Lc.un x z).1) * (x.q : ℂ) ^ (-w) := fun w => by
    show (if IsUnramifiedIrreducible ((locOf x).dual (Lc.un x z).1).1 then 1 - _ * (x.q : ℂ) ^ (-(w + ((((locOf x).dual (Lc.un x z).1).2 : ℕ) : ℂ) / 2)) else 1) = _
    rw [if_pos h1, h0]; simp [locOf]
  have q0 : (x.q : ℂ) ≠ 0 := by
    have := (LocalCoefficients.wlf.weil.phi x).2.2.1
    exact_mod_cast (by omega : x.q ≠ 0)
  simp only [ParameterLFactorInv, dualP, Multiset.map_singleton, Multiset.prod_singleton, z2, neg_zero, Complex.ofReal_zero, add_zero]
  rw [e, h2, ea, ← Complex.cpow_neg, neg_neg, ← Complex.cpow_add _ _ q0]
  simp
variable {k : Fld} [NumberField k]
theorem abs_of (c : Cusp k (Fin 1)) (t : ℝ) (e : (Hecke.one k).cusp.twAbs (t * Complex.I) = c.dual) (v : AutomorphicTensorProduct.Pl k) :
    ParameterLFactorInv (Cusp.par (ptV k v) c) (t * Complex.I) = 0 := by
  have h2 : c.dual.par (ptV k v) = {Lc.un (ptV k v) (t * Complex.I)} := by
    rw [← e]; exact tw_one S (ptV k v) _
  have h3 := (LocalCoefficients.Det.parOps S 1 (ptV k v) c.dual).1
  rw [show c.dual.dual = c from (LocalCoefficients.cusps k 1 c).2.1, h2] at h3
  rw [h3, parameterLFactorInv_dual₃ _ (by simp)]
omit S in
theorem inf_ind [IsTotallyComplex k] {n : ℕ} {π : Cusp k (Fin n)} {e u l z} (i : RankinSelbergTheory.Ind π e u l z) (w : CP k) :
    π.inf w.1.embedding = pE (l w) (z w) ∧ π.inf (conjugation₂ w.1.embedding) = parametersMinusHalfWeight (l w) (z w) := by
  obtain ⟨A, a, p, q⟩ := UnitaryConverseTheorem.SolubleBaseChangeInduction.MixedSignatureInduction.exists_complexParameter_enumeration π w i
  have r1 : π.parameterAtEmbedding w.1.embedding = Finset.univ.val.map A := by
    rw [BaseChangeAndInduction.Ar.embeddingParam_eq_ite₂ π _ w (InfinitePlace.mk_embedding w.1), if_pos rfl, a]
  have r2 : π.parameterAtEmbedding (conjugation₂ w.1.embedding) = BaseChangeAndInduction.Ar.negateWeights₃ (Finset.univ.val.map A) := by
    rw [← r1]; exact BaseChangeAndInduction.Ar.embeddingParam_conjugate₂ π _
  rw [BaseChangeAndInduction.Ar.infChar_eq_pPart_param, BaseChangeAndInduction.Ar.infChar_eq_pPart_param, r1, r2, TotallyRealFunctoriality.InductionCentralCharacter.pz_map_eq_pE, TotallyRealFunctoriality.InductionCentralCharacter.pz_ngm_map_eq_qE, p, q]
  exact ⟨rfl, rfl⟩
def gA (p : (k →+* ℂ) → Multiset ℂ) (s : ℂ) : ℂ := ∏ u : CP k, TotallyRealFunctoriality.InductionCentralCharacter.F (p u.1.embedding) (p (conjugation₂ u.1.embedding)) s
theorem isEntireWithFunctionalEquation_cuspidal [IsTotallyComplex k] (hx : TotallyRealFunctoriality.MbX) (π : CF k) (u : π.f.Unitary) (v₀ : AutomorphicTensorProduct.Pl k)
    (h0 : ∀ s, ParameterLFactorInv (π.f.par (ptV k v₀)) s ≠ 0) : IsEntireWithFunctionalEquation₂ (fun v => π.f.par (ptV k v)) 1 (gA π.f.inf) := by
  obtain ⟨⟨n, c⟩, hn⟩ := π
  replace hn : 0 < n := hn
  have : IsEmpty (RP k) := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
  let c' : Cusp k (Fin 1) := (Hecke.one k).cusp
  have u' : c'.Unitary := BaseChangeAndInduction.Ar.one_unitary
  have gp : ∀ v, GoodPsi (ptV k v) (psi (ptV k v)) := fun v => (LocalCoefficients.wlf.psi.std _).2
  have sh := fun v => RankinSelbergTheory.Main.sha k n c v (psi (ptV k v)) hn (gp v).1 (gp v).2
  have sh' := fun v => RankinSelbergTheory.Main.sha k 1 c' v (psi (ptV k v)) one_pos (gp v).1 (gp v).2
  obtain ⟨P, Pd, ε, J⟩ := Ai.localFactors_ex' BaseChangeAndInduction.Main.glob c c' hn one_pos
  have Pe : ∀ v s, (P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) = ParameterLFactorInv (Cusp.par (ptV k v) c) s ∧
      (Pd v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) = ParameterLFactorInv (dualP (Cusp.par (ptV k v) c)) s ∧
      ε v s = epsPsi _ (ψv v) (Cusp.par (ptV k v) c) s := fun v s => by
    have := ((LocalCoefficients.recs S).1 (ptV k v)).pair n 1 (c.loc v) (c'.loc v) (psi (ptV k v)) (P v) (Pd v) (ε v) hn
      one_pos (sh v).1 (sh' v).1 (gp v) (sh v).2 (sh' v).2 (J v) s
    have o : rec' (ptV k v) (Fin 1) (c'.loc v) = {((locOf (ptV k v)).one, 0)} := one_par S (ptV k v)
    rw [o, (LocalCoefficients.wlf.laws (ptV k v)).tensorParameter_one] at this
    exact this
  have nd : ∀ t, ¬ RankinSelbergTheory.Du c c' t := by
    rintro t ⟨rfl, e⟩
    exact h0 _ (abs_of S c t e v₀)
  obtain ⟨a, b, hab⟩ := RankinSelbergTheory.Main.fe k n 1 c c' hn one_pos u u'
  have hG := hab c c' u u' (RankinSelbergTheory.WhittakerModels.same_self _) (RankinSelbergTheory.WhittakerModels.same_self _)
  obtain ⟨f, fd, d1, p1, d2, p2, h1, h2, fe⟩ := BaseChangeAndInduction.CuspFormLocalComponents₂.fe2 RankinSelbergTheory.Main.sha RankinSelbergTheory.Main.part RankinSelbergTheory.Main.ent RankinSelbergTheory.Main.localFactorsHaveNoPoles_holds hn one_pos u u' J nd hG
  obtain ⟨T, hT, -⟩ := BaseChangeAndInduction.CuspFormLocalComponents₂.eps_fin RankinSelbergTheory.Main.sha hn one_pos J
  obtain ⟨A, iA, -⟩ := BaseChangeAndInduction.Ar.ex_ind LocalHarmonicAnalysis.locAll.2.1 c
  have i1 : RankinSelbergTheory.Ind c' _ _ _ _ := AutomorphicTensorProduct.Ar.sgn_one (k := k)
  have E := hx k n 1 c c' _ _ _ _ _ _ _ _ a b hn one_pos u u' iA i1 hG
  have E' : MeromorphicEq (a / b) (gA c.inf) := by
    refine E.trans ((MeromorphicEq.of_eq (g := fun s => ∏ w, ∏ i, gC (A w i).1 (A w i).2 s) fun s => by simp [TotallyRealFunctoriality.gP]).trans
      (MeromorphicEq.prod _ fun w _ => ?_))
    rw [(inf_ind iA w).1, (inf_ind iA w).2]
    exact TotallyRealFunctoriality.InductionCentralCharacter.prod_F _ _
  refine ⟨f, fd, d1, p1, d2, p2, fun s hs => ⟨?_, ?_⟩, T.eventually_cofinite_notMem.mono fun v hv s => ?_, ?_⟩
  · simpa only [fun v => (Pe v s).1] using h1 s (by linarith)
  · simpa only [fun v => (Pe v s).2.1] using h2 s (by linarith)
  · exact (Pe v s).2.2.symm.trans (congrFun (hT v hv) s)
  · filter_upwards [E', TotallyRealFunctoriality.InductionCentralCharacter.nz_ev hG.2.1 hG.2.2.2.1] with s e nb
    have := fe (1 - s)
    simp only [sub_sub_cancel, fun v => (Pe v s).2.2] at this
    show f s = 1 * gA c.inf s * _ * _
    rw [← e, Pi.div_apply]
    field_simp
    exact this.trans (by ring)
omit S in
theorem F_add (p q p' q' : Multiset ℂ) (s) : TotallyRealFunctoriality.InductionCentralCharacter.F (p + p') (q + q') s = TotallyRealFunctoriality.InductionCentralCharacter.F p q s * TotallyRealFunctoriality.InductionCentralCharacter.F p' q' s := by
  simp only [TotallyRealFunctoriality.InductionCentralCharacter.F, Multiset.map_add, Multiset.prod_add]; ring
theorem isEntireWithFunctionalEquation_isobaric [IsTotallyComplex k] (hx : TotallyRealFunctoriality.MbX) (v₀ : AutomorphicTensorProduct.Pl k) (Z : Isob k) : AutomorphicTensorProduct.Unit Z →
    (∀ s, ParameterLFactorInv (LocalLanglandsCorrespondence.isobaricParamAtPlace Z v₀) s ≠ 0) → IsEntireWithFunctionalEquation₂ (LocalLanglandsCorrespondence.isobaricParamAtPlace Z) 1 (gA (isobaricInfinitesimalCharacter Z)) := by
  induction Z using Multiset.induction_on with
  | empty => exact fun _ _ => isEntireWithFunctionalEquation_congr isEntireWithFunctionalEquation_zero (MeromorphicEq.of_eq fun s => by simp [gA, isobaricInfinitesimalCharacter, TotallyRealFunctoriality.InductionCentralCharacter.F])
  | cons a Z ih =>
    intro u h
    have e : LocalLanglandsCorrespondence.isobaricParamAtPlace (a ::ₘ Z) = (fun v => a.f.par (ptV k v)) + LocalLanglandsCorrespondence.isobaricParamAtPlace Z := funext fun v => Multiset.cons_bind _ _ _
    rw [e] at h ⊢
    have h' : ∀ s, ParameterLFactorInv (a.f.par (ptV k v₀)) s ≠ 0 ∧ ParameterLFactorInv (LocalLanglandsCorrespondence.isobaricParamAtPlace Z v₀) s ≠ 0 := fun s => by
      have := h s
      simp only [ParameterLFactorInv, Pi.add_apply, Multiset.map_add, Multiset.prod_add] at this
      exact mul_ne_zero_iff.1 this
    refine isEntireWithFunctionalEquation_congr (isEntireWithFunctionalEquation_add (isEntireWithFunctionalEquation_cuspidal S hx a (u a (Multiset.mem_cons_self _ _)) v₀ fun s => (h' s).1)
      (ih (fun b hb => u b (Multiset.mem_cons_of_mem hb)) fun s => (h' s).2)) (MeromorphicEq.of_eq fun s => ?_)
    simp only [gA, isobaricInfinitesimalCharacter, Multiset.cons_bind, F_add, Finset.prod_mul_distrib]
end
theorem F_sum {ι : Type} (T : Finset ι) (p q : ι → Multiset ℂ) (s) :
    TotallyRealFunctoriality.InductionCentralCharacter.F (∑ i ∈ T, p i) (∑ i ∈ T, q i) s = ∏ i ∈ T, TotallyRealFunctoriality.InductionCentralCharacter.F (p i) (q i) s := by
  induction T using Finset.induction_on with
  | empty => simp [TotallyRealFunctoriality.InductionCentralCharacter.F]
  | insert a T ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.prod_insert ha, F_add, ih]
theorem arch {F K : Fld} [NumberField F] [NumberField K] [IsTotallyComplex F] (h : F ≤ K) {S σ : CF K} {e u l z e' u' l' z'}
    (i : RankinSelbergTheory.Ind S.f e u l z) (i' : RankinSelbergTheory.Ind σ.f e' u' l' z') {p : (F →+* ℂ) → Multiset ℂ}
    (hp : ∀ φ, p φ = ∑ φ' ∈ Finset.univ.filter (fun φ' : K →+* ℂ => φ'.comp (incl h) = φ),
      (isobaricInfinitesimalCharacter {S} φ').bind fun a => (isobaricInfinitesimalCharacter {σ} φ').map (a + ·)) : MeromorphicEq (gA p) (gI l z l' z') := by
  let _ := (incl h).toAlgebra
  have : IsTotallyComplex K := isTotallyComplex_of_algebra F K
  obtain ⟨τ, hin, hτ, bij⟩ := UnitaryConverseTheorem.SolubleBaseChangeInduction.InducedCentralCharacter₂.exists_indexing_complex_places (K := F) (L := K) rfl
  let r : (K →+* ℂ) → Multiset ℂ := fun φ => sm (S.f.inf φ) (σ.f.inf φ)
  have hp' : ∀ φ, p φ = ∑ φ' ∈ BaseChangeAndInduction.QuadraticCharacterInduction.ovE K φ, r φ' := fun φ => by
    rw [hp]; simp only [isobaricInfinitesimalCharacter, Multiset.singleton_bind]; rfl
  have p1 : ∀ w : CP F, p w.1.embedding = ∑ t, r (τ w t) := fun w => by
    rw [hp', hτ, Finset.sum_image fun a _ b _ q => hin w q]
  have p2 : ∀ w : CP F, p (conjugation₂ w.1.embedding) = ∑ t, r (conjugation₂ (τ w t)) := fun w => by
    rw [← Finset.sum_image (f := fun φ => r (conjugation₂ φ)) fun a _ b _ q => hin w q, ← hτ, hp']
    refine (Finset.sum_nbij' conjugation₂ conjugation₂ (fun a ha => BaseChangeAndInduction.QuadraticCharacterInduction.conj_mem_embeddingsAbove ha) (fun a ha => ?_) (fun a _ => embeddingConj_embeddingConj a)
      (fun a _ => embeddingConj_embeddingConj a) fun a _ => rfl).symm
    simpa only [embeddingConj_embeddingConj] using BaseChangeAndInduction.QuadraticCharacterInduction.conj_mem_embeddingsAbove ha
  have s2 : ∀ s, ∏ w, ∏ t, ∏ i, ∏ j, gC (l (pl (τ w t)) i + l' (pl (τ w t)) j) (z (pl (τ w t)) i + z' (pl (τ w t)) j) s =
      gI l z l' z' s := fun s => by
    rw [gI, ← bij.prod_comp fun w => ∏ i, ∏ j, gC (l w i + l' w j) (z w i + z' w j) s, Fintype.prod_prod_type]
  refine MeromorphicEq.trans (MeromorphicEq.prod _ fun w _ => ?_) (MeromorphicEq.of_eq s2)
  rw [p1, p2]
  refine (MeromorphicEq.of_eq fun s => F_sum _ _ _ s).trans (MeromorphicEq.prod _ fun t _ => ?_)
  generalize τ w t = φ
  obtain ⟨a, b⟩ := inf_ind i (pl φ)
  obtain ⟨a', b'⟩ := inf_ind i' (pl φ)
  rcases TotallyRealFunctoriality.InductionCentralCharacter.mk_or (σ := φ) (w := pl φ) rfl with q | q
  · rw [← q] at a b a' b'
    simp only [r, a, b, a', b']
    exact (TotallyRealFunctoriality.InductionCentralCharacter.prod_prod_complexGammaFactor _ _ _ _).symm
  · have q' : (pl φ).1.embedding = conjugation₂ φ := (embeddingConj_embeddingConj _).symm.trans (congrArg conjugation₂ q.symm)
    rw [← q] at b b'
    rw [q'] at a a'
    simp only [r, a, b, a', b']
    exact (TotallyRealFunctoriality.InductionCentralCharacter.prod_prod_complexGammaFactor_swap _ _ _ _).symm
end SolubleTowers.Cv.CvG
end
end
