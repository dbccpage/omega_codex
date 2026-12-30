import Gln.Functoriality.Statements.Statements.CompletedLFunctions.ModelDefs
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.ParameterOperations
import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.RankinSelberg
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.DensityTheorem
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.Main
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Defs
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.ChangeOfAdditiveCharacter
section
open NumberField IsDedekindDomain Complex Filter
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CompletedLFunctionTheory.StandardCharacterFactors
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open CharactersWithLocalConditions (Fld)
open WeilDeligneTheory (ptV psi locR epsPsi)
open SymmetricPowerDeduction.Loc (tenP dualP ParameterLFactorInv)
variable {k : Fld} [NumberField k]
theorem scaledAddChar_one_unit (v : AdelicSymplecticBasics.Pl k) : scaledAddChar (1 : kˣ) v = psi (ptV k v) := by
  have e : AdelicSymplecticBasics.toV v ((1 : kˣ) : k) = 1 := by simp
  simp only [scaledAddChar, e]; exact AddChar.mulShift_one _
theorem finiteEpsilon_one_eq_localEpsilon (φ : TotallyRealAndCMFunctoriality.Fam k) (v : AdelicSymplecticBasics.Pl k) (s : ℂ) :
    eF 1 φ v s = SymmetricPowerDeduction.Loc.parameterEpsilon (l := WeilDeligneTheory.locOf (ptV k v)) (φ.fin v) s := by
  simp only [eF, scaledAddChar_one_unit]; rfl
theorem differentiable_localEpsilon (x : WeilDeligneTheory.Pt) (φ : WeilDeligneTheory.Par x) : Differentiable ℂ (SymmetricPowerDeduction.Loc.parameterEpsilon (l := WeilDeligneTheory.locOf x) φ) := by
  unfold SymmetricPowerDeduction.Loc.parameterEpsilon
  induction φ using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (((LocalCoefficients.wlf.laws x).eps_diff a.1).1.comp (differentiable_id.add_const _)).mul ih
theorem differentiable_eF_one (φ : TotallyRealAndCMFunctoriality.Fam k) (v : AdelicSymplecticBasics.Pl k) : Differentiable ℂ (eF 1 φ v) := by
  have : eF 1 φ v = SymmetricPowerDeduction.Loc.parameterEpsilon (l := WeilDeligneTheory.locOf (ptV k v)) (φ.fin v) := funext (finiteEpsilon_one_eq_localEpsilon φ v)
  rw [this]; exact differentiable_localEpsilon _ _
theorem unramified_tensor₂ (x : WeilDeligneTheory.Pt) {φ ψ : WeilDeligneTheory.Par x} (h : SymmetricPowerDeduction.Loc.Unr (l := WeilDeligneTheory.locOf x) φ) (h' : SymmetricPowerDeduction.Loc.Unr (l := WeilDeligneTheory.locOf x) ψ) :
    SymmetricPowerDeduction.Loc.Unr (l := WeilDeligneTheory.locOf x) (tenP φ ψ) := by
  intro c hc
  simp only [tenP, Multiset.mem_bind, Multiset.mem_map] at hc
  obtain ⟨a, ha, b, hb, d, hd, rfl⟩ := hc
  obtain ⟨e, e1, e2, -⟩ := (LocalCoefficients.wlf.laws x).unramifiedTensor₂ a.1 b.1 (h a ha) (h' b hb)
  rw [e1, Multiset.mem_singleton] at hd
  exact hd ▸ e2
theorem unr_par (S : SupercuspidalCorrespondenceExists) {n : ℕ} (π : Cusp k (Fin n)) (hn : 0 < n) :
    ∀ᶠ v in cofinite, SymmetricPowerDeduction.Loc.Unr (l := WeilDeligneTheory.locOf (ptV k v)) (π.par (ptV k v)) := by
  filter_upwards [(LocalHarmonicAnalysis.flathAll k n π).unr] with v hv
  have l := LocalCoefficients.locF_holds k n π v
  have gp := (LocalCoefficients.wlf.psi.std (ptV k v)).2
  have g := (_root_.RankinSelbergTheory.Main.sha k n π v (psi (ptV k v)) hn gp.1 gp.2).1
  obtain ⟨z, -, h, -⟩ := Lt.hecke_ex LocalCoefficients.wlf (LocalCoefficients.Det.locP S) (x := ptV k v) g (hv _ l.1)
  intro a ha
  have e : π.par (ptV k v) = ∑ i, {Lc.un (ptV k v) (z i)} := h
  rw [e] at ha
  obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 ha
  have hi' : a = Lc.un (ptV k v) (z i) := Multiset.mem_singleton.1 hi
  rw [hi']; exact Lc.unramified_unramifiedPoint _
theorem eventually_finiteEpsilon_tensor_cusp_eq_one (S : SupercuspidalCorrespondenceExists) {n m : ℕ} (π : Cusp k (Fin n)) (π' : Cusp k (Fin m)) (hn : 0 < n) (hm : 0 < m) :
    ∀ᶠ v in cofinite, eF 1 (tenF (AutomorphicRepComparison.famC π) (AutomorphicRepComparison.famC π')) v = 1 := by
  filter_upwards [unr_par S π hn, unr_par S π' hm, LocalCoefficients.wlf.psi.ae k] with v a b c
  funext s
  have gp := (LocalCoefficients.wlf.psi.std (ptV k v)).2
  simp only [eF, scaledAddChar_one_unit]
  exact LocalCoefficients.wlf.eps.unr _ _ _ s gp c (unramified_tensor₂ _ a b)
theorem infiniteEpsilon_eq_at_zero (c : TotallyRealAndCMFunctoriality.Fam k) (s : ℂ) : eI 1 c s = eI 1 c 0 := by
  refine Finset.prod_congr rfl fun w _ => ?_
  have r1 : (w.embedding ((1 : kˣ) : k)).re = 1 := by simp
  have c1 : w.embedding ((1 : kˣ) : k) = 1 := by simp
  simp only [eW]
  split_ifs with h
  · rw [r1]; simp only [eR]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun a _ => ?_)
    rcases a with ⟨a | a, b⟩ <;> simp [chR]
  · rw [c1]; simp only [eC]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun a _ => ?_)
    simp [chC]
theorem continuous_globalEpsilon (c : TotallyRealAndCMFunctoriality.Fam k) (h : ∀ᶠ v in cofinite, eF 1 c v = 1) : Continuous (eG 1 c) := by
  have hs : {v | ¬ eF 1 c v = 1}.Finite := h
  have e : eG 1 c = fun s => (∏ v ∈ hs.toFinset, eF 1 c v s) * eI 1 c 0 := by
    funext s
    rw [eG, infiniteEpsilon_eq_at_zero c s]
    refine congrArg (· * _) (finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_)
    simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
    exact fun e => hv (by simp [e])
  rw [e]
  exact (continuous_finsetProd _ fun v _ => (differentiable_eF_one c v).continuous).mul continuous_const
end CompletedLFunctionTheory.StandardCharacterFactors
end
end
section
open NumberField IsDedekindDomain Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory.StandardCharacterFactors
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open CharactersWithLocalConditions (Fld)
open WeilDeligneTheory (ptV psi locR epsPsi)
open SymmetricPowerDeduction.Loc (tenP dualP ParameterLFactorInv)
variable {k : Fld} [NumberField k] {n m : ℕ}
theorem exists_rankinSelberg_local_factors (π : Cusp k (Fin n)) (π' : Cusp k (Fin m)) (hn : 0 < n) (hm : 0 < m) : ∃ P Pd ε, RankinSelbergTheory.AreFiniteLocalFactors π π' P Pd ε := by
  have h : ∀ v : RankinSelbergTheory.Pl k, ∃ P Pd ε, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (π.loc v) (π'.loc v) (psi (ptV k v)) P Pd ε := fun v => by
    have gp := (LocalCoefficients.wlf.psi.std (ptV k v)).2
    have a := RankinSelbergTheory.Main.sha k n π v (psi (ptV k v)) hn gp.1 gp.2
    have b := RankinSelbergTheory.Main.sha k m π' v (psi (ptV k v)) hm gp.1 gp.2
    exact LocalHarmonicAnalysis.MirabolicRankinSelberg.exists_LE _ _ (psi (ptV k v)) hn hm a.1 b.1 gp.1 gp.2 a.2 b.2
  choose P Pd ε h using h
  exact ⟨P, Pd, ε, h⟩
theorem rankinSelberg_local_factors_eq (S : SupercuspidalCorrespondenceExists) {π : Cusp k (Fin n)} {π' : Cusp k (Fin m)} (hn : 0 < n) (hm : 0 < m) {P Pd ε}
    (J : RankinSelbergTheory.AreFiniteLocalFactors π π' P Pd ε) (v : RankinSelbergTheory.Pl k) (s : ℂ) :
    (P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) = LF (tenF (AutomorphicRepComparison.famC π) (AutomorphicRepComparison.famC π')) v s ∧
    (Pd v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) = LF (dualF (tenF (AutomorphicRepComparison.famC π) (AutomorphicRepComparison.famC π'))) v s ∧
    ε v s = eF 1 (tenF (AutomorphicRepComparison.famC π) (AutomorphicRepComparison.famC π')) v s := by
  have gp := (LocalCoefficients.wlf.psi.std (ptV k v)).2
  have a := RankinSelbergTheory.Main.sha k n π v (psi (ptV k v)) hn gp.1 gp.2
  have b := RankinSelbergTheory.Main.sha k m π' v (psi (ptV k v)) hm gp.1 gp.2
  have h := ((LocalCoefficients.recs S).1 (ptV k v)).pair n m (π.loc v) (π'.loc v) _ _ _ _ hn hm a.1 b.1 gp a.2 b.2 (J v) s
  refine ⟨h.1, h.2.1, h.2.2.trans ?_⟩
  simp only [eF, scaledAddChar_one_unit]; rfl
theorem cmp {c : TotallyRealAndCMFunctoriality.Fam k} {P : RankinSelbergTheory.Pl k → Polynomial ℂ} (hP : ∀ v s, (P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) = LF c v s) {x : ℝ}
    {Q Q₀ f f₀ : ℂ → ℂ} (dQ : Differentiable ℂ Q) (dQ₀ : Differentiable ℂ Q₀) (df : Differentiable ℂ f)
    (df₀ : Differentiable ℂ f₀) (E : EuI x c Q f) (L : RankinSelbergTheory.HasEulerProductFarRight P Q₀ f₀) (s : ℂ) : f₀ s * Q s = f s * Q₀ s := by
  obtain ⟨x₀, hL⟩ := L
  have : (fun s => f₀ s * Q s) = fun s => f s * Q₀ s := LocalLanglandsCorrespondence.psi.ent_eq (df₀.mul dQ) (df.mul dQ₀) (LocalHarmonicAnalysis.MirabolicRankinSelberg.ev_lR.2 ⟨max x x₀, fun s hs => by
    obtain ⟨y, hy, e⟩ := E s ((le_max_left _ _).trans_lt hs)
    obtain ⟨y', hy', e'⟩ := hL s ((le_max_right _ _).trans_lt hs)
    simp only [hP] at hy'
    rw [hy.unique hy'] at e
    show f₀ s * Q s = f s * Q₀ s
    rw [e, e']; ring⟩)
  exact congrFun this s
end CompletedLFunctionTheory.StandardCharacterFactors
namespace CompletedLFunctionTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
theorem fe0 : StandardFunctionalEquation := by
  intro S GA GX k _ n m π π' hn hm U U'
  have ae := StandardCharacterFactors.eventually_finiteEpsilon_tensor_cusp_eq_one S π π' hn hm
  refine ⟨ae, ?_⟩
  intro x Q Q' f f' dQ dQ' df df' E E'
  obtain ⟨P, Pd, ε, J⟩ := StandardCharacterFactors.exists_rankinSelberg_local_factors π π' hn hm
  obtain ⟨a, b, H⟩ := RankinSelbergTheory.Main.fe k n m π π' hn hm U U'
  have G := H π π' U U' (RankinSelbergTheory.WhittakerModels.same_self _) (RankinSelbergTheory.WhittakerModels.same_self _)
  obtain ⟨e, u, l, z, e', u', l', z', I, I', hg⟩ := GA k n m π π' hn hm U U'
  have hx := ArchimedeanWhittakerTheory.cm_exact_gamma_product k n m π π' e u l z e' u' l' z' a b hn hm U U' I I' G
  have nb := AutomorphicTensorProduct.Ar.gam_ne G
  obtain ⟨-, -, -, -, hG⟩ := G
  obtain ⟨f₀, g₀, Q₀, df₀, dg₀, dQ₀, Q0, L, L', hF⟩ := hG P Pd ε J
  have c1 := StandardCharacterFactors.cmp (fun v s => (StandardCharacterFactors.rankinSelberg_local_factors_eq S hn hm J v s).1) dQ dQ₀ df df₀ E L
  have dQ₁ : Differentiable ℂ fun s => Q₀ (1 - s) := dQ₀.comp (differentiable_const 1 |>.sub differentiable_id)
  have c2 := StandardCharacterFactors.cmp (fun v s => (StandardCharacterFactors.rankinSelberg_local_factors_eq S hn hm J v s).2.1) dQ' dQ₁ df' dg₀ E' L'
  have hε : ∀ s, (∏ᶠ v, ε v s) = ∏ᶠ v, eF 1 (tenF (AutomorphicRepComparison.famC π) (AutomorphicRepComparison.famC π')) v s := fun s =>
    finprod_congr fun v => (StandardCharacterFactors.rankinSelberg_local_factors_eq S hn hm J v s).2.2
  set χ := tenF (AutomorphicRepComparison.famC π) (AutomorphicRepComparison.famC π') with hχ
  have dL := (GX k χ 0).2.2.1
  have dLd := (GX k (dualF χ) 0).2.2.1
  obtain ⟨z₁, hz₁⟩ := Function.ne_iff.1 (GX k (dualF χ) 0).2.2.2.1
  obtain ⟨z₂, hz₂⟩ := Function.ne_iff.1 Q0
  have nL := ((BaseChangeAndInduction.isMeromorphicNowhereLocallyZero_of_entire dLd hz₁).refl 1).ne
  have nQ := (BaseChangeAndInduction.isMeromorphicNowhereLocallyZero_of_entire dQ₀ hz₂).ne
  have d1 : Differentiable ℂ fun s : ℂ => 1 - s := differentiable_const 1 |>.sub differentiable_id
  have key : BaseChangeAndInduction.MeromorphicEq (fun s => f s * Q' (1 - s) * LI (dualF χ) (1 - s))
      fun s => eG 1 χ s * (f' (1 - s) * Q s) * LI χ s := by
    filter_upwards [nb, nL, nQ, hx, hg] with s b0 l0 q0 h1 h2
    have h3 := h1.trans h2
    simp only [Pi.div_apply] at h3
    have a1 : a s * LI (dualF χ) (1 - s) = eI 1 χ s * LI χ s * b s := by
      field_simp at h3
      linear_combination h3
    have a2 : f₀ s * LI (dualF χ) (1 - s) = eI 1 χ s * LI χ s * (∏ᶠ v, ε v s) * g₀ (1 - s) := by
      apply mul_right_cancel₀ b0
      linear_combination LI (dualF χ) (1 - s) * hF s + (∏ᶠ v, ε v s) * g₀ (1 - s) * a1
    have a3 := c1 s
    have a4 := c2 (1 - s)
    simp only [sub_sub_cancel] at a4
    apply mul_left_cancel₀ q0
    simp only [eG, ← hε]
    linear_combination Q s * Q' (1 - s) * a2 - Q' (1 - s) * LI (dualF χ) (1 - s) * a3 +
      Q s * eI 1 χ s * LI χ s * (∏ᶠ v, ε v s) * a4
  have := BaseChangeAndInduction.MeromorphicEq.eq_of_cont key
    (((df.mul (dQ'.comp d1)).mul (dLd.comp d1)).continuous)
    (((StandardCharacterFactors.continuous_globalEpsilon χ ae).mul ((df'.comp d1).mul dQ).continuous).mul dL.continuous)
  intro s
  exact congrFun this s
end CompletedLFunctionTheory
end
end
