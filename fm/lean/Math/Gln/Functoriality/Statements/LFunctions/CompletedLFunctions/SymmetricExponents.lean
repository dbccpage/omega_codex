import Gln.Functoriality.Statements.Statements.CompletedLFunctions.RootNumberStatements
import Gln.Functoriality.SmallRank.LFunctions.LandauLemma.AbsoluteConvergence
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.ParameterOperations
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.Part01
section
open NumberField IsDedekindDomain Complex Filter
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CompletedLFunctionTheory
namespace SymmetricExponents
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands GaloisRepresentationFacts WBC
open AutomorphicRepresentationsGL.Loc (span_map mem_prin_congr star_mem_prin maps_bar)
open AutomorphicRepresentationsGL.Ex (flip_of isLoc_bar isComplexConjugateRep_conj langlandsParam_complexConjugate)
open CharactersWithLocalConditions (Fld)
open WeilDeligneTheory (ptV)
open SymmetricPowerDeduction.Loc (tenP dualP)
open AdmissibleField.In (tenC)
open AutomorphicRepComparison (famC IsTemperedFamily)
theorem star_complexCharacter (k : ℤ) (u : ℂ) {x : ℂ} (h : x ≠ 0) : star (chC k u x) = chC (-k) (conj u) x := by
  have hn : (‖x‖ : ℂ) ≠ 0 := by simpa using h
  have e : conj (x / ‖x‖) = (x / ‖x‖)⁻¹ := by
    rw [map_div₀, Complex.conj_ofReal, inv_div, div_eq_div_iff hn h, Complex.conj_mul']
    ring
  have c : conj ((‖x‖ : ℂ) ^ (2 * u)) = (‖x‖ : ℂ) ^ (2 * conj u) := by
    have t : 2 * conj u = conj (2 * u) := Complex.ext (by simp) (by simp)
    rw [t, Complex.cpow_conj _ _ (by simp [Complex.arg_ofReal_of_nonneg (norm_nonneg x), Real.pi_ne_zero.symm]), Complex.conj_ofReal]
  simp only [chC, star_mul', Complex.star_def, map_zpow₀, e, c, _root_.inv_zpow', _root_.zpow_neg]
section
variable {n : ℕ} {H : Type} [Group H] {V V' : Submodule ℂ (H → ℂ)} {j : GL (Fin n) ℂ →* H} {φ : Multiset (ℤ × ℂ)}
theorem complexParameter_star (hV : ∀ f ∈ V, star f ∈ V') (h : HasComplexParameter j V φ) : HasComplexParameter j V' (φ.map fun a => (-a.1, conj a.2)) := by
  obtain ⟨a, a1, rfl, h⟩ := h
  refine ⟨fun i => (-(a i).1, conj (a i).2), fun i j hij => by simpa using a1 hij, Multiset.map_map _ _ _,
    maps_bar hV
      (span_map (starLinearEquiv ℂ (A := _ → ℂ)).toLinearMap fun f hf => mem_prin_congr (fun i x hx => ?_) (star_mem_prin hf))
      (span_map (starLinearEquiv ℂ (A := _ → ℂ)).toLinearMap fun f hf => mem_prin_congr (fun i x hx => ?_) (star_mem_prin hf)) h⟩
  · rw [star_complexCharacter _ _ hx]; simp
  · exact star_complexCharacter _ _ hx
end
variable {k : Fld} [NumberField k] {n : ℕ}
theorem bar_eq (S : SupercuspidalCorrespondenceExists) (π : Cusp k (Fin n)) (u : π.Unitary) : π.dual.1 = T.conjFunctionSubmodule π.1 := by
  let π' : Cusp k (Fin n) := ⟨_, (LocalCoefficients.cusps _ n π).2.2.1⟩
  refine congrArg Subtype.val (BaseChangeAndInduction.Main.strongMultiplicityOne_holds₃ _ _ π.dual π' (.of_forall fun v => ?_))
  have R := (LocalCoefficients.recs S).1 (ptV k v)
  have g := fun ρ : Cusp k (Fin n) => (LocalCoefficients.locF_holds _ _ ρ v).1.1
  exact R.inj _ _ _ (g _) (g _) (((LocalCoefficients.Det.parOps S n (ptV k v) π).1).trans
    (R.dual _ _ _ (g _) (g _) ((LocalCoefficients.locF_holds _ _ π v).2.2.2.2.2.2.2 u π' rfl)).symm)
theorem fin_herm (S : SupercuspidalCorrespondenceExists) (π : Cusp k (Fin n)) (u : π.Unitary) (v) :
    (π.par (ptV k v)).map (fun a => (a.1, -a.2)) = π.par (ptV k v) := by
  have h := isLoc_bar (bar_eq S π u) (LocalCoefficients.locF_holds _ _ π v).1
  have L := LocalCoefficients.Det.locP S
  exact flip_of (LocalCoefficients.wlf.laws _) ((LocalCoefficients.Det.parOps S n (ptV k v) π).1.symm.trans
    ((LocalCoefficients.Det.par_eq S h).trans (langlandsParam_complexConjugate LocalCoefficients.wlf L.ht L.z1 L.z93 (LocalCoefficients.locF_holds _ _ π v).1.1 (isComplexConjugateRep_conj _))))
theorem re_herm (S : SupercuspidalCorrespondenceExists) (π : Cusp k (Fin n)) (u : π.Unitary) (w) :
    (π.parR w).map (fun a => (a.1, -a.2)) = π.parR w := by
  have h := (LocalCoefficients.locInf _ _ π).1 w
  exact flip_of WeilDeligneTheory.laws_real (h.2.1.symm.trans (h.2.2.1 _ (bar_eq S π u)))
theorem co_herm (S : SupercuspidalCorrespondenceExists) (π : Cusp k (Fin n)) (u : π.Unitary) (w) :
    (π.parC w).map (fun a => (a.1, -conj a.2)) = π.parC w := by
  have h := (LocalCoefficients.locInf _ _ π).2 w
  have b : HasComplexParameter (jC w) π.dual.1 ((π.parC w).map fun a => (-a.1, conj a.2)) :=
    complexParameter_star (fun f hf => by rw [bar_eq S π u]; exact AutomorphicRepresentationsGL.Loc.mem_conjSubmodule_iff.2 (by rwa [star_star])) ((LocalHarmonicAnalysis.parC_jC_iff_eq π w _).2 rfl)
  have e := ((LocalHarmonicAnalysis.parC_jC_iff_eq π.dual w _).1 b).trans h.2.1
  have e2 := congrArg (Multiset.map fun a : ℤ × ℂ => (-a.1, -a.2)) e
  simpa [Multiset.map_map, Function.comp] using e2
theorem tensorParameter_map_neg_exponent {l : SymmetricPowerDeduction.Loc} (φ ψ : l.Par) : (tenP φ ψ).map (fun a => (a.1, -a.2)) =
    tenP (φ.map fun a => (a.1, -a.2)) (ψ.map fun a => (a.1, -a.2)) := by
  simp only [tenP, Multiset.map_bind, Multiset.bind_map, Multiset.map_map, Function.comp]
  refine Multiset.bind_congr fun x _ => Multiset.bind_congr fun y _ => Multiset.map_congr rfl fun c _ => ?_
  simp [add_comm]
theorem map_neg_conj_tenC (a b : Multiset (ℤ × ℂ)) : (tenC a b).map (fun p => (p.1, -conj p.2)) =
    tenC (a.map fun p => (p.1, -conj p.2)) (b.map fun p => (p.1, -conj p.2)) := by
  simp only [tenC, Multiset.map_bind, Multiset.bind_map, Multiset.map_map, Function.comp]
  refine Multiset.bind_congr fun x _ => Multiset.map_congr rfl fun y _ => ?_
  simp [add_comm]
theorem herm_tenF {φ ψ : TotallyRealAndCMFunctoriality.Fam k} (a : Herm φ) (b : Herm ψ) : Herm (tenF φ ψ) := by
  refine ⟨fun v => ?_, fun w => ?_, fun w => ?_⟩
  · exact (tensorParameter_map_neg_exponent _ _).trans (congrArg₂ tenP (a.1 v) (b.1 v))
  · exact (tensorParameter_map_neg_exponent (l := WeilDeligneTheory.locR) _ _).trans (congrArg₂ (tenP (l := WeilDeligneTheory.locR)) (a.2.1 w) (b.2.1 w))
  · exact (map_neg_conj_tenC _ _).trans (congrArg₂ tenC (a.2.2 w) (b.2.2 w))
theorem herm_sum {ι : Type} [Fintype ι] (φ : ι → TotallyRealAndCMFunctoriality.Fam k) (h : ∀ i, Herm (φ i)) : Herm (familySum φ) := by
  refine ⟨fun v => ?_, fun w => ?_, fun w => ?_⟩
  · exact (map_sum (Multiset.mapAddMonoidHom _) _ _).trans (Finset.sum_congr rfl fun i _ => (h i).1 v)
  · exact (map_sum (Multiset.mapAddMonoidHom _) _ _).trans (Finset.sum_congr rfl fun i _ => (h i).2.1 w)
  · exact (map_sum (Multiset.mapAddMonoidHom _) _ _).trans (Finset.sum_congr rfl fun i _ => (h i).2.2 w)
theorem herm_of_isTemperedFamily {φ : TotallyRealAndCMFunctoriality.Fam k} (h : IsTemperedFamily φ) : Herm φ := by
  refine ⟨fun v => ?_, fun w => ?_, fun w => ?_⟩
  · refine (Multiset.map_congr (g := fun a => a) rfl fun a ha => ?_).trans (Multiset.map_id' _)
    exact Prod.ext rfl (by simp [h.1 v a ha])
  · refine (Multiset.map_congr (g := fun a => a) rfl fun a ha => ?_).trans (Multiset.map_id' _)
    exact Prod.ext rfl (by simp [h.2.1 w a ha])
  · refine (Multiset.map_congr (g := fun a => a) rfl fun a ha => ?_).trans (Multiset.map_id' _)
    have := h.2.2 w a ha
    refine Prod.ext rfl (Complex.ext ?_ ?_) <;> simp [this]
end SymmetricExponents
end CompletedLFunctionTheory
end
end
section
open NumberField IsDedekindDomain Complex Filter
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CompletedLFunctionTheory
namespace SymmetricExponents
open CharactersWithLocalConditions (Fld)
open WeilDeligneTheory (ptV locOf locR)
open SymmetricPowerDeduction.Loc (dualP ParameterLFactorInv)
theorem c2 : conj (2 : ℂ) = 2 := Complex.ext (by simp) (by simp)
theorem gammaReal_conj (s : ℂ) : Gammaℝ (conj s) = conj (Gammaℝ s) := by
  have e : conj s / 2 = conj (s / 2) := by simp [c2]
  have a : (-conj s / 2) = conj (-s / 2) := by simp [c2]
  have h : ((Real.pi : ℝ) : ℂ).arg ≠ Real.pi := by
    simp [Complex.arg_ofReal_of_nonneg Real.pi_pos.le, Real.pi_ne_zero.symm]
  rw [Gammaℝ_def, Gammaℝ_def, e, Complex.Gamma_conj, a, Complex.cpow_conj _ _ h, map_mul, Complex.conj_ofReal]
theorem gammaComplex_conj (s : ℂ) : Gammaℂ (conj s) = conj (Gammaℂ s) := by
  have h' : (2 * (Real.pi : ℂ)).arg ≠ Real.pi := by
    have t : 2 * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [t, Complex.arg_ofReal_of_nonneg (by positivity)]
    exact Real.pi_ne_zero.symm
  have a : -conj s = conj (-s) := by simp
  have c : conj (2 * (Real.pi : ℂ)) = 2 * (Real.pi : ℂ) := by simp [Complex.conj_ofReal, c2]
  rw [Gammaℂ_def, Gammaℂ_def, Complex.Gamma_conj, a, Complex.cpow_conj _ _ h', c]
  simp only [map_mul, c2]
theorem locOf_Linv_dual_eq_conj (x : WeilDeligneTheory.Pt) (a : (locOf x).Irr) (z : ℂ) :
    (locOf x).Linv ((locOf x).dual a) z = conj ((locOf x).Linv a (conj z)) := by
  have H := LocalCoefficients.wlf.laws x
  by_cases h : WeilDeligneTheory.IsUnramifiedIrreducible a.1
  · have u : (locOf x).unr (a.1, 0) := ⟨rfl, h⟩
    obtain ⟨d1, d2⟩ := H.unr_dual _ u
    have n1 := (H.unr_dim _ u).2
    have e : conj ((locOf x).ev (a.1, 0)) = ((locOf x).ev (a.1, 0))⁻¹ := by
      rw [Complex.inv_def, Complex.normSq_eq_norm_sq, n1]; simp
    have u2 : WeilDeligneTheory.IsUnramifiedIrreducible ((locOf x).dual a).1 := d1.2
    show (if WeilDeligneTheory.IsUnramifiedIrreducible ((locOf x).dual a).1 then _ else _) = conj (if WeilDeligneTheory.IsUnramifiedIrreducible a.1 then _ else _)
    rw [if_pos u2, if_pos h]
    have hq : ((x.q : ℂ)).arg ≠ Real.pi := by
      simp [Real.pi_ne_zero.symm]
    have cq : conj ((x.q : ℂ) ^ (-(conj z + (a.2 : ℂ) / 2))) = (x.q : ℂ) ^ (-(z + (a.2 : ℂ) / 2)) := by
      have t : -(z + (a.2 : ℂ) / 2) = conj (-(conj z + (a.2 : ℂ) / 2)) := by simp [c2]
      rw [t, Complex.cpow_conj _ _ hq]; simp
    rw [map_sub, map_one, map_mul, cq]
    have e' : ((locOf x).dual a).1.1 (WeilDeligneTheory.Phi x.k x.P) = conj (a.1.1 (WeilDeligneTheory.Phi x.k x.P)) := by
      have := d2.trans e.symm
      exact this
    rw [e']
    rfl
  · have u2 : ¬ WeilDeligneTheory.IsUnramifiedIrreducible ((locOf x).dual a).1 := fun q => h (by
      have u : (locOf x).unr (((locOf x).dual a).1, 0) := ⟨rfl, q⟩
      have := (H.unr_dual _ u).1.2
      have dd := H.dual_dual (a.1, 0)
      have e : (locOf x).dual (((locOf x).dual a).1, 0) = (a.1, 0) := dd
      rw [e] at this
      exact this)
    show (if WeilDeligneTheory.IsUnramifiedIrreducible ((locOf x).dual a).1 then _ else _) = conj (if WeilDeligneTheory.IsUnramifiedIrreducible a.1 then _ else _)
    rw [if_neg u2, if_neg h]; simp
theorem RI_Linv_dual_eq_conj (a : SymmetricPowerDeduction.RI) (z : ℂ) : SymmetricPowerDeduction.RI.RealWeilLFactorInv a.dual z = conj (SymmetricPowerDeduction.RI.RealWeilLFactorInv a (conj z)) := by
  rcases a with ⟨e, t⟩ | ⟨e, t⟩
  · show (Gammaℝ _)⁻¹ = conj (Gammaℝ _)⁻¹
    rw [map_inv₀, ← gammaReal_conj]; simp
  · show (Gammaℂ _)⁻¹ = conj (Gammaℂ _)⁻¹
    rw [map_inv₀, ← gammaComplex_conj]; simp [c2]
theorem parameterLFactorInv_dual₄ {l : SymmetricPowerDeduction.Loc} (hc : ∀ a z, l.Linv (l.dual a) z = conj (l.Linv a (conj z))) {φ : l.Par}
    (h : φ.map (fun a => (a.1, -a.2)) = φ) (s : ℂ) : ParameterLFactorInv (dualP φ) s = conj (ParameterLFactorInv φ (conj s)) := by
  have e : dualP φ = φ.map fun a => (l.dual a.1, a.2) := by
    conv_lhs => rw [← h]
    simp [dualP, Multiset.map_map, Function.comp]
  rw [e]
  simp only [ParameterLFactorInv, map_multiset_prod, Multiset.map_map, Function.comp]
  congr 1
  refine Multiset.map_congr rfl fun a _ => ?_
  rw [hc]; simp
theorem iC_neg_eq_conj (l : ℤ) (z : ℂ) : RankinSelbergTheory.iC (-l) z = conj (RankinSelbergTheory.iC l (conj z)) := by
  show (Gammaℂ _)⁻¹ = conj (Gammaℂ _)⁻¹
  rw [map_inv₀, ← gammaComplex_conj]; simp [c2]
theorem lc_dual {φ : ArchimedeanWeilGroup.ComplexParameter₄} (h : φ.map (fun a => (a.1, -conj a.2)) = φ) (s : ℂ) :
    LC (φ.map fun a => (-a.1, -a.2)) s = conj (LC φ (conj s)) := by
  have e : (φ.map fun a => (-a.1, -a.2)) = φ.map fun a => (-a.1, conj a.2) := by
    conv_lhs => rw [← h]
    simp [Multiset.map_map, Function.comp]
  rw [e]
  simp only [LC, map_multiset_prod, Multiset.map_map, Function.comp]
  congr 1
  refine Multiset.map_congr rfl fun a _ => ?_
  rw [iC_neg_eq_conj]; simp
variable {k : Fld} [NumberField k]
theorem finiteLFactor_dual_of_hermitian {φ : TotallyRealAndCMFunctoriality.Fam k} (h : Herm φ) (v s) : LF (dualF φ) v s = conj (LF φ v (conj s)) :=
  parameterLFactorInv_dual₄ (locOf_Linv_dual_eq_conj (ptV k v)) (h.1 v) s
theorem infiniteLFactor_dual_of_hermitian {φ : TotallyRealAndCMFunctoriality.Fam k} (h : Herm φ) (s) : LI (dualF φ) s = conj (LI φ (conj s)) := by
  simp only [LI, map_prod]
  refine Finset.prod_congr rfl fun w _ => ?_
  simp only [InfinitePlaceLFactor]
  split_ifs with r
  · exact parameterLFactorInv_dual₄ (l := locR) RI_Linv_dual_eq_conj (h.2.1 _) s
  · exact lc_dual (h.2.2 _) s
end SymmetricExponents
end CompletedLFunctionTheory
end
end
section
open NumberField IsDedekindDomain Complex Filter Topology
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory
namespace SymmetricExponents
theorem star_diff {h : ℂ → ℂ} (d : Differentiable ℂ h) : Differentiable ℂ fun s => conj (h (conj s)) := fun s =>
  by
    have := (d (conj s)).conj_conj
    rw [starRingEnd_self_apply] at this
    exact this
theorem analyticOnNhd_univ_of_differentiable {h : ℂ → ℂ} (d : Differentiable ℂ h) : AnalyticOnNhd ℂ h Set.univ :=
  fun z _ => d.analyticAt z
theorem frequently_re_eq_half : ∃ᶠ z in 𝓝[≠] (1 / 2 : ℂ), z.re = 1 / 2 := by
  have t : Tendsto (fun n : ℕ => (1 / 2 : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I) atTop (𝓝[≠] (1 / 2 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n => ?_⟩
    · have a : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1) : ℝ)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have b := ((Complex.continuous_ofReal.tendsto 0).comp a).mul_const I
      simpa using b.const_add (1 / 2 : ℂ)
    · have p : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      intro e
      have e' : (1 / 2 : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I = 1 / 2 := e
      have := congrArg Complex.im e'
      simp at this
      have q : ((n : ℝ) + 1) ≠ 0 := by positivity
      rcases this with h | h <;> exact q (by exact_mod_cast h)
  exact t.frequently (.of_forall fun n => by simp)
theorem ev_ne {u : ℂ → ℂ} (d : Differentiable ℂ u) (h : ∃ s, u s ≠ 0) : ∀ᶠ z in 𝓝[≠] (1 / 2 : ℂ), u z ≠ 0 := by
  rcases (d.analyticAt (1 / 2 : ℂ)).eventually_eq_zero_or_eventually_ne_zero with e | e
  · obtain ⟨s, hs⟩ := h
    have : u = 0 := (analyticOnNhd_univ_of_differentiable d).eq_of_eventuallyEq (analyticOnNhd_univ_of_differentiable (differentiable_const 0)) e |>.trans rfl
    exact absurd (congrFun this s) hs
  · exact e
theorem exists_norm_eq_one_on_critical_line {f g P Q L L' E : ℂ → ℂ} (df : Differentiable ℂ f) (dg : Differentiable ℂ g) (dP : Differentiable ℂ P)
    (dQ : Differentiable ℂ Q) (dL' : Differentiable ℂ L') (nf : ∃ s, f s ≠ 0) (nP : ∃ s, P s ≠ 0) (nQ : ∃ s, Q s ≠ 0)
    (nL : ∃ s, L' s ≠ 0) (hL : ∀ s, L' s = conj (L (conj s)))
    (hE : ∀ s : ℂ, 1 < s.re → g s * conj (P (conj s)) = conj (f (conj s)) * Q s)
    (FE : ∀ s, f s * Q (1 - s) * L' (1 - s) = E s * (g (1 - s) * P s) * L s) :
    ∃ s : ℂ, s.re = 1 / 2 ∧ ‖E s‖ = 1 := by
  have dP' := star_diff dP
  have df' := star_diff df
  have id : (fun s => g s * conj (P (conj s))) = fun s => conj (f (conj s)) * Q s := by
    refine (analyticOnNhd_univ_of_differentiable (dg.mul dP')).eq_of_eventuallyEq (analyticOnNhd_univ_of_differentiable (df'.mul dQ)) (z₀ := 2) ?_
    have : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [this] with s hs using hE s hs
  have r : Differentiable ℂ fun s : ℂ => 1 - s := by fun_prop
  have e1 := ev_ne df nf
  have e2 := ev_ne (dQ.comp r) (by
    obtain ⟨s, hs⟩ := nQ
    exact ⟨1 - s, by simpa using hs⟩)
  have e3 := ev_ne (dL'.comp r) (by
    obtain ⟨s, hs⟩ := nL
    exact ⟨1 - s, by simpa using hs⟩)
  have e4 := ev_ne dP nP
  obtain ⟨s, ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, hs⟩ := (((e1.and e2).and e3).and e4).and_frequently frequently_re_eq_half |>.exists
  refine ⟨s, hs, ?_⟩
  have cs : conj (1 - s) = s := by
    refine Complex.ext ?_ ?_
    · simp [hs]; norm_num
    · simp
  have i1 := congrFun id (1 - s)
  simp only [cs] at i1
  have l1 : L' (1 - s) = conj (L s) := by rw [hL, cs]
  have F := FE s
  rw [l1] at F
  simp only [Function.comp] at a2 a3
  rw [l1] at a3
  have q : f s * conj (L s) * conj (P s) = E s * (conj (f s) * L s * P s) := by
    apply mul_left_cancel₀ a2
    linear_combination (conj (P s)) * F + (E s * P s * L s) * i1
  have b0 : f s * conj (L s) * conj (P s) ≠ 0 := mul_ne_zero (mul_ne_zero a1 a3) (by simpa using a4)
  have c : conj (f s) * L s * P s = conj (f s * conj (L s) * conj (P s)) := by simp
  rw [c] at q
  generalize f s * conj (L s) * conj (P s) = b at q b0
  have n : ‖b‖ = ‖E s‖ * ‖b‖ := by
    calc ‖b‖ = ‖E s * conj b‖ := congrArg norm q
      _ = _ := by rw [norm_mul, Complex.norm_conj]
  have : ‖b‖ ≠ 0 := by simpa using b0
  exact (mul_right_cancel₀ this (by rw [one_mul]; exact n)).symm
end SymmetricExponents
end CompletedLFunctionTheory
end
end
section
open NumberField IsDedekindDomain Complex Filter Topology
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory
namespace SymmetricExponents
open CharactersWithLocalConditions (Fld)
open CompletedLFunctionResults (pol)
theorem coe_map (T : Multiset ℝ) : (T >>= fun a => pure (a : ℂ)) = Multiset.map (fun a : ℝ => (a : ℂ)) T := by
  show T.bind (fun a => ({(a : ℂ)} : Multiset ℂ)) = _
  exact Multiset.bind_singleton _ _
theorem pol_a (T T' : Multiset ℝ) (e : T' = T.map (-·)) (s : ℂ) : pol (T'.map fun t => 1 + t * I) (1 - s) =
    (-1) ^ Multiset.card T * pol (T.map fun t => t * I) s := by
  subst e
  simp only [coe_map, pol, Multiset.map_map, Function.comp]
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a T ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, ih]
    push_cast
    ring
theorem pol_b (T : Multiset ℝ) (s : ℂ) : pol (T.map fun t => 1 + t * I) s =
    (-1) ^ Multiset.card T * pol (T.map fun t => -(t * I)) (1 - s) := by
  simp only [coe_map, pol, Multiset.map_map, Function.comp]
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a T ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, ih]
    ring
theorem pol_ne (p : Multiset ℂ) : ∃ s, pol p s ≠ 0 := by
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset p.toFinset
  refine ⟨s, fun e => ?_⟩
  obtain ⟨z, hz, e⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 e)
  exact hs (Multiset.mem_toFinset.2 (sub_eq_zero.1 e ▸ hz))
variable {k : Fld} [NumberField k]
theorem unit_core (Sh : Shape) (GX : InfiniteLFactorGammaRealProduct) {φ : TotallyRealAndCMFunctoriality.Fam k} (hφ : Herm φ) (e1 : ∀ᶠ v in cofinite, eF 1 φ v = 1)
    {f g P Q : ℂ → ℂ} (df : Differentiable ℂ f) (dg : Differentiable ℂ g) (dP : Differentiable ℂ P)
    (dQ : Differentiable ℂ Q) (nf : ∃ s, f s ≠ 0) (nP : ∃ s, P s ≠ 0) (nQ : ∃ s, Q s ≠ 0)
    (ef : EuI 1 φ P f) (eg : EuI 1 (dualF φ) Q g)
    (FE : ∀ s, f s * Q (1 - s) * LI (dualF φ) (1 - s) = eG 1 φ s * (g (1 - s) * P s) * LI φ s) :
    ‖eG 1 φ (1 / 2)‖ = 1 := by
  have G := GX k (dualF φ) 0
  have hE : ∀ s : ℂ, 1 < s.re → g s * conj (P (conj s)) = conj (f (conj s)) * Q s := fun s hs => by
    obtain ⟨y, hy, fy⟩ := eg s hs
    obtain ⟨y', hy', fy'⟩ := ef (conj s) (by simpa using hs)
    have h2 := hy'.map (starRingEnd ℂ) Complex.continuous_conj
    have e : ((starRingEnd ℂ) ∘ fun v => (LF φ v (conj s))⁻¹) = fun v => (LF (dualF φ) v s)⁻¹ := by
      funext v
      simp [finiteLFactor_dual_of_hermitian hφ v s]
    rw [e] at h2
    have := hy.unique h2
    rw [fy, fy', this, map_mul]
    ring
  obtain ⟨s, hs, h⟩ := exists_norm_eq_one_on_critical_line df dg dP dQ G.2.2.1 nf nP nQ (Function.ne_iff.1 G.2.2.2.1) (infiniteLFactor_dual_of_hermitian hφ) hE FE
  obtain ⟨a, B, ha, hB, hS⟩ := Sh k φ e1
  rw [hS] at h ⊢
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hB, hs] at h
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hB]
  simpa using h
end SymmetricExponents
theorem hermitianFamilyReduction_holds : HermitianFamilyReduction := fun S k _ => ⟨fun n π _ u => ⟨SymmetricExponents.fin_herm S π u, SymmetricExponents.re_herm S π u, SymmetricExponents.co_herm S π u⟩,
  fun _ _ => SymmetricExponents.herm_tenF, fun _ _ => SymmetricExponents.herm_sum, fun _ => SymmetricExponents.herm_of_isTemperedFamily⟩
theorem unitI : UnitI := fun Sh GX k _ φ h c => by
  rcases c with ⟨T, f, f', a, B, hf, hf', ha, hB, he, fe⟩ | ⟨f, g, P, Q, df, dg, dP, dQ, ef, eg, nz, ic, fe⟩
  · refine SymmetricExponents.unit_core Sh GX h (he 1).1 hf.1 hf'.1 (Du.diffPol _) (Du.diffPol _) ⟨2, hf.2.2.2 2 (by simp)⟩
      (SymmetricExponents.pol_ne _) (SymmetricExponents.pol_ne _) hf.2.2.1 hf'.2.2.1 fun s => ?_
    have hs := (he 1).2 s
    have e := fe s
    rw [SymmetricExponents.pol_a T _ rfl s, SymmetricExponents.pol_b T s, hs]
    have u : ((-1 : ℂ) ^ Multiset.card T) ≠ 0 := by simp
    linear_combination ((-1 : ℂ) ^ Multiset.card T) * e
  · have n := nz 2 (by simp) (by norm_num)
    exact SymmetricExponents.unit_core Sh GX h (ic 1).1 df dg dP dQ ⟨2, n.1⟩ ⟨2, n.2.2.1⟩ ⟨2, n.2.2.2⟩ ef eg fe
end CompletedLFunctionTheory
end
end
