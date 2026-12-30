import Gln.Functoriality.Statements.Statements.CompletedLFunctions.ModelDefs
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Main
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.DeligneTheorems
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.ChangeOfAdditiveCharacter
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.QuotientIntegral
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GaloisTransport
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.DensityTheorem
import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.Telescoping
section
open NumberField IsDedekindDomain Complex Filter
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CompletedLFunctionTheory.Sh
open WeilDeligneTheory (ptV psi epsPsi)
theorem exists_multiset_prod_eq_mul_cpow₂ {α : Type} (M : Multiset α) (f : α → ℂ → ℂ)
    (h : ∀ a ∈ M, ∃ (c : ℂ) (A : ℝ), c ≠ 0 ∧ 0 < A ∧ ∀ s, f a s = c * (A : ℂ) ^ s) :
    ∃ (c : ℂ) (A : ℝ), c ≠ 0 ∧ 0 < A ∧ ∀ s, (M.map fun a => f a s).prod = c * (A : ℂ) ^ s := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨1, 1, one_ne_zero, one_pos, fun s => by simp⟩
  | cons a M ih =>
    obtain ⟨c, A, hc, hA, e⟩ := h a (Multiset.mem_cons_self a M)
    obtain ⟨c', A', hc', hA', e'⟩ := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
    refine ⟨c * c', A * A', mul_ne_zero hc hc', mul_pos hA hA', fun s => ?_⟩
    rw [Multiset.map_cons, Multiset.prod_cons, e, e', Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg hA.le hA'.le]
    ring
theorem fin_shape {α : Type} (T : Finset α) (f : α → ℂ → ℂ)
    (h : ∀ a, ∃ (c : ℂ) (A : ℝ), c ≠ 0 ∧ 0 < A ∧ ∀ s, f a s = c * (A : ℂ) ^ s) :
    ∃ (c : ℂ) (A : ℝ), c ≠ 0 ∧ 0 < A ∧ ∀ s, ∏ a ∈ T, f a s = c * (A : ℂ) ^ s := by
  obtain ⟨c, A, hc, hA, e⟩ := exists_multiset_prod_eq_mul_cpow₂ T.val f fun a _ => h a
  exact ⟨c, A, hc, hA, e⟩
theorem eps_shape (x : WeilDeligneTheory.Pt) (φ : WeilDeligneTheory.Par x) :
    ∃ (c : ℂ) (A : ℝ), c ≠ 0 ∧ 0 < A ∧ ∀ s, epsPsi x (psi x) φ s = c * (A : ℂ) ^ s := by
  have E := (WeilDeligneTheory.mainEps ClassFieldsTheory.classFieldTheory_of_reciprocity ClassFieldsTheory.deligne41 ClassFieldsTheory.deligne511).2.1
  refine exists_multiset_prod_eq_mul_cpow₂ φ (fun a s => WeilDeligneTheory.indecomposableEpsilon x (psi x) a.1 (s + a.2)) fun a _ => ?_
  obtain ⟨c, A, hc, hA, e⟩ := E.shape x a.1
  refine ⟨c * (A : ℂ) ^ (a.2 : ℂ), A, mul_ne_zero hc ?_, hA, fun s => ?_⟩
  · exact Complex.cpow_ne_zero_iff.2 (Or.inl (by exact_mod_cast hA.ne'))
  rw [show WeilDeligneTheory.indecomposableEpsilon x (psi x) a.1 (s + a.2) = (WeilDeligneTheory.locOf x).eps a.1 (s + a.2) from rfl, e,
    Complex.cpow_add _ _ (by exact_mod_cast hA.ne')]
  ring
variable {k : CharactersWithLocalConditions.Fld} [NumberField k]
theorem scaledAddChar_one_eq (v : AdelicSymplecticBasics.Pl k) : scaledAddChar 1 v = psi (ptV k v) := by
  have e : AdelicSymplecticBasics.toV v ((1 : kˣ) : k) = 1 := by
    rw [Units.val_one]; exact map_one (AdelicSymplecticBasics.toV v)
  unfold scaledAddChar
  rw [e]
  exact AddChar.mulShift_one _
theorem exists_eF_one_eq_const_mul_cpow (φ : TotallyRealAndCMFunctoriality.Fam k) (v : AdelicSymplecticBasics.Pl k) :
    ∃ (c : ℂ) (A : ℝ), c ≠ 0 ∧ 0 < A ∧ ∀ s, eF 1 φ v s = c * (A : ℂ) ^ s := by
  obtain ⟨c, A, hc, hA, e⟩ := eps_shape (ptV k v) (φ.fin v)
  exact ⟨c, A, hc, hA, fun s => by rw [eF, scaledAddChar_one_eq, e]⟩
theorem realCharacter_apply_one (e : ℕ) (u : ℂ) : AutomorphicRepresentationsGL.chR e u 1 = 1 := by simp [AutomorphicRepresentationsGL.chR]
theorem chC_one (l : ℤ) (u : ℂ) : AutomorphicRepresentationsGL.chC l u 1 = 1 := by simp [AutomorphicRepresentationsGL.chC]
theorem exists_eR_one_eq_const (φ : ArchimedeanWeilGroup.RealParameter₃) : ∃ c : ℂ, c ≠ 0 ∧ ∀ s, eR 1 φ s = c := by
  refine ⟨(φ.map fun a => Sum.elim (fun p : Bool × ℝ => I ^ p.1.toNat) (fun p : ℕ+ × ℝ => I ^ ((p.1 : ℕ) + 1)) a.1).prod,
    Multiset.prod_ne_zero fun e => ?_, fun s => ?_⟩
  · obtain ⟨a, -, ha⟩ := Multiset.mem_map.1 e
    rcases a with ⟨p | p, t⟩ <;> simp at ha
  · unfold eR
    congr 1
    refine Multiset.map_congr rfl fun a _ => ?_
    rcases a with ⟨p | p, t⟩ <;> simp [realCharacter_apply_one]
theorem exists_eC_one_eq_const (φ : ArchimedeanWeilGroup.ComplexParameter₄) : ∃ c : ℂ, c ≠ 0 ∧ ∀ s, eC 1 φ s = c := by
  refine ⟨(φ.map fun a => I ^ a.1.natAbs).prod, Multiset.prod_ne_zero fun e => ?_, fun s => ?_⟩
  · obtain ⟨a, -, ha⟩ := Multiset.mem_map.1 e
    simp at ha
  · unfold eC
    congr 1
    refine Multiset.map_congr rfl fun a _ => ?_
    simp [chC_one]
theorem exists_eW_one_eq_const_mul_cpow (φ : TotallyRealAndCMFunctoriality.Fam k) (w : InfinitePlace k) : ∃ (c : ℂ) (A : ℝ), c ≠ 0 ∧ 0 < A ∧ ∀ s, eW 1 φ w s = c * (A : ℂ) ^ s := by
  unfold eW
  split_ifs with h
  · obtain ⟨c, hc, e⟩ := exists_eR_one_eq_const (φ.re ⟨w, h⟩)
    exact ⟨c, 1, hc, one_pos, fun s => by simp [e]⟩
  · obtain ⟨c, hc, e⟩ := exists_eC_one_eq_const (φ.co ⟨w, InfinitePlace.not_isReal_iff_isComplex.1 h⟩)
    exact ⟨c, 1, hc, one_pos, fun s => by simp [e]⟩
theorem exists_eI_one_eq_const_mul_cpow (φ : TotallyRealAndCMFunctoriality.Fam k) : ∃ (c : ℂ) (A : ℝ), c ≠ 0 ∧ 0 < A ∧ ∀ s, eI 1 φ s = c * (A : ℂ) ^ s :=
  fin_shape Finset.univ (eW 1 φ) (exists_eW_one_eq_const_mul_cpow φ)
end CompletedLFunctionTheory.Sh
end
end
section
open NumberField IsDedekindDomain Complex Filter
open scoped Classical Topology
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CompletedLFunctionTheory.Sh
open WeilDeligneTheory (ptV psi epsPsi GoodPsi)
open SymmetricPowerDeduction.Loc (tenP dualP ParameterLFactorInv)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (HasPairLAndEpsilonFactors evq Generic rec' SupercuspidalCorrespondenceExists IsLocalCentralCharacter)
variable {n m : ℕ}
theorem gam_eq (S : SupercuspidalCorrespondenceExists) {x : WeilDeligneTheory.Pt} (hn : 0 < n) (hm : 0 < m) (ρ : Rp (GLv (Fin n) x.v)) (ρ' : Rp (GLv (Fin m) x.v))
    (g : ρ.Good) (g' : ρ'.Good) {ψ : AddChar x.K Circle} (gp : GoodPsi x ψ) (w : Generic ρ ψ) (w' : Generic ρ' ψ) (s : ℂ) :
    BaseChangeAndInduction.rankinSelbergGammaFactor ρ ρ' ψ s = epsPsi x ψ (tenP (rec' x _ ρ) (rec' x _ ρ')) s * ParameterLFactorInv (tenP (rec' x _ ρ) (rec' x _ ρ')) s /
      ParameterLFactorInv (dualP (tenP (rec' x _ ρ) (rec' x _ ρ'))) (1 - s) := by
  obtain ⟨P, Pd, ε, L⟩ := LocalHarmonicAnalysis.MirabolicRankinSelberg.exists_LE ρ ρ' ψ hn hm g g' gp.1 gp.2 w w'
  have Lt := Classical.epsilon_spec (p := fun t : Polynomial ℂ × Polynomial ℂ × (ℂ → ℂ) => HasPairLAndEpsilonFactors ρ ρ' ψ t.1 t.2.1 t.2.2)
    ⟨(P, Pd, ε), L⟩
  unfold BaseChangeAndInduction.rankinSelbergGammaFactor
  generalize Classical.epsilon (fun t : Polynomial ℂ × Polynomial ℂ × (ℂ → ℂ) => HasPairLAndEpsilonFactors ρ ρ' ψ t.1 t.2.1 t.2.2) = t at Lt ⊢
  have A := (LocalCoefficients.recs S).1 x |>.pair n m ρ ρ' ψ _ _ _ hn hm g g' gp w w' Lt
  simp only [evq]
  rw [(A s).1, (A (1 - s)).2.1, (A s).2.2]
theorem eps_shift (S : SupercuspidalCorrespondenceExists) {x : WeilDeligneTheory.Pt} (hn : 0 < n) (hm : 0 < m) (ρ : Rp (GLv (Fin n) x.v)) (ρ' : Rp (GLv (Fin m) x.v))
    (g : ρ.Good) (g' : ρ'.Good) {ψ : AddChar x.K Circle} (gp : GoodPsi x ψ) (w : ∀ ψ, GoodPsi x ψ → Generic ρ ψ)
    (w' : ∀ ψ, GoodPsi x ψ → Generic ρ' ψ) {ω ω' : x.Kˣ →* ℂˣ} (hω : IsLocalCentralCharacter ρ ω) (hω' : IsLocalCentralCharacter ρ' ω') (a : x.Kˣ) (s : ℂ) :
    epsPsi x (ψ.mulShift a) (tenP (rec' x _ ρ) (rec' x _ ρ')) s =
      LocalLanglandsCorrespondence.psi.fac a ω ω' n m s * epsPsi x ψ (tenP (rec' x _ ρ) (rec' x _ ρ')) s := by
  have gpa : GoodPsi x (ψ.mulShift a) := ⟨gp.1.comp (continuous_const_mul _), LocalLanglandsCorrespondence.psi.psi_sh_ne gp.2 a⟩
  have J := LocalLanglandsCorrespondence.psi.gamR_mulShift (LocalLanglandsCorrespondence.psi.dualZetaIntegralMulShift_of_measureShift LocalLanglandsCorrespondence.psi.sdvShift) (LocalLanglandsCorrespondence.psi.zetaE LocalLanglandsCorrespondence.psi.sdvShift) hn hm hω hω' gp.1 gp.2 g g'
    (w ψ gp) (w' ψ gp) a
  have H := LocalCoefficients.wlf.laws x
  set χ := tenP (rec' x _ ρ) (rec' x _ ρ') with hχ
  have E : BaseChangeAndInduction.MeromorphicEq (epsPsi x (ψ.mulShift a) χ) fun s => LocalLanglandsCorrespondence.psi.fac a ω ω' n m s * epsPsi x ψ χ s := by
    refine BaseChangeAndInduction.meromorphicEq_iff.2 fun z => ?_
    filter_upwards [BaseChangeAndInduction.meromorphicEq_iff.1 J z, (H.diff_L χ).2 z, AutomorphicRepresentationsGL.Ld.ne_zero_comp_one_sub_of_differentiable (H.diff_L (dualP χ)) z] with s e a1 a2
    rw [gam_eq S hn hm ρ ρ' g g' gpa (w _ gpa) (w' _ gpa), gam_eq S hn hm ρ ρ' g g' gp (w _ gp) (w' _ gp)] at e
    have e' : epsPsi x (ψ.mulShift a) χ s * ParameterLFactorInv χ s / ParameterLFactorInv (dualP χ) (1 - s) =
        LocalLanglandsCorrespondence.psi.fac a ω ω' n m s * (epsPsi x ψ χ s * ParameterLFactorInv χ s / ParameterLFactorInv (dualP χ) (1 - s)) := e
    rw [mul_div_assoc, mul_div_assoc, ← mul_assoc] at e'
    exact mul_right_cancel₀ (div_ne_zero a1 a2) e'
  have hf : Continuous fun s => LocalLanglandsCorrespondence.psi.fac a ω ω' n m s := by
    have : ((‖(a : x.K)‖ : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (norm_pos_iff.2 a.ne_zero).ne'
    unfold LocalLanglandsCorrespondence.psi.fac
    exact continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl this))
  exact congrFun (E.eq_of_cont (AutomorphicRepresentationsGL.Ld.eps_cont LocalCoefficients.wlf gpa χ) (hf.mul (AutomorphicRepresentationsGL.Ld.eps_cont LocalCoefficients.wlf gp χ))) s
end CompletedLFunctionTheory.Sh
end
end
section
open NumberField IsDedekindDomain Complex Filter
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CompletedLFunctionTheory
open WeilDeligneTheory (ptV psi epsPsi GoodPsi)
theorem shape : Shape := by
  intro k _ φ hφ
  have hfin : (Function.mulSupport fun v => eF 1 φ v).Finite := hφ
  have hT : ∀ s, (Function.mulSupport fun v => eF 1 φ v s) ⊆ (hfin.toFinset : Set (AdelicSymplecticBasics.Pl k)) := fun s v hv => by
    refine hfin.mem_toFinset.2 fun e => hv ?_
    exact congrFun e s
  obtain ⟨c, A, hc, hA, e⟩ := Sh.fin_shape hfin.toFinset (fun v => eF 1 φ v) (Sh.exists_eF_one_eq_const_mul_cpow φ)
  obtain ⟨c', A', hc', hA', e'⟩ := Sh.exists_eI_one_eq_const_mul_cpow φ
  refine ⟨c * c', A * A', mul_ne_zero hc hc', mul_pos hA hA', fun s => ?_⟩
  rw [eG, finprod_eq_prod_of_mulSupport_subset _ (hT s), e, e', Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg hA.le hA'.le]
  ring
theorem indF : IndF := by
  intro S k _ n m π π' hn hm hu hu' c ω ω' v s hc hc'
  have L := LocalCoefficients.locF_holds k n π v
  have L' := LocalCoefficients.locF_holds k m π' v
  have gen : ∀ {n : ℕ} (ρ : AutomorphicRepresentationsGL.Cusp k (Fin n)), 0 < n → ∀ ψ, GoodPsi (ptV k v) ψ → (ρ.loc v).Good ∧ AutomorphicRepresentationsGL.Generic (ρ.loc v) ψ :=
    fun ρ h ψ g => RankinSelbergTheory.Main.sha k _ ρ v ψ h g.1 g.2
  have gp : GoodPsi (ptV k v) (psi (ptV k v)) := (LocalCoefficients.wlf.psi.std _).2
  have E := Sh.eps_shift S hn hm (x := ptV k v) (π.loc v) (π'.loc v) (gen π hn _ gp).1 (gen π' hm _ gp).1 gp
    (fun ψ g => (gen π hn ψ g).2) (fun ψ g => (gen π' hm ψ g).2) (L.2.2.2.2.2.1 ω hc) (L'.2.2.2.2.2.1 ω' hc')
    (Units.map (AdelicSymplecticBasics.toV v).toMonoidHom c) s
  have e1 : eF 1 (tenF (AutomorphicRepComparison.famC π) (AutomorphicRepComparison.famC π')) v s =
      epsPsi (ptV k v) (psi (ptV k v)) (SymmetricPowerDeduction.Loc.tenP (AutomorphicRepresentationsGL.rec' (ptV k v) _ (π.loc v)) (AutomorphicRepresentationsGL.rec' (ptV k v) _ (π'.loc v))) s := by
    rw [eF, Sh.scaledAddChar_one_eq]
    rfl
  rw [e1]
  exact E.trans (by simp only [LocalLanglandsCorrespondence.psi.fac]; rfl)
end CompletedLFunctionTheory
end
end
