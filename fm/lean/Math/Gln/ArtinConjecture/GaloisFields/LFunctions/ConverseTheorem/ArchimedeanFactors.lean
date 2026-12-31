import Gln.Functoriality.Statements.Statements.CompletedLFunctions.ComparisonStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.MeromorphicStrip
set_option autoImplicit false
open NumberField Filter Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ConverseTheoremSupercuspidal
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement SymmetricPowerDeduction.Loc

def IsEntireNonzero (f : ℂ → ℂ) : Prop := Differentiable ℂ f ∧ ∀ᶠ s in codiscrete ℂ, f s ≠ 0

theorem IsEntireNonzero.one : IsEntireNonzero fun _ => 1 := ⟨differentiable_const _, Eventually.of_forall fun _ => one_ne_zero⟩

theorem IsEntireNonzero.mul {f g : ℂ → ℂ} (hf : IsEntireNonzero f) (hg : IsEntireNonzero g) : IsEntireNonzero fun s => f s * g s :=
  ⟨hf.1.mul hg.1, (hf.2.and hg.2).mono fun _ h => mul_ne_zero h.1 h.2⟩

theorem IsEntireNonzero.mprod {ι : Type} (m : Multiset ι) (f : ι → ℂ → ℂ) (h : ∀ i ∈ m, IsEntireNonzero (f i)) :
    IsEntireNonzero fun s => (m.map fun i => f i s).prod := by
  induction m using Multiset.induction_on with
  | empty => simpa using IsEntireNonzero.one
  | cons a m ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (h a (Multiset.mem_cons_self _ _)).mul (ih fun i hi => h i (Multiset.mem_cons_of_mem hi))

theorem IsEntireNonzero.goodFactor_finset_prod {ι : Type} (S : Finset ι) (f : ι → ℂ → ℂ) (h : ∀ i ∈ S, IsEntireNonzero (f i)) :
    IsEntireNonzero fun s => ∏ i ∈ S, f i s := IsEntireNonzero.mprod S.val f h

theorem IsEntireNonzero.of_pt {f : ℂ → ℂ} (hf : Differentiable ℂ f) (s₀ : ℂ) (h : f s₀ ≠ 0) : IsEntireNonzero f :=
  ⟨hf, TotallyRealFunctoriality.InductionCentralCharacter.nz_ev hf fun e => h (by rw [e]; rfl)⟩

theorem isEntireNonzero_inv_GammaReal (c : ℂ) : IsEntireNonzero fun s => (Gammaℝ (s + c))⁻¹ :=
  IsEntireNonzero.of_pt (differentiable_Gammaℝ_inv.comp (differentiable_id.add_const c)) (1 - c)
    (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos (by simp)))

theorem isEntireNonzero_inv_GammaComplex (c : ℂ) : IsEntireNonzero fun s => (Gammaℂ (s + c))⁻¹ :=
  IsEntireNonzero.of_pt (differentiable_Gammaℂ_inv.comp (differentiable_id.add_const c)) (1 - c) (inv_ne_zero (by
    simp only [sub_add_cancel, Gammaℂ]
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Gamma_ne_zero_of_re_pos (by simp))
    exact (cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).2 (by exact_mod_cast (by positivity : (2 * Real.pi) ≠ 0))))

theorem goodF_Linv_add_real (r : SymmetricPowerDeduction.RI) (x : ℝ) : IsEntireNonzero fun s => SymmetricPowerDeduction.RI.RealWeilLFactorInv r (s + x) := by
  rcases r with ⟨e, y⟩ | ⟨m, y⟩
  · have := isEntireNonzero_inv_GammaReal (x + y * I + (e.toNat : ℂ))
    refine ⟨?_, ?_⟩
    · convert this.1 using 1; funext s; simp only [SymmetricPowerDeduction.RI.RealWeilLFactorInv]; ring_nf
    · refine this.2.mono fun s h => ?_; convert h using 2; simp only [SymmetricPowerDeduction.RI.RealWeilLFactorInv]; ring_nf
  · have := isEntireNonzero_inv_GammaComplex (x + y * I + ((m : ℕ) : ℂ) / 2)
    refine ⟨?_, ?_⟩
    · convert this.1 using 1; funext s; simp only [SymmetricPowerDeduction.RI.RealWeilLFactorInv]; ring_nf
    · refine this.2.mono fun s h => ?_; convert h using 2; simp only [SymmetricPowerDeduction.RI.RealWeilLFactorInv]; ring_nf

theorem goodF_real_LFactor (φ : ArchimedeanWeilGroup.RealParameter₃) : IsEntireNonzero (CompletedLFunctionTheory.LR φ) := by
  have := IsEntireNonzero.mprod φ (fun a s => SymmetricPowerDeduction.RI.RealWeilLFactorInv a.1 (s + a.2)) fun a _ => goodF_Linv_add_real a.1 a.2
  exact this

theorem goodF_complex_LFactor (φ : ArchimedeanWeilGroup.ComplexParameter₄) : IsEntireNonzero (CompletedLFunctionTheory.LC φ) := by
  refine IsEntireNonzero.mprod φ (fun a s => RankinSelbergTheory.iC a.1 (s + a.2)) fun a _ => ?_
  have := isEntireNonzero_inv_GammaComplex (a.2 + (a.1.natAbs : ℂ) / 2)
  refine ⟨?_, ?_⟩
  · convert this.1 using 1; funext s; simp only [RankinSelbergTheory.iC]; ring_nf
  · refine this.2.mono fun s h => ?_; convert h using 2; simp only [RankinSelbergTheory.iC]; ring_nf

instance codiscrete_complex_neBot : (codiscrete ℂ).NeBot := ⟨fun h => by
  have h0 : (∅ : Set ℂ) ∈ codiscrete ℂ := by rw [h]; exact Filter.mem_bot
  have := (mem_codiscrete.1 h0) 0
  simp only [Set.compl_empty, Filter.principal_univ, disjoint_top] at this
  exact (inferInstance : (nhdsWithin (0 : ℂ) {0}ᶜ).NeBot).ne this⟩

theorem goodLI {k : Fld} [NumberField k] (η : TotallyRealAndCMFunctoriality.Fam k) : IsEntireNonzero (CompletedLFunctionTheory.LI η) := by
  refine IsEntireNonzero.goodFactor_finset_prod Finset.univ (fun w s => CompletedLFunctionTheory.InfinitePlaceLFactor η w s) fun w _ => ?_
  by_cases h : w.IsReal
  · have := goodF_real_LFactor (η.re ⟨w, h⟩)
    simpa [CompletedLFunctionTheory.InfinitePlaceLFactor, h] using this
  · have := goodF_complex_LFactor (η.co ⟨w, InfinitePlace.not_isReal_iff_isComplex.1 h⟩)
    simpa [CompletedLFunctionTheory.InfinitePlaceLFactor, h] using this

theorem differentiable_LI {k : Fld} [NumberField k] (η : TotallyRealAndCMFunctoriality.Fam k) : Differentiable ℂ (CompletedLFunctionTheory.LI η) := (goodLI η).1

theorem LI_ne_zero {k : Fld} [NumberField k] (η : TotallyRealAndCMFunctoriality.Fam k) : CompletedLFunctionTheory.LI η ≠ 0 := fun h => by
  obtain ⟨s, hs⟩ := (goodLI η).2.exists
  exact hs (by rw [h]; rfl)

theorem LC_tenC_eq_iLC (a b : Multiset (ℤ × ℂ)) (s : ℂ) : CompletedLFunctionTheory.LC (AdmissibleField.In.tenC a b) s = CyclicBaseChange.C.iLC a b s := by
  simp only [CompletedLFunctionTheory.LC, AdmissibleField.In.tenC, CyclicBaseChange.C.iLC, Multiset.map_bind, Multiset.map_map, Function.comp_def, Prod.fst_add,
    Prod.snd_add]

theorem LI_tenF_eq_iLP (pq : CyclicBaseChange.C.SmallParametersDetermined) {k : Fld} [NumberField k] {n m : ℕ} (ρ : Cusp k (Fin n)) (φ : TotallyRealAndCMFunctoriality.Fam k)
    (e : RP k → Fin m → ℕ) (l : CP k → Fin m → ℤ) (kk : RP k → Fin m → ℕ) (c : ArchimedeanWhittakerTheory.Par k m)
    (hre : ∀ w, φ.re w = CyclicBaseChange.C.blockRealParameter (e w) (kk w) (c.1 w)) (hco : ∀ w, φ.co w = CyclicBaseChange.C.prC (l w) (c.2 w)) :
    CompletedLFunctionTheory.LI (CompletedLFunctionTheory.tenF (AutomorphicRepComparison.famC ρ) φ) =
      CyclicBaseChange.C.invArchLFactorOfParameters (fun w => CyclicBaseChange.C.blockRealParameter (e w) (kk w) (c.1 w)) ρ.parR (fun w => CyclicBaseChange.C.prC (l w) (c.2 w)) ρ.parC := by
  funext s
  simp only [CompletedLFunctionTheory.LI, CyclicBaseChange.C.invArchLFactorOfParameters]
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun w : InfinitePlace k => w.IsReal)
    (fun w => CompletedLFunctionTheory.InfinitePlaceLFactor (CompletedLFunctionTheory.tenF (AutomorphicRepComparison.famC ρ) φ) w s)]
  congr 1
  · refine Finset.prod_congr (by ext; simp) fun w _ => ?_
    simp only [CompletedLFunctionTheory.InfinitePlaceLFactor, w.2, dite_true, CompletedLFunctionTheory.LR, CompletedLFunctionTheory.tenF, AutomorphicRepComparison.famC]
    rw [← hre w]
    exact (congrFun (pq.2.2.1 (ρ.parR w) (φ.re w)).2.2.1 s)
  · refine Fintype.prod_equiv (Equiv.subtypeEquivRight fun w => InfinitePlace.not_isReal_iff_isComplex) _ _ fun w => ?_
    have h : ¬ (w.1).IsReal := w.2
    simp only [CompletedLFunctionTheory.InfinitePlaceLFactor, h, dite_false, CompletedLFunctionTheory.tenF, AutomorphicRepComparison.famC, LC_tenC_eq_iLC]
    rw [← hco]
    exact (congrFun (pq.2.1 _ _).2.2.1 s)

end ArtinGaloisProofs.ConverseTheoremSupercuspidal
