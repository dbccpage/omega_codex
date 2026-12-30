import Gln.Functoriality.Statements.AutomorphicForms.Parameters.CapelliOperators
import Gln.Functoriality.Statements.ArchimedeanParameters.LocalComparison
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.Traces
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.CasimirStatements
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.Archimedean
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.Functions
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical Quaternion
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepComparison
namespace CapelliOperators
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK GLFin SquareMatrix₇ capelli)
open AutomorphicRepresentationsGL.Loc (lD stdS Four lie_lD_mem_prin four_lie)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem tr_diag {F : Type} [Field F] {τ : F →+* ℂ} {ρ : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)} {b l s} (h : ArchimedeanLanglandsParameter.IsOrderedWeightBasis (n := n) ρ b l s)
    (x : ArchimedeanLanglandsParameter.W τ) (z : ℂ) (hx : x.1.val = z) : LinearMap.trace ℂ _ (ρ x) = ∑ a, ArchimedeanLanglandsParameter.complexQuasiCharacter (l a) (s a) z := by
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, h.1 x z a hx]
  simp
theorem wt_eq {F : Type} [Field F] {τ : F →+* ℂ} {ρ : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)} {b l s b' l' s'}
    (h : ArchimedeanLanglandsParameter.IsOrderedWeightBasis (n := n) ρ b l s) (h' : ArchimedeanLanglandsParameter.IsOrderedWeightBasis (n := n) ρ b' l' s') :
    (Finset.univ.val.map fun i => (l i, s i)) = Finset.univ.val.map fun i => (l' i, s' i) :=
  ArchimedeanWeilGroup.ParameterTraces.eq_of_complexTrace_eq _ _ fun x hx => by
    obtain ⟨z, e1, e2⟩ := ArchimedeanWeilGroup.WeilGroupStructure.exists_eq_complexUnitToQuat_of_inC hx
    have hv : x.val = ((z : ℂ) : ℍ) := by rw [e1]; rfl
    have m := ArchimedeanWeilGroup.WeilGroupStructure.mem_weilGroup_of_inC τ hx
    have t : ∀ (l : Fin n → ℤ) (s : Fin n → ℂ), ArchimedeanWeilGroup.trC (Finset.univ.val.map fun i => (l i, s i)) x = ∑ a, ArchimedeanLanglandsParameter.complexQuasiCharacter (l a) (s a) z :=
      fun l s => by
        simp only [ArchimedeanWeilGroup.trC, Multiset.map_map, Function.comp_def, ← e2]
        rfl
    rw [t, t, ← tr_diag h ⟨x, m⟩ z hv, ← tr_diag h' ⟨x, m⟩ z hv]
theorem wt_inf {F : Type} [Field F] {τ : F →+* ℂ} {ρ : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)} {b l s b' l' s'}
    (h : ArchimedeanLanglandsParameter.IsOrderedWeightBasis (n := n) ρ b l s) (h' : ArchimedeanLanglandsParameter.IsOrderedWeightBasis (n := n) ρ b' l' s') (z : ℂ) :
    ((Finset.univ.val.map fun i => s i + (l i : ℂ) / 2).map (z + ·)).prod = ∏ a, (z + (s' a + (l' a : ℂ) / 2)) := by
  have e := congrArg (Multiset.map fun p : ℤ × ℂ => z + (p.2 + (p.1 : ℂ) / 2)) (wt_eq h h')
  simp only [Multiset.map_map, Function.comp_def] at e
  simp only [Multiset.map_map, Function.comp_def]
  rw [e]
  rfl
theorem inf_of {𝕜 : Type} [RCLike 𝕜] {j : GLFin n 𝕜 →* GK K n} (G : Good j) {W V : Submodule ℂ (Fa K n)} (R : IsRep W V)
    {P : Submodule ℂ (GLFin n 𝕜 → ℂ)} (hP : ∀ f ∈ P, ∀ X, lD X f ∈ P) (c : ℂ → ℂ) (hc : ∀ f ∈ P, ∀ u, capelli (.id _) u f = c u • f)
    (hr : SubquotientReceivesModule W V j (P : Set (GLFin n 𝕜 → ℂ))) (u : ℂ) {φ : Fa K n} (hφ : φ ∈ V) : capelli j u φ - c u • φ ∈ W := by
  obtain ⟨T, ⟨f, hf, h0⟩, hT⟩ := hr
  exact core G R hP c hc T hf h0 (fun f hf => ⟨(hT f hf).1, (hT f hf).2.2⟩) u hφ
def stdSub (χ : Fin n → ℝ → ℂ) (Q : Fin n → Fin n → ℕ → Prop) : Submodule ℂ (GL (Fin n) ℝ → ℂ) where
  carrier := stdS χ Q
  add_mem' {f g} hf hg := ⟨(ArchimedeanWeilGroup.PrincipalSeriesLocalDictionary.principalSeriesSubmodule _).add_mem hf.1 hg.1, fun a b k h1 h2 =>
    ArchimedeanWeilGroup.PrincipalSeriesLocalDictionary.four_add hf.1.1 hg.1.1 (hf.2 a b k h1 h2) (hg.2 a b k h1 h2)⟩
  zero_mem' := ⟨(ArchimedeanWeilGroup.PrincipalSeriesLocalDictionary.principalSeriesSubmodule _).zero_mem, fun a b k h1 h2 => ArchimedeanWeilGroup.PrincipalSeriesLocalDictionary.four_zero⟩
  smul_mem' c f hf := ⟨(ArchimedeanWeilGroup.PrincipalSeriesLocalDictionary.principalSeriesSubmodule _).smul_mem c hf.1, fun a b k h1 h2 => ArchimedeanWeilGroup.PrincipalSeriesLocalDictionary.four_smul c (hf.2 a b k h1 h2)⟩
theorem stdSub_lie {χ : Fin n → ℝ → ℂ} {Q} (f) (h : f ∈ stdSub χ Q) (X) : lD X f ∈ stdSub χ Q :=
  ⟨lie_lD_mem_prin h.1 X, fun a b k h1 h2 => four_lie h.1.1 (h.2 a b k h1 h2) X⟩
def IsAdjacentPositiveWeight (l : Fin n → ℤ) (a b : Fin n) (k : ℕ) : Prop := b.val = a.val + 1 ∧ 0 < l a ∧ k = (l a).toNat
theorem real_set (χ : Fin n → ℝ → ℂ) (l : Fin n → ℤ) :
    {f | f ∈ ArchimedeanLanglandsParameter.principalSeries χ ∧ ∀ a a', a'.val = a.val + 1 → 0 < l a → ArchimedeanLanglandsParameter.DiscreteSeriesBlockCondition a a' (l a) f} = (stdSub χ (IsAdjacentPositiveWeight l) : Set _) := by
  ext f
  have ne : ∀ a a' : Fin n, a'.val = a.val + 1 → a ≠ a' := fun a a' h e => by
    rw [e] at h; omega
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(ArchimedeanWeilGroup.local_dictionary.1 ℝ n χ).1 ▸ h1, fun a b k hab ⟨q1, q2, q3⟩ r hr m g hm => ?_⟩
    refine (ArchimedeanWeilGroup.local_dictionary.2.2 n a b (l a) f (ne a b q1)).1 (h2 a b q1 q2) r hr m g ?_
    rw [q3, Int.toNat_of_nonneg q2.le] at hm
    exact hm
  · rintro ⟨h1, h2⟩
    refine ⟨(ArchimedeanWeilGroup.local_dictionary.1 ℝ n χ).1.symm ▸ h1, fun a a' q1 q2 => (ArchimedeanWeilGroup.local_dictionary.2.2 n a a' (l a) f (ne a a' q1)).2 fun r hr m g hm => ?_⟩
    refine h2 a a' (l a).toNat ?_ ⟨q1, q2, rfl⟩ r hr m g ?_
    · exact Fin.lt_def.2 (by omega)
    · rw [Int.toNat_of_nonneg q2.le]
      exact hm
theorem real_cap (e : Fin n → ℕ) (u : Fin n → ℂ) (Q) (f) (hf : f ∈ stdSub (fun a => ArchimedeanLanglandsParameter.realQuasiCharacter (e a) (u a)) Q) (z : ℂ) :
    capelli (.id _) z f = (∏ a, (z + u a)) • f :=
  funext fun g => (RamanujanSelberg.capelliOnPrincipalSeries_holds RamanujanSelberg.capAlg RamanujanSelberg.capCalc n).1 e u f hf.1 z g
abbrev cSub (χ : Fin n → ℂ → ℂ) : Submodule ℂ (GL (Fin n) ℂ → ℂ) := ArchimedeanWeilGroup.PrincipalSeriesLocalDictionary.principalSeriesSubmodule χ
theorem cSub_lie {χ : Fin n → ℂ → ℂ} (f) (h : f ∈ cSub χ) (X) : lD X f ∈ cSub χ := lie_lD_mem_prin h X
theorem cplx_cap (k : Fin n → ℤ) (u : Fin n → ℂ) (f) (hf : f ∈ cSub fun a => ArchimedeanLanglandsParameter.complexQuasiCharacter (k a) (u a)) (z : ℂ) :
    capelli (.id _) z f = (∏ a, (z + (u a + (k a : ℂ) / 2))) • f :=
  funext fun g => ((RamanujanSelberg.capelliOnPrincipalSeries_holds RamanujanSelberg.capAlg RamanujanSelberg.capCalc n).2 k u f hf z g).1
theorem cplx_set (χ : Fin n → ℂ → ℂ) : ArchimedeanLanglandsParameter.principalSeries χ = (cSub χ : Set _) := (ArchimedeanWeilGroup.local_dictionary.1 ℂ n χ).1
end CapelliOperators
end AutomorphicRepComparison
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK GLFin capelli)
namespace CapelliOperators
theorem back {F : Type} [Field F] [NumberField F] {n : ℕ} {e : RamanujanSelberg.G F n ≃ₜ* GK F n} {W V : Submodule ℂ (Fa F n)} {𝕜 : Type} [RCLike 𝕜]
    (j : GL (Fin n) 𝕜 →* RamanujanSelberg.G F n) (c : ℂ → ℂ)
    (h : ∀ z, ∀ φ ∈ V, capelli (e.toMulEquiv.toMonoidHom.comp j) z φ - c z • φ ∈ W) (z : ℂ) :
    ∀ φ ∈ pl e V, capelli j z φ - c z • φ ∈ pl e W := by
  rintro _ ⟨φ, hφ, rfl⟩
  refine ⟨_, h z φ hφ, ?_⟩
  have k := Eb.capelli_comp j e.toMulEquiv.toMonoidHom z φ
  show (capelli (e.toMulEquiv.toMonoidHom.comp j) z φ - c z • φ) ∘ e = capelli j z (φ ∘ e) - c z • (φ ∘ e)
  exact (congrArg (· - c z • (φ ∘ e)) k).symm
end CapelliOperators
theorem tLb : TLb := by
  intro F _ _ n π τ a b l s hR hW
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison F n
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hA⟩ := e0 F n e he
  obtain ⟨hU, H2⟩ := e2 e0 F n e he
  have H1 := e1 e0 F n e he
  obtain ⟨W, hw⟩ := hU π.W
  obtain ⟨V, hv⟩ := hU π.V
  have irr : IsIrreducibleAdelicSubquotient W V := (H2 W V).2.1.1 (hw ▸ hv ▸ π.irr)
  have rep : IsRep W V := ⟨irr, fun φ h => (H1 φ).2.1.1 (π.aut (φ ∘ e) (hv ▸ ⟨φ, h, rfl⟩))⟩
  have rc := (H2 W V).2.2 π hw hv
  have gd := (hA fun _ _ j => CapelliOperators.Good j).2 CapelliOperators.good
  refine ⟨fun e' => ?_, fun e' hc hτ => ?_⟩
  · obtain ⟨b', l', u', ee, x, hx, hWt, -, hM⟩ := hR.1 e'
    have G := (gd (InfinitePlace.mk τ)).1 e'
    have rv := (rc.2.1 ℝ (RamanujanSelberg.infinitePlaceEmbedding _ e') _).1 hM
    rw [CapelliOperators.real_set] at rv
    intro z
    rw [CapelliOperators.wt_inf hW hWt z, hw, hv]
    exact CapelliOperators.back (RamanujanSelberg.infinitePlaceEmbedding _ e') (fun z => ∏ a, (z + (u' a + (l' a : ℂ) / 2)))
      (fun z φ h => CapelliOperators.inf_of G rep CapelliOperators.stdSub_lie _ (CapelliOperators.real_cap ee (fun a => u' a + (l' a : ℂ) / 2) _) rv z h) z
  · obtain ⟨b', l', u', hWt, hM⟩ := hR.2 e' hc hτ
    have G := (gd (InfinitePlace.mk τ)).2 e' hc
    have rv := (rc.2.1 ℂ (RamanujanSelberg.infinitePlaceEmbedding _ e') _).1 hM
    rw [CapelliOperators.cplx_set] at rv
    intro z
    rw [CapelliOperators.wt_inf hW hWt z, hw, hv]
    exact CapelliOperators.back (RamanujanSelberg.infinitePlaceEmbedding _ e') (fun z => ∏ a, (z + (u' a + (l' a : ℂ) / 2)))
      (fun z φ h => CapelliOperators.inf_of G rep CapelliOperators.cSub_lie _ (CapelliOperators.cplx_cap l' u') rv z h) z
end AutomorphicRepComparison
end
end
