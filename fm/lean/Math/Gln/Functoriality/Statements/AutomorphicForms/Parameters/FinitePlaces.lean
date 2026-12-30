import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.CasselmanStatements
import Gln.Functoriality.Statements.AutomorphicForms.IrreducibleQuotient.Main
import Gln.Functoriality.Statements.AutomorphicForms.ConstantTerm.Admissibility
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.FormalSumsMain
import Gln.Functoriality.Statements.ArchimedeanParameters.StandardModules
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.ClassDeterminesRepresentation
import Gln.Functoriality.Statements.RealGroups.PrincipalSeries.ImagesFinitelyGenerated
section
open NumberField Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open RamanujanSelberg (GK GLFin Pl IsAdelicModelComparison)
open LocalCorrespondence (lf)
namespace FinitePlaceParameters₃
variable {F : Type} [Field F] [NumberField F]

theorem data (P : ∀ n, AutomorphicRepresentation.Rep F n → Prop)
    (H : ∀ (r : ℕ) (m : Fin r → ℕ) (h : ∀ i, 0 < m i) (c : ∀ i, Cusp F (Fin (m i)))
      (V₀ V₁ W V : Submodule ℂ (Fa F (∑ i, m i))) (e : RamanujanSelberg.G F (∑ i, m i) ≃ₜ* GK F (∑ i, m i))
      (ρ : AutomorphicRepresentation.Rep F (∑ i, m i)), IsAdelicModelComparison e → IsIrreducibleAdelicSubquotient V₀ V₁ → V₁ ≤ InducedModule.globalInducedModule c → IsAdelicSubquotientIso V₀ V₁ W V →
      ρ.W = pl e W → ρ.V = pl e V → P _ ρ) (n : ℕ) (ρ : AutomorphicRepresentation.Rep F n) : P n ρ := by
  choose e he using RamanujanSelberg.exists_adelicModelComparison F
  obtain ⟨W, V, hW, hV, hR⟩ := V.CompactGroupComplements.setup (he n) ρ
  obtain ⟨r, m, h, π, V₀, V₁, hm, hI, hInd, hI1, hI2⟩ := AutomorphicRepComparison.V.convI F n W V hR
  subst h
  exact H r m hm π V₀ V₁ W V (e _) ρ (he _) hI (fun f hf => Submodule.subset_span (hInd f hf)) hI1 hW hV

theorem locs (k : AutomorphicHypotheses) {r : ℕ} {m : Fin r → ℕ} (h : ∀ i, 0 < m i) (c : ∀ i, Cusp F (Fin (m i)))
    (V₀ V₁ W V : Submodule ℂ (Fa F (∑ i, m i))) (e : RamanujanSelberg.G F (∑ i, m i) ≃ₜ* GK F (∑ i, m i))
    (ρ : AutomorphicRepresentation.Rep F (∑ i, m i)) (he : IsAdelicModelComparison e) (hI : IsIrreducibleAdelicSubquotient V₀ V₁) (hle : V₁ ≤ InducedModule.globalInducedModule c) (hO : IsAdelicSubquotientIso V₀ V₁ W V)
    (hW : ρ.W = pl e W) (hV : ρ.V = pl e V) (v : Pl F) :
    ∃ τ : LocalCorrespondence.Irr (lf v) (∑ i, m i), ρ.Loc v τ.π := by
  obtain ⟨p, g, hl, -⟩ := InducedModule.locFin F r m h c v V₀ V₁ (InducedModule.finSp F r m h c v) hI hle
  obtain ⟨τ, rfl⟩ := (k.gm.2.2 (lf v) _).1 p g
  exact ⟨τ, ((((k.e2 k.e0 F _ e he).2 W V).2.2 ρ hW hV).1 v _ _).2 ((isoP F _ V₀ V₁ W V hI hO).1 v _ _ hl)⟩

end FinitePlaceParameters₃

theorem tAf : TAf := by
  intro k a ε rec hL F _ _ n ρ
  refine FinitePlaceParameters₃.data (fun n ρ => ∃ φ, ρ.RecFin rec φ) ?_ n ρ
  intro r m h c V₀ V₁ W V e ρ he hI hle hO hW hV
  choose t ht using FinitePlaceParameters₃.locs k h c V₀ V₁ W V e ρ he hI hle hO hW hV
  exact ⟨⟨fun v => rec _ _ (t v), fun _ => 1⟩, fun v => ⟨t v, ht v, 1, by simp⟩⟩

end AutomorphicRepComparison
end
end
section
open NumberField Matrix
open NumberField.InfinitePlace
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepComparison
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open AutomorphicRepresentationsGL.BadulescuRenardClassification (PrincipalSeriesSubmodule₂)
open RamanujanSelberg (GK GLFin Pl IsAdelicModelComparison)
open LocalCorrespondence (lf)
open ArchimedeanWeilGroup.ArchStandardModuleDictionary (recAt_re recAt_co rv ex_co standardComplex_comp_conj)
namespace FinitePlaceParameters₃
variable {F : Type} [Field F] [NumberField F]

theorem recAt_of (hw : ArchimedeanWeilGroup.ArchimedeanWeilGroupFacts) (h0 : E0) (h2 : E2) {n : ℕ} (e : RamanujanSelberg.G F n ≃ₜ* GK F n) (ρ : AutomorphicRepresentation.Rep F n)
    (W V : Submodule ℂ (Fa F n)) (re : RP F → ArchimedeanWeilGroup.RealParameter₃) (co : CP F → ArchimedeanWeilGroup.ComplexParameter₄) (τ : F →+* ℂ)
    (a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)) (he : IsAdelicModelComparison e) (hW : ρ.W = pl e W) (hV : ρ.V = pl e V)
    (hR1 : ∀ h : (InfinitePlace.mk τ).IsReal, ArchimedeanWeilGroup.Cls a (ArchimedeanWeilGroup.trR (re ⟨_, h⟩)))
    (hC1 : ¬ (InfinitePlace.mk τ).IsReal → ArchimedeanWeilGroup.Cls a (ArchimedeanWeilGroup.trC (atK re co τ)))
    (hS : StdAt W V (.mk τ) re co) : ρ.RecAt τ a := by
  have hr := (((h2 h0 F n e he).2 W V).2.2 ρ hW hV).2.1
  by_cases hR : (InfinitePlace.mk τ).IsReal
  · rw [recAt_re _ _ _ hR, rv hr _ (AutomorphicRepresentationsGL.jR ⟨_, hR⟩) (RamanujanSelberg.AdelicModelIsomorphism.e_re he ⟨_, hR⟩)]
    exact ((hw.w3 F τ _ a n).1 (InfinitePlace.isReal_mk_iff.1 hR) _).2 ⟨_, hS.1 hR, hR1 hR⟩
  · have hI' := hC1 hR
    have c := InfinitePlace.not_isReal_iff_isComplex.1 hR
    have hc := fun R => (hw.w3 F τ _ a n).2 (fun q => hR (InfinitePlace.isReal_mk_iff.2 q)) R
    obtain ⟨E, cE, hE, ⟨t, hj⟩ | ⟨t, hj⟩⟩ := ex_co he τ hR
    · rw [recAt_co _ _ _ E cE hE, rv hr _ _ hj]
      refine (hc _).2 ⟨_, hS.2 c, ?_⟩
      rwa [AutomorphicRepComparison.atK, dif_neg hR, if_pos t] at hI'
    · rw [recAt_co _ _ _ E cE hE, rv hr _ _ hj]
      refine (hc _).2 ⟨_, standardComplex_comp_conj _ (hS.2 c), ?_⟩
      rwa [AutomorphicRepComparison.atK, dif_neg hR, if_neg t] at hI'

theorem dim_of {n : ℕ} {R : Set (GL (Fin n) ℝ → ℂ) → Prop} {φ : ArchimedeanWeilGroup.RealParameter₃} (h : ArchimedeanWeilGroup.IsStandardRealParameter R φ) : ArchimedeanWeilGroup.dimR φ = n := by
  obtain ⟨β, a, ε, h1, h2, rfl, h3⟩ := h
  have c : ∑ i, Fintype.card (β.B i) = n := by
    rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv β.blk), Fintype.card_fin]
  show ((Finset.univ.val.map a).map fun a => a.1.dim).sum = n
  rw [Multiset.map_map]
  exact (Finset.sum_congr rfl fun i _ => h1 i).symm.trans c

theorem card_of {n : ℕ} {R : Set (GL (Fin n) ℂ → ℂ) → Prop} {φ : ArchimedeanWeilGroup.ComplexParameter₄} (h : ArchimedeanWeilGroup.IsStandardComplexParameter R φ) :
    Multiset.card φ = n := by
  obtain ⟨a, -, rfl, -⟩ := h
  simp

theorem ex_a (hw : ArchimedeanWeilGroup.ArchimedeanWeilGroupFacts) (τ : F →+* ℂ) (n : ℕ) (re : RP F → ArchimedeanWeilGroup.RealParameter₃) (co : CP F → ArchimedeanWeilGroup.ComplexParameter₄)
    (hre : ∀ w, ArchimedeanWeilGroup.dimR (re w) = n) (hco : ∀ w, Multiset.card (co w) = n) :
    ∃ a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ), (∀ h : (InfinitePlace.mk τ).IsReal, ArchimedeanWeilGroup.Cls a (ArchimedeanWeilGroup.trR (re ⟨_, h⟩))) ∧
      (¬ (InfinitePlace.mk τ).IsReal → ArchimedeanWeilGroup.Cls a (ArchimedeanWeilGroup.trC (atK re co τ))) := by
  by_cases hR : (InfinitePlace.mk τ).IsReal
  · obtain ⟨a, ha⟩ := (hw.w3e.2.2.1 F τ n).1 (InfinitePlace.isReal_mk_iff.1 hR) _ (hre ⟨_, hR⟩)
    exact ⟨a, fun _ => ha, fun q => (q hR).elim⟩
  · have cd : Multiset.card (atK re co τ) = n := by
      rw [atK, dif_neg hR]
      split_ifs
      · exact hco _
      · simpa [AdmissibleField.In.cjC] using hco _
    obtain ⟨a, ha⟩ := (hw.w3e.2.2.1 F τ n).2 (fun q => hR (InfinitePlace.isReal_mk_iff.2 q)) _ cd
    exact ⟨a, fun h => (hR h).elim, fun _ => ha⟩

variable {r : ℕ} {m : Fin r → ℕ}

theorem std_re (hN : CasselmanJacquetNonvanishing) (hQ : CasselmanSubquotientIsQuotient) (hG : ConstituentContainsPrincipalSubquotient) (h : ∀ i, 0 < m i) (c : ∀ i, Cusp F (Fin (m i)))
    (V₀ V₁ : Submodule ℂ (Fa F (∑ i, m i))) (hI : IsIrreducibleAdelicSubquotient V₀ V₁) (hle : V₁ ≤ InducedModule.globalInducedModule c) (w : RP F) :
    ∃ φ, ArchimedeanWeilGroup.IsStandardRealParameter (SubquotientReceivesModule V₀ V₁ (jR w)) φ := by
  obtain ⟨e, u, N, Q, hq, hi, hM⟩ := (hG F r m h c V₀ V₁ hI hle).1 w
  obtain ⟨e', u', hrec⟩ := (hQ hN).1 _ e u N Q hq hi
  have gN : IsGK N := hi.1
  have gP : IsGK (PrincipalSeriesSubmodule₂ fun i => chR (e' i) (u' i)) := InducedModule.PrincipalSeriesImageFinGen.isGK_PR₂
  obtain ⟨N', hlt, gN', hN'⟩ := InducedModule.quotientMapComposition_holds ℝ _ _ (.id _) N Q (PrincipalSeriesSubmodule₂ fun i => chR (e' i) (u' i)) gP
    (fun φ hφ => ⟨fun k hk => (gN φ hφ).2.2.1 k hk, fun X => (gN φ hφ).2.2.2 X⟩) hrec
  obtain ⟨φ, -, β, a, ε, h1, h2, h3, h4⟩ := InducedModule.realStandardMapExists_holds _ e' u' N' hlt gN'
  exact ⟨φ, β, a, ε, h1, h2, h3, hM _ (hN' _ h4)⟩

theorem std_co (hN : CasselmanJacquetNonvanishing) (hQ : CasselmanSubquotientIsQuotient) (hA : ComplexPrincipalSeriesQuotientParameter) (hG : ConstituentContainsPrincipalSubquotient) (h : ∀ i, 0 < m i) (c : ∀ i, Cusp F (Fin (m i)))
    (V₀ V₁ : Submodule ℂ (Fa F (∑ i, m i))) (hI : IsIrreducibleAdelicSubquotient V₀ V₁) (hle : V₁ ≤ InducedModule.globalInducedModule c) (w : CP F) :
    ∃ φ, ArchimedeanWeilGroup.IsStandardComplexParameter (SubquotientReceivesModule V₀ V₁ (jC w)) φ := by
  obtain ⟨l, u, N, Q, hq, hi, hM⟩ := (hG F r m h c V₀ V₁ hI hle).2 w
  obtain ⟨l', u', hrec⟩ := (hQ hN).2 _ l u N Q hq hi
  have gN : IsGK N := hi.1
  have gP : IsGK (PrincipalSeriesSubmodule₂ fun i => chC (l' i) (u' i)) := InducedModule.PrincipalSeriesImageFinGen.isGK_PR₂
  obtain ⟨N', hlt, gN', hN'⟩ := InducedModule.quotientMapComposition_holds ℂ _ _ (.id _) N Q (PrincipalSeriesSubmodule₂ fun i => chC (l' i) (u' i)) gP
    (fun φ hφ => ⟨fun k hk => (gN φ hφ).2.2.1 k hk, fun X => (gN φ hφ).2.2.2 X⟩) hrec
  obtain ⟨φ, a, h1, h2, h3⟩ := hA _ l' u' N' hlt gN'
  exact ⟨φ, a, h1, h2, hM _ (hN' _ h3)⟩

end FinitePlaceParameters₃

theorem tAa : TAa := by
  intro k hN hQ hA hG a ε rec hL F _ _ n ρ
  refine FinitePlaceParameters₃.data (fun n ρ => ∃ φ, ρ.Rec rec φ) ?_ n ρ
  intro r m h c V₀ V₁ W V e ρ he hI hle hO hW hV
  choose t ht using FinitePlaceParameters₃.locs k h c V₀ V₁ W V e ρ he hI hle hO hW hV
  have A : ∀ w : RP F, ∃ φ, ArchimedeanWeilGroup.IsStandardRealParameter (SubquotientReceivesModule V₀ V₁ (jR w)) φ := FinitePlaceParameters₃.std_re hN hQ hG h c V₀ V₁ hI hle
  have B : ∀ w : CP F, ∃ φ, ArchimedeanWeilGroup.IsStandardComplexParameter (SubquotientReceivesModule V₀ V₁ (jC w)) φ := FinitePlaceParameters₃.std_co hN hQ hA hG h c V₀ V₁ hI hle
  choose re hre using A
  choose co hco using B
  have hS : ∀ w, StdAt W V w re co := fun w =>
    (isoP F _ V₀ V₁ W V hI hO).2 w re co ⟨fun h => hre ⟨w, h⟩, fun h => hco ⟨w, h⟩⟩
  have C := fun τ : F →+* ℂ => FinitePlaceParameters₃.ex_a ArchimedeanWeilGroup.wAll τ (∑ i, m i) re co (fun w => FinitePlaceParameters₃.dim_of (hre w)) (fun w => FinitePlaceParameters₃.card_of (hco w))
  choose b hb1 hb2 using C
  exact ⟨⟨fun v => rec _ _ (t v), b⟩, fun v => ⟨t v, ht v, 1, by simp⟩, fun τ =>
    FinitePlaceParameters₃.recAt_of ArchimedeanWeilGroup.wAll k.e0 k.e2 e ρ W V re co τ (b τ) he hW hV (hb1 τ) (hb2 τ) (hS _)⟩

end AutomorphicRepComparison
end
end
