import Gln.Functoriality.Statements.Statements.CompletedLFunctions.FactorisationConductorStatements
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.LocalConductor
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.GammaDecay
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.Contragredient
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.FormalSumsMain
import Gln.Functoriality.Statements.AutomorphicForms.CuspidalRepresentations.TransferCuspidality
open NumberField IsDedekindDomain Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory
namespace AdjointFactorisation
open CharactersWithLocalConditions (Fld)
open SymmetricPowerDeduction.Loc (tenP dualP parameterDim ParameterLFactorInv)
open WeilDeligneTheory (ptV locR)
open AdmissibleField.In (atEm tenC cjC)
open AutomorphicRepComparison (famC FamPar AutomorphicHypotheses)
open CompletedLFunctionResults
open AutomorphicRepresentation (Rep Fam)
open CompletedLFunctionTheory.LocalAdjointLifts (oneF)
open AutomorphicRepresentationsGL (restrictRealParameterToComplex RP CP plE)
variable {k : Fld} [NumberField k] {K : Type} [Field K] [NumberField K]
theorem unit_mem {l : SymmetricPowerDeduction.Loc} (L : l.Laws) {X : l.Par} (h : X ≠ 0) : (l.one, (0 : ℝ)) ∈ tenP X (dualP X) := by
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero h
  have h1 : (l.dual a.1, (0 : ℝ)) ∈ tenP ({(l.dual a.1, 0)} : l.Par) ({(l.one, 0)} : l.Par) := by
    rw [LocalAdjointLifts.tensorParameter_one₂ L]; simp
  have h2 : l.dual a.1 ∈ l.ten (l.dual a.1) l.one := by
    simp only [tenP, Multiset.singleton_bind, Multiset.mem_map] at h1
    obtain ⟨c, hc, e⟩ := h1
    simp only [Prod.mk.injEq] at e
    exact e.1 ▸ hc
  have h3 := L.frob _ _ _ h2
  rw [L.dual_dual] at h3
  simp only [tenP, dualP, Multiset.mem_bind, Multiset.mem_map]
  refine ⟨a, ha, _, ⟨a, ha, rfl⟩, l.one, h3, ?_⟩
  simp
def psF (φ : TotallyRealAndCMFunctoriality.Fam k) : TotallyRealAndCMFunctoriality.Fam k :=
  ⟨fun v => ((tenF φ (dualF φ)).fin v).erase ((WeilDeligneTheory.locOf (ptV k v)).one, 0),
   fun w => ((tenF φ (dualF φ)).re w).erase (locR.one, 0), fun w => ((tenF φ (dualF φ)).co w).erase (0, 0)⟩
theorem split (φ : TotallyRealAndCMFunctoriality.Fam k) (hf : ∀ v, φ.fin v ≠ 0) (hr : ∀ w, φ.re w ≠ 0) (hc : ∀ w, φ.co w ≠ 0) :
    tenF φ (dualF φ) = addFamily (psF φ) (oneF k) := by
  have e : ∀ {α : Type} [DecidableEq α] (s : Multiset α) (a : α), a ∈ s → s = s.erase a + {a} := fun s a h => by
    rw [add_comm, Multiset.singleton_add, Multiset.cons_erase h]
  have h1 : ∀ v, (tenF φ (dualF φ)).fin v = (addFamily (psF φ) (oneF k)).fin v := fun v =>
    @e _ _ _ _ (unit_mem (LocalCorrespondence.PairEpsilonFactors.laws _) (hf v))
  have h2 : ∀ v, (tenF φ (dualF φ)).re v = (addFamily (psF φ) (oneF k)).re v := fun v =>
    @e _ _ _ _ (unit_mem WeilDeligneTheory.laws_real (hr v))
  have h3 : ∀ v, (tenF φ (dualF φ)).co v = (addFamily (psF φ) (oneF k)).co v := fun v => by
    refine @e _ _ _ _ ?_
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero (hc v)
    simp only [tenF, dualF, tenC, Multiset.mem_bind, Multiset.mem_map]
    exact ⟨a, ha, (-a.1, -a.2), ⟨a, ha, rfl⟩, Prod.ext (add_neg_cancel _) (add_neg_cancel _)⟩
  have g : ∀ x y : TotallyRealAndCMFunctoriality.Fam k, x.fin = y.fin → x.re = y.re → x.co = y.co → x = y := fun x y a b c => by
    cases x; cases y; simp_all
  exact g _ _ (funext h1) (funext h2) (funext h3)
theorem re_ne {n : ℕ} (σ : k ≃+* K) {φ : Fam K n} {φ₀ : TotallyRealAndCMFunctoriality.Fam k} (hφ : FamPar σ φ φ₀) (n0 : 0 < n) (w : RP k) : φ₀.re w ≠ 0 := by
  intro z
  have c := Cv.card_of σ hφ w.1.embedding
  have h : (InfinitePlace.mk w.1.embedding).IsReal := by rw [InfinitePlace.mk_embedding]; exact w.2
  have e : (⟨_, h⟩ : RP k) = w := Subtype.ext (InfinitePlace.mk_embedding _)
  unfold atEm at c
  rw [dif_pos h, e, z] at c
  simp [restrictRealParameterToComplex] at c
  omega
theorem co_ne {n : ℕ} (σ : k ≃+* K) {φ : Fam K n} {φ₀ : TotallyRealAndCMFunctoriality.Fam k} (hφ : FamPar σ φ φ₀) (n0 : 0 < n) (w : CP k) : φ₀.co w ≠ 0 := by
  intro z
  have c := Cv.card_of σ hφ w.1.embedding
  have h : ¬ (InfinitePlace.mk w.1.embedding).IsReal := by
    rw [InfinitePlace.mk_embedding]; exact InfinitePlace.not_isReal_iff_isComplex.2 w.2
  have e : (⟨_, InfinitePlace.not_isReal_iff_isComplex.1 h⟩ : CP k) = w := Subtype.ext (InfinitePlace.mk_embedding _)
  unfold atEm at c
  rw [dif_neg h] at c
  split_ifs at c
  · rw [e, z] at c
    simp at c
    omega
  · rw [e, z] at c
    simp [cjC] at c
    omega
theorem fin_ne {n : ℕ} (kit : AutomorphicHypotheses) (σ : k ≃+* K) {φ : Fam K n} {φ₀ : TotallyRealAndCMFunctoriality.Fam k} (hφ : FamPar σ φ φ₀) (n0 : 0 < n) (v) : φ₀.fin v ≠ 0 := by
  intro z
  have c := Cv.dim_of kit σ hφ v
  rw [z] at c
  simp [parameterDim] at c
  omega
theorem infinitePlaceLFactor_addFamily (φ ψ : TotallyRealAndCMFunctoriality.Fam k) (w s) : InfinitePlaceLFactor (addFamily φ ψ) w s = InfinitePlaceLFactor φ w s * InfinitePlaceLFactor ψ w s := by
  unfold InfinitePlaceLFactor
  split_ifs with h
  · exact VerticalStripDecay.LR_add _ _ s
  · simp [LC, addFamily]
end AdjointFactorisation
theorem adjointFactorEveryField_holds : AdjointFactorEveryField := fun kit hF hA du dF dI dd a ε rec hL F _ _ n π φ φ' χ ψ B s hc hr hd ht hj => by
  obtain ⟨k, _, ⟨σ⟩⟩ := AutomorphicRepComparison.models.1 F
  obtain ⟨π₀, L⟩ := (AutomorphicRepComparison.cuspidalModelLifting_holds kit a ε rec hL k F σ n).1 π hc
  have n0 := hc.1
  have fφ := (L.rc φ).1 hr
  have D := dd k F σ n φ _ fφ
  have fd := D.1 φ' hd
  have fχ := D.2.2.2 n φ' _ χ fd ht
  have e := AdjointFactorisation.split (AutomorphicRepComparison.famC π₀) (AdjointFactorisation.fin_ne kit σ fφ n0) (AdjointFactorisation.re_ne σ fφ n0) (AdjointFactorisation.co_ne σ fφ n0)
  have fψ : AutomorphicRepComparison.FamPar σ ψ (AdjointFactorisation.psF (AutomorphicRepComparison.famC π₀)) :=
    ⟨fun v => LocalAdjointLifts.fin_adj hF σ v n0 _ _ _ _ (fφ.1 v) (congrFun (congrArg TotallyRealAndCMFunctoriality.Fam.fin e) _) (hj.1 v),
      fun τ => LocalAdjointLifts.inf_adj hA τ _ (AutomorphicRepComparison.TransferCuspidality₂.real_comp σ τ) _ _ n0 _ _ (fφ.2 τ) e (hj.2 τ)⟩
  refine ⟨fun v => ?_, fun w => ?_⟩
  · rw [(dF a ε rec hL k F σ B _ χ _ fχ v s).1, (dF a ε rec hL k F σ B _ ψ _ fψ v s).1, e]
    refine (VerticalStripDecay.finiteLFactor_familyAdd _ _ _ s).trans ?_
    congr 1
    rw [LocalConductor.finiteLFactor_oneFamily, AutomorphicRepComparison.FormalSumUnramified.residueCard_modelPlace_eq]
  · rw [((dI k F σ _ χ _ fχ).2.2.2 B s).1 w, ((dI k F σ _ ψ _ fψ).2.2.2 B s).1 w, e, AdjointFactorisation.infinitePlaceLFactor_addFamily, LocalConductor.infinitePlaceLFactor_oneFamily]
    have c : (w.comap σ.toRingHom).IsReal ↔ w.IsReal := InfinitePlace.isReal_comap_iff σ
    simp only [c]
end CompletedLFunctionTheory
end
