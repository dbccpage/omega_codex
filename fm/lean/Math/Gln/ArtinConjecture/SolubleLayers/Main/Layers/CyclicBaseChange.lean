import Gln.ArtinConjecture.SolubleLayers.Main.Layers.GaloisTheory
import Gln.ArtinConjecture.SolubleLayers.Main.Layers.CyclicTowers
import Gln.ArtinConjecture.SolubleLayers.Main.Layers.CyclicStep
open NumberField
namespace ArtinSoluble.Main.Wide
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

set_option autoImplicit false

theorem cyc_of (I : In) {𝒜} (U : CyclicBaseChange.C.Wide.ClosedUnderCyclicExtension 𝒜) (o : CyclicBaseChange.C.ArthurClozelTotallyComplex 𝒜) (ha : ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k], k ≃+* F → 𝒜 k) :
    Step F ∧ ∀ σ : RamanujanSelberg.Form F, Sph σ.φ → HasTowerBaseChanges σ := by
  have ac := CyclicBaseChange.C.Wide.aC U o SolubleTowers.M.qe SolubleTowers.cmp SolubleTowers.twF
  have ia := CyclicBaseChange.C.Wide.infA_of_arthurClozel U SolubleTowers.M.I SolubleTowers.M.infO o SolubleTowers.M.qe SolubleTowers.cmp SolubleTowers.twF
  have bc (K : Type) [Field K] [NumberField K] [Algebra F K] (t : SolubleTowers.IsTower F K) := ArtinGaloisProofs.SolvableBaseChangeClauses.exists_baseChange_unramified I.main I.base.dict I.base.nearPar
    ((CyclicBaseChange.C.SolubleTransferFields.baseChange_all_of_admissible SolubleTowers.M.automorphicTransferInputs_holds SolubleTowers.M.I (SolubleTowers.modelsInAlgClosure_of_towers SolubleTowers.twF) (SolubleTowers.plD SolubleTowers.M.I) (CyclicBaseChange.C.Wide.aIt U ac ia SolubleTowers.twF) (SolubleTowers.wXa SolubleTowers.M.I)
      (CyclicBaseChange.C.Wide.bCt U SolubleTowers.M.I SolubleTowers.M.nonUnitaryLifts_holds ac ia) ac F K ha).1 t).2
  refine ⟨fun a ε r hL K _ _ _ gal pr σ φ θ hφ hθ => ?_, fun σ _ g hg M _ _ _ t => bc M t g hg.1⟩
  have sph : Sph σ.φ := by obtain ⟨_, π, _, h, -⟩ := hφ; exact h.2.2.mono fun _ h => h.imp fun _ h => h.1
  have := Fact.mk pr
  have := isCyclic_of_prime_card (IsGalois.card_aut_eq_finrank F K)
  obtain ⟨A, hA, ae, -⟩ := bc K ((I.base.towers F K K).2 (isSolvable_of_comm (IsCyclic.commGroup (α := K ≃ₐ[F] K)).mul_comm)) σ sph
  obtain ⟨X, hX⟩ := (I.main.comp a ε r hL K A hA.2).1
  have u : IsSum (single σ) := ⟨fun _ => rfl, fun _ => sph⟩
  have e : isobaricSumDatum (single σ) = cuspFormDatum σ := funext₂ fun v m => (ArtinGaloisProofs.SolvableBaseChangeClauses.isobaric_data_of_isSum u v m).trans (Fin.sum_univ_one _)
  exact ⟨A, X, hA, hX, LayerCyclicStep.main I.lent2 hL ac ia ha gal pr u hA (by rwa [e]) (LayerCyclicStep.ofSum_single hφ) hθ hX (I.main.small a ε r hL F _ _ u (LayerCyclicStep.ofSum_single hφ))⟩

theorem step_complex (I : In) [IsTotallyComplex F] : Step F :=
  (cyc_of I (𝒜 := CyclicBaseChange.C.TCx) ⟨fun C t _ r => t _ (r.comp (AutomorphicRepresentationsGL.incl C.le))⟩ (fun k k' _ _ d s σ η C p a _ => I.lent2.ac k k' d s σ η C p a)
    fun _ _ e _ h => ArtinGaloisProofs.SplitPlaceBaseChange.not_isReal_of_isTotallyComplex _ (h.comp e.symm.toRingHom)).1

theorem cyc (I : In) (o : CyclicBaseChange.C.ArthurClozelTotallyComplex Layer) (h : IsLayer F) : Step F ∧ ∀ σ : RamanujanSelberg.Form F, Sph σ.φ → HasTowerBaseChanges σ :=
  cyc_of I (CyclicBaseChange.C.Wide.closedUnderCyclicExtension_of_solvable fun k K _ _ _ _ s h => (isLayer_iff (.refl K)).1 (((isLayer_iff (.refl k)).2 h).step K s)) o fun _ _ e => (isLayer_iff e.symm).1 h

end ArtinSoluble.Main.Wide
