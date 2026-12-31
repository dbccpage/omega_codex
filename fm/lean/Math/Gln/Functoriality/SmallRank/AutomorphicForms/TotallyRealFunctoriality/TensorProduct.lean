import Gln.Functoriality.SmallRank.Statements.CMFields.TensorSymmetricPowers
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.WeakTensorSatake
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.TrivialCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.ParameterOperations
import Gln.Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.ParameterAlgebra
open NumberField Filter
open scoped Classical
noncomputable section
namespace TotallyRealFunctoriality
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction SymmetricPowerDeduction.Loc
theorem tensorParameter_comm (x : Pt) (φ ψ : Par x) : tenP φ ψ = tenP ψ φ :=
  Z_inj LocalCoefficients.wlf.weil x (by funext t g; rw [z_tenP LocalCoefficients.wlf.weil, z_tenP LocalCoefficients.wlf.weil, mul_comm])
section
variable {F : Fld} [NumberField F]
theorem localParameter_singleton_unitaryCusp (v : AutomorphicTensorProduct.Pl F) (π : UC F) : LocalLanglandsCorrespondence.parI (ptV F v) {ofUnitaryCusp π} = π.1.2.par (ptV F v) :=
  Multiset.singleton_bind _ _
theorem realParameterOfSum_singleton_unitaryCusp (π : UC F) (w) : realParameterOfSum {ofUnitaryCusp π} w = π.1.2.parR w := Multiset.singleton_bind _ _
theorem unitary_singleton_unitaryCusp (π : UC F) : AutomorphicTensorProduct.Unit {ofUnitaryCusp π} := fun p hp => by
  rw [Multiset.mem_singleton.1 hp]; exact π.2.2
theorem rank_one' (π : UC F) : rank {ofUnitaryCusp π} = π.1.1 := by
  rw [rank, Multiset.map_singleton, Multiset.sum_singleton]; rfl
end
theorem c2g (S : SupercuspidalCorrespondenceExists) (hs : SmallExponentRigidity) (h3 : T3F) (hr : ReX) (hu : CMBaseChange.Uni)
    {F : Fld} [NumberField F] [tF : IsTotallyReal F] (π₁ : UC F) (Z B : Isob F) (uZ : AutomorphicTensorProduct.Unit Z)
    (w : IsWeakTensorProduct₂ {ofUnitaryCusp π₁} Z B) (T : TotallyRealAndCMFunctoriality.Tempered π₁) :
    AutomorphicTensorProduct.Unit B ∧ (∀ v, LocalLanglandsCorrespondence.parI (ptV F v) B = tenP (π₁.1.2.par (ptV F v)) (LocalLanglandsCorrespondence.parI (ptV F v) Z)) ∧
      ∀ w, realParameterOfSum B w = tenP (l := locR) (π₁.1.2.parR w) (realParameterOfSum Z w) := by
  have tr : IsTotallyRealOrCM₂ F := .inl tF
  have S' := hs S
  have tp : CMBaseChange.IsTemperedAlmostEverywhere₃ {ofUnitaryCusp π₁} := ((PolarisedDeformation.mm2.sph_ae' _).and (.of_forall T.1)).mono fun v h =>
    (S'.2 F (ofUnitaryCusp π₁) v π₁.2.2).2.2.2 (h.1 _ (Multiset.mem_singleton_self _)) |>.1 h.2
  have uB := hu F _ _ B (unitary_singleton_unitaryCusp π₁) uZ tp w
  have sm : ∀ (A : Isob F) (_ : AutomorphicTensorProduct.Unit A) (v : AutomorphicTensorProduct.Pl F), SymmetricPowerDeduction.Loc.Small (LocalLanglandsCorrespondence.parI (ptV F v) A) := fun A uA v a ha => by
    obtain ⟨ρ, hρ, m⟩ := Multiset.mem_bind.1 ha
    exact (S'.2 F ρ v (uA ρ hρ)).1 a m
  refine ⟨uB, fun v => ?_, fun u => ?_⟩
  · have e := (h3 (ptV F v) _ _ B tr (unitary_singleton_unitaryCusp π₁) uZ w).2.trans
      (congrArg sup (congrArg₂ tenP (localParameter_singleton_unitaryCusp v π₁) rfl))
    refine S'.1 _ _ _ (sm B uB v) (fun a ha => ?_) e
    obtain ⟨a', ha', b, hb, -, e⟩ := mem_tensorParameter.1 ha
    rw [e, T.1 v a' ha', zero_add]
    exact sm Z uZ v b hb
  · have := hr F _ _ B (unitary_singleton_unitaryCusp π₁) uZ uB w (fun u a ha => T.2.1 u a (by rwa [realParameterOfSum_singleton_unitaryCusp] at ha)) u
    rwa [realParameterOfSum_singleton_unitaryCusp] at this
theorem unit_and_parI_eq_tenP_of_temperedAE (S : SupercuspidalCorrespondenceExists) (hs : SmallExponentRigidity) (h3 : T3F) (h4 : TemperedEverywhereOfAlmostEverywhere) (hr : ReX) (hu : CMBaseChange.Uni)
    {F : Fld} [NumberField F] [tF : IsTotallyReal F] (π₁ π₂ : UC F) (B : Isob F)
    (w : IsWeakTensorProduct₂ {ofUnitaryCusp π₁} {ofUnitaryCusp π₂} B) (t : TotallyRealAndCMFunctoriality.IsTemperedAlmostEverywhere π₁) :
    AutomorphicTensorProduct.Unit B ∧ (∀ v, LocalLanglandsCorrespondence.parI (ptV F v) B = tenP (π₁.1.2.par (ptV F v)) (π₂.1.2.par (ptV F v))) ∧
      ∀ w, realParameterOfSum B w = tenP (l := locR) (π₁.1.2.parR w) (π₂.1.2.parR w) := by
  obtain ⟨a, b, c⟩ := c2g S hs h3 hr hu π₁ _ B (unitary_singleton_unitaryCusp π₂) w (h4 F π₁ (.inl tF) t)
  exact ⟨a, fun v => (b v).trans (congrArg _ (localParameter_singleton_unitaryCusp v π₂)), fun u => (c u).trans (congrArg _ (realParameterOfSum_singleton_unitaryCusp π₂ u))⟩
theorem c2 (S : SupercuspidalCorrespondenceExists) (h2 : TensorProductLocalParameters.T2) (hd : IsobaricUnitaryDecomposition) (hs : SmallExponentRigidity) (h3 : T3F) (h4 : TemperedEverywhereOfAlmostEverywhere) (hr : ReX) (hu : CMBaseChange.Uni) :
    TotallyRealAndCMFunctoriality.C2 := by
  intro F _ tF π₁ π₂
  have tr : IsTotallyRealOrCM₂ F := .inl tF
  obtain ⟨B, rk, sp, -⟩ := h2 F _ _ (unitary_singleton_unitaryCusp π₁) (unitary_singleton_unitaryCusp π₂)
  have w : IsWeakTensorProduct₂ {ofUnitaryCusp π₁} {ofUnitaryCusp π₂} B := ((PolarisedDeformation.mm2.sph_ae' _).and (PolarisedDeformation.mm2.sph_ae' _)).mono fun v h => (sp v trivial h.1 h.2).2
  have w' := PolarisedDeformation.hi.weakTensor_comm w
  obtain ⟨T, r, un, fin, re, -⟩ := hd S F B
  refine ⟨T, ?_, fun v => ?_, fun t => ?_⟩
  · rw [r, rk, rank_one', rank_one']
  · have e := (h3 (ptV F v) _ _ B tr (unitary_singleton_unitaryCusp π₁) (unitary_singleton_unitaryCusp π₂) w).2.trans
      (congrArg sup (congrArg₂ tenP (localParameter_singleton_unitaryCusp v π₁) (localParameter_singleton_unitaryCusp v π₂)))
    rw [fin]; exact e
  · have main : AutomorphicTensorProduct.Unit B ∧ (∀ v, LocalLanglandsCorrespondence.parI (ptV F v) B = tenP (π₁.1.2.par (ptV F v)) (π₂.1.2.par (ptV F v))) ∧
        ∀ w, realParameterOfSum B w = tenP (l := locR) (π₁.1.2.parR w) (π₂.1.2.parR w) := by
      rcases t with t | t
      · exact unit_and_parI_eq_tenP_of_temperedAE S hs h3 h4 hr hu π₁ π₂ B w t
      · obtain ⟨a, b, c⟩ := unit_and_parI_eq_tenP_of_temperedAE S hs h3 h4 hr hu π₂ π₁ B w' t
        exact ⟨a, fun v => (b v).trans (tensorParameter_comm _ _ _), fun u => (c u).trans (laws_real.tensorComm₂ _ _)⟩
    exact ⟨un main.1, fun v => (fin v).trans (main.2.1 v), fun u => (re u).trans (main.2.2 u)⟩
end TotallyRealFunctoriality
