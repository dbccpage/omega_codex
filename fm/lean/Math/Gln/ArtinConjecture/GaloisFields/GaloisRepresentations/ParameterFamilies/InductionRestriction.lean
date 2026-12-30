import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ParameterFamilies.ArchimedeanInduction
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ParameterFamilies.WeilDeligneInductionCongruence
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RankOne.LocalNorm
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ParameterInductionRestriction
open ArtinGalois.Par ArtinGalois.Aut ArtinGalois.AutomorphicParameterComparison
open LocalCorrespondence (lf WD)
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem ind_fin {φ' : Fam K} {φ : Fam F} {ψ' : AutomorphicRepresentation.Fam K φ'.n} {ψ : AutomorphicRepresentation.Fam F φ.n} (hF' : IsSameParameterFamily φ' ψ') (hF : IsSameParameterFamily φ ψ)
    (v : RamanujanSelberg.Pl F) :
    (∀ (ι : Type) [Fintype ι] (w : ι ≃ {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v}) (e : ∀ i, LocalCorrespondence.Ext (lf v) (lf (w i).1)),
      (∀ i, (e i).Over) → WD.IsInd e (fun i => φ'.fin (w i).1) (φ.fin v)) ↔
    ∀ [Fintype {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v}] (e : ∀ w : {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v}, LocalCorrespondence.Ext (lf v) (lf w.1)),
      (∀ w, (e w).Over) → WD.IsInd e (fun w => ψ'.fin w.1) (ψ.fin v) := by
  constructor
  · intro H I e he
    exact (ind_congr (fun w => hF'.1 w.1) (hF.1 v)).1 (H _ (Equiv.refl _) e he)
  · intro H ι I w e he
    letI := Fintype.ofEquiv ι w
    let e' : ∀ s : {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v}, LocalCorrespondence.Ext (lf v) (lf s.1) :=
      Equiv.piCongrLeft (fun s : {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v} => LocalCorrespondence.Ext (lf v) (lf s.1)) w e
    have e'w : ∀ i, e' (w i) = e i := fun i =>
      Equiv.piCongrLeft_apply_apply (fun s : {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v} => LocalCorrespondence.Ext (lf v) (lf s.1)) w e i
    have he' : ∀ s, (e' s).Over := fun s => by
      obtain ⟨i, rfl⟩ := w.surjective s
      rw [e'w]
      exact he i
    have h := ind_reindex w ((ind_congr (fun s => hF'.1 s.1) (hF.1 v)).2 (H e' he'))
    rw [show (fun i => e' (w i)) = e from funext e'w] at h
    exact h

theorem ind_main {φ' : Fam K} {φ : Fam F} {ψ' : AutomorphicRepresentation.Fam K φ'.n} {ψ : AutomorphicRepresentation.Fam F φ.n} (hF' : IsSameParameterFamily φ' ψ') (hF : IsSameParameterFamily φ ψ) :
    Ind φ' φ ↔ ψ'.Ind ψ := by
  unfold ArtinGalois.Par.Ind AutomorphicRepresentation.Fam.Ind
  refine and_congr (forall_congr' fun v => ind_fin hF' hF v) ?_
  exact ind_inf hF' hF

theorem res_main {φ : Fam F} {φ' : Fam K} (h : φ.n = φ'.n) {ψ : AutomorphicRepresentation.Fam F φ.n} {ψ' : AutomorphicRepresentation.Fam K φ.n}
    (hF : IsSameParameterFamily φ ψ) (hF' : IsSameParameterFamily φ' (h ▸ ψ')) : Res φ φ' ↔ ψ.Res ψ' := by
  obtain ⟨n', fin', re', co', dR, dC, unr⟩ := φ'
  change φ.n = n' at h
  subst h
  unfold ArtinGalois.Par.Res AutomorphicRepresentation.Fam.Res
  constructor
  · rintro ⟨_, hf, hi⟩
    refine ⟨fun v w e he => ?_, (res_inf hF hF' rfl).1 hi⟩
    have hv := ArtinGaloisProofs.e_r1.under_of_over e he
    subst hv
    exact (res_congr (hF.1 _) (hF'.1 w)).1 (hf w e he)
  · rintro ⟨hf, hi⟩
    exact ⟨rfl, fun w e he => (res_congr (hF.1 _) (hF'.1 w)).2 (hf _ w e he), (res_inf hF hF' rfl).2 hi⟩

end ArtinGaloisProofs.ParameterInductionRestriction

theorem ArtinGalois.EN.inductionComparisonReduction_holds : ArtinGalois.EN.InductionComparisonReduction := by
  unfold ArtinGalois.EN.InductionComparisonReduction ArtinGalois.AutomorphicParameterComparison.InductionRestrictionComparison
  intro _ F K _ _ _ _ _
  exact ⟨fun φ' φ ψ' ψ hF' hF => ArtinGaloisProofs.ParameterInductionRestriction.ind_main hF' hF,
    fun φ φ' h ψ ψ' hF hF' => ArtinGaloisProofs.ParameterInductionRestriction.res_main h hF hF'⟩
