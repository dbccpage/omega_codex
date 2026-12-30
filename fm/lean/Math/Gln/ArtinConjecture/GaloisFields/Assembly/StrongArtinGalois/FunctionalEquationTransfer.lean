import Gln.ArtinConjecture.GaloisFields.Assembly.StrongArtinGalois.ExactInduction
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.StrongArtinGaloisFamilies
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.InducedDatumApproximation ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction
open LocalCorrespondence (lf WD)
open DworkFamily.St (Fld AbsGaloisRat)

theorem local_tensor_parameter_sum_left {l : SymmetricPowerDeduction.Loc} {ι : Type} (s : Finset ι) (P : ι → l.Par) (C : l.Par) :
    SymmetricPowerDeduction.Loc.tenP (∑ i ∈ s, P i) C = ∑ i ∈ s, SymmetricPowerDeduction.Loc.tenP (P i) C := by
  refine Finset.induction_on s ?_ ?_
  · simp [SymmetricPowerDeduction.Loc.tenP]
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    simp [SymmetricPowerDeduction.Loc.tenP, Multiset.add_bind]

theorem local_tensor_parameter_sum_right {l : SymmetricPowerDeduction.Loc} {ι : Type} (s : Finset ι) (P : l.Par) (Q : ι → l.Par) :
    SymmetricPowerDeduction.Loc.tenP P (∑ i ∈ s, Q i) = ∑ i ∈ s, SymmetricPowerDeduction.Loc.tenP P (Q i) := by
  refine Finset.induction_on s ?_ ?_
  · simp [SymmetricPowerDeduction.Loc.tenP]
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    simp [SymmetricPowerDeduction.Loc.tenP, Multiset.add_bind, Multiset.bind_add]

theorem complex_tensor_parameter_sum_left {ι : Type} (s : Finset ι) (P : ι → ComplexParameter₅) (C : ComplexParameter₅) :
    tensorComplex (∑ i ∈ s, P i) C = ∑ i ∈ s, tensorComplex (P i) C := by
  refine Finset.induction_on s ?_ ?_
  · simp [tensorComplex]
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    simp [tensorComplex, Multiset.add_bind]

theorem complex_tensor_parameter_sum_right {ι : Type} (s : Finset ι) (P : ComplexParameter₅) (Q : ι → ComplexParameter₅) :
    tensorComplex P (∑ i ∈ s, Q i) = ∑ i ∈ s, tensorComplex P (Q i) := by
  refine Finset.induction_on s ?_ ?_
  · simp [tensorComplex]
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    simp [tensorComplex, Multiset.add_bind, Multiset.bind_add]

theorem real_tensor_parameter_sum_left {ι : Type} (s : Finset ι) (P : ι → RealParameter₄) (C : RealParameter₄) :
    tensorReal (∑ i ∈ s, P i) C = ∑ i ∈ s, tensorReal (P i) C :=
  local_tensor_parameter_sum_left (l := WeilDeligneTheory.locR) s P C

theorem real_tensor_parameter_sum_right {ι : Type} (s : Finset ι) (P : RealParameter₄) (Q : ι → RealParameter₄) :
    tensorReal P (∑ i ∈ s, Q i) = ∑ i ∈ s, tensorReal P (Q i) :=
  local_tensor_parameter_sum_right (l := WeilDeligneTheory.locR) s P Q

theorem sumEq_one {F : Type} [Field F] [NumberField F] (η : Fam F) {k : ℕ} (P : Fin k → Fam F)
    (h1 : ∀ v, (η.fin v).tr = ∑ i, ((P i).fin v).tr) (h2 : ∀ w hw, η.re w hw = ∑ i, (P i).re w hw)
    (h3 : ∀ w hw, η.co w hw = ∑ i, (P i).co w hw) :
    SumEq (fun o : Option (Fin 0) => o.elim η Fin.elim0) P := by
  refine ⟨fun v => ?_, fun w hw => ?_, fun w hw => ?_⟩ <;> rw [Fintype.sum_option, Fin.sum_univ_zero, add_zero]
  · exact h1 v
  · exact h2 w hw
  · exact h3 w hw

theorem functional_equation_of_family_iso (hO : Ops) (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec) (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (F : Type) [Field F]
    [NumberField F] {Z Z' : Fam F} (hiso : IsLocallyIsomorphicFamily Z Z') (hp : Poly Z) (hp' : Poly Z') (hfe : FamilySelfFunctionalEquation ε Z') : FamilySelfFunctionalEquation ε Z := by
  have hss := (((hO.1 a ε r hL F F).2.2.1 Z Z' Z Z).2.2 hiso).2.1
  refine (hO.2.2.2.2 a ε r hL F F).1 1 0 Z (fun _ => Z') Fin.elim0 ?_ hp (fun _ => ⟨hp', hfe⟩) (fun j => j.elim0)
  refine sumEq_one Z _ (fun v => ?_) (fun w hw => ?_) (fun w hw => ?_)
  · simp [hss.1 v]
  · simp [hss.2.1]
  · simp [hss.2.2]

end ArtinGaloisProofs.StrongArtinGaloisFamilies
