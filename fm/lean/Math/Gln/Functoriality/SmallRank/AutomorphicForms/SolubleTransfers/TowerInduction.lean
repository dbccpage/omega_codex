import Gln.Functoriality.SmallRank.Assembly.SolubleTransfers.StatementComparison
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.FunctionalEquation
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTransfer.TrivialCharacter
open NumberField Filter Polynomial
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SolubleTowers
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (AllAutomorphicInduction)
namespace InductionAlongTowers
theorem hasAutomorphicInduction_of_unitary {k K : Fld} [NumberField k] [NumberField K] (h : k ≤ K) (H : AllAutomorphicInduction h) (B : Isob K) (u : AutomorphicTensorProduct.Unit B) : HasAutomorphicInduction h B := by
  induction B using Multiset.induction_on with
  | empty => exact TotallyRealFunctoriality.hasAutomorphicInduction_zero h
  | cons b B ih =>
    rw [← Multiset.singleton_add]
    exact TotallyRealFunctoriality.compatible_with_add (H b (u b (Multiset.mem_cons_self b B))) (ih fun π hπ => u π (Multiset.mem_cons_of_mem hπ))
theorem isWeakInduction_self {k : Fld} [NumberField k] (h : k ≤ k) (B : Isob k) : IsWeakAutomorphicInduction h B B := by
  rw [TotallyRealFunctoriality.isWeakInduction_iff_eulerPoly]
  exact .of_forall fun v => by
    simp only [show ov h v = {v} from BaseChangeAndInduction.LocalBaseChange₃.placesOver_refl₄ v, Finset.prod_singleton, show fd h v = 1 from BaseChangeAndInduction.LocalBaseChange₃.fd_refl v,
      show und h v = v from BaseChangeAndInduction.LocalBaseChange₃.placeUnder_refl₅ v, expand_one]
theorem go (AC : CyclicInductionAndBaseChange) (IA : CyclicTransferInfinitesimalCharacters) (F : TwF) (n : ℕ) (k K : Fld) (t : PrimeCyclicTowerLe n k K) : ∀ [NumberField k] [NumberField K] (h : k ≤ K), Adm k →
    ∀ B : Isob K, AutomorphicTensorProduct.Unit B → ∃ A : Isob k, AutomorphicTensorProduct.Unit A ∧ IsWeakAutomorphicInduction h B A ∧
      ∀ φ, isobaricInfinitesimalCharacter A φ = ∑ φ' ∈ Finset.univ.filter (fun φ' : K →+* ℂ => φ'.comp (incl h) = φ), isobaricInfinitesimalCharacter B φ' := by
  induction t with
  | refl n k =>
    intro _ _ h ad B u
    refine ⟨B, u, isWeakInduction_self h B, fun φ => ?_⟩
    have e : ∀ φ' : k →+* ℂ, φ'.comp (incl h) = φ' := fun _ => RingHom.ext fun _ => rfl
    simp only [e]
    rw [Finset.filter_eq' Finset.univ φ]
    simp
  | step n k k' k'' d s σ η C t hd ih =>
    intro _ _ h ad B u
    have hk := (F.1 n k k' t).1
    have ad' := (F.1 n k k' t).2.2.2.2.2 inferInstance ad
    obtain ⟨A', u', w', -⟩ := hasAutomorphicInduction_of_unitary C.le (AC k' k'' d s σ η C hd ad').1 B u
    obtain ⟨A, uA, wA, iA⟩ := ih hk ad A' u'
    have i' := (IA k' k'' d s σ η C hd ad' A' B u' u).2 w'
    refine ⟨A, uA, TotallyRealFunctoriality.isWeakInduction_trans wA w', fun φ => ?_⟩
    have cc : ∀ φ'' : k'' →+* ℂ, (φ''.comp (incl C.le)).comp (incl hk) = φ''.comp (incl h) := fun _ => RingHom.ext fun _ => rfl
    rw [iA φ, Finset.sum_congr rfl fun φ' _ => i' φ',
      ← Finset.sum_fiberwise_of_maps_to (g := fun φ'' : k'' →+* ℂ => φ''.comp (incl C.le))
        (t := Finset.univ.filter (fun φ' : k' →+* ℂ => φ'.comp (incl hk) = φ)) (fun φ'' hφ => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hφ ⊢
          rw [cc, hφ])]
    refine Finset.sum_congr rfl fun φ' hφ' => Finset.sum_congr ?_ fun _ _ => rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hφ'
    ext φ''
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun e => ⟨by rw [← cc, e, hφ'], e⟩, fun e => e.2⟩
end InductionAlongTowers
end SolubleTowers
