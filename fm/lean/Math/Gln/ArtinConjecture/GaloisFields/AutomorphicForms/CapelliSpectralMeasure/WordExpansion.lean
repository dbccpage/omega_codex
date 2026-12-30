import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CapelliSpectralMeasure.ColumnDeterminant
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CapelliSmoothing
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements
variable {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ}

def capList (p : InfinitePlace k) (cj : Bool) (u : ℂ) : List (ℂ × List (LieAlgebraBasisIndex k r)) :=
  (Finset.univ : Finset (Equiv.Perm (Fin r))).toList.flatMap
    (fun σ => scale₃ (((σ.sign : ℤ) : ℂ)) (ColumnExpansionTerms p cj u σ (List.finRange r)))

lemma ev_flatMap {ι : Type} (l : List ι) (F : ι → List (ℂ × List (LieAlgebraBasisIndex k r))) (w : RamanujanSelberg.G k r → ℂ) (g : RamanujanSelberg.G k r) :
    ev (l.flatMap F) w g = (l.map fun i => ev (F i) w g).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.flatMap_cons, ev_append, ih, List.map_cons, List.sum_cons]

lemma capList_len (p : InfinitePlace k) (cj : Bool) (u : ℂ) : ∀ q ∈ capList (r := r) p cj u, q.2.length ≤ r := by
  intro q hq
  simp only [capList, List.mem_flatMap, scale₃, List.mem_map] at hq
  obtain ⟨σ, -, q', hq', rfl⟩ := hq
  simpa using length_le_of_mem_columnWords p cj u σ _ q' hq'

lemma cap_eq (p : InfinitePlace k) (cj : Bool) (u : ℂ) (j : ℕ) (w : RamanujanSelberg.G k r → ℂ) (hj : r ≤ j) (hw : HasContinuousRightDerivatives j w) :
    cap p cj u w = ev (capList p cj u) w := by
  funext g
  unfold cap RamanujanSelberg.capelli
  rw [capList, ev_flatMap, ← Finset.sum_map_toList]
  congr 1
  apply List.map_congr_left
  intro σ _
  rw [evalWords_scale, foldr_eq_evalWords_columnWords p cj u σ j w hw _ (by simpa using hj)]

end ArtinGaloisProofs.CapelliSmoothing
