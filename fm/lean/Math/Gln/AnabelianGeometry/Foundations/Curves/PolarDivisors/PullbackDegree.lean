import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PolarDivisors.Lemmas

noncomputable section

open Classical

namespace PadicSections
namespace G
namespace DivisorDegreePullback

open PadicSections.B PadicSections.V PadicSections.G.PolarDivisorUniqueness PadicSections.G.DegreeOnePlaceSum₂ PlaceRestriction₂

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E]
  [IsScalarTower k F E]

theorem deg_pull [IsAlgClosed k] (hF : IsFunField k F) (hfin : FiniteDimensional F E)
    {ι : Type} {a : ι → F} {D : HDiv k F} {D' : HDiv k E} (hD : PDt a D)
    (hD' : PDt (fun i => algebraMap F E (a i)) D') :
    D'.deg = (Module.finrank F E : ℤ) * D.deg := by
  obtain ⟨hE, hfund⟩ := sum_ramificationIdx_places_eq_finrank k F E hF hfin
  obtain ⟨-, hunifF, hdivF, -, -, hdegF, -⟩ := PadicSections.V.CBaseT_base k F hF
  obtain ⟨-, hunifE, -, -, -, hdegE, -⟩ := PadicSections.V.CBaseT_base k E hE
  haveI : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.of_finite F E
  choose S e hS he hsum using hfund
  have hval : ∀ P W, W ∈ S P → D' W = (e P W : ℤ) * D P := fun P W hW =>
    val_pull hunifF hunifE hdivF hD hD' W P (e P W) (he P W hW).2
  have hover : ∀ P W, W ∈ S P → P = res (F := F) W := fun P W hW => by
    apply Subtype.ext
    have h1 := (hS P W).1 hW
    have h2 := res_over (F := F) (k := k) W
    unfold PlaceLiesOver₅ at h1 h2
    rw [← h1, ← h2]
  have hdisj : (D.support : Set (HPlace k F)).PairwiseDisjoint S := by
    intro P _ P' _ hne
    refine Finset.disjoint_left.2 fun W h1 h2 => hne ?_
    rw [hover P W h1, hover P' W h2]
  have hsub : D'.support ⊆ D.support.biUnion S := by
    intro W hW
    have hW0 := Finsupp.mem_support_iff.1 hW
    let P := res (F := F) W
    have hWS : W ∈ S P := (hS P W).2 (res_over W)
    rw [hval P W hWS] at hW0
    refine Finset.mem_biUnion.2 ⟨P, Finsupp.mem_support_iff.2 ?_, hWS⟩
    intro h0; apply hW0; rw [h0, mul_zero]
  rw [deg_one_sum hdegE, deg_one_sum hdegF, Finset.mul_sum,
    Finset.sum_subset hsub (fun W _ hW => Finsupp.notMem_support_iff.1 hW),
    Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Finset.sum_congr rfl fun W hW => hval P W hW, ← Finset.sum_mul, ← hsum P]
  push_cast
  ring
