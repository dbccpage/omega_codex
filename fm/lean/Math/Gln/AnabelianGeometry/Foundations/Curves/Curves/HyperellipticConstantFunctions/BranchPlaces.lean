import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPlaces.Statements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticConstantFunctions.Basic

noncomputable section

open Polynomial Classical

namespace PadicSections
namespace K

universe u

theorem card_roots_eq_natDegree_of_squarefree {K : Type u} [Field K] [IsAlgClosed K] {f : K[X]} (hf : Squarefree f) :
    f.roots.toFinset.card = f.natDegree := by
  have hsep : f.Separable := PerfectField.separable_iff_squarefree.2 hf
  rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep), IsAlgClosed.card_roots_eq_natDegree]

theorem exists_branch_places_card_ge (hEx : CurvePointHasPlace.{u}) {K F : Type u} [Field K] [IsAlgClosed K] [Field F]
    [Algebra K F] {f : K[X]} {g : ℕ} (C : KCurve K F f) (hs : KSmooth f g) :
    ∃ Bs : Finset (B.HPlace K F), 2 * g + 1 ≤ Bs.card ∧ ∀ W ∈ Bs, ∃ r : K, C.IsFirstChartPoint W r 0 := by
  have hf0 : f ≠ 0 := fun h => by
    rcases hs.2.2.2 with e | e <;> simp [h] at e
  have hex : ∀ r : f.roots.toFinset, ∃ V : B.HPlace K F, C.IsFirstChartPoint V r.1 0 := fun r => by
    have hr := r.2
    rw [Multiset.mem_toFinset, mem_roots hf0, IsRoot.def] at hr
    exact (hEx K F f g C hs).1 r.1 0 (by rw [hr]; ring)
  let φ : f.roots.toFinset → B.HPlace K F := fun r => (hex r).choose
  have hφ : ∀ r, C.IsFirstChartPoint (φ r) r.1 0 := fun r => (hex r).choose_spec
  have hinj : Function.Injective φ := fun r r' e => by
    have h1 := (hφ r).1
    have h2 := (hφ r').1
    rw [e] at h1
    exact Subtype.ext (const_unique_of_valuation_sub_lt_one₃ _ h1 h2)
  refine ⟨Finset.univ.image φ, ?_, fun W hW => ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe,
      card_roots_eq_natDegree_of_squarefree hs.2.2.1]
    rcases hs.2.2.2 with e | e <;> omega
  · obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hW
    exact ⟨r.1, hφ r⟩

end K
end PadicSections

end
