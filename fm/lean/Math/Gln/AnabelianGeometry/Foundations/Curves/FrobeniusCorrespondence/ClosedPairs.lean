import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.FrobeniusCorrespondence.Clauses

noncomputable section

namespace PadicSections
namespace G
namespace HE

variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime] (D : Datum K)

def partnerGeneratingSet (e1 : D.Om → RatFuncZModClosure p) (t : D.Om) (H : Subgroup (GK K)) (k0 : Set D.Om)
    (S : Set (ValuationSubring K)) : Set (GK K × RatFuncZModGaloisGroup p) :=
  {q | q.1 ∈ H ∧ q.2 ∈ ConstantsFixingSubgroup₂ p D e1 k0 ∧ ∃ u ∈ D.PL, below u ∉ S ∧
      ∃ n, CPartner p D e1 t k0 q.1 u n q.2}

theorem partnerPairLimitSet_eq_iInter_closure (e1 : D.Om → RatFuncZModClosure p) (t : D.Om) (H : Subgroup (GK K)) (k0 : Set D.Om) :
    PartnerPairLimitSet p D e1 t H k0 = ⋂ (S : Set (ValuationSubring K)) (_ : S.Finite),
      closure (partnerGeneratingSet p D e1 t H k0 S) := rfl

theorem isClosed_partnerPairLimitSet (e1 : D.Om → RatFuncZModClosure p) (t : D.Om) (H : Subgroup (GK K)) (k0 : Set D.Om) :
    IsClosed (PartnerPairLimitSet p D e1 t H k0) := by
  rw [partnerPairLimitSet_eq_iInter_closure]
  exact isClosed_iInter fun S => isClosed_iInter fun _ => isClosed_closure

theorem partnerGeneratingSet_anti (e1 : D.Om → RatFuncZModClosure p) (t : D.Om) (H : Subgroup (GK K)) (k0 : Set D.Om)
    {S S' : Set (ValuationSubring K)} (h : S ⊆ S') :
    partnerGeneratingSet p D e1 t H k0 S' ⊆ partnerGeneratingSet p D e1 t H k0 S := by
  rintro q ⟨h1, h2, u, hu, hS, hr⟩
  exact ⟨h1, h2, u, hu, fun hm => hS (h hm), hr⟩

theorem map_mem_partnerPairLimitSet_of_continuous (e1 : D.Om → RatFuncZModClosure p) (t : D.Om) (H : Subgroup (GK K)) (k0 : Set D.Om)
    (f : GK K × RatFuncZModGaloisGroup p → GK K × RatFuncZModGaloisGroup p) (hf : Continuous f) (S0 : Set (ValuationSubring K))
    (hS0 : S0.Finite)
    (hg : ∀ S : Set (ValuationSubring K), S.Finite → S0 ⊆ S →
      ∀ q ∈ partnerGeneratingSet p D e1 t H k0 S, f q ∈ partnerGeneratingSet p D e1 t H k0 S) :
    ∀ q ∈ PartnerPairLimitSet p D e1 t H k0, f q ∈ PartnerPairLimitSet p D e1 t H k0 := by
  intro q hq
  rw [partnerPairLimitSet_eq_iInter_closure] at hq ⊢
  simp only [Set.mem_iInter] at hq ⊢
  intro S hS
  have hSS : (S ∪ S0).Finite := hS.union hS0
  have h1 := hq _ hSS
  have h2 : f q ∈ closure (f '' partnerGeneratingSet p D e1 t H k0 (S ∪ S0)) :=
    map_mem_closure hf h1 (fun x hx => Set.mem_image_of_mem f hx)
  have h3 : f '' partnerGeneratingSet p D e1 t H k0 (S ∪ S0) ⊆ partnerGeneratingSet p D e1 t H k0 S := by
    rintro _ ⟨x, hx, rfl⟩
    exact partnerGeneratingSet_anti p D e1 t H k0 Set.subset_union_left
      (hg _ hSS Set.subset_union_right x hx)
  exact closure_mono h3 h2

example : IsTopologicalGroup (GK K) := inferInstance
example : IsTopologicalGroup (RatFuncZModGaloisGroup p) := inferInstance

end HE
end G
end PadicSections

end
