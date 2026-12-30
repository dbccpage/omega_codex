import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOneFiniteness.WitnessDatum
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOneFilling.DataDescent
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOneFilling.Restriction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOneFilling.Isomorphism
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOneFilling.Kernel
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOneFilling.Marking
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOneFilling.Automorphism
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOneFiniteness.FillingDescentLemmas

noncomputable section
open Pointwise
namespace PadicSections
namespace G
namespace FillingQuotientWitness
open B HR GenusOneLevelSubgroup MultiplicityOne₂ GenusOneFreeBasis

theorem witness_descends_to_filling_quotient {l n m : ℕ} {G E E' : Type} [Group G] [TopologicalSpace G] [T2Space G]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [T2Space E']
    (hl : l.Prime) (π : E →* G) (hπc : Continuous π) (c : Fin n → π.ker) (hKp : GenusZeroNumberField.Keeps π c)
    (σ : Fin m → Fin n) (hσ : Function.Injective σ)
    (q : E →* E') (hqc : Continuous q) (hqs : Function.Surjective q)
    (hqk : q.ker = (Subgroup.normalClosure ((fun j => (c j : E)) '' {j | j ∉ Set.range σ})).topologicalClosure)
    (π' : E' →* G) (hπq : π'.comp q = π) (c' : Fin m → π'.ker) (hc' : ∀ j, (c' j : E') = q (c (σ j)))
    (C : Cv l) (lab : Fin n → HPlace C.k C.L) (Q : ℕ)
    (al : towerGaloisGroup₂ C.k C.L C.A l (Set.range lab) ≃ₜ* π.ker)
    (ph : twT C.k C.L C.A l (Set.range lab) ≃+* twT C.k C.L C.A l (Set.range lab)) (e : E)
    (hW : FrobeniusMarkingWitness π c C (Set.range lab) lab Q al ph e) (hS : twHypS (Set.range (lab ∘ σ))) :
    ∃ (al' : towerGaloisGroup₂ C.k C.L C.A l (Set.range (lab ∘ σ)) ≃ₜ* π'.ker)
      (ph' : twT C.k C.L C.A l (Set.range (lab ∘ σ)) ≃+* twT C.k C.L C.A l (Set.range (lab ∘ σ))),
      FrobeniusMarkingWitness π' c' C (Set.range (lab ∘ σ)) (lab ∘ σ) Q al' ph' (q e) ∧
      (∀ s s', FrattiniFrame.IsRes l s s' → (al' s' : E') = q (al s : E)) ∧
      ∀ x : twT C.k C.L C.A l (Set.range (lab ∘ σ)), ∃ y : twT C.k C.L C.A l (Set.range lab),
        (y : C.A) = (x : C.A) ∧ ((ph y : _) : C.A) = ((ph' x : _) : C.A) := by
  obtain ⟨hinj, -, hhyp, hfrob, hfix, hmark, hrel⟩ := hW
  have hB : twBase C.k C.L C.A l :=
    ⟨C.hyp.1, C.hyp.2.2.2.2.1, C.hyp.2.2.2.2.2.1, C.hyp.2.2.2.2.2.2, hl, C.hyp.2.2.2.1⟩
  have hMk : IsInertiaMarking π.ker c l lab al := WitnessDescentFilling.mark_up hmark
  have hKS : KeepsS l lab ph := keeps_cusps_of_towerFrobenius_of_fixed lab Q ph hfrob hfix
  have hFc : IsClosed (π.ker : Set E) := isClosed_ker_of_continuous₂ π hπc
  have hπq' : ∀ x, π' (q x) = π x := fun x => DFunLike.congr_fun hπq x
  have hFF : π.ker.map q = π'.ker := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      rw [MonoidHom.mem_ker, hπq']; exact hx
    · intro hy
      obtain ⟨x, rfl⟩ := hqs y
      refine ⟨x, ?_, rfl⟩
      show π x = 1
      rw [← hπq']; exact hy
  set I : Finset (Fin n) := Finset.univ.filter (fun j => j ∉ Set.range σ) with hI
  have hIc : ((I : Finset (Fin n)) : Set (Fin n)) = {j | j ∉ Set.range σ} := by
    ext j; simp [hI]
  obtain ⟨res, hres, hrc, hrs⟩ := RestrictionExistence₂.resEx_holds C.k C.L C.A l (Set.range (lab ∘ σ)) (Set.range lab) hB
    (Set.range_comp_subset_range σ lab)
  have hrk := restrictionKernelEqStabilizerClosure_holds C.k C.L C.A l hB n m lab σ hinj hσ res hres
  have hkk := markingMapsStabilizerClosure_holds C.k C.L C.A l hB E π.ker (inferInstance) hFc n c lab al hinj hMk
    (WitnessDescentFilling.cls_of_keeps π c hKp) I
  rw [hIc] at hkk
  have hset : (⋃ (i : Fin n) (_ : i ∉ Set.range σ) (W : towerPlace C.k C.L C.A l (Set.range lab))
      (_ : W.1.comap (algebraMap C.L _) = (lab i).1), (twStab W : Set (towerGaloisGroup₂ C.k C.L C.A l (Set.range lab)))) =
      ⋃ (i : Fin n) (_ : i ∈ I) (W : towerPlace C.k C.L C.A l (Set.range lab))
      (_ : W.1.comap (algebraMap C.L _) = (lab i).1), (twStab W : Set (towerGaloisGroup₂ C.k C.L C.A l (Set.range lab))) := by
    simp only [hI, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hset] at hrk
  have hNle : q.ker ≤ π.ker := by
    rw [hqk]
    refine (Subgroup.topologicalClosure_minimal _ ?_ hFc)
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨j, -, rfl⟩
    exact (c j).2
  have hmap : res.ker.map (π.ker.subtype.comp al.toMulEquiv.toMonoidHom) = q.ker ⊓ π.ker := by
    rw [hrk, hkk, ← hqk, inf_eq_left.2 hNle]
  have : IsGalois C.L (twT C.k C.L C.A l (Set.range (lab ∘ σ))) := tower_isGalois _ _ _ _ _
  have : IsGalois C.L (twT C.k C.L C.A l (Set.range lab)) := tower_isGalois _ _ _ _ _
  have : T2Space (towerGaloisGroup₂ C.k C.L C.A l (Set.range (lab ∘ σ))) := krullTopology_t2
  have : CompactSpace (towerGaloisGroup₂ C.k C.L C.A l (Set.range lab)) :=
    (galois_towerGroup_isProL C.k C.L C.A l (Set.range lab) hB).2.1
  obtain ⟨al', hal'⟩ := isoDescendsToQuotient_holds _ _ E E' π.ker π'.ker al res q hrc hrs hqc hFF hmap
  obtain ⟨ph', hF', -, hag⟩ := FrobeniusRestrictsSubtower.frobeniusRestrictsToSubtower_holds C.k C.L C.A l hB n m lab σ hinj hσ Q ph hfrob hKS
  have hMk' := MarkingDescentQuotient.markingDescendsToQuotient_holds C.k C.L C.A l hB E E' π.ker π'.ker q hqc hFc hFF n m c c' lab σ
    hinj hσ hc' al al' res hres hal' hMk
  have hRel' := frobenius_conj_relation_descends q al al' res hres hrs hal' ph ph' hfrob.2.2.1 hag e hrel
  refine ⟨al', ph', ⟨hinj.comp hσ, rfl, hS, hF', fun j => WitnessDescentFilling.phFix_down ph ph' hag _ (hfix (σ j)),
    WitnessDescentFilling.mark_down hMk', hRel'⟩, fun s s' hss => ?_, hag⟩
  have : res s = s' := WitnessDescentFilling.res_eq_down (fun x => (hag x).imp fun _ h => h.1) s _ _ (hres s) hss
  rw [← this]; exact hal' s

end FillingQuotientWitness
end G
end PadicSections
