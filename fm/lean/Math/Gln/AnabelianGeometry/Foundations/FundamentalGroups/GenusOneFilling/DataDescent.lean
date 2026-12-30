import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOneFilling.Substatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOneFilling.ConjugationRelation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Restriction.Existence
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.GaloisOverBase
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Main
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.ReductionToSpecialization

noncomputable section

namespace PadicSections
namespace G
namespace GenusOneFreeBasis

open HR B
open Pointwise

theorem isClosed_ker_of_continuous₂ {E : Type} [Group E] [TopologicalSpace E] {Q : Type} [Group Q] [TopologicalSpace Q]
    [T2Space Q] (π : E →* Q) (hπc : Continuous π) : IsClosed (π.ker : Set E) := by
  have : (π.ker : Set E) = π ⁻¹' {1} := by ext x; simp
  rw [this]; exact isClosed_singleton.preimage hπc

theorem cuspFilling_datum_descends (hR : RestrictionKernelEqStabilizerClosure) (hP : FrobeniusRestrictsToSubtower) (hA : IsoDescendsToQuotient) (hK : MarkingMapsStabilizerClosure)
    (hM : MarkingDescendsToQuotient)
    {p l n m : ℕ} {K : Type} [Field K] (hkc : IsAlgClosed (kF (K := K) p)) (hln : (l : kF (K := K) p) ≠ 0)
    (hlp : l.Prime)
    {E E' : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [T2Space E']
    (π : E →* HE.GK K) (hπc : Continuous π) (c : Fin n → π.ker) (I : Finset (Fin n))
    (hCls : ∀ (e : E) (i : Fin n), ∃ f ∈ π.ker, MulAut.conj e • CuspGroupClosure c i = MulAut.conj f • CuspGroupClosure c i)
    (q : E →* E') (hqc : Continuous q) (hqs : Function.Surjective q)
    (hqk : q.ker = (Subgroup.normalClosure ((fun j => (c j : E)) '' (I : Set (Fin n)))).topologicalClosure)
    (π' : E' →* HE.GK K) (hπq : π'.comp q = π) (σ : Fin m → Fin n) (hσi : Function.Injective σ)
    (hσr : Set.range σ = (↑I : Set (Fin n))ᶜ) (hm : 1 ≤ m)
    (c' : Fin m → π'.ker) (hc' : ∀ k, (c' k : E') = q (c (σ k)))
    (u : ValuationSubring (HE.Cl K)) (d : ℕ) {L A : Type} [Field L] [Field A] [Algebra (kF (K := K) p) L]
    [Algebra L A] (S : Fin n → HPlace (kF (K := K) p) L)
    (al : towerGaloisGroup₂ (kF (K := K) p) L A l (Set.range S) ≃ₜ* π.ker)
    (ph : twT (kF (K := K) p) L A l (Set.range S) ≃+* twT (kF (K := K) p) L A l (Set.range S)) (e : E)
    (hD : GenusOneLevelSubgroup.GenusOneDatumAtPlace p l π c u d S al ph e) :
    ∃ (al' : towerGaloisGroup₂ (kF (K := K) p) L A l (Set.range (S ∘ σ)) ≃ₜ* π'.ker)
      (ph' : twT (kF (K := K) p) L A l (Set.range (S ∘ σ)) ≃+* twT (kF (K := K) p) L A l (Set.range (S ∘ σ))),
      GenusOneLevelSubgroup.GenusOneDatumAtPlace p l π' c' u d (S ∘ σ) al' ph' (q e) ∧
      (∀ x : twT (kF (K := K) p) L A l (Set.range (S ∘ σ)), ∃ y : twT (kF (K := K) p) L A l (Set.range S),
        (y : A) = (x : A) ∧ ((ph y : _) : A) = ((ph' x : _) : A)) ∧
      ∀ (s : towerGaloisGroup₂ (kF (K := K) p) L A l (Set.range S)) (s' : towerGaloisGroup₂ (kF (K := K) p) L A l (Set.range (S ∘ σ))),
        (∀ x : twT (kF (K := K) p) L A l (Set.range (S ∘ σ)), ∃ y : twT (kF (K := K) p) L A l (Set.range S),
          (y : A) = (x : A) ∧ ((s y : _) : A) = ((s' x : _) : A)) →
        ((al' s' : π'.ker) : E') = q ((al s : π.ker) : E) := by
  obtain ⟨hDeg, hC, hMk, hF, hKS, hFr, hRel⟩ := hD
  have hB : twBase (kF (K := K) p) L A l := ⟨hkc, hC.1, hC.2.2.2.2.1, hC.2.2.2.2.2, hlp, hln⟩
  have hSi : Function.Injective S := hC.2.2.1
  have : T2Space (HE.GK K) := krullTopology_t2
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
  obtain ⟨res, hres, hrc, hrs⟩ := RestrictionExistence₂.resEx_holds (kF (K := K) p) L A l (Set.range (S ∘ σ)) (Set.range S) hB
    (Set.range_comp_subset_range σ S)
  have hrk := hR (kF (K := K) p) L A l hB n m S σ hSi hσi res hres
  have hkk := hK (kF (K := K) p) L A l hB E π.ker (inferInstance) hFc n c S al hSi hMk
    (fun e i => by
      obtain ⟨f, hf, h⟩ := hCls e i
      exact ⟨⟨f, hf⟩, h⟩) I
  have hset : (⋃ (i : Fin n) (_ : i ∉ Set.range σ) (W : towerPlace (kF (K := K) p) L A l (Set.range S))
      (_ : W.1.comap (algebraMap L _) = (S i).1), (twStab W : Set (towerGaloisGroup₂ (kF (K := K) p) L A l (Set.range S)))) =
      ⋃ (i : Fin n) (_ : i ∈ I) (W : towerPlace (kF (K := K) p) L A l (Set.range S))
      (_ : W.1.comap (algebraMap L _) = (S i).1), (twStab W : Set (towerGaloisGroup₂ (kF (K := K) p) L A l (Set.range S))) := by
    simp only [hσr, Set.mem_compl_iff, Finset.mem_coe, not_not]
  rw [hset] at hrk
  have hNle : q.ker ≤ π.ker := by
    rw [hqk]
    refine (Subgroup.topologicalClosure_minimal _ ?_ hFc)
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨j, -, rfl⟩
    exact (c j).2
  have hmap : res.ker.map (π.ker.subtype.comp al.toMulEquiv.toMonoidHom) = q.ker ⊓ π.ker := by
    rw [hrk, hkk, ← hqk, inf_eq_left.2 hNle]
  have : IsGalois L (twT (kF (K := K) p) L A l (Set.range (S ∘ σ))) := tower_isGalois _ _ _ _ _
  have : IsGalois L (twT (kF (K := K) p) L A l (Set.range S)) := tower_isGalois _ _ _ _ _
  have : T2Space (towerGaloisGroup₂ (kF (K := K) p) L A l (Set.range (S ∘ σ))) := krullTopology_t2
  have : CompactSpace (towerGaloisGroup₂ (kF (K := K) p) L A l (Set.range S)) :=
    (galois_towerGroup_isProL (kF (K := K) p) L A l (Set.range S) hB).2.1
  obtain ⟨al', hal'⟩ := hA _ _ E E' π.ker π'.ker al res q hrc hrs hqc hFF hmap
  obtain ⟨ph', hF', hKS', hag⟩ := hP (kF (K := K) p) L A l hB n m S σ hSi hσi (p ^ d) ph hF hKS
  have hMk' := hM (kF (K := K) p) L A l hB E E' π.ker π'.ker q hqc hFc hFF n m c c' S σ hSi hσi hc' al al'
    res hres hal' hMk
  have hC' : IsHyperbolicCurveData (kF (K := K) p) L A 1 (S ∘ σ) := by
    refine ⟨hC.1, hC.2.1, hSi.comp hσi, ⟨Set.finite_range _, fun g hg => ?_⟩, hC.2.2.2.2⟩
    have hg1 : g = 1 := PicardReductionToSpecialisation.genus_uniq hg hC.2.1
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    have : 0 < (Set.range (S ∘ σ)).ncard := (Set.ncard_pos (Set.finite_range _)).2 (Set.range_nonempty _)
    rw [hg1]; omega
  refine ⟨al', ph', ⟨hDeg, hC', hMk', hF', hKS', by rw [hπq']; exact hFr, ?_⟩, hag, ?_⟩
  · exact frobenius_conj_relation_descends q al al' res hres hrs hal' ph ph' hF.2.2.1 hag e hRel
  · intro s s' hss
    have : res s = s' := by
      ext x
      obtain ⟨y, h1, h2⟩ := hss x
      exact (hres s x y h1).trans h2
    rw [← this]; exact hal' s

end GenusOneFreeBasis
end G
end PadicSections
