import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.DecompositionGroup

noncomputable section

namespace PadicSections.G.LocalDegreeFormula

open HE PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory PadicSections.G.FrobeniusCongruenceExponent PadicSections.G.InertiaSubgroupAtPlace PadicSections.G.ValuationActionOrbits PadicSections.G.DecompositionInertiaConj

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] [CharP (Cl K) p]

theorem local_degree_eq_relIndex_mul (X N : Subgroup (GK K)) (hX : IsOpenGaloisSubgroup₂ X) (hN : IsOpenGaloisSubgroup₂ N) [hNn : N.Normal] (hNX : N ≤ X)
    (s : ClosureValuationSubring K) [Finite (IsLocalRing.ResidueField (below s))] :
    ee N s * dg p N s = (DecompositionSubgroupIn₂ N s).relIndex (DecompositionSubgroupIn₂ X s) * (ee X s * dg p X s) := by
  classical
  have hB := index_mul_frobeniusDegree (p := p) X N hX hN hNX s
  set D := DecompositionSubgroupIn₂ X s
  have hND : DecompositionSubgroupIn₂ N s ≤ D := fun n hn => ⟨hNX hn.1, hn.2⟩
  have hIX := is_le (p := p) X s
  let I' := (InertiaSubgroupIn₂ X s).subgroupOf D
  let Dn' := (DecompositionSubgroupIn₂ N s).subgroupOf D
  haveI hDn'n : Dn'.Normal := ⟨fun n hn g => by
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    exact ⟨hNn.conj_mem _ hn.1 _, ((DecompositionSubgroupIn₂ X s).mul_mem ((DecompositionSubgroupIn₂ X s).mul_mem g.2 (hND hn)) ((DecompositionSubgroupIn₂ X s).inv_mem g.2)).2⟩⟩
  have hM : (InertiaSubgroupIn₂ X s ⊔ DecompositionSubgroupIn₂ N s).subgroupOf D = I' ⊔ Dn' := Subgroup.subgroupOf_sup hIX hND
  rw [hM] at hB
  have h1 : (DecompositionSubgroupIn₂ N s).relIndex D = (DecompositionSubgroupIn₂ N s).relIndex (InertiaSubgroupIn₂ X s) * (I' ⊔ Dn').index := by
    have := Subgroup.relIndex_mul_index (H := Dn') (K := I' ⊔ Dn') le_sup_right
    rw [Subgroup.relIndex_sup_right, Subgroup.relIndex_subgroupOf hIX] at this
    exact this.symm
  have h2 : ee N s = (DecompositionSubgroupIn₂ N s).relIndex (InertiaSubgroupIn₂ X s) * ee X s := by
    have e1 : (DecompositionSubgroupIn₂ N s).relIndex (InertiaSubgroupIn₂ X s) = N.relIndex (InertiaSubgroupIn₂ X s) := by
      rw [← Subgroup.inf_relIndex_right, ← Subgroup.inf_relIndex_right (H := N)]
      congr 1
      ext g
      simp only [Subgroup.mem_inf]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, (hIX h.2).2⟩, h.2⟩⟩
    have e2 := Subgroup.relIndex_mul_relIndex (H := N ⊓ InertiaGroupAt s) (K := X ⊓ InertiaGroupAt s) (L := InertiaGroupAt s)
      (inf_le_inf_right _ hNX) inf_le_right
    rw [Subgroup.inf_relIndex_right, Subgroup.inf_relIndex_right] at e2
    have e3 : (N ⊓ InertiaGroupAt s).relIndex (X ⊓ InertiaGroupAt s) = N.relIndex (InertiaSubgroupIn₂ X s) := by
      rw [← Subgroup.inf_relIndex_right (H := N)]
      congr 1
      ext g
      simp only [Subgroup.mem_inf, InertiaSubgroupIn₂]
      tauto
    rw [e1, ee, ee, ← e2, e3]
  rw [h1, h2, ← hB]
  ring

theorem loc (H H'' : Subgroup (GK K)) (hH : IsOpenGaloisSubgroup₂ H) (hH'' : IsOpenGaloisSubgroup₂ H'') (hle : H'' ≤ H)
    (s : ClosureValuationSubring K) [Finite (IsLocalRing.ResidueField (below s))] :
    ee H'' s * dg p H'' s = (DecompositionSubgroupIn₂ H'' s).relIndex (DecompositionSubgroupIn₂ H s) * (ee H s * dg p H s) := by
  classical
  haveI := fin_index H'' hH''
  set N := H''.normalCore
  have hNo : IsOpenGaloisSubgroup₂ N := Subgroup.isOpen_of_isClosed_of_finiteIndex _
    (H''.normalCore_isClosed (H''.isClosed_of_isOpen hH''))
  have hNH : N ≤ H'' := H''.normalCore_le
  have a1 := local_degree_eq_relIndex_mul (p := p) H N hH hNo (hNH.trans hle) s
  have a2 := local_degree_eq_relIndex_mul (p := p) H'' N hH'' hNo hNH s
  have hD1 : DecompositionSubgroupIn₂ N s ≤ DecompositionSubgroupIn₂ H'' s := fun n hn => ⟨hNH hn.1, hn.2⟩
  have hD2 : DecompositionSubgroupIn₂ H'' s ≤ DecompositionSubgroupIn₂ H s := fun n hn => ⟨hle hn.1, hn.2⟩
  have a3 := Subgroup.relIndex_mul_relIndex (H := DecompositionSubgroupIn₂ N s) (K := DecompositionSubgroupIn₂ H'' s) (L := DecompositionSubgroupIn₂ H s) hD1 hD2
  have hne : (DecompositionSubgroupIn₂ N s).relIndex (DecompositionSubgroupIn₂ H'' s) ≠ 0 := by
    haveI := fin_index N hNo
    have : (DecompositionSubgroupIn₂ N s).relIndex (DecompositionSubgroupIn₂ H'' s) = N.relIndex (DecompositionSubgroupIn₂ H'' s) := by
      rw [← Subgroup.inf_relIndex_right, ← Subgroup.inf_relIndex_right (H := N)]
      congr 1
      ext g
      simp only [Subgroup.mem_inf]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, h.2⟩⟩
    rw [this]
    exact Subgroup.FiniteIndex.index_ne_zero (H := N.subgroupOf (DecompositionSubgroupIn₂ H'' s))
  rw [a2, ← a3] at a1
  have := a1.symm
  rw [mul_assoc] at this
  exact (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hne) this).symm

end PadicSections.G.LocalDegreeFormula
