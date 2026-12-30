import Mathlib
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ProPProjection.CrystallineRestriction

set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.CharacterProPProjection

open DworkFamily.St
open scoped Kronecker Matrix

variable {p : ℕ} [Fact p.Prime]

theorem isHodgeTateLocal_of_crystalline_restriction {Mf F' : Fld} {ν : Rep p 1} (hI : IsRep Mf ν) [FiniteDimensional ℚ Mf]
    (hMF : Mf ≤ F') {j : Qb →+* Ql p} {P : Ideal Zb} (hj : Ind j P) (hc : IsCrystallineRep (localGaloisSubgroup j F' P) (pullbackToLocalGalois j ν)) :
    PadicHodge.IsHodgeTateLocal (localGaloisSubgroup j Mf P) (pullbackToLocalGalois j ν) :=
  ((PadicHodge.local_admissibility_laws p).desc 1 _ _ _ (localGaloisSubgroup_mono (gal_mono hMF))
    (isRepL_pull hI (isOpen_localGaloisSubgroup₃ hj) (fun _ h => res_mem_gal_of_mem_localGaloisSubgroup h))).2
    ((PadicHodge.local_admissibility_laws p).hodgeTateOfDeRham _ _ _ ((PadicHodge.local_admissibility_laws p).cris_dR _ _ _ hc))

theorem ht_twist {Mf F'' : Fld} {ν : Rep p 1} {m : ℕ} (H : Hyp Mf ν m) [FiniteDimensional ℚ Mf]
    [FiniteDimensional ℚ F''] {j : Qb →+* Ql p} {P : Ideal Zb} (hj : Ind j P) (hF : Gal F'' ≤ CharacterCongruentOneSubgroup H.rep)
    (hνHT : PadicHodge.IsHodgeTateLocal (localGaloisSubgroup j Mf P) (pullbackToLocalGalois j ν)) {γ : Γ p} {k : ℤ}
    (hk : HasHodgeTateWeightMultiset (localGaloisSubgroup j Mf P) (pullbackToLocalGalois j ν) γ {k}) : HasHodgeTateWeightMultiset (localGaloisSubgroup j Mf P) (pullbackToLocalGalois j (proPPartChar m ν)) γ {k} := by
  have L := PadicHodge.local_admissibility_laws p
  have hFM : Gal F'' ≤ Gal Mf := hF.trans (UU_le_Gal H.rep)
  have oM : IsOpen (localGaloisSubgroup j Mf P : Set (Γ p)) := isOpen_localGaloisSubgroup₃ hj
  have o2 : IsOpen (localGaloisSubgroup j F'' P : Set (Γ p)) := isOpen_localGaloisSubgroup₃ hj
  have sub : localGaloisSubgroup j F'' P ≤ localGaloisSubgroup j Mf P := localGaloisSubgroup_mono hFM
  have rχ : IsContinuousRepOnOpenSubgroup (localGaloisSubgroup j Mf P) (pullbackToLocalGalois j (nearestRootInvChar m ν)) :=
    isRepL_pull (isRep_nearestRootInvChar H) oM (fun _ h => res_mem_gal_of_mem_localGaloisSubgroup h)
  have rχ2 : IsContinuousRepOnOpenSubgroup (localGaloisSubgroup j F'' P) (pullbackToLocalGalois j (nearestRootInvChar m ν)) :=
    isRepL_pull (isRep_nearestRootInvChar H) o2 (fun _ h => hFM (res_mem_gal_of_mem_localGaloisSubgroup h))
  have triv : ∀ g ∈ localGaloisSubgroup j F'' P, pullbackToLocalGalois j (nearestRootInvChar m ν) g = 1 := fun g hg => nearestRootInvChar_eq_one_of_mem H (hF (res_mem_gal_of_mem_localGaloisSubgroup hg))
  obtain ⟨c2, h2⟩ := L.unr 1 (localGaloisSubgroup j F'' P) (pullbackToLocalGalois j (nearestRootInvChar m ν)) rχ2 (fun g hg _ => triv g hg)
  have htl2 : PadicHodge.IsHodgeTateLocal (localGaloisSubgroup j F'' P) (pullbackToLocalGalois j (nearestRootInvChar m ν)) := L.hodgeTateOfDeRham _ _ _ (L.cris_dR _ _ _ c2)
  have htlM : PadicHodge.IsHodgeTateLocal (localGaloisSubgroup j Mf P) (pullbackToLocalGalois j (nearestRootInvChar m ν)) := (L.desc 1 _ _ _ sub rχ).2 htl2
  have hχM : HasHodgeTateWeightMultiset (localGaloisSubgroup j Mf P) (pullbackToLocalGalois j (nearestRootInvChar m ν)) γ {0} := by
    have := ((L.res 1 (localGaloisSubgroup j Mf P) (localGaloisSubgroup j F'' P) (pullbackToLocalGalois j (nearestRootInvChar m ν)) (pullbackToLocalGalois j (nearestRootInvChar m ν)) 1 1 o2
      (fun g hg => by simpa using sub hg) (fun g _ => by simp)).2.2.2.1 htlM).2 γ {0}
    rw [mul_one] at this
    exact this.2 (by simpa using h2 γ)
  have hτ : ∀ g ∈ localGaloisSubgroup j Mf P, (pullbackToLocalGalois j (proPPartChar m ν) g).val =
      Matrix.reindex finProdFinEquiv finProdFinEquiv ((pullbackToLocalGalois j ν g).val ⊗ₖ (pullbackToLocalGalois j (nearestRootInvChar m ν) g).val) := by
    intro g _
    ext a b
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
    simp [pullbackToLocalGalois, proPPartChar, Matrix.mul_apply]
    generalize (finProdFinEquiv.symm 0 : Fin 1 × Fin 1) = q
    obtain ⟨q1, q2⟩ := q
    rw [Subsingleton.elim q1 0, Subsingleton.elim q2 0]
  have T := (L.tens 1 1 (localGaloisSubgroup j Mf P) (pullbackToLocalGalois j ν) (pullbackToLocalGalois j (nearestRootInvChar m ν)) (pullbackToLocalGalois j (proPPartChar m ν)) hτ).2.2
    hνHT htlM
  have h3 := T.2 γ {k} {0} hk hχM
  simp only [Multiset.singleton_bind, Multiset.map_singleton, add_zero] at h3
  exact h3

theorem local_psi {Mf : Fld} {ν : Rep p 1} {m : ℕ} (H : Hyp Mf ν m) [FiniteDimensional ℚ Mf]
    {j : Qb →+* Ql p} {P : Ideal Zb} (hj : Ind j P) {f : Γ p → ℤ} (F' : Fld) (hMF : Mf ≤ F')
    (hFD : FiniteDimensional ℚ F') (hcop : Nat.Coprime ((Ine P ⊓ Gal F').relIndex (Ine P ⊓ Gal Mf)) p)
    (hcr : IsCrystallineRep (localGaloisSubgroup j F' P) (pullbackToLocalGalois j ν)) (hht : ∀ γ : Γ p, HasHodgeTateWeightMultiset (localGaloisSubgroup j Mf P) (pullbackToLocalGalois j ν) γ {f γ}) :
    ∃ F'' : Fld, Mf ≤ F'' ∧ FiniteDimensional ℚ F'' ∧
      Nat.Coprime ((Ine P ⊓ Gal F'').relIndex (Ine P ⊓ Gal Mf)) p ∧
      IsCrystallineRep (localGaloisSubgroup j F'' P) (pullbackToLocalGalois j (proPPartChar m ν)) ∧
      ∀ γ : Γ p, HasHodgeTateWeightMultiset (localGaloisSubgroup j Mf P) (pullbackToLocalGalois j (proPPartChar m ν)) γ {f γ} := by
  obtain ⟨F'', hFD'', hG⟩ := exists_fld F' (CharacterCongruentOneSubgroup H.rep) (isOpen_characterCongruentOneSubgroup H.rep)
  have hsub : Gal F'' ≤ CharacterCongruentOneSubgroup H.rep := hG ▸ inf_le_right
  have hsubF : Gal F'' ≤ Gal F' := hG ▸ inf_le_left
  have hMF'' : Mf ≤ F'' := by
    intro x hx
    rw [← InfiniteGalois.fixedField_fixingSubgroup F'']
    rw [IntermediateField.mem_fixedField_iff]
    intro σ hσ
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 (UU_le_Gal H.rep (hsub hσ)) x hx
  refine ⟨F'', hMF'', hFD'', ?_, ?_, fun γ => ht_twist H hj hsub (isHodgeTateLocal_of_crystalline_restriction H.rep hMF hj hcr) (hht γ)⟩
  · have hA : Ine P ⊓ Gal F' ≤ Ine P ⊓ Gal Mf := inf_le_inf_left _ (gal_mono hMF)
    have e1 : Ine P ⊓ Gal F'' = (Ine P ⊓ Gal F') ⊓ CharacterCongruentOneSubgroup H.rep := by rw [hG, inf_assoc]
    rw [e1, ← Subgroup.relIndex_mul_relIndex _ _ _ inf_le_left hA, Subgroup.inf_relIndex_left]
    exact Nat.Coprime.mul_left (coprime_relIndex H.rep _ (inf_le_right.trans (gal_mono hMF))) hcop
  · refine crys_congr' (ρ₁ := pullbackToLocalGalois j ν) (fun g hg => ?_) (crys_res' hcr (localGaloisSubgroup_mono hsubF) (isOpen_localGaloisSubgroup₃ hj))
    show ν (res j g) = ν (res j g) * nearestRootInvChar m ν (res j g)
    rw [nearestRootInvChar_eq_one_of_mem H (hsub (res_mem_gal_of_mem_localGaloisSubgroup hg)), mul_one]

end ArtinGaloisProofs.CharacterProPProjection
