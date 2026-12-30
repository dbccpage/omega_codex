import Gln.ArtinConjecture.GaloisFields.Statements.SlopesAndWeights.SlopesAndUnitCriterion
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
set_option autoImplicit false
set_option linter.style.haveILetI false
open scoped Matrix
noncomputable section
namespace ArtinGaloisProofs.UnramifiedQuotientOnComponent
open DworkFamily.St ArtinGalois.Data ArtinGalois.Loc AutomorphyLiftingStatement

variable {p : ℕ} [Fact p.Prime]

theorem ht_uniq {n : ℕ} {H : Subgroup (Γ p)} {U : LocalGaloisMatrixFunction p n} {γ : Γ p} {M M' : Multiset ℤ}
    (h : HasHodgeTateWeightMultiset H U γ M) (h' : HasHodgeTateWeightMultiset H U γ M') : M = M' :=
  Multiset.ext.2 fun i => (h i).trans (h' i).symm

theorem res_conj (j : CharactersWithLocalConditions.Qb →+* AutomorphyLiftingStatement.Ql p) (γ g : Γ p) :
    DworkFamily.St.res ((γ : PadicAlgClosure p →+* PadicAlgClosure p).comp j) g = DworkFamily.St.res j (γ⁻¹ * g * γ) := by
  apply AlgEquiv.ext
  intro a
  apply ((γ : PadicAlgClosure p →+* PadicAlgClosure p).comp j).injective
  have e1 := PadicHodge.res_spec ((γ : PadicAlgClosure p →+* PadicAlgClosure p).comp j) g a
  have e2 := PadicHodge.res_spec j (γ⁻¹ * g * γ) a
  change ((γ : PadicAlgClosure p →+* PadicAlgClosure p).comp j) (PadicHodge.res ((γ : PadicAlgClosure p →+* PadicAlgClosure p).comp j) g a) =
    ((γ : PadicAlgClosure p →+* PadicAlgClosure p).comp j) (PadicHodge.res j (γ⁻¹ * g * γ) a)
  rw [e1]
  simp only [RingHom.comp_apply] at e2 ⊢
  rw [e2, AlgEquiv.mul_apply, AlgEquiv.mul_apply]
  simp

theorem ind_conj (j : CharactersWithLocalConditions.Qb →+* AutomorphyLiftingStatement.Ql p) (P : Ideal CharactersWithLocalConditions.Zb) (hj : DworkFamily.St.Ind j P) (γ : Γ p) :
    DworkFamily.St.Ind ((γ : PadicAlgClosure p →+* PadicAlgClosure p).comp j) P := fun x => by
  rw [hj x]
  simp only [RingHom.comp_apply]
  rw [show ((γ : PadicAlgClosure p →+* PadicAlgClosure p) (j x)) = γ (j x) from rfl, norm_gal]

theorem ht_all {n : ℕ} (k : CharactersWithLocalConditions.Fld) (P : Ideal CharactersWithLocalConditions.Zb) (U : AutomorphyLiftingStatement.Rep n (AutomorphyLiftingStatement.Ql p)) (Mw : (CharactersWithLocalConditions.Qb →+* AutomorphyLiftingStatement.Ql p) → Multiset ℤ)
    (hdR : ∀ j, DworkFamily.St.Ind j P → IsDeRhamLocalRep (localGaloisSubgroup j k P) (pullbackToLocalGalois j U) ∧ HasHodgeTateWeightMultiset (localGaloisSubgroup j k P) (pullbackToLocalGalois j U) 1 (Mw j))
    (j : CharactersWithLocalConditions.Qb →+* AutomorphyLiftingStatement.Ql p) (hj : DworkFamily.St.Ind j P) (γ : Γ p) :
    HasHodgeTateWeightMultiset (localGaloisSubgroup j k P) (pullbackToLocalGalois j U) γ (Mw ((γ : PadicAlgClosure p →+* PadicAlgClosure p).comp j)) := by
  set j' := (γ : PadicAlgClosure p →+* PadicAlgClosure p).comp j
  have hj' := ind_conj j P hj γ
  have hopen : IsOpen (localGaloisSubgroup j' k P : Set (Γ p)) := (hdR j' hj').1.1.1
  have hmem : ∀ g ∈ localGaloisSubgroup j' k P, γ⁻¹ * g * γ ∈ localGaloisSubgroup j k P := fun g hg => by
    rw [localGaloisSubgroup, Subgroup.mem_comap] at hg ⊢
    rw [← res_conj]; exact hg
  have hval : ∀ g ∈ localGaloisSubgroup j' k P, pullbackToLocalGalois j' U g = 1 * pullbackToLocalGalois j U (γ⁻¹ * g * γ) * 1⁻¹ := fun g _ => by
    simp only [one_mul, inv_one, mul_one, pullbackToLocalGalois]
    rw [res_conj]
  have hr := (PadicHodge.local_admissibility_laws p).res n (localGaloisSubgroup j k P) (localGaloisSubgroup j' k P) (pullbackToLocalGalois j U) (pullbackToLocalGalois j' U) 1 γ hopen hmem hval
  have hHTL := (PadicHodge.local_admissibility_laws p).hodgeTateOfDeRham n _ _ (hdR j hj).1
  have := ((hr.2.2.2.1 hHTL).2 1 (Mw j')).2 (hdR j' hj').2
  rwa [one_mul] at this

theorem stepAt_of_deRham {b κ : ℕ} (k : CharactersWithLocalConditions.Fld) (P : Ideal CharactersWithLocalConditions.Zb) (h : LocalLiftingRing.HodgeTateWeightFamily p) (ρ₁ ρ₂ : AutomorphyLiftingStatement.Rep (2 * b + 1) (Ol p))
    (h1 : PadicHodge.D.S k k P h ρ₁) (h2 : PadicHodge.D.S k k P h ρ₂) (hst : ArtinGalois.BEnd.StepAt k P b κ (gen ρ₁)) :
    ArtinGalois.BEnd.StepAt k P b κ (gen ρ₂) := by
  intro j hj γ
  have d1 : ∀ j, DworkFamily.St.Ind j P → IsDeRhamLocalRep (localGaloisSubgroup j k P) (pullbackToLocalGalois j (gen ρ₁)) ∧
      HasHodgeTateWeightMultiset (localGaloisSubgroup j k P) (pullbackToLocalGalois j (gen ρ₁)) 1 (h j) := h1.1.2
  have d2 : ∀ j, DworkFamily.St.Ind j P → IsDeRhamLocalRep (localGaloisSubgroup j k P) (pullbackToLocalGalois j (gen ρ₂)) ∧
      HasHodgeTateWeightMultiset (localGaloisSubgroup j k P) (pullbackToLocalGalois j (gen ρ₂)) 1 (h j) := h2.1.2
  have e : h ((γ : PadicAlgClosure p →+* PadicAlgClosure p).comp j) = ArtinGalois.Data.stepWeights b κ :=
    ht_uniq (d1 _ (ind_conj j P hj γ)).2 (hst _ (ind_conj j P hj γ) 1)
  rw [← e]
  exact ht_all k P (gen ρ₂) h d2 j hj γ

theorem connect_symm {n : ℕ} (k : CharactersWithLocalConditions.Fld) (P : Ideal CharactersWithLocalConditions.Zb) (ρ₁ ρ₂ : AutomorphyLiftingStatement.Rep n (Ol p))
    (hC : Connect k P ρ₁ ρ₂) : Connect k P ρ₂ ρ₁ := by
  obtain ⟨hred, h, E, R, ρ, I, hCR, hS1, hS2, x₁, x₂, hp1, hp2, 𝔭, hmin, h1, h2⟩ := hC
  exact ⟨fun g hg => ⟨(hred g hg).2, (hred g hg).1⟩, h, E, R, ρ, I, hCR, hS2, hS1, x₂, x₁, hp2, hp1, 𝔭, hmin, h2, h1⟩

theorem eps_mem (E : LocalLiftingRing.Cf p) (g : Γ p) (c : ℕ) : ((localCyclotomicCharacter g : PadicAlgClosure p) ^ c) ∈ LocalLiftingRing.OE E := by
  have e : (localCyclotomicCharacter g : PadicAlgClosure p) = algebraMap ℚ_[p] (PadicAlgClosure p) ((cyclotomicCharacter (PadicAlgClosure p) p g.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) := rfl
  refine pow_mem (LocalLiftingRing.mem_coefficientRing_iff.2 ⟨?_, ?_⟩) c
  · rw [e]; exact E.algebraMap_mem _
  · rw [e, PadicAlgCl.norm_extends]; exact PadicInt.norm_le_one _

end ArtinGaloisProofs.UnramifiedQuotientOnComponent
