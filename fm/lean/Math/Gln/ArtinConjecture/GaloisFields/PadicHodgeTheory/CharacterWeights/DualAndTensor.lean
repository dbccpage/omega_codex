import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CharacterWeights.HodgeTateWeights
import Gln.ArtinConjecture.GaloisFields.Families.GaloisAction.PlacesBelow
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.UnitImage.TotallyComplexComposite

set_option autoImplicit false
open DworkFamily.St
open ArtinGalois.Fam
open ArtinGalois.Data (LieOverSamePlace Over IsAbelianProPQuotient₂)
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.CharacterHodgeTateWeights

section gen
variable {p n : ℕ} [Fact p.Prime]

theorem res_comp (j : Qb →+* Ql p) (s : AbsGaloisRat) (γ : Γ p) :
    res (j.comp (s : Qb →+* Qb)) γ = s⁻¹ * res j γ * s :=
  AlgEquiv.ext fun x => (j.comp (s : Qb →+* Qb)).injective (by
    rw [res_spec']
    show γ (j (s x)) = j (s ((s⁻¹ * res j γ * s) x))
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply, res_spec'])

theorem ind_comp {j : Qb →+* Ql p} {P : Ideal Zb} (h : Ind j P) (s : AbsGaloisRat) :
    Ind (j.comp (s : Qb →+* Qb)) (s⁻¹ • P) := fun x => by
  rw [Ideal.mem_inv_pointwise_smul_iff, h]; rfl

theorem dec_conj {P : Ideal Zb} {g : AbsGaloisRat} (s : AbsGaloisRat) (h : g ∈ DecompositionGroupAt P) : s⁻¹ * g * s ∈ DecompositionGroupAt (s⁻¹ • P) := by
  have h' : g • P = P := h
  change (s⁻¹ * g * s) • (s⁻¹ • P) = s⁻¹ • P
  rw [mul_smul, mul_smul, smul_inv_smul, h']

theorem over_of_ind {j : Qb →+* Ql p} {P : Ideal Zb} (h : Ind j P) : Over p P := by
  obtain ⟨Q, m, q, hQ⟩ := (PadicHodge.trans p).ind j
  obtain rfl := ind_uniq h hQ
  exact ⟨m, q⟩

theorem mv {k : Fld} (fd : FiniteDimensional ℚ k) {s : AbsGaloisRat} {ρ ρ' : Rep p n} {j : Qb →+* Ql p} {P : Ideal Zb}
    (h : Ind j P) (hG : ∀ g ∈ Gal k, s⁻¹ * g * s ∈ Gal k) (hρ : ∀ g ∈ Gal k, ρ' g = ρ (s⁻¹ * g * s))
    (hd : IsDeRhamLocalRep (localGaloisSubgroup (j.comp (s : Qb →+* Qb)) k (s⁻¹ • P)) (pullbackToLocalGalois (j.comp (s : Qb →+* Qb)) ρ)) :
    IsDeRhamLocalRep (localGaloisSubgroup j k P) (pullbackToLocalGalois j ρ') ∧ ∀ M, HasHodgeTateWeightMultiset (localGaloisSubgroup (j.comp (s : Qb →+* Qb)) k (s⁻¹ • P))
      (pullbackToLocalGalois (j.comp (s : Qb →+* Qb)) ρ) 1 M → HasHodgeTateWeightMultiset (localGaloisSubgroup j k P) (pullbackToLocalGalois j ρ') 1 M := by
  obtain ⟨-, -, c, d, -⟩ := (PadicHodge.local_admissibility_laws p).res n (localGaloisSubgroup (j.comp (s : Qb →+* Qb)) k (s⁻¹ • P)) (localGaloisSubgroup j k P)
    (pullbackToLocalGalois (j.comp (s : Qb →+* Qb)) ρ) (pullbackToLocalGalois j ρ') 1 1 (open_loc k h fd)
    (fun g hg => by
      rw [inv_one, one_mul, mul_one, mem_locR_iff, res_comp]
      exact ⟨dec_conj s (mem_locR_iff.1 hg).1, hG _ (mem_locR_iff.1 hg).2⟩)
    (fun g hg => by
      simp only [inv_one, one_mul, mul_one, pullbackToLocalGalois, res_comp]
      exact hρ _ (mem_locR_iff.1 hg).2)
  refine ⟨c hd, fun M hM => ?_⟩
  have := (d ((PadicHodge.local_admissibility_laws p).hodgeTateOfDeRham _ _ _ hd)).2 1 M
  rw [one_mul] at this
  exact this.1 hM

theorem gl_fin_one_ext {x y : GL (Fin 1) (Ql p)} (h : x.val 0 0 = y.val 0 0) : x = y :=
  Units.ext (Matrix.ext fun i j => by fin_cases i; fin_cases j; exact h)

theorem gl_fin_one_mul_val (x y : GL (Fin 1) (Ql p)) : (x * y).val 0 0 = x.val 0 0 * y.val 0 0 := by
  simp [Units.val_mul, Matrix.mul_apply]

theorem gl_fin_one_mul_comm (x y : GL (Fin 1) (Ql p)) : x * y = y * x :=
  gl_fin_one_ext (by rw [gl_fin_one_mul_val, gl_fin_one_mul_val, mul_comm])

theorem deRham_hodgeTate_inv_character {H : Subgroup (Γ p)} {ρ τ : LocalGaloisMatrixFunction p 1} (e : ∀ g ∈ H, τ g = (ρ g)⁻¹) (hd : IsDeRhamLocalRep H ρ) :
    IsDeRhamLocalRep H τ ∧ ∀ γ a, HasHodgeTateWeightMultiset H ρ γ {a} → HasHodgeTateWeightMultiset H τ γ {-a} := by
  obtain ⟨-, d, t⟩ := (PadicHodge.local_admissibility_laws p).dual 1 H ρ τ fun g hg => by
    rw [e g hg]
    exact Matrix.ext fun i j => by fin_cases i; fin_cases j; rfl
  refine ⟨d hd, fun γ a h => ?_⟩
  have := (t ((PadicHodge.local_admissibility_laws p).hodgeTateOfDeRham _ _ _ hd)).2 γ _ h
  simp only [Multiset.map_singleton] at this
  exact this

theorem deRham_hodgeTate_mul_character {H : Subgroup (Γ p)} {ρ ρ' τ : LocalGaloisMatrixFunction p 1}
    (e : ∀ g ∈ H, (τ g).val 0 0 = (ρ g).val 0 0 * (ρ' g).val 0 0) (hd : IsDeRhamLocalRep H ρ) (hd' : IsDeRhamLocalRep H ρ') :
    IsDeRhamLocalRep H τ ∧ ∀ γ a b, HasHodgeTateWeightMultiset H ρ γ {a} → HasHodgeTateWeightMultiset H ρ' γ {b} → HasHodgeTateWeightMultiset H τ γ {a + b} := by
  obtain ⟨-, d, t⟩ := (PadicHodge.local_admissibility_laws p).tens 1 1 H ρ ρ' τ fun g hg => by
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, e g hg, Fin.fin_one_eq_zero]
  refine ⟨d hd hd', fun γ a b h h' => ?_⟩
  have := (t ((PadicHodge.local_admissibility_laws p).hodgeTateOfDeRham _ _ _ hd) ((PadicHodge.local_admissibility_laws p).hodgeTateOfDeRham _ _ _ hd')).2 γ _ _ h h'
  simp only [Multiset.singleton_bind, Multiset.map_singleton] at this
  exact this

end gen

end ArtinGaloisProofs.CharacterHodgeTateWeights
