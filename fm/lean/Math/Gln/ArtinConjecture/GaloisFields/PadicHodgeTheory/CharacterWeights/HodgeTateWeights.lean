import Gln.ArtinConjecture.GaloisFields.Families.AxisWeight.Statements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.MainTheorems
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup

set_option autoImplicit false
open DworkFamily.St
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CharacterHodgeTateWeights
variable {p n : ℕ} [Fact p.Prime]

theorem mem_locR_iff {j : Qb →+* Ql p} {k : Fld} {P : Ideal Zb} {g : Γ p} :
    g ∈ localGaloisSubgroup j k P ↔ res j g ∈ DecompositionGroupAt P ∧ res j g ∈ Gal k := Iff.rfl

theorem open_loc {j : Qb →+* Ql p} {P : Ideal Zb} (k : Fld) (h : Ind j P) (fd : FiniteDimensional ℚ k) :
    IsOpen (localGaloisSubgroup j k P : Set (Γ p)) := ((PadicHodge.trans p).op P j k h fd).1

theorem res_spec' (j : Qb →+* Ql p) (γ : Γ p) (x : Qb) : j (res j γ x) = γ (j x) := PadicHodge.res_spec j γ x

theorem norm_gam (γ : Γ p) (y : Ql p) : ‖γ y‖ = ‖y‖ := by
  rw [← PadicAlgCl.spectralNorm_eq, ← PadicAlgCl.spectralNorm_eq]
  simp only [spectralNorm, minpoly.algEquiv_eq]

theorem res_left (γ0 : Γ p) (j : Qb →+* Ql p) (g : Γ p) :
    res ((γ0 : Ql p →+* Ql p).comp j) g = res j (γ0⁻¹ * g * γ0) :=
  AlgEquiv.ext fun x => ((γ0 : Ql p →+* Ql p).comp j).injective (by
    rw [res_spec']
    simp only [RingHom.coe_comp, Function.comp_apply]
    rw [res_spec', AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.aut_inv]
    exact (γ0.apply_symm_apply _).symm)

theorem ind_left {j : Qb →+* Ql p} {P : Ideal Zb} (h : Ind j P) (γ0 : Γ p) :
    Ind ((γ0 : Ql p →+* Ql p).comp j) P := fun x => by
  rw [h x]
  show _ ↔ ‖γ0 (j x)‖ < 1
  rw [norm_gam]

theorem ht_left {k : Fld} (fd : FiniteDimensional ℚ k) {ρ : Rep p n} {j : Qb →+* Ql p} {P : Ideal Zb}
    (hj : Ind j P) (hd : IsDeRhamLocalRep (localGaloisSubgroup j k P) (pullbackToLocalGalois j ρ)) (γ0 : Γ p) :
    IsDeRhamLocalRep (localGaloisSubgroup ((γ0 : Ql p →+* Ql p).comp j) k P) (pullbackToLocalGalois ((γ0 : Ql p →+* Ql p).comp j) ρ) ∧
    ∀ M, HasHodgeTateWeightMultiset (localGaloisSubgroup j k P) (pullbackToLocalGalois j ρ) γ0 M ↔
      HasHodgeTateWeightMultiset (localGaloisSubgroup ((γ0 : Ql p →+* Ql p).comp j) k P) (pullbackToLocalGalois ((γ0 : Ql p →+* Ql p).comp j) ρ) 1 M := by
  obtain ⟨-, -, c, d, -⟩ := (PadicHodge.local_admissibility_laws p).res n (localGaloisSubgroup j k P) (localGaloisSubgroup ((γ0 : Ql p →+* Ql p).comp j) k P) (pullbackToLocalGalois j ρ)
    (pullbackToLocalGalois ((γ0 : Ql p →+* Ql p).comp j) ρ) 1 γ0 (open_loc k (ind_left hj γ0) fd)
    (fun g hg => by
      rw [mem_locR_iff] at hg ⊢
      rw [← res_left]; exact hg)
    (fun g _ => by simp [pullbackToLocalGalois, res_left])
  refine ⟨c hd, fun M => ?_⟩
  have := (d ((PadicHodge.local_admissibility_laws p).hodgeTateOfDeRham _ _ _ hd)).2 1 M
  rwa [one_mul] at this

theorem ht_unique {H : Subgroup (Γ p)} {ρ : LocalGaloisMatrixFunction p n} {γ : Γ p} {M M' : Multiset ℤ}
    (h : HasHodgeTateWeightMultiset H ρ γ M) (h' : HasHodgeTateWeightMultiset H ρ γ M') : M = M' :=
  Multiset.ext.2 fun i => (h i).trans (h' i).symm

theorem ht_one {H : Subgroup (Γ p)} {ρ : LocalGaloisMatrixFunction p 1} (h : IsDeRhamLocalRep H ρ) (γ : Γ p) : ∃ a : ℤ, HasHodgeTateWeightMultiset H ρ γ {a} := by
  obtain ⟨-, h⟩ := (PadicHodge.local_admissibility_laws p).hodgeTateOfDeRham 1 H ρ h
  obtain ⟨M, m1, m2⟩ := h γ
  obtain ⟨a, rfl⟩ := Multiset.card_eq_one.1 m1
  exact ⟨a, m2⟩

theorem ind_uniq {j : Qb →+* Ql p} {P Q : Ideal Zb} (h : Ind j P) (h' : Ind j Q) : P = Q :=
  Ideal.ext fun x => (h x).trans (h' x).symm

def kOf (k : Fld) (ρ : Rep p 1) (σ : Qb →+* Ql p) : ℤ :=
  if h : ∃ a : ℤ, ∃ P, Ind σ P ∧ HasHodgeTateWeightMultiset (localGaloisSubgroup σ k P) (pullbackToLocalGalois σ ρ) 1 {-a} then h.choose else 0

theorem kOf_spec {k : Fld} {ρ : Rep p 1} {σ : Qb →+* Ql p} {P : Ideal Zb} {a : ℤ} (hP : Ind σ P)
    (h : HasHodgeTateWeightMultiset (localGaloisSubgroup σ k P) (pullbackToLocalGalois σ ρ) 1 {-a}) : kOf k ρ σ = a := by
  have ex : ∃ a : ℤ, ∃ P, Ind σ P ∧ HasHodgeTateWeightMultiset (localGaloisSubgroup σ k P) (pullbackToLocalGalois σ ρ) 1 {-a} := ⟨a, P, hP, h⟩
  rw [kOf, dif_pos ex]
  obtain ⟨Q, hQ, hh⟩ := ex.choose_spec
  obtain rfl := ind_uniq hQ hP
  have := ht_unique hh h
  rw [Multiset.singleton_inj] at this
  exact neg_inj.1 this

theorem part1 {k : Fld} (fd : FiniteDimensional ℚ k) {ρ : Rep p 1} {j : Qb →+* Ql p} {P : Ideal Zb}
    (hj : Ind j P) (hd : IsDeRhamLocalRep (localGaloisSubgroup j k P) (pullbackToLocalGalois j ρ)) (γ : Γ p) :
    HasHodgeTateWeightMultiset (localGaloisSubgroup j k P) (pullbackToLocalGalois j ρ) γ {-(kOf k ρ ((γ : Ql p →+* Ql p).comp j))} := by
  obtain ⟨d', e⟩ := ht_left fd hj hd γ
  obtain ⟨a, ha⟩ := ht_one d' 1
  have hk : kOf k ρ ((γ : Ql p →+* Ql p).comp j) = -a :=
    kOf_spec (ind_left hj γ) (by rw [neg_neg]; exact ha)
  rw [hk, neg_neg]
  exact (e _).2 ha

end ArtinGaloisProofs.CharacterHodgeTateWeights
