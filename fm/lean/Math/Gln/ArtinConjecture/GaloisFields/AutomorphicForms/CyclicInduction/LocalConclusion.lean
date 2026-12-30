import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalInduction.Statement
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicInduction.SumOfCharacters
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalConstants.ArtinRestriction
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.InductionLocalCompatibility
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Rep)
open LocalCorrespondence (lf)
open ArtinGalois.Fam

theorem sup_eq {B : Base} {D : Datum B} (A : F0 D) (K : Fld) (hω : ∀ g ∈ Gal K, A.ω g = 1) :
    K ⊔ A.Mt = K ⊔ A.M := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup (K ⊔ A.Mt), ← InfiniteGalois.fixedField_fixingSubgroup (K ⊔ A.M)]
  congr 1
  ext g
  rw [IntermediateField.fixingSubgroup_sup, IntermediateField.fixingSubgroup_sup, Subgroup.mem_inf, Subgroup.mem_inf]
  change g ∈ Gal K ∧ g ∈ Gal A.Mt ↔ g ∈ Gal K ∧ g ∈ Gal A.M
  rw [A.hMt, A.hM]
  constructor
  · rintro ⟨h1, h2, h3, -⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, h3, hω g h1⟩

theorem finrank_sup_of_omega_trivial (hF : ArtinGalois.Fam.CuspidalInduction.CompositumCyclicOfDegreeP) {B : Base} {D : Datum B} (A : F0 D) (K : Fld) [NumberField K]
    (hM : A.Mid K) (hω : ∀ g ∈ Gal K, A.ω g = 1) (L : Fld) [NumberField L] (h : K ≤ L) (hL : L = K ⊔ A.Mt) :
    letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
    FiniteDimensional K L ∧ Module.finrank K L = B.p := by
  obtain ⟨-, -, -, -, -, hc, -, -⟩ := hF B D A K hM hω
  obtain ⟨-, hfd, hrk, -⟩ := hc
  rw [← hL] at hfd hrk
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have : FiniteDimensional K L := FiniteDimensional.right ℚ K L
  refine ⟨this, ?_⟩
  have h1 := Module.finrank_mul_finrank ℚ K L
  have h2 : 0 < Module.finrank ℚ K := Module.finrank_pos
  rw [hrk, mul_comm (B.p)] at h1
  exact Nat.eq_of_mul_eq_mul_left h2 h1

theorem rev_lin {R : Type} [Field R] (b : R) : (X - C b : R[X]).reverse = 1 - C b * X := by
  rw [sub_eq_add_neg, ← C_neg, reverse_add_C]
  have : (X : R[X]).reverse = 1 := by
    have h := reverse_mul_X (1 : R[X])
    rw [one_mul] at h
    rw [h]
    simpa using reverse_C (1 : R)
  rw [this, natDegree_X, pow_one, C_neg, neg_mul, ← sub_eq_add_neg]

theorem rev_prod {ι R : Type} [CommSemiring R] [NoZeroDivisors R] (s : Finset ι) (f : ι → R[X]) :
    (∏ i ∈ s, f i).reverse = ∏ i ∈ s, (f i).reverse := by
  induction s using Finset.induction_on with
  | empty => simpa using reverse_C (1 : R)
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, reverse_mul_of_domain, ih]

theorem join (hF : ArtinGalois.Fam.CuspidalInduction.CompositumCyclicOfDegreeP) (h1 : ArtinGalois.Fam.InductionLocalCompatibility.WeakInductionComparison) (h2 : ArtinGalois.Fam.InductionLocalCompatibility.UnrSplit)
    (h3 : ArtinGalois.Fam.InductionLocalCompatibility.LocInd) (h4 : ArtinGalois.Fam.InductionLocalCompatibility.FrobInv) : ArtinGalois.Fam.CuspidalInduction.InducedFormUnramifiedAwayFromP := by
  intro ins B D A η hA K _ hM hω L _ hL χ hχ hpar φ hφ hAI
  have hKL : K ≤ L := hL ▸ le_sup_left
  obtain ⟨hfd, hrk⟩ := finrank_sup_of_omega_trivial hF A K hM hω L hKL hL
  letI := (IntermediateField.inclusion hKL).toRingHom.toAlgebra
  have hn : 0 < B.p := B.fp.out.pos
  have hWI := h1 K L hKL B.p hn χ hχ.1 φ hφ.1 hfd hrk hχ.2 hφ.2 hAI
  have hLM : L = K ⊔ A.M := hL.trans (sup_eq A K hω)
  obtain ⟨ar, ε, r, hr⟩ := ins.llc.2.2.1
  have hΦex : ∀ x : LocalCorrespondence.LF, ∃ Φ : x.W, LocalCorrespondence.LF.deg Φ = -1 := fun x => (ins.llc.2.1.1 x).2.2
  refine ⟨hφ, fun w hw => ?_⟩
  obtain ⟨ι, hι, wv, e, P, Vi, hov, hP, hind, hVi, i, hi, hch⟩ :=
    h3 ins B D A η hA K hM L hKL hLM χ hχ hpar w hw ar ε r hr
  obtain ⟨U, hUs, hUu, -⟩ := h2 _ _ Vi hVi
  have hl3 := ins.l3b K L hKL B.p hn χ hχ.1 φ hφ.1 hfd hWI w ι wv e hov ar ε r hr P hP Vi hind U hUs
  obtain ⟨⟨V, hV⟩, -, hsat⟩ := (ins.smo K B.p φ hn hφ).1 ar ε r hr w
  have hVs := hl3.2 V hV
  have hVu := unr_of_sum hVs hUu
  obtain ⟨Φ0, hΦ0⟩ := hΦex (lf w)
  have hroots : ∀ Φ : (lf w).W, LocalCorrespondence.LF.deg Φ = -1 → (V.ρ Φ).charpoly.roots = (V.ρ Φ0).charpoly.roots := by
    intro Φ hΦ
    rw [charpoly_sum hVs, charpoly_sum hVs]
    refine congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
    rw [val_indep (hUu j) (hΦ.trans hΦ0.symm)]
  refine ⟨⟨_, (hsat V _ hV).2 ⟨hVu, hroots⟩⟩, fun Pp f a hPp hf ha => ?_⟩
  have ha' := ((hsat V a hV).1 ha).2 Φ0 hΦ0
  obtain ⟨g, hg, -⟩ := ArtinGaloisProofs.e_loc3.img_ex hi Φ0
  set M := (ArtinGalois.Data.IndRep A.t (D.kF ⊔ A.M) (A.psiEta η) f⁻¹).val with hMdef
  set u : Fin B.p → ℂ := fun j => (U j).ρ Φ0 0 0 with hu
  have hQ : M.charpoly.map B.iC.toRingHom = ∏ j, (X - C (u j)) := by
    rw [hMdef, h4 B D A η hA K hM w hw i hi Φ0 g hΦ0 hg Pp f hPp hf, ← hch Φ0 g hΦ0 hg, charpoly_sum hUs]
  have hprod : (∏ j, (X - C (u j)) : ℂ[X]) = ((Finset.univ.val.map u).map (fun z => X - C z)).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
  have haeq : a = Finset.univ.val.map u := by
    rw [← ha', charpoly_sum hVs, hprod, roots_multiset_prod_X_sub_C]
  have hωf : A.ω f = 1 := hω f hf.1
  simp only [hωf, if_true, pow_one, Multiset.map_id']
  constructor
  · have hd := Matrix.det_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits (M.map B.iC.toRingHom).charpoly)
    rw [Matrix.charpoly_map, hQ, hprod, roots_multiset_prod_X_sub_C] at hd
    have e2 : B.iC.toRingHom M.det = (M.map B.iC.toRingHom).det := RingHom.map_det _ _
    rw [haeq, ← hd, ← e2]
    simp
  · have hM' : M.charpoly = ∏ j, (X - C (B.iC.symm (u j))) := by
      have := congrArg (Polynomial.map B.iC.symm.toRingHom) hQ
      rw [Polynomial.map_map] at this
      simp only [RingEquiv.symm_toRingHom_comp_toRingHom, Polynomial.map_id] at this
      rw [this, Polynomial.map_prod]
      simp
    rw [ArtinGalois.Fam.F0.Pol, ← hMdef, ← Matrix.reverse_charpoly, hM', rev_prod, haeq, hp, Multiset.map_map]
    rw [Finset.prod_eq_multiset_prod]
    congr 1
    refine Multiset.map_congr rfl fun j _ => ?_
    simp [rev_lin]

end ArtinGaloisProofs.InductionLocalCompatibility

theorem ArtinGalois.Fam.InductionLocalCompatibility.n_join_holds : ArtinGalois.Fam.InductionLocalCompatibility.N_join := by
  unfold ArtinGalois.Fam.InductionLocalCompatibility.N_join
  exact ArtinGaloisProofs.InductionLocalCompatibility.join
