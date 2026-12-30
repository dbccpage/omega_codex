import Gln.ArtinConjecture.GaloisFields.Families.ModelOperators.CoefficientCompatibility
set_option autoImplicit false
open CategoryTheory Matrix NumberField ArtinGalois.Fam ArtinGaloisProofs.ModelChainMapMatrices
open scoped Classical
noncomputable section
open DworkFamily.St (Ql)

set_option maxHeartbeats 800000 in
theorem ArtinGalois.Fam.ringOperatorsOfBaseChange_holds : ArtinGalois.Fam.RingOperatorsOfBaseChange := by
  unfold ArtinGalois.Fam.RingOperatorsOfBaseChange
  intro hN hO
  unfold ArtinGalois.Fam.FiniteModelOperatorsOverRing
  intro h1 h2 h3 h4 B D c W0 C hyp226 hNS hSp n χ f φ hfo hm hlev hcusp hsph hev hn1 hn2 I hI hfin hcpl hopen πU hπ
  obtain ⟨c1, hc1⟩ := hN h1 h2 h3 h4 B D c W0 C hyp226 hNS hSp n χ f φ hfo hm hlev hcusp hsph hev hn1 hn2 I hI hfin hcpl hopen πU hπ
  obtain ⟨c2, hc2⟩ := hO h1 h2 h3 h4 B D c W0 C hyp226 hNS hSp n χ f φ hfo hm hlev hcusp hsph hev hn1 hn2 I hI hfin hcpl hopen πU hπ
  refine ⟨max c1 c2, fun cc hcc => ?_⟩
  letI := imageRingAlgebra f
  obtain ⟨rkZ, dZ, hdd, hbd, aA, bA, ⟨hab⟩, ⟨hba⟩, natR⟩ := hc1 cc (le_of_max_le_left hcc)
  obtain ⟨hunit, opA, hcomm, bcR⟩ := hc2 cc (le_of_max_le_right hcc)
  let PA := PsiOf (fun w j => opA (Sum.inl (w, j))) (fun w => opA (Sum.inr (Sum.inl w))) (pOf D opA) (mOfOp D opA)
  let M : (InvertibleOperatorIndex D n ⊕ NilpotentOperatorIndex D n) ⊕ (PlaceOutsideLevel D n × Fin D.N) → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) (chS f).range :=
    fun x => mOf (aA ≫ PA x ≫ bA)
  refine ⟨rkZ, dZ, hdd, fun j => M (Sum.inl (Sum.inl j)), fun k => M (Sum.inl (Sum.inr k)), fun t => M (Sum.inr t),
    fun j => isCM_mOf_hom _, fun k => isCM_mOf_hom _, fun t => isCM_mOf_hom _, hbd, ?_, ?_⟩
  · intro x y
    have e : ∀ z, Sum.elim (Sum.elim (fun j => M (Sum.inl (Sum.inl j))) (fun k => M (Sum.inl (Sum.inr k))))
        (fun t => M (Sum.inr t)) z = M z := by
      rintro ((j | k) | t) <;> rfl
    simp only [e]
    have H : Homotopy ((aA ≫ PA y ≫ bA) ≫ (aA ≫ PA x ≫ bA)) ((aA ≫ PA x ≫ bA) ≫ (aA ≫ PA y ≫ bA)) :=
      (kH aA bA hba (PA y) (PA x)).trans ((Homotopy.ofEq (by rw [psi_comm opA hcomm y x])).trans
        (kH aA bA hba (PA x) (PA y)).symm)
    have h := chainHomotopic_mOf_of_homotopy _ _ H
    have e1 : mOf ((aA ≫ PA y ≫ bA) ≫ (aA ≫ PA x ≫ bA)) = fun i => M x i * M y i :=
      funext fun i => mOf_comp _ _ i
    have e2 : mOf ((aA ≫ PA x ≫ bA) ≫ (aA ≫ PA y ≫ bA)) = fun i => M y i * M x i :=
      funext fun i => mOf_comp _ _ i
    rw [e1, e2] at h
    exact h
  · intro R _ _ φR hφ ε hε mact hmact ψT ψU ψP ψM hok
    obtain ⟨a, b, ⟨hab'⟩, ⟨hba'⟩, nat⟩ := natR R φR hφ ε hε
    have bc := bcR R φR hφ ε hε mact hmact ψT ψU ψP ψM hok
    have key : ∀ x, a ≫ PsiOf ψT ψU ψP ψM x ≫ b = BaseChangedMatrixComplexHom dZ hdd φR (M x) (isCM_mOf_hom _) := fun x =>
      mOf_nat φR (aA ≫ PA x ≫ bA) (a ≫ PsiOf ψT ψU ψP ψM x ≫ b)
        (nat (PA x) (PsiOf ψT ψU ψP ψM x) (fun q y' y h => rel_psi opA hunit ψT ψU ψP ψM bc x q y' y h))
    refine ⟨b, bij_of a b hab' hba', fun j i => ?_, fun k i => ?_, fun t => ⟨?_⟩⟩
    · exact ((homotopyConj a b hba' (PsiOf ψT ψU ψP ψM (Sum.inl (Sum.inl j)))).homologyMap_eq i).trans
        (by rw [key (Sum.inl (Sum.inl j))])
    · exact ((homotopyConj a b hba' (PsiOf ψT ψU ψP ψM (Sum.inl (Sum.inr k)))).homologyMap_eq i).trans
        (by rw [key (Sum.inl (Sum.inr k))])
    · exact (homotopyConj a b hba' (PsiOf ψT ψU ψP ψM (Sum.inr t))).trans (Homotopy.ofEq (by rw [key (Sum.inr t)]))
