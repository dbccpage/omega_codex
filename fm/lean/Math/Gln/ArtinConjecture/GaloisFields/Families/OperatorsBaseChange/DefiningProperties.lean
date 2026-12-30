import Gln.ArtinConjecture.GaloisFields.Families.OperatorsBaseChange.HeckeOperators
set_option autoImplicit false
open CategoryTheory Matrix NumberField
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.OperatorsCoefficientChange
open ArtinGalois.Fam
open DworkFamily.St (Ql)

variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} {W0 : BasicWeightData D} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p} {cc : ℕ}
  {I : ℕ → Ideal (chS f).range}

theorem Lev.form_of_reducesToOperators (L : Lev W0 f cc)
    (hI : ∀ (m : ℕ) (a : (chS f).range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m)
    {ψ : (letI := imageRingAlgebra f; TwistedWeightCochains (R := (chS f).range) c W0 n cc (epsA f) ⟶ TwistedWeightCochains (R := (chS f).range) c W0 n cc (epsA f))}
    {ψm : ∀ m, FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aI f I m) cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aI f I m) cc)}
    (hψ : ReducesToOperators I ψ ψm) (Rs : Finset (FiniteAdelicGL₁₁ D))
    (a : FiniteAdelicGL₁₁ D → (letI := imageRingAlgebra f; MaW D c (DescendedBasicLattice c W0) (chS f).range →ₗ[(chS f).range] MaW D c (DescendedBasicLattice c W0) (chS f).range))
    (am : ∀ m, FiniteAdelicGL₁₁ D → LatticeCoefficientModule D c W0 n (aI f I m) →ₗ[LevelWeightDiamondAlgebra D c n ⧸ aI f I m] LatticeCoefficientModule D c W0 n (aI f I m))
    (hm : ∀ m F g, (ArtinGalois.Fam.Rep.fn D (ψm m) F).1 g = ∑ x ∈ Rs, am m x (F.1 (g * x)))
    (ha : ∀ m, ∀ x ∈ Rs, ∀ z, coefficientChangeMap₂ W0 f (toLevelQuotientHom f I m) (pointReduction_algebraMap m) (a x z) = am m x (coefficientChangeMap₂ W0 f (toLevelQuotientHom f I m) (pointReduction_algebraMap m) z)) :
    Form ψ Rs a := by
  letI := imageRingAlgebra f
  intro F g
  refine detect W0 hI norm_p _ _ fun m => ?_
  have r := L.relF_red (hφ := pointReduction_algebraMap (I := I) m) (pointReduction_inverseNebentypusUnit (I := I) m) F
  refine ((hψ m _ _ r) g).symm.trans ?_
  refine ((hm m _ g).trans ?_)
  rw [coefficientChangeMap_sum]
  exact Finset.sum_congr rfl fun x hx => (congrArg (am m x) (r (g * x))).trans (ha m x hx _).symm

theorem Lev.predA (L : Lev W0 f cc)
    (hI : ∀ (m : ℕ) (a : (chS f).range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m)
    (ho : ∀ m, OpenId (aI f I m)) (hU : UpOperatorsExistAllBases) (hR : PositiveOperatorsExistAllBases)
    (πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K) (hπ : ∀ w, IsUnif (D := D) (πU w))
    (x : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} ⊕ (({w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} × Fin (B.b + 2)) ⊕ ({w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} × Fin (B.b + 1))))
    {ψ : (letI := imageRingAlgebra f; TwistedWeightCochains (R := (chS f).range) c W0 n cc (epsA f) ⟶ TwistedWeightCochains (R := (chS f).range) c W0 n cc (epsA f))}
    (hψ : LiftsAt W0 f cc πU (Sum.inr x) ψ) :
    letI := imageRingAlgebra f
    OpPred W0 πU cc (chS f).range (epsA f) (monoidActionOverImage W0 f) (Sum.inr x) ψ := by
  letI := imageRingAlgebra f
  have hex : ∀ m, ∃ ψ', OpPred W0 πU cc (LevelWeightDiamondAlgebra D c n ⧸ aI f I m) (inverseNebentypus D c n (aI f I m)) (positiveMonoidAction D c W0 n (aI f I m)) (Sum.inr x) ψ' := by
    intro m
    rcases x with w | ⟨w, i⟩ | ⟨w, i⟩
    · exact hU B D c W0 n _ cc (L.opHyp (ho m)) w.1 w.2 (πU w) (hπ w)
    · exact (hR B D c W0 n _ cc (L.opHyp (ho m)) w.1 w.2).1 i.val (Nat.le_of_lt_succ i.2)
    · exact (hR B D c W0 n _ cc (L.opHyp (ho m)) w.1 w.2).2.1 i.val (Nat.le_of_lt_succ i.2)
  choose ψm hm using hex
  have hred : ReducesToOperators I ψ ψm := fun m => hψ _ (toLevelQuotientHom f I m) (pointReduction_algebraMap m) _ (pointReduction_inverseNebentypusUnit m) _ (phm_monoidAction_eq_smul m) (ψm m) (hm m)
  have hmact : ∀ (m : ℕ) (y : FiniteAdelicGL₁₁ D) z, coefficientChangeMap₂ W0 f (toLevelQuotientHom f I m) (pointReduction_algebraMap m) (monoidActionOverImage W0 f y z) =
      positiveMonoidAction D c W0 n (aI f I m) y (coefficientChangeMap₂ W0 f (toLevelQuotientHom f I m) (pointReduction_algebraMap m) z) := by
    intro m y z
    rw [phm_monoidAction_eq_smul]
    exact (coefficientChangeMap_smul _ _).trans (congrArg _ (coefficientChangeMap_scaledAction _ _ _))
  rcases x with w | ⟨w, i⟩ | ⟨w, i⟩
  · refine ⟨hπ w, fun t ht Rs h1 h2 => ?_⟩
    exact L.form_of_reducesToOperators hI hred Rs
      (cosetMonoidAction D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f)) t (zRg D c W0 (chS f).range w.1 (πU w)))
      (fun m => cosetMonoidAction D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ aI f I m) n cc (inverseNebentypus D c n (aI f I m))) t
        (zRg D c W0 (LevelWeightDiamondAlgebra D c n ⧸ aI f I m) w.1 (πU w)))
      (fun m => (hm m).2 t ht Rs h1 h2) fun m y _ z => L.bcM_cosetMonoidAction (pointReduction_inverseNebentypusUnit m) _ _ _ _ (fun _ => bcM_zRg _ _ _) z
  · refine ⟨(hm 0).1, fun n' j hov e he t ht Rs h1 => ?_⟩
    exact L.form_of_reducesToOperators hI hred Rs (monoidActionOverImage W0 f) (fun m => positiveMonoidAction D c W0 n (aI f I m))
      (fun m => (hm m).2 n' j hov e he t ht Rs h1) fun m y _ z => hmact m y z
  · refine ⟨(hm 0).1, fun n' j hov e he t ht Rs h1 => ?_⟩
    exact L.form_of_reducesToOperators hI hred Rs (monoidActionOverImage W0 f) (fun m => positiveMonoidAction D c W0 n (aI f I m))
      (fun m => (hm m).2 n' j hov e he t ht Rs h1) fun m y _ z => hmact m y z

end ArtinGaloisProofs.OperatorsCoefficientChange
