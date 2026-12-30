import Gln.ArtinConjecture.GaloisFields.Families.ModelOperators.QuotientCommutation
import Gln.ArtinConjecture.GaloisFields.Families.HeckeOperators.UniformLevelFiniteOrder
set_option autoImplicit false
open CategoryTheory Matrix NumberField TensorProduct
open scoped Classical
noncomputable section
open ArtinGalois.Fam ArtinGaloisProofs.ModelOperatorBaseChange
open DworkFamily.St (Ql)

set_option maxHeartbeats 800000 in
theorem ArtinGalois.Fam.fMOpsBC_holds : ArtinGalois.Fam.FiniteModelOperatorsBaseChange := by
  unfold ArtinGalois.Fam.FiniteModelOperatorsBaseChange
  intro hOps _ _ _ B D c W0 _ _ _ _ n χ f φ hμ hm hLev hcusp hsph hEv hnorm hUn I hI _ _ hopen πU hπU
  obtain ⟨h6, -, -, h8T, h8U, -, h8R, -, h9c, h10, h11, -, -⟩ := hOps
  obtain ⟨c1, hc1⟩ := ArtinGalois.Fam.opUnifF_holds B D c W0 n χ f φ hμ hm hLev hcusp hsph hEv hnorm I hI hopen
  refine ⟨max c1 1, fun cc hcc => ?_⟩
  letI := imageRingAlgebra f
  have hop : ∀ m, OpHyp D c W0 n (aI f I m) cc := fun m => hc1 m cc (le_of_max_le_left hcc)
  have hcc1 : 1 ≤ cc := le_of_max_le_right hcc
  have hfree := (ArtinGalois.Fam.descendedLatticeFreeSpanning_holds (B := B) D c W0).1
  have hsep := sep f I W0 hfree hI
  have htw := twA W0 f I hfree hI cc hop
  have hρm : ∀ m (u : LevelSubgroup D n cc) X, coefficientChangeMap₂ W0 f (toLevelQuotient f I m) (hφm f I m)
      (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f) u X) =
      coefficientModuleRep D c W0 n (aI f I m) cc u (coefficientChangeMap₂ W0 f (toLevelQuotient f I m) (hφm f I m) X) := fun m =>
    (twRep_coefficientChangeMap W0 f (toLevelQuotient f I m) (hφm f I m) (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => epsA f u.1)
      (fun u => inverseNebentypus D c n (aI f I m) u.1) (fun u => hεm f I m u.1) htw).2
  choose t ht using goodEx (n := n) πU hπU
  have h6' := h6 B D n cc hcc1
  choose Rs hRs1 hRs2 using fun x => ArtinGalois.Fam.repsEx_holds B D (LevelSubgroup D n cc) h6'.2.1 h6'.2.2 (t x)
  have hQ : ∀ x m, ∃ ψ, OpProp W0 cc x πU (coefficientModuleRep D c W0 n (aI f I m) cc)
      (fun w => normalizedActionOnCoefficients D c W0 n (aI f I m) w.1 (πU w)) (positiveMonoidAction D c W0 n (aI f I m)) ψ := by
    intro x m
    rcases x with ⟨w, j⟩ | w | ⟨w, i⟩ | ⟨w, i⟩
    · exact (h8T B D c W0 n (aI f I m) cc (hop m) w.1 w.2).1 (j.val + 1) (by omega) (by have := j.isLt; omega)
    · exact h8U B D c W0 n (aI f I m) cc (hop m) w.1 w.2 (πU w) (hπU w)
    · exact (h8R B D c W0 n (aI f I m) cc (hop m) w.1 w.2).1 i.val (by have := i.isLt; omega)
    · exact (h8R B D c W0 n (aI f I m) cc (hop m) w.1 w.2).2.1 i.val (by have := i.isLt; omega)
  choose ψq hψq using hQ
  let actA : FiniteModelOperatorIndex₂ D n → FiniteAdelicGL₁₁ D → MaW D c (DescendedBasicLattice c W0) (chS f).range →ₗ[(chS f).range] MaW D c (DescendedBasicLattice c W0) (chS f).range :=
    fun x => actOf W0 cc x (t x) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f))
      (fun w => zRg D c W0 (chS f).range w.1 (πU w)) (modelMonoidActionOverRange W0 f)
  have hact : ∀ x m y X, coefficientChangeMap₂ W0 f (toLevelQuotient f I m) (hφm f I m) (actA x y X) =
      actOf W0 cc x (t x) (coefficientModuleRep D c W0 n (aI f I m) cc) (fun w => normalizedActionOnCoefficients D c W0 n (aI f I m) w.1 (πU w))
        (positiveMonoidAction D c W0 n (aI f I m)) y (coefficientChangeMap₂ W0 f (toLevelQuotient f I m) (hφm f I m) X) := fun x m y X =>
    coefficientChangeMap_actOf W0 f cc (toLevelQuotient f I m) (hφm f I m) x (t x) _ _ (hρm m) _ _
      (fun w X => coefficientChangeMap_zRg W0 f (toLevelQuotient f I m) (hφm f I m) w.1 (πU w) X) _ _
      (fun z X => coefficientChangeMap_modelMonoidActionOverRange W0 f (toLevelQuotient f I m) (hφm f I m) _ (positiveMonoidAction_eq W0 f I m) z X) y X
  have hfit := fun x m => fits W0 cc x πU (t x) (Rs x) _ _ _ (ψq x m) (ht x) (hRs1 x) (hRs2 x) (hψq x m)
  choose opA hopA using fun x => mkOp W0 f I cc hsep hρm (Rs x) (actA x) (ψq x) _ (fun m y _ X => hact x m y X) (hfit x)
  have lq : ∀ x m F g, (Rep.fn D (ψq x m) (bcF W0 f cc (toLevelQuotient f I m) (hφm f I m) _ (hρm m) F)).1 g =
      coefficientChangeMap₂ W0 f (toLevelQuotient f I m) (hφm f I m) ((Rep.fn D (opA x) F).1 g) := fun x m F g =>
    link W0 f cc (toLevelQuotient f I m) (hφm f I m) _ (Rs x) (actA x) _ (fun y _ X => hact x m y X) (opA x) (hopA x)
      (ψq x m) (hfit x m) _ F (fun _ => rfl) g
  refine ⟨fun w => norm_unit f hUn w.1 w.2, opA, fun x y => commOf W0 f I cc hsep hρm (opA x) (opA y) (ψq x) (ψq y)
    (lq x) (lq y) (fun m => qcomm W0 (aI f I m) cc πU (h9c B) h10 h11 (hop m) (fun x => ψq x m) (fun x => hψq x m) x y), ?_⟩
  intro R _ _ φR hφ ε hε mact hmact ψT ψU ψP ψM hpsi x y' y hrel
  have hρR := (twRep_coefficientChangeMap W0 f φR hφ (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => epsA f u.1) (fun u => ε u.1)
    (fun u => by rw [← hε u.1]; rfl) htw).2
  have hprop : OpProp W0 cc x πU (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε) (fun w => zRg D c W0 R w.1 (πU w)) mact
      (opOf ψT ψU ψP ψM x) := by
    rcases x with ⟨w, j⟩ | w | ⟨w, i⟩ | ⟨w, i⟩
    · exact hpsi.1 w j
    · exact hpsi.2.1 w
    · exact hpsi.2.2.1 w i.val (by have := i.isLt; omega)
    · exact hpsi.2.2.2 w i.val (by have := i.isLt; omega)
  have hfitR := fits W0 cc x πU (t x) (Rs x) _ _ _ _ (ht x) (hRs1 x) (hRs2 x) hprop
  exact fun g => link W0 f cc φR hφ _ (Rs x) (actA x) _
    (fun z _ X => coefficientChangeMap_actOf W0 f cc φR hφ x (t x) _ _ hρR _ _ (fun w X => coefficientChangeMap_zRg W0 f φR hφ w.1 (πU w) X) _ _
      (fun z X => coefficientChangeMap_modelMonoidActionOverRange W0 f φR hφ mact hmact z X) z X)
    (opA x) (hopA x) _ hfitR y' y hrel g
