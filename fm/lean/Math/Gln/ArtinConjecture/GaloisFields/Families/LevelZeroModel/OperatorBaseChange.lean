import Gln.ArtinConjecture.GaloisFields.Families.LevelZeroModel.OperatorFormula
import Gln.ArtinConjecture.GaloisFields.Families.HeckeActionOnComplexes.HeckeHomomorphism
set_option autoImplicit false
open CategoryTheory Matrix NumberField TensorProduct
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FiniteModelCoefficientChange.OperatorBaseChange
open ArtinGalois.Fam
open DworkFamily.St (Ql)

attribute [local instance] ArtinGaloisProofs.FiniteModelCoefficientChange.algG

variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ}

def placeOf (x : FiniteModelOperatorIndex₂ D n) : RamanujanSelberg.Pl D.K :=
  match x with
  | Sum.inl (w, _) => w.1
  | Sum.inr (Sum.inl w) => w.1
  | Sum.inr (Sum.inr (Sum.inl (w, _))) => w.1
  | Sum.inr (Sum.inr (Sum.inr (w, _))) => w.1

section q
variable (W0 : BasicWeightData D) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ)
  (πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K)

theorem at2 (x : FiniteModelOperatorIndex₂ D n) (ψ : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc))
    (hψ : OpProp W0 cc x πU (coefficientModuleRep D c W0 n 𝔞 cc) (fun w => normalizedActionOnCoefficients D c W0 n 𝔞 w.1 (πU w)) (positiveMonoidAction D c W0 n 𝔞) ψ) :
    IsLocalOperatorOnDomain D c W0 n 𝔞 cc (placeOf x) ψ := by
  rcases x with ⟨w, j⟩ | w | ⟨w, i⟩ | ⟨w, i⟩
  · exact Or.inl ⟨w.2, Or.inl ⟨j.val + 1, by omega, by have := j.isLt; omega, hψ⟩⟩
  · exact Or.inr (Or.inl ⟨w.2, πU w, hψ⟩)
  · exact Or.inr (Or.inr ⟨w.2, Or.inl ⟨i.val, hψ⟩⟩)
  · exact Or.inr (Or.inr ⟨w.2, Or.inr (Or.inl ⟨i.val, hψ⟩)⟩)

theorem qcomm (h9c : OperatorsAtDistinctPlacesCommute (B := B)) (h10 : SphericalHeckeOperatorsCommute) (h11 : PositiveOperatorsCommute) (hop : OpHyp D c W0 n 𝔞 cc)
    (ψ : FiniteModelOperatorIndex₂ D n → (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)))
    (hψ : ∀ x, OpProp W0 cc x πU (coefficientModuleRep D c W0 n 𝔞 cc) (fun w => normalizedActionOnCoefficients D c W0 n 𝔞 w.1 (πU w)) (positiveMonoidAction D c W0 n 𝔞) (ψ x))
    (x y : FiniteModelOperatorIndex₂ D n) : ψ x ≫ ψ y = ψ y ≫ ψ x := by
  by_cases hne : placeOf x ≠ placeOf y
  · exact h9c D c W0 n 𝔞 cc (ψ x) (ψ y) (placeOf x) hop (at2 W0 𝔞 cc πU x _ (hψ x))
      (Or.inl ⟨placeOf y, Ne.symm hne, at2 W0 𝔞 cc πU y _ (hψ y)⟩)
  rw [ne_eq, not_not] at hne
  have hPS : ∀ w, D.LiesAbovePlaceSet₂ D.P w → D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w := fun w ⟨v, hv, h⟩ => ⟨v, Or.inl (ArtinGaloisProofs.LevelSubgroupCompactOpen.P_sub hv), h⟩
  have hRS : ∀ w, D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w → D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w := fun w ⟨v, hv, h⟩ => ⟨v, Or.inr hv, h⟩
  have hx := hψ x
  have hy := hψ y
  rcases x with ⟨w, j⟩ | w | ⟨w, i⟩ | ⟨w, i⟩ <;> rcases y with ⟨w', j'⟩ | w' | ⟨w', i'⟩ | ⟨w', i'⟩ <;>
    simp only [placeOf] at hne
  · obtain rfl : w = w' := Subtype.ext hne
    exact (h10 B D c W0 n 𝔞 cc _ _ w.1 hop w.2).1 (j.val + 1) (j'.val + 1) (by omega)
      (by have := j.isLt; omega) (by omega) (by have := j'.isLt; omega) hx hy
  · exact absurd (hPS _ w'.2) (hne ▸ w.2)
  · exact absurd (hRS _ w'.2) (hne ▸ w.2)
  · exact absurd (hRS _ w'.2) (hne ▸ w.2)
  · exact absurd (hPS _ w.2) (hne.symm ▸ w'.2)
  · obtain rfl : w = w' := Subtype.ext hne
    rfl
  · exact (ArtinGaloisProofs.HeckeOperatorComposition.not_mem_P_and_mem_Rn D n _ w.2 (hne ▸ w'.2)).elim
  · exact (ArtinGaloisProofs.HeckeOperatorComposition.not_mem_P_and_mem_Rn D n _ w.2 (hne ▸ w'.2)).elim
  · exact absurd (hRS _ w.2) (hne.symm ▸ w'.2)
  · exact (ArtinGaloisProofs.HeckeOperatorComposition.not_mem_P_and_mem_Rn D n _ w'.2 (hne.symm ▸ w.2)).elim
  · exact h11 B D c W0 n 𝔞 cc _ _ w.1 hop w.2 (Or.inl ⟨i.val, hx⟩) (Or.inl ⟨i'.val, hne ▸ hy⟩)
  · exact h11 B D c W0 n 𝔞 cc _ _ w.1 hop w.2 (Or.inl ⟨i.val, hx⟩) (Or.inr (Or.inl ⟨i'.val, hne ▸ hy⟩))
  · exact absurd (hRS _ w.2) (hne.symm ▸ w'.2)
  · exact (ArtinGaloisProofs.HeckeOperatorComposition.not_mem_P_and_mem_Rn D n _ w'.2 (hne.symm ▸ w.2)).elim
  · exact h11 B D c W0 n 𝔞 cc _ _ w.1 hop w.2 (Or.inr (Or.inl ⟨i.val, hx⟩)) (Or.inl ⟨i'.val, hne ▸ hy⟩)
  · exact h11 B D c W0 n 𝔞 cc _ _ w.1 hop w.2 (Or.inr (Or.inl ⟨i.val, hx⟩)) (Or.inr (Or.inl ⟨i'.val, hne ▸ hy⟩))
end q

end ArtinGaloisProofs.FiniteModelCoefficientChange.OperatorBaseChange



namespace ArtinGaloisProofs.FiniteModelCoefficientChange.OperatorBaseChange
open ArtinGalois.Fam
open DworkFamily.St (Ql)
set_option maxHeartbeats 800000 in
theorem levelZeroOperatorProperty_of_opHyp (hOps : OpsIn2) {B : Base} {D : Datum B} {c : Coef B} (W0 : BasicWeightData D) {n : ℕ} (f : LevelWeightDiamondAlgebra D c n →+* Ql B.p)
    (hUn : ∀ a : f.range, ‖(a : Ql B.p)‖ = 1 → IsUnit a) (I : ℕ → Ideal f.range)
    (hI : ∀ (m : ℕ) (a : f.range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m)
    (hunif : ∃ c1 : ℕ, ∀ m cc, c1 ≤ cc → OpHyp D c W0 n (aG f I m) cc) : LevelZeroOperatorProperty W0 n f := by
  unfold LevelZeroOperatorProperty
  intro πU hπU
  obtain ⟨h6, -, -, h8T, h8U, -, h8R, -, h9c, h10, h11, -, -⟩ := hOps
  obtain ⟨c1, hc1⟩ := hunif
  refine ⟨max c1 1, fun cc hcc => ?_⟩
  letI := algG f
  have hop : ∀ m, OpHyp D c W0 n (aG f I m) cc := fun m => hc1 m cc (le_of_max_le_left hcc)
  have hcc1 : 1 ≤ cc := le_of_max_le_right hcc
  have hfree := (ArtinGalois.Fam.descendedLatticeFreeSpanning_holds (B := B) D c W0).1
  have hsep := sep f I W0 hfree hI
  have htw := twA W0 f I hfree hI cc hop
  have hρm : ∀ m (u : LevelSubgroup D n cc) X, coeffChangeModule W0 f (rangeToQuotientHom f I m) (hφm f I m)
      (twistedWeightModuleRep D c (DescendedBasicLattice c W0) f.range n cc (nebentypusUnitOverRange f) u X) =
      coefficientModuleRep D c W0 n (aG f I m) cc u (coeffChangeModule W0 f (rangeToQuotientHom f I m) (hφm f I m) X) := fun m =>
    (twRep_coeffChangeModule W0 f (rangeToQuotientHom f I m) (hφm f I m) (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => nebentypusUnitOverRange f u.1)
      (fun u => inverseNebentypus D c n (aG f I m) u.1) (fun u => hεm f I m u.1) htw).2
  choose t ht using goodEx (n := n) πU hπU
  have h6' := h6 B D n cc hcc1
  choose Rs hRs1 hRs2 using fun x => ArtinGalois.Fam.repsEx_holds B D (LevelSubgroup D n cc) h6'.2.1 h6'.2.2 (t x)
  have hQ : ∀ x m, ∃ ψ, OpProp W0 cc x πU (coefficientModuleRep D c W0 n (aG f I m) cc)
      (fun w => normalizedActionOnCoefficients D c W0 n (aG f I m) w.1 (πU w)) (positiveMonoidAction D c W0 n (aG f I m)) ψ := by
    intro x m
    rcases x with ⟨w, j⟩ | w | ⟨w, i⟩ | ⟨w, i⟩
    · exact (h8T B D c W0 n (aG f I m) cc (hop m) w.1 w.2).1 (j.val + 1) (by omega) (by have := j.isLt; omega)
    · exact h8U B D c W0 n (aG f I m) cc (hop m) w.1 w.2 (πU w) (hπU w)
    · exact (h8R B D c W0 n (aG f I m) cc (hop m) w.1 w.2).1 i.val (by have := i.isLt; omega)
    · exact (h8R B D c W0 n (aG f I m) cc (hop m) w.1 w.2).2.1 i.val (by have := i.isLt; omega)
  choose ψq hψq using hQ
  let actA : FiniteModelOperatorIndex₂ D n → FiniteAdelicGL₁₁ D → MaW D c (DescendedBasicLattice c W0) f.range →ₗ[f.range] MaW D c (DescendedBasicLattice c W0) f.range :=
    fun x => actOf W0 cc x (t x) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) f.range n cc (nebentypusUnitOverRange f))
      (fun w => zRg D c W0 f.range w.1 (πU w)) (monoidActionOverRange W0 f)
  have hact : ∀ x m y X, coeffChangeModule W0 f (rangeToQuotientHom f I m) (hφm f I m) (actA x y X) =
      actOf W0 cc x (t x) (coefficientModuleRep D c W0 n (aG f I m) cc) (fun w => normalizedActionOnCoefficients D c W0 n (aG f I m) w.1 (πU w))
        (positiveMonoidAction D c W0 n (aG f I m)) y (coeffChangeModule W0 f (rangeToQuotientHom f I m) (hφm f I m) X) := fun x m y X =>
    coeffChangeModule_actOf W0 f cc (rangeToQuotientHom f I m) (hφm f I m) x (t x) _ _ (hρm m) _ _
      (fun w X => coeffChangeModule_zRg W0 f (rangeToQuotientHom f I m) (hφm f I m) w.1 (πU w) X) _ _
      (fun z X => coeffChangeModule_monoidActionOverRange W0 f (rangeToQuotientHom f I m) (hφm f I m) _ (positiveMonoidAction_eq W0 f I m) z X) y X
  have hfit := fun x m => fits W0 cc x πU (t x) (Rs x) _ _ _ (ψq x m) (ht x) (hRs1 x) (hRs2 x) (hψq x m)
  choose opA hopA using fun x => mkOp W0 f I cc hsep hρm (Rs x) (actA x) (ψq x) _ (fun m y _ X => hact x m y X) (hfit x)
  have lq : ∀ x m F g, (Rep.fn D (ψq x m) (bcF W0 f cc (rangeToQuotientHom f I m) (hφm f I m) _ (hρm m) F)).1 g =
      coeffChangeModule W0 f (rangeToQuotientHom f I m) (hφm f I m) ((Rep.fn D (opA x) F).1 g) := fun x m F g =>
    link W0 f cc (rangeToQuotientHom f I m) (hφm f I m) _ (Rs x) (actA x) _ (fun y _ X => hact x m y X) (opA x) (hopA x)
      (ψq x m) (hfit x m) _ F (fun _ => rfl) g
  refine ⟨fun w => norm_unit f hUn w.1 w.2, opA, fun x y => commOf W0 f I cc hsep hρm (opA x) (opA y) (ψq x) (ψq y)
    (lq x) (lq y) (fun m => qcomm W0 (aG f I m) cc πU (h9c B) h10 h11 (hop m) (fun x => ψq x m) (fun x => hψq x m) x y), ?_⟩
  intro R _ _ φR hφ ε hε mact hmact ψT ψU ψP ψM hpsi x y' y hrel
  have hρR := (twRep_coeffChangeModule W0 f φR hφ (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => nebentypusUnitOverRange f u.1) (fun u => ε u.1)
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
    (fun z _ X => coeffChangeModule_actOf W0 f cc φR hφ x (t x) _ _ hρR _ _ (fun w X => coeffChangeModule_zRg W0 f φR hφ w.1 (πU w) X) _ _
      (fun z X => coeffChangeModule_monoidActionOverRange W0 f φR hφ mact hmact z X) z X)
    (opA x) (hopA x) _ hfitR y' y hrel g

end ArtinGaloisProofs.FiniteModelCoefficientChange.OperatorBaseChange
