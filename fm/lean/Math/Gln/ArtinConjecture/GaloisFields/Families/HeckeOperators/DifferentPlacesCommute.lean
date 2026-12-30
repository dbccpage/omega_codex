import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.LevelZeroFiniteModel
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.DisjointSupport.OperatorExpansion
set_option autoImplicit false
open NumberField IsDedekindDomain CategoryTheory ArtinGalois.Fam ArtinGaloisProofs.OperatorSupportExpansion
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TwistedOperatorsCommute
open DworkFamily.St (Ql)

section tw
variable {B : Base} {D : Datum B} {lam : RegularWeightTuple D} {W : LowestWeightDataChoice D lam} {O : Subring (Ql B.p)}
variable (Lt : Submodule O (AmbientWeightTensorSpace W)) (A : Type) [CommRing A] [Algebra O A]

theorem twRep_gen1 {U : Type} [Monoid U] (act : U → PadicGeneralLinearProduct D) (ε : U → Aˣ) (C : RamanujanSelberg.Pl D.K → Prop) (u : U)
    (hu : IsSupportedOnPPlaces C (act u)) : Gen1 Lt A C (twRep Lt A act ε u) := by
  have e1 : Gen1 Lt A C (1 : Module.End A (TensorProduct O A Lt)) :=
    ⟨1, 1, 1, isSupportedOnPPlaces_one C, by rw [scAct_one, one_smul]⟩
  unfold twRep
  split_ifs with h
  · show Gen1 Lt A C (twAct Lt A act ε u)
    unfold twAct
    split_ifs with h'
    · exact ⟨_, 1, _, hu, by rw [baseChange_restrict_eq_scaledAction_one]⟩
    · exact ⟨0, 1, 1, isSupportedOnPPlaces_one C, (zero_smul _ _).symm⟩
  · exact e1
end tw

variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n : ℕ} {f : LevelWeightDiamondAlgebra D c n →+* Ql B.p} {cc : ℕ}

theorem doubleCosetGenerator_centralOperator (w : RamanujanSelberg.Pl D.K) (π : w.adicCompletion D.K) (hπ : IsUnif (D := D) π) :
    Gen1 (DescendedBasicLattice c W0) (Ql B.p) (· = w) (zF W0 w π : Module.End (Ql B.p) (LatticeScalarExtension W0 (c := c))) := by
  unfold zF
  split_ifs with hp
  · have hπ0 : π ≠ 0 := ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne hπ
    have he : ∀ i : Fin D.N, (if i = lastIndex₂ D then 1 else if Str D w then π else π⁻¹) ≠ 0 := fun i => by
      split_ifs
      · exact one_ne_zero
      · exact hπ0
      · exact inv_ne_zero hπ0
    have hex : ∃ g, IsUniformiserDiagonalElement (D := D) ⟨w, hp⟩ π g := by
      refine ⟨Pi.mulSingle (⟨w, hp⟩ : PlP D) (ArtinGaloisProofs.DoubleCosetLeftReps.dg _ he), fun w' h => Pi.mulSingle_eq_of_ne h _, ?_⟩
      rw [Pi.mulSingle_eq_same, ArtinGaloisProofs.DoubleCosetLeftReps.diagonalUnit_val_eq_diagonal]
    have hz := Classical.epsilon_spec hex
    exact ⟨1, _, _, fun w' h => hz.1 w' (fun e => h (by rw [e])), (one_smul _ _).symm⟩
  · exact ⟨0, 1, 1, isSupportedOnPPlaces_one _, (zero_smul _ _).symm⟩

def HasExpansionSupportedIn (C : RamanujanSelberg.Pl D.K → Prop)
    (ψ : FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint W0 f cc) ⟶ FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint W0 f cc)) : Prop :=
  ∃ (Rs : Finset (FiniteAdelicGL₁₁ D)) (a : FiniteAdelicGL₁₁ D → Module.End (Ql B.p) (LatticeScalarExtension W0 (c := c))),
    (∀ φ g, (Rep.fn D ψ φ).1 g = ∑ x ∈ Rs, a x (φ.1 (g * x))) ∧
    ∀ x ∈ Rs, IsSupportedOnPlaces C x ∧ Gen (DescendedBasicLattice c W0) (Ql B.p) C (a x)

theorem hasExpansionSupportedIn_of_doubleCoset (hcc : 1 ≤ cc) (C : RamanujanSelberg.Pl D.K → Prop) {t : FiniteAdelicGL₁₁ D} (ht : IsSupportedOnPlaces C t)
    {A : Module.End (Ql B.p) (LatticeScalarExtension W0 (c := c))} (hA : Gen1 (DescendedBasicLattice c W0) (Ql B.p) C A)
    {ψ : FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint W0 f cc) ⟶ FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint W0 f cc)}
    (hψ : IsDoubleCosetOperatorOnReps D (LevelSubgroup D n cc) (twistedLevelRepAtPoint W0 f cc) t A ψ) : HasExpansionSupportedIn C ψ := by
  obtain ⟨Rs, hR, hT, hS⟩ := loc_reps (n := n) hcc C ht
  refine ⟨Rs, fun x => if h : x * t⁻¹ ∈ LevelSubgroup D n cc then twistedLevelRepAtPoint W0 f cc ⟨_, h⟩ ∘ₗ A else 0,
    hψ Rs hR hT, fun x hx => ⟨hS x hx, ?_⟩⟩
  dsimp only
  rw [dif_pos (hT x hx), ← Module.End.mul_eq_comp]
  refine gen_mul ?_ hA
  exact twRep_gen1 (DescendedBasicLattice c W0) (Ql B.p) _ _ C _ (isSupportedOnPPlaces_pPart (isSupportedOnPlaces_mul (hS x hx) (isSupportedOnPlaces_inv ht)))

theorem top_expand (hcc : 1 ≤ cc) (w : RamanujanSelberg.Pl D.K) (i : ℕ)
    {ψ : FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint W0 f cc) ⟶ FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint W0 f cc)}
    (h : IsTop D (LevelSubgroup D n cc) (twistedLevelRepAtPoint W0 f cc) w i ψ) : HasExpansionSupportedIn (· = w) ψ := by
  obtain ⟨π, hπ⟩ := ArtinGaloisProofs.DoubleCosetLeftReps.exists_unif (D := D) w
  have hπ0 : π ≠ 0 := ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne hπ
  have he : ∀ j : Fin D.N, (if j.val < i then π else 1) ≠ 0 := fun j => by
    split_ifs
    · exact hπ0
    · exact one_ne_zero
  have ht := isLocAt_diagonal_loc w _ he
  exact hasExpansionSupportedIn_of_doubleCoset hcc _ ht.2 ⟨1, 1, 1, isSupportedOnPPlaces_one _, by rw [scAct_one, one_smul]; rfl⟩ (h π hπ _ ht)

theorem hasExpansionSupportedIn_of_isUpOperator (hcc : 1 ≤ cc) (w : RamanujanSelberg.Pl D.K) (π : w.adicCompletion D.K)
    {ψ : FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint W0 f cc) ⟶ FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint W0 f cc)}
    (h : IsUpOperator D (LevelSubgroup D n cc) (twistedLevelRepAtPoint W0 f cc) w π (zF W0 w π) ψ) : HasExpansionSupportedIn (· = w) ψ := by
  obtain ⟨hπ, hU⟩ := h
  have hπ0 : π ≠ 0 := ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne hπ
  have he : ∀ i : Fin D.N, (if i = lastIndex₂ D then 1 else if Str D w then π else π⁻¹) ≠ 0 := fun i => by
    split_ifs
    · exact one_ne_zero
    · exact hπ0
    · exact inv_ne_zero hπ0
  have ht := isLocAt_diagonal_loc w _ he
  exact hasExpansionSupportedIn_of_doubleCoset hcc _ ht.2 (doubleCosetGenerator_centralOperator w π hπ) (hU _ ht)

theorem exp_comm {w w' : RamanujanSelberg.Pl D.K} (hne : w ≠ w')
    {ψ ψ' : FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint W0 f cc) ⟶ FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint W0 f cc)}
    (h : HasExpansionSupportedIn (· = w) ψ) (h' : HasExpansionSupportedIn (· = w') ψ') : ψ ≫ ψ' = ψ' ≫ ψ := by
  obtain ⟨Rs, a, h1, hS⟩ := h
  obtain ⟨Rs', b, h2, hS'⟩ := h'
  have hd : Disj (D := D) (· = w) (· = w') := fun u e e' => hne (e.symm.trans e')
  exact comm_of ψ ψ' Rs Rs' a b h1 h2 fun x hx y hy =>
    ⟨mul_comm_of_isSupportedOnPlaces_disjoint hd (hS x hx).1 (hS' y hy).1, gen_comm hd (hS x hx).2 (hS' y hy).2⟩

theorem end_comm (i : ℕ) {ψ ψ' : FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint W0 f cc) ⟶ FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint W0 f cc)}
    (h : ψ ≫ ψ' = ψ' ≫ ψ) : Commute (twistedCohomologyEnd i (cochainMapOfHom D ψ)) (twistedCohomologyEnd i (cochainMapOfHom D ψ')) := by
  have e : cochainMapOfHom D ψ ≫ cochainMapOfHom D ψ' = cochainMapOfHom D ψ' ≫ cochainMapOfHom D ψ := by
    let F := groupCohomology.cochainsFunctor (Ql B.p) (GL (Fin D.N) D.K)
    exact ((F.map_comp ψ ψ').symm.trans (congrArg (fun m => F.map m) h)).trans (F.map_comp ψ' ψ)
  have e1 := (HomologicalComplex.homologyMap_comp (cochainMapOfHom D ψ) (cochainMapOfHom D ψ') i).symm.trans
    ((congrArg (fun m => HomologicalComplex.homologyMap m i) e).trans
      (HomologicalComplex.homologyMap_comp (cochainMapOfHom D ψ') (cochainMapOfHom D ψ) i))
  exact (congrArg ModuleCat.Hom.hom e1).symm

end ArtinGaloisProofs.TwistedOperatorsCommute
