import Gln.ArtinConjecture.GaloisFields.Families.OperatorsBaseChange.Reductions
set_option autoImplicit false
open CategoryTheory Matrix NumberField
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.OperatorsCoefficientChange
open ArtinGalois.Fam
open DworkFamily.St (Ql)

variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} {W0 : BasicWeightData D} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p} {cc : ℕ}

structure Lev (W0 : BasicWeightData D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (cc : ℕ) : Prop where
  hcc : 1 ≤ cc
  hm : ∀ u ∈ LevelSubgroup D n cc, ∀ v ∈ LevelSubgroup D n cc, invNebentypusAtPoint f (u * v) = invNebentypusAtPoint f u * invNebentypusAtPoint f v

theorem Lev.pointNebentypusUnit_mul (L : Lev W0 f cc) (u v : FiniteAdelicGL₁₁ D) (hu : u ∈ LevelSubgroup D n cc) (hv : v ∈ LevelSubgroup D n cc) :
    epsA f (u * v) = epsA f u * epsA f v :=
  Units.ext (Subtype.ext (congrArg Units.val (L.hm u hu v hv)))

theorem Lev.twR (L : Lev W0 f cc) {R : Type} [CommRing R] [Algebra c.O R] (φR : (chS f).range →+* R) (ε : FiniteAdelicGL₁₁ D → Rˣ)
    (hε : ∀ u, Units.map φR.toMonoidHom (epsA f u) = ε u) :
    TwIsAct (DescendedBasicLattice c W0) R (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => ε u.1) := by
  apply ArtinGaloisProofs.TwistedLevelAction.twIsAct_of
  · intro u y hy
    exact ArtinGalois.Fam.descendedLatticeIntegralStableAllBases_holds B D c W0 _ (ArtinGaloisProofs.TwistedLevelAction.isIntegralAboveP_of_levelSubgroup ArtinGalois.Fam.levelSubgroupOpenCompactAllBases_holds L.hcc u.2) y hy
  · funext w; simp [pPart]
  · intro u v; funext w; simp [pPart]
  · have h1 : epsA f (1 : FiniteAdelicGL₁₁ D) = 1 := by
      have h := L.pointNebentypusUnit_mul 1 1 (one_mem _) (one_mem _)
      rw [one_mul] at h
      exact mul_eq_left.1 h.symm
    show ε (1 : FiniteAdelicGL₁₁ D) = 1
    rw [← hε, h1, map_one]
  · intro u v
    show ε (u.1 * v.1) = ε u.1 * ε v.1
    rw [← hε, ← hε, ← hε, L.pointNebentypusUnit_mul _ _ u.2 v.2, map_mul]

theorem Lev.twA (L : Lev W0 f cc) :
    letI := imageRingAlgebra f
    TwIsAct (DescendedBasicLattice c W0) (chS f).range (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => epsA f u.1) := by
  letI := imageRingAlgebra f
  exact L.twR (RingHom.id _) (epsA f) fun u => Units.ext rfl

variable {R : Type} [CommRing R] [Algebra c.O R] {φR : (chS f).range →+* R}
  {hφ : ∀ o : c.O, φR ((chS f).rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c n) o)) = algebraMap c.O R o} {ε : FiniteAdelicGL₁₁ D → Rˣ}

theorem Lev.coefficientChangeMap_levelAction (L : Lev W0 f cc) (hε : ∀ u, Units.map φR.toMonoidHom (epsA f u) = ε u) (u : LevelSubgroup D n cc)
    (z : @MaW B D c _ _ (DescendedBasicLattice c W0) (chS f).range _ (imageRingAlgebra f)) :
    letI := imageRingAlgebra f
    coefficientChangeMap₂ W0 f φR hφ (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f) u z) =
      twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε u (coefficientChangeMap₂ W0 f φR hφ z) := by
  letI := imageRingAlgebra f
  have hA := L.twA
  have hR := L.twR φR ε hε
  have eA : twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f) u =
      twAct (DescendedBasicLattice c W0) (chS f).range (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => epsA f u.1) u := by
    unfold twistedWeightModuleRep twRep
    rw [dif_pos ⟨hA.2.1, hA.2.2⟩]
    rfl
  have eR : twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε u =
      twAct (DescendedBasicLattice c W0) R (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => ε u.1) u := by
    unfold twistedWeightModuleRep twRep
    rw [dif_pos ⟨hR.2.1, hR.2.2⟩]
    rfl
  rw [eA, eR]
  unfold twAct
  rw [dif_pos (hA.1 u), dif_pos (hA.1 u), LinearMap.smul_apply, LinearMap.smul_apply, coefficientChangeMap_smul, coefficientChangeMap_baseChange]
  congr 1
  exact congrArg Units.val (hε u.1)

theorem Lev.bcM_cosetMonoidAction (L : Lev W0 f cc) (hε : ∀ u, Units.map φR.toMonoidHom (epsA f u) = ε u) (t x : FiniteAdelicGL₁₁ D)
    (T : (letI := imageRingAlgebra f; MaW D c (DescendedBasicLattice c W0) (chS f).range →ₗ[(chS f).range] MaW D c (DescendedBasicLattice c W0) (chS f).range))
    (T' : MaW D c (DescendedBasicLattice c W0) R →ₗ[R] MaW D c (DescendedBasicLattice c W0) R)
    (hT : ∀ z, coefficientChangeMap₂ W0 f φR hφ (T z) = T' (coefficientChangeMap₂ W0 f φR hφ z))
    (z : @MaW B D c _ _ (DescendedBasicLattice c W0) (chS f).range _ (imageRingAlgebra f)) :
    letI := imageRingAlgebra f
    coefficientChangeMap₂ W0 f φR hφ (cosetMonoidAction D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f)) t T x z) =
      cosetMonoidAction D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε) t T' x (coefficientChangeMap₂ W0 f φR hφ z) := by
  letI := imageRingAlgebra f
  unfold cosetMonoidAction
  by_cases h : x * t⁻¹ ∈ LevelSubgroup D n cc
  · rw [dif_pos h, dif_pos h, LinearMap.comp_apply, LinearMap.comp_apply, L.coefficientChangeMap_levelAction hε, hT]
  · rw [dif_neg h, dif_neg h, LinearMap.zero_apply, LinearMap.zero_apply, coefficientChangeMap_zero]

def Lev.red (L : Lev W0 f cc) (hφ : ∀ o : c.O, φR ((chS f).rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c n) o)) = algebraMap c.O R o)
    (hε : ∀ u, Units.map φR.toMonoidHom (epsA f u) = ε u)
    (y : (letI := imageRingAlgebra f; Fu D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f)))) :
    Fu D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε) :=
  ⟨fun g => coefficientChangeMap₂ W0 f φR hφ (y.1 g), fun u g => by
    letI := imageRingAlgebra f
    show coefficientChangeMap₂ W0 f φR hφ (y.1 (g * u)) = _
    rw [y.2 u g, L.coefficientChangeMap_levelAction hε]⟩

theorem Lev.relF_red (L : Lev W0 f cc) (hε : ∀ u, Units.map φR.toMonoidHom (epsA f u) = ε u)
    (y : (letI := imageRingAlgebra f; Fu D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f)))) :
    IsCoefficientChange W0 f cc φR hφ ε (L.red hφ hε y) y :=
  fun _ => rfl

def Form (ψ : (letI := imageRingAlgebra f; TwistedWeightCochains (R := (chS f).range) c W0 n cc (epsA f) ⟶ TwistedWeightCochains (R := (chS f).range) c W0 n cc (epsA f)))
    (Rs : Finset (FiniteAdelicGL₁₁ D))
    (a : FiniteAdelicGL₁₁ D → (letI := imageRingAlgebra f; MaW D c (DescendedBasicLattice c W0) (chS f).range →ₗ[(chS f).range] MaW D c (DescendedBasicLattice c W0) (chS f).range)) :
    Prop :=
  letI := imageRingAlgebra f
  ∀ F g, (ArtinGalois.Fam.Rep.fn D ψ F).1 g = ∑ x ∈ Rs, a x (F.1 (g * x))

theorem Form.relF {ψ : (letI := imageRingAlgebra f; TwistedWeightCochains (R := (chS f).range) c W0 n cc (epsA f) ⟶ TwistedWeightCochains (R := (chS f).range) c W0 n cc (epsA f))}
    {Rs : Finset (FiniteAdelicGL₁₁ D)}
    {a : FiniteAdelicGL₁₁ D → (letI := imageRingAlgebra f; MaW D c (DescendedBasicLattice c W0) (chS f).range →ₗ[(chS f).range] MaW D c (DescendedBasicLattice c W0) (chS f).range)}
    (h : Form ψ Rs a) (ψ' : TwistedWeightCochains c W0 n cc ε ⟶ TwistedWeightCochains c W0 n cc ε)
    (a' : FiniteAdelicGL₁₁ D → MaW D c (DescendedBasicLattice c W0) R →ₗ[R] MaW D c (DescendedBasicLattice c W0) R)
    (h' : ∀ F g, (ArtinGalois.Fam.Rep.fn D ψ' F).1 g = ∑ x ∈ Rs, a' x (F.1 (g * x)))
    (ha : ∀ x ∈ Rs, ∀ z, coefficientChangeMap₂ W0 f φR hφ (a x z) = a' x (coefficientChangeMap₂ W0 f φR hφ z))
    (y' : Fu D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε)) (y) (hy : IsCoefficientChange W0 f cc φR hφ ε y' y) :
    IsCoefficientChange W0 f cc φR hφ ε (ArtinGalois.Fam.Rep.fn D ψ' y') (ArtinGalois.Fam.Rep.fn D ψ y) := by
  letI := imageRingAlgebra f
  intro g
  rw [h', h, coefficientChangeMap_sum]
  exact Finset.sum_congr rfl fun x hx => by rw [hy, ha x hx]

variable {I : ℕ → Ideal (chS f).range}

theorem Lev.lift (L : Lev W0 f cc)
    (hI : ∀ (m : ℕ) (a : (chS f).range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m)
    (Rs : Finset (FiniteAdelicGL₁₁ D))
    (a : FiniteAdelicGL₁₁ D → (letI := imageRingAlgebra f; MaW D c (DescendedBasicLattice c W0) (chS f).range →ₗ[(chS f).range] MaW D c (DescendedBasicLattice c W0) (chS f).range))
    (am : ∀ m, FiniteAdelicGL₁₁ D → LatticeCoefficientModule D c W0 n (aI f I m) →ₗ[LevelWeightDiamondAlgebra D c n ⧸ aI f I m] LatticeCoefficientModule D c W0 n (aI f I m))
    (hex : ∀ m, ∃ ψ : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aI f I m) cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aI f I m) cc),
      ∀ F g, (ArtinGalois.Fam.Rep.fn D ψ F).1 g = ∑ x ∈ Rs, am m x (F.1 (g * x)))
    (ha : ∀ m, ∀ x ∈ Rs, ∀ z, coefficientChangeMap₂ W0 f (toLevelQuotientHom f I m) (pointReduction_algebraMap m) (a x z) = am m x (coefficientChangeMap₂ W0 f (toLevelQuotientHom f I m) (pointReduction_algebraMap m) z)) :
    ∃ ψ, Form (cc := cc) ψ Rs a := by
  letI := imageRingAlgebra f
  let P : Fu D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f)) → FiniteAdelicGL₁₁ D →
      MaW D c (DescendedBasicLattice c W0) (chS f).range := fun F g => ∑ x ∈ Rs, a x (F.1 (g * x))
  have hmem : ∀ F, P F ∈ Fu D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f)) := by
    intro F u g
    refine detect W0 hI norm_p _ _ fun m => ?_
    obtain ⟨ψ, hψ⟩ := hex m
    have key : ∀ g', coefficientChangeMap₂ W0 f (toLevelQuotientHom f I m) (pointReduction_algebraMap m) (P F g') =
        (ArtinGalois.Fam.Rep.fn D ψ (L.red (pointReduction_algebraMap m) (pointReduction_inverseNebentypusUnit m) F)).1 g' := by
      intro g'
      refine Eq.trans ?_ (hψ _ g').symm
      rw [coefficientChangeMap_sum]
      exact Finset.sum_congr rfl fun x hx => ha m x hx _
    rw [key, L.coefficientChangeMap_levelAction (pointReduction_inverseNebentypusUnit m), key]
    exact (ArtinGalois.Fam.Rep.fn D ψ (L.red (pointReduction_algebraMap m) (pointReduction_inverseNebentypusUnit m) F)).2 u g
  let l : Fu D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f)) →ₗ[(chS f).range]
      Fu D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f)) :=
    { toFun := fun F => ⟨P F, hmem F⟩
      map_add' := fun F F' => Subtype.ext (funext fun g => by
        show ∑ x ∈ Rs, a x (F.1 (g * x) + F'.1 (g * x)) = ∑ x ∈ Rs, a x (F.1 (g * x)) + ∑ x ∈ Rs, a x (F'.1 (g * x))
        simp only [map_add, Finset.sum_add_distrib])
      map_smul' := fun r F => Subtype.ext (funext fun g => by
        show ∑ x ∈ Rs, a x (r • F.1 (g * x)) = r • ∑ x ∈ Rs, a x (F.1 (g * x))
        simp only [map_smul, Finset.smul_sum]) }
  refine ⟨Rep.ofHom ⟨l, fun γ => LinearMap.ext fun F => Subtype.ext (funext fun g => ?_)⟩, fun F g => rfl⟩
  show ∑ x ∈ Rs, a x (F.1 ((iK D γ)⁻¹ * (g * x))) = ∑ x ∈ Rs, a x (F.1 ((iK D γ)⁻¹ * g * x))
  simp only [mul_assoc]

def ReducesToOperators (I : ℕ → Ideal (chS f).range)
    (ψ : (letI := imageRingAlgebra f; TwistedWeightCochains (R := (chS f).range) c W0 n cc (epsA f) ⟶ TwistedWeightCochains (R := (chS f).range) c W0 n cc (epsA f)))
    (ψm : ∀ m, FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aI f I m) cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aI f I m) cc)) :
    Prop :=
  letI := imageRingAlgebra f
  ∀ m y' y, IsCoefficientChange W0 f cc (toLevelQuotientHom f I m) (pointReduction_algebraMap m) (inverseNebentypus D c n (aI f I m)) y' y →
    IsCoefficientChange W0 f cc (toLevelQuotientHom f I m) (pointReduction_algebraMap m) (inverseNebentypus D c n (aI f I m)) (ArtinGalois.Fam.Rep.fn D (ψm m) y') (ArtinGalois.Fam.Rep.fn D ψ y)

theorem Lev.comm (L : Lev W0 f cc)
    (hI : ∀ (m : ℕ) (a : (chS f).range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m)
    {ψ φ : (letI := imageRingAlgebra f; TwistedWeightCochains (R := (chS f).range) c W0 n cc (epsA f) ⟶ TwistedWeightCochains (R := (chS f).range) c W0 n cc (epsA f))}
    {ψm φm : ∀ m, FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aI f I m) cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aI f I m) cc)}
    (hψ : ReducesToOperators I ψ ψm) (hφ : ReducesToOperators I φ φm) (h : ∀ m, ψm m ≫ φm m = φm m ≫ ψm m) : ψ ≫ φ = φ ≫ ψ := by
  letI := imageRingAlgebra f
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  refine LinearMap.ext fun F => Subtype.ext (funext fun g => ?_)
  refine detect W0 hI norm_p _ _ fun m => ?_
  have r := L.relF_red (hφ := pointReduction_algebraMap (I := I) m) (pointReduction_inverseNebentypusUnit (I := I) m) F
  have e1 := hφ m _ _ (hψ m _ _ r) g
  have e2 := hψ m _ _ (hφ m _ _ r) g
  refine e1.symm.trans (Eq.trans ?_ e2)
  exact congrArg (fun T => (ArtinGalois.Fam.Rep.fn D T (L.red (pointReduction_algebraMap m) (pointReduction_inverseNebentypusUnit m) F)).1 g) (h m)

end ArtinGaloisProofs.OperatorsCoefficientChange
