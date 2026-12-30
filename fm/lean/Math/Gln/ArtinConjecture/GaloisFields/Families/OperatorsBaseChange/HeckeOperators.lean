import Gln.ArtinConjecture.GaloisFields.Families.OperatorsBaseChange.Lifting
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.DisjointSupport.OperatorExpansion
import Gln.ArtinConjecture.GaloisFields.LocalFields.CompletionEmbeddings.Uniformizer
set_option autoImplicit false
open CategoryTheory Matrix NumberField
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.OperatorsCoefficientChange
open ArtinGalois.Fam
open DworkFamily.St (Ql)

variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} {W0 : BasicWeightData D}

def OpPred (W0 : BasicWeightData D) (πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K) (cc : ℕ) (R : Type)
    [CommRing R] [Algebra c.O R] (ε : FiniteAdelicGL₁₁ D → Rˣ) (mact : FiniteAdelicGL₁₁ D → MaW D c (DescendedBasicLattice c W0) R →ₗ[R] MaW D c (DescendedBasicLattice c W0) R) :
    FiniteModelOperatorIndex₂ D n → (TwistedWeightCochains c W0 n cc ε ⟶ TwistedWeightCochains c W0 n cc ε) → Prop
  | Sum.inl (w, i), ψ => ArtinGalois.Fam.IsTop D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε) w.1 (i.val + 1) ψ
  | Sum.inr (Sum.inl w), ψ => IsUpOperator D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε) w.1 (πU w) (zRg D c W0 R w.1 (πU w)) ψ
  | Sum.inr (Sum.inr (Sum.inl (w, i))), ψ => IsPositiveDiagonalOperator D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε) w.1 i.val mact ψ
  | Sum.inr (Sum.inr (Sum.inr (w, i))), ψ => IsShiftedNegativeDiagonalOperator D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε) w.1 i.val mact ψ

def placeOfIndex : FiniteModelOperatorIndex₂ D n → RamanujanSelberg.Pl D.K
  | Sum.inl (w, _) => w.1
  | Sum.inr (Sum.inl w) => w.1
  | Sum.inr (Sum.inr (Sum.inl (w, _))) => w.1
  | Sum.inr (Sum.inr (Sum.inr (w, _))) => w.1

theorem operatorAtPlace_of_operatorPredicate {πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K} {cc : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)}
    (x : FiniteModelOperatorIndex₂ D n) (ψ : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc))
    (h : OpPred W0 πU cc (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (inverseNebentypus D c n 𝔞) (positiveMonoidAction D c W0 n 𝔞) x ψ) :
    IsLocalOperatorOnDomain D c W0 n 𝔞 cc (placeOfIndex x) ψ := by
  rcases x with ⟨w, i⟩ | w | ⟨w, i⟩ | ⟨w, i⟩
  · exact Or.inl ⟨w.2, Or.inl ⟨i.val + 1, Nat.le_add_left 1 _, i.2, h⟩⟩
  · exact Or.inr (Or.inl ⟨w.2, πU w, h⟩)
  · exact Or.inr (Or.inr ⟨w.2, Or.inl ⟨i.val, h⟩⟩)
  · exact Or.inr (Or.inr ⟨w.2, Or.inr (Or.inl ⟨i.val, h⟩)⟩)

theorem reps {cc : ℕ} (hcc : 1 ≤ cc) (t : FiniteAdelicGL₁₁ D) :
    ∃ Rs : Finset (FiniteAdelicGL₁₁ D), IsReps D (LevelSubgroup D n cc) t Rs ∧ ∀ x ∈ Rs, x * t⁻¹ ∈ LevelSubgroup D n cc := by
  obtain ⟨Rs, h1, h2, -⟩ := ArtinGaloisProofs.OperatorSupportExpansion.loc_reps (n := n) hcc (fun _ => True) (t := t) fun w h => absurd trivial h
  exact ⟨Rs, h1, h2⟩

theorem rn_t {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w) (k : ℕ) :
    ∃ (j : Fin D.r) (e : (D.q j n).adicCompletion D.F →+* w.adicCompletion D.K) (t : FiniteAdelicGL₁₁ D), PlaceLiesAbove w (D.q j n) ∧
      (∀ x : D.F, e (algebraMap D.F _ x) = baseToCompletion (D := D) w x) ∧
      IsLocAt D w (Matrix.diagonal fun j' : Fin D.N => if j'.val < k then
        (if Str D w then e (D.unif j n) else (e (D.unif j n))⁻¹) else 1) t := by
  obtain ⟨v, hv, hov⟩ := hw
  unfold Datum.AuxiliaryPlaceSet₂ at hv
  split_ifs at hv with hn
  · exact absurd hv (Set.notMem_empty v)
  obtain ⟨j, rfl⟩ := hv
  obtain ⟨e, he⟩ := (ArtinGalois.Fam.eUnif_holds B D j n w hov).1
  have hu0 : D.unif j n ≠ 0 := fun h0 => by
    have := D.hunif j n
    rw [h0, map_zero] at this
    exact WithZero.exp_ne_zero this.symm
  have heu : e (D.unif j n) ≠ 0 := fun h0 => hu0 (e.injective (h0.trans (map_zero e).symm))
  have hd : ∀ j' : Fin D.N, (if j'.val < k then (if Str D w then e (D.unif j n) else (e (D.unif j n))⁻¹) else 1) ≠ 0 :=
    fun j' => by
      split_ifs
      · exact heu
      · exact inv_ne_zero heu
      · exact one_ne_zero
  exact ⟨j, e, _, hov, he, ArtinGaloisProofs.OperatorSupportExpansion.isLocAt_diagonal_loc w _ hd⟩

variable {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p} {cc : ℕ} {I : ℕ → Ideal (chS f).range}

theorem Lev.opHyp (L : Lev W0 f cc) {m : ℕ} (ho : OpenId (aI f I m)) : OpHyp D c W0 n (aI f I m) cc :=
  ⟨ho, L.hcc, L.twR (toLevelQuotientHom f I m) (inverseNebentypus D c n (aI f I m)) (pointReduction_inverseNebentypusUnit m)⟩

theorem phm_monoidAction_eq_smul (m : ℕ) (x : FiniteAdelicGL₁₁ D) :
    positiveMonoidAction D c W0 n (aI f I m) x =
      toLevelQuotientHom f I m ((chS f).rangeRestrict (monoidActionScalar D c n x)) • scAct D (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ aI f I m) 1 (pPart D x) := by
  rw [pointReduction_rangeRestrict]
  rfl

def LiftsAt (W0 : BasicWeightData D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (cc : ℕ)
    (πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K) (x : FiniteModelOperatorIndex₂ D n)
    (ψ : (letI := imageRingAlgebra f; TwistedWeightCochains (R := (chS f).range) c W0 n cc (epsA f) ⟶ TwistedWeightCochains (R := (chS f).range) c W0 n cc (epsA f))) :
    Prop :=
  letI := imageRingAlgebra f
  ∀ (R : Type) [CommRing R] [Algebra c.O R] (φR : (chS f).range →+* R)
    (hφ : ∀ o : c.O, φR ((chS f).rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c n) o)) = algebraMap c.O R o)
    (ε : FiniteAdelicGL₁₁ D → Rˣ), (∀ u, Units.map φR.toMonoidHom (Units.map (chS f).rangeRestrict.toMonoidHom (inverseNebentypusUnit D c n u)) = ε u) →
    ∀ mact : FiniteAdelicGL₁₁ D → MaW D c (DescendedBasicLattice c W0) R →ₗ[R] MaW D c (DescendedBasicLattice c W0) R,
    (∀ x, mact x = φR ((chS f).rangeRestrict (monoidActionScalar D c n x)) • scAct D (DescendedBasicLattice c W0) R 1 (pPart D x)) →
    ∀ ψ' : TwistedWeightCochains c W0 n cc ε ⟶ TwistedWeightCochains c W0 n cc ε, OpPred W0 πU cc R ε mact x ψ' →
    ∀ y' y, IsCoefficientChange W0 f cc φR hφ ε y' y → IsCoefficientChange W0 f cc φR hφ ε (ArtinGalois.Fam.Rep.fn D ψ' y') (ArtinGalois.Fam.Rep.fn D ψ y)

theorem Lev.op_ex (L : Lev W0 f cc)
    (hI : ∀ (m : ℕ) (a : (chS f).range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m)
    (ho : ∀ m, OpenId (aI f I m)) (hT : SphericalHeckeOperatorsExistAllBases) (hU : UpOperatorsExistAllBases) (hR : PositiveOperatorsExistAllBases)
    (πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K) (hπ : ∀ w, IsUnif (D := D) (πU w))
    (x : FiniteModelOperatorIndex₂ D n) :
    ∃ ψ, LiftsAt W0 f cc πU x ψ ∧ ∃ ψm, ReducesToOperators (W0 := W0) (cc := cc) I ψ ψm ∧
      ∀ m, IsLocalOperatorOnDomain D c W0 n (aI f I m) cc (placeOfIndex x) (ψm m) := by
  letI := imageRingAlgebra f
  have hex : ∀ m, ∃ ψ, OpPred W0 πU cc (LevelWeightDiamondAlgebra D c n ⧸ aI f I m) (inverseNebentypus D c n (aI f I m)) (positiveMonoidAction D c W0 n (aI f I m)) x ψ := by
    intro m
    rcases x with ⟨w, i⟩ | w | ⟨w, i⟩ | ⟨w, i⟩
    · exact (hT B D c W0 n _ cc (L.opHyp (ho m)) w.1 w.2).1 (i.val + 1) (Nat.le_add_left 1 _) i.2
    · exact hU B D c W0 n _ cc (L.opHyp (ho m)) w.1 w.2 (πU w) (hπ w)
    · exact (hR B D c W0 n _ cc (L.opHyp (ho m)) w.1 w.2).1 i.val (Nat.le_of_lt_succ i.2)
    · exact (hR B D c W0 n _ cc (L.opHyp (ho m)) w.1 w.2).2.1 i.val (Nat.le_of_lt_succ i.2)
  choose ψm hψm using hex
  suffices ∃ ψ, LiftsAt W0 f cc πU x ψ by
    obtain ⟨ψ, hψ⟩ := this
    exact ⟨ψ, hψ, ψm, fun m => hψ _ (toLevelQuotientHom f I m) (pointReduction_algebraMap m) _ (pointReduction_inverseNebentypusUnit m) _ (phm_monoidAction_eq_smul m) (ψm m) (hψm m),
      fun m => operatorAtPlace_of_operatorPredicate x _ (hψm m)⟩
  obtain ⟨Rs, a, ra, hpred, hcomp⟩ : ∃ (Rs : Finset (FiniteAdelicGL₁₁ D))
      (a : FiniteAdelicGL₁₁ D → MaW D c (DescendedBasicLattice c W0) (chS f).range →ₗ[(chS f).range] MaW D c (DescendedBasicLattice c W0) (chS f).range)
      (ra : ∀ (R : Type) [CommRing R] [Algebra c.O R] (ε : FiniteAdelicGL₁₁ D → Rˣ)
        (mact : FiniteAdelicGL₁₁ D → MaW D c (DescendedBasicLattice c W0) R →ₗ[R] MaW D c (DescendedBasicLattice c W0) R), FiniteAdelicGL₁₁ D → MaW D c (DescendedBasicLattice c W0) R →ₗ[R] MaW D c (DescendedBasicLattice c W0) R),
      (∀ (R : Type) [CommRing R] [Algebra c.O R] (ε : FiniteAdelicGL₁₁ D → Rˣ)
        (mact : FiniteAdelicGL₁₁ D → MaW D c (DescendedBasicLattice c W0) R →ₗ[R] MaW D c (DescendedBasicLattice c W0) R) (ψ' : TwistedWeightCochains c W0 n cc ε ⟶ TwistedWeightCochains c W0 n cc ε),
        OpPred W0 πU cc R ε mact x ψ' → ∀ F g, (ArtinGalois.Fam.Rep.fn D ψ' F).1 g = ∑ y ∈ Rs, ra R ε mact y (F.1 (g * y))) ∧
      ∀ (R : Type) [CommRing R] [Algebra c.O R] (φR : (chS f).range →+* R)
        (hφ : ∀ o : c.O, φR ((chS f).rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c n) o)) = algebraMap c.O R o)
        (ε : FiniteAdelicGL₁₁ D → Rˣ), (∀ u, Units.map φR.toMonoidHom (epsA f u) = ε u) →
        ∀ mact : FiniteAdelicGL₁₁ D → MaW D c (DescendedBasicLattice c W0) R →ₗ[R] MaW D c (DescendedBasicLattice c W0) R,
        (∀ x, mact x = φR ((chS f).rangeRestrict (monoidActionScalar D c n x)) • scAct D (DescendedBasicLattice c W0) R 1 (pPart D x)) →
        ∀ y ∈ Rs, ∀ z, coefficientChangeMap₂ W0 f φR hφ (a y z) = ra R ε mact y (coefficientChangeMap₂ W0 f φR hφ z) := by
    rcases x with ⟨w, i⟩ | w | ⟨w, i⟩ | ⟨w, i⟩
    · obtain ⟨π, hπ'⟩ := ArtinGaloisProofs.DoubleCosetLeftReps.exists_unif (D := D) w.1
      have he : ∀ j : Fin D.N, (if j.val < i.val + 1 then π else 1) ≠ 0 := fun j => by
        split_ifs
        · exact ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne hπ'
        · exact one_ne_zero
      obtain ⟨t, ht⟩ : ∃ t, IsLocAt D w.1 (Matrix.diagonal fun j : Fin D.N => if j.val < i.val + 1 then π else 1) t :=
        ⟨_, ArtinGaloisProofs.OperatorSupportExpansion.isLocAt_diagonal_loc w.1 _ he⟩
      obtain ⟨Rs, h1, h2⟩ := reps (n := n) L.hcc t
      refine ⟨Rs, cosetMonoidAction D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f)) t LinearMap.id,
        fun R _ _ ε _ => cosetMonoidAction D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε) t LinearMap.id,
        fun R _ _ ε _ ψ' h => h π hπ' _ ht Rs h1 h2, fun R _ _ φR hφ ε hε _ _ y _ z => ?_⟩
      exact L.bcM_cosetMonoidAction hε _ _ _ _ (fun _ => rfl) z
    · have he : ∀ j : Fin D.N, (if j = lastIndex₂ D then 1 else if Str D w.1 then πU w else (πU w)⁻¹) ≠ 0 := fun j => by
        split_ifs
        · exact one_ne_zero
        · exact ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne (hπ w)
        · exact inv_ne_zero (ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne (hπ w))
      obtain ⟨t, ht⟩ : ∃ t, IsLocAt D w.1
          (Matrix.diagonal fun j : Fin D.N => if j = lastIndex₂ D then 1 else if Str D w.1 then πU w else (πU w)⁻¹) t :=
        ⟨_, ArtinGaloisProofs.OperatorSupportExpansion.isLocAt_diagonal_loc w.1 _ he⟩
      obtain ⟨Rs, h1, h2⟩ := reps (n := n) L.hcc t
      refine ⟨Rs, cosetMonoidAction D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f)) t
          (zRg D c W0 (chS f).range w.1 (πU w)),
        fun R _ _ ε _ => cosetMonoidAction D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε) t (zRg D c W0 R w.1 (πU w)),
        fun R _ _ ε _ ψ' h => h.2 _ ht Rs h1 h2, fun R _ _ φR hφ ε hε _ _ y _ z => ?_⟩
      exact L.bcM_cosetMonoidAction hε _ _ _ _ (fun _ => bcM_zRg _ _ _) z
    · obtain ⟨j, e, t, hov, he, ht⟩ := rn_t w.2 i.val
      obtain ⟨Rs, h1, -⟩ := reps (n := n) L.hcc t
      refine ⟨Rs, monoidActionOverImage W0 f, fun R _ _ _ mact => mact,
        fun R _ _ ε mact ψ' h => h.2 n j hov e he t ht Rs h1, fun R _ _ φR hφ ε hε mact hmact y _ z => ?_⟩
      show _ = mact y _
      rw [hmact]
      exact (coefficientChangeMap_smul _ _).trans (congrArg _ (coefficientChangeMap_scaledAction _ _ _))
    · obtain ⟨j, e, t, hov, he, ht⟩ := rn_t w.2 (B.b + 1 + i.val)
      obtain ⟨Rs, h1, -⟩ := reps (n := n) L.hcc t
      refine ⟨Rs, monoidActionOverImage W0 f, fun R _ _ _ mact => mact,
        fun R _ _ ε mact ψ' h => h.2 n j hov e he t ht Rs h1, fun R _ _ φR hφ ε hε mact hmact y _ z => ?_⟩
      show _ = mact y _
      rw [hmact]
      exact (coefficientChangeMap_smul _ _).trans (congrArg _ (coefficientChangeMap_scaledAction _ _ _))
  obtain ⟨ψ, hψ⟩ := L.lift hI Rs a (fun m => ra _ (inverseNebentypus D c n (aI f I m)) (positiveMonoidAction D c W0 n (aI f I m)))
    (fun m => ⟨ψm m, hpred _ _ _ (ψm m) (hψm m)⟩)
    (fun m => hcomp _ (toLevelQuotientHom f I m) (pointReduction_algebraMap m) _ (pointReduction_inverseNebentypusUnit m) _ (phm_monoidAction_eq_smul m))
  exact ⟨ψ, fun R _ _ φR hφ ε hε mact hmact ψ' h' y' y hy =>
    hψ.relF ψ' _ (hpred R ε mact ψ' h') (hcomp R φR hφ ε hε mact hmact) y' y hy⟩

theorem exists_hecke_support_representatives (n : ℕ) (hcc : 1 ≤ cc) (hh : RamifiedHeckeFunction D c W0) :
    ∃ Rs : Finset (FiniteAdelicGL₁₁ D), (∀ x ∈ Rs, hh.h x ≠ 0) ∧ ∀ y, hh.h y ≠ 0 → ∃! x, x ∈ Rs ∧ x⁻¹ * y ∈ LocalLevelProductSet D := by
  have h6 := ArtinGalois.Fam.levelSubgroupOpenCompact_holds D n cc hcc
  obtain ⟨Rs0, hRs0⟩ := hh.cpt
  have hrep := fun x0 : FiniteAdelicGL₁₁ D => ArtinGalois.Fam.repsEx_holds B D (LevelSubgroup D n cc) h6.2.1 h6.2.2 x0
  let Cs : Finset (FiniteAdelicGL₁₁ D) := (Rs0.biUnion fun x0 => (hrep x0).choose.image (ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D (ArtinGaloisProofs.LocalLevelHeckeOperator.IsPlaceOutsideP D))).filter
    fun x => hh.h x ≠ 0
  refine ArtinGaloisProofs.OperatorSupportExpansion.canon (ArtinGaloisProofs.LocalLevelHeckeOperator.TameLocalLevelSubgroup D) (fun x => hh.h x ≠ 0) Cs (fun y hy => ?_)
    fun x hx => (Finset.mem_filter.1 hx).2
  obtain ⟨x0, hx0, u, hu, u', hu', hyx⟩ := hRs0 y hy
  obtain ⟨z, ⟨hz, hzy⟩, -⟩ := ((hrep x0).choose_spec).1.2 y
    ⟨u, ArtinGaloisProofs.LocalLevelHeckeOperator.mem_levelSubgroup_of_mem_tameLevelSet (D := D) hu, u', ArtinGaloisProofs.LocalLevelHeckeOperator.mem_levelSubgroup_of_mem_tameLevelSet (D := D) hu', hyx⟩
  have hs : (ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D (ArtinGaloisProofs.LocalLevelHeckeOperator.IsPlaceOutsideP D) z)⁻¹ * y ∈ LocalLevelProductSet D := by
    have hy' : ArtinGaloisProofs.OperatorSupportExpansion.IsSupportedOnPlaces (ArtinGaloisProofs.LocalLevelHeckeOperator.IsPlaceOutsideP D) y := hh.supp y hy
    rw [← ArtinGaloisProofs.OperatorSupportExpansion.adelicRestrictToPlaces_inv, ← ArtinGaloisProofs.OperatorSupportExpansion.adelicRestrictToPlaces_eq_self hy', ← ArtinGaloisProofs.OperatorSupportExpansion.adelicRestrictToPlaces_mul]
    exact ArtinGaloisProofs.LocalLevelHeckeOperator.maskG_mem_tameLevelSet (D := D) hzy
  have hne : hh.h (ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D (ArtinGaloisProofs.LocalLevelHeckeOperator.IsPlaceOutsideP D) z) ≠ 0 := by
    have e := hh.binv (ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D (ArtinGaloisProofs.LocalLevelHeckeOperator.IsPlaceOutsideP D) z) 1 _ (ArtinGaloisProofs.LocalLevelHeckeOperator.TameLocalLevelSubgroup D).one_mem hs
    rw [one_mul, mul_inv_cancel_left] at e
    rw [← e]
    exact hy
  exact ⟨_, Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨x0, hx0, Finset.mem_image.2 ⟨z, hz, rfl⟩⟩, hne⟩, hs⟩

theorem Lev.exists_heckeAlgebra_operator_over_point (L : Lev W0 f cc)
    (hI : ∀ (m : ℕ) (a : (chS f).range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m)
    (ho : ∀ m, OpenId (aI f I m)) (hH : HeckeAlgebraOperatorsExistAllBases) (hh : RamifiedHeckeFunction D c W0) :
    letI := imageRingAlgebra f
    ∃ ψ : TwistedWeightCochains (R := (chS f).range) c W0 n cc (epsA f) ⟶ TwistedWeightCochains (R := (chS f).range) c W0 n cc (epsA f),
      (∀ (R : Type) [CommRing R] [Algebra c.O R] (φR : (chS f).range →+* R)
        (hφ : ∀ o : c.O, φR ((chS f).rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c n) o)) = algebraMap c.O R o)
        (ε : FiniteAdelicGL₁₁ D → Rˣ) (ψ' : TwistedWeightCochains c W0 n cc ε ⟶ TwistedWeightCochains c W0 n cc ε), FiniteModelHeckeGalois.IsHeckeAlgebraOperatorOverRing W0 cc ε hh ψ' →
        ∀ y' y, IsCoefficientChange W0 f cc φR hφ ε y' y → IsCoefficientChange W0 f cc φR hφ ε (ArtinGalois.Fam.Rep.fn D ψ' y') (ArtinGalois.Fam.Rep.fn D ψ y)) ∧
      ∃ ψm, ReducesToOperators (W0 := W0) (cc := cc) I ψ ψm ∧ ∀ m, IsHeckeAlgebraOperator D c W0 n (aI f I m) cc hh (ψm m) := by
  letI := imageRingAlgebra f
  choose ψm hψm using fun m => hH B D c W0 n _ cc (L.opHyp (ho m)) hh
  obtain ⟨Rs, h1, h2⟩ := exists_hecke_support_representatives n L.hcc hh
  obtain ⟨ψ, hψ⟩ := L.lift hI Rs (fun x => scAct D (DescendedBasicLattice c W0) (chS f).range ((hh.h x : c.O) : Ql B.p) (pPart D x))
    (fun m x => scAct D (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ aI f I m) ((hh.h x : c.O) : Ql B.p) (pPart D x))
    (fun m => ⟨ψm m, hψm m Rs h1 h2⟩) (fun m x _ z => coefficientChangeMap_scaledAction _ _ _)
  refine ⟨ψ, fun R _ _ φR hφ ε ψ' h' y' y hy => hψ.relF ψ' _ (h' Rs h1 h2) (fun x _ z => coefficientChangeMap_scaledAction _ _ _) y' y hy,
    ψm, fun m => hψ.relF (ψm m) _ (hψm m Rs h1 h2) (fun x _ z => coefficientChangeMap_scaledAction _ _ _), hψm⟩

end ArtinGaloisProofs.OperatorsCoefficientChange
