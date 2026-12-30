import Gln.ArtinConjecture.GaloisFields.Families.LevelZeroModel.ChainMapMatrices
import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.Operators
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.MatrixComplexes.LeftHomology
set_option autoImplicit false
open CategoryTheory Matrix NumberField ArtinGalois.Fam
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FiniteModelCoefficientChange.OperatorChainMatrices
open DworkFamily.St (Ql)
section rel
variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} {W0 : BasicWeightData D} {f : LevelWeightDiamondAlgebra D c n →+* Ql B.p} {cc : ℕ}
  {R : Type} [CommRing R] [Algebra c.O R] {φR : f.range →+* R}
  {hφ : ∀ o : c.O, φR (f.rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c n) o)) = algebraMap c.O R o} {ε : FiniteAdelicGL₁₁ D → Rˣ}

set_option maxHeartbeats 1600000 in
theorem rel_psi
    (opA : (letI := algG f; FiniteModelOperatorIndex₂ D n → (TwistedWeightCochains (R := f.range) c W0 n cc (nebentypusUnitOverRange f) ⟶
      TwistedWeightCochains (R := f.range) c W0 n cc (nebentypusUnitOverRange f))))
    (hunit : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}, IsUnit ((Ideal.absNorm w.1.asIdeal : ℕ) : f.range))
    (ψT : PlaceOutsideLevel D n → Fin D.N → (TwistedWeightCochains c W0 n cc ε ⟶ TwistedWeightCochains c W0 n cc ε))
    (ψU : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → (TwistedWeightCochains c W0 n cc ε ⟶ TwistedWeightCochains c W0 n cc ε))
    (ψP ψM : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ → (TwistedWeightCochains c W0 n cc ε ⟶ TwistedWeightCochains c W0 n cc ε))
    (bcR : ∀ (x : FiniteModelOperatorIndex₂ D n) y' y, IsCoefficientChangeOf W0 f cc φR hφ ε y' y →
      IsCoefficientChangeOf W0 f cc φR hφ ε (ArtinGalois.Fam.Rep.fn D (opOf ψT ψU ψP ψM x) y') (ArtinGalois.Fam.Rep.fn D (opA x) y))
    (x : (InvertibleOperatorIndex D n ⊕ NilpotentOperatorIndex D n) ⊕ (PlaceOutsideLevel D n × Fin D.N)) (q : ℕ) (y' y) (hy : IsCochainCoeffChange W0 f cc φR hφ ε q y' y) :
    IsCochainCoeffChange W0 f cc φR hφ ε q (((PsiOf ψT ψU ψP ψM x).f q).hom y')
      (((letI := algG f; PsiOf (fun w j => opA (Sum.inl (w, j))) (fun w => opA (Sum.inr (Sum.inl w)))
        (pOf D opA) (mOfOp D opA) x).f q).hom y) := by
  letI := algG f
  have hb1 : B.b + 1 < B.b + 2 := Nat.lt_succ_self _
  have hP : ∀ w (i : ℕ) (hi : i < B.b + 2) y' y, IsCoefficientChangeOf W0 f cc φR hφ ε y' y →
      IsCoefficientChangeOf W0 f cc φR hφ ε (ArtinGalois.Fam.Rep.fn D (ψP w i) y') (ArtinGalois.Fam.Rep.fn D (pOf D opA w i) y) := by
    intro w i hi y' y h
    rw [pOf, dif_pos hi]
    exact bcR (Sum.inr (Sum.inr (Sum.inl (w, ⟨i, hi⟩)))) y' y h
  rcases x with ((w | w) | (⟨w, i⟩ | ⟨w, i⟩)) | t
  · exact rel_cochainMap (ψU w) (opA (Sum.inr (Sum.inl w))) (fun y' y h => bcR (Sum.inr (Sum.inl w)) y' y h) q y' y hy
  · exact rel_cochainMap (ψP w (B.b + 1)) (pOf D opA w (B.b + 1)) (hP w _ hb1) q y' y hy
  · refine rel_lin (cochainMapOfHom D (ψP w i.val)) (𝟙 _) (cochainMapOfHom D (pOf D opA w i.val)) (𝟙 _)
      ((-1 : f.range) ^ i.val * ringZPow ((Ideal.absNorm w.1.asIdeal : ℕ) : f.range)
        (((i.val * (i.val - 1) / 2 : ℕ) : ℤ) - ((i.val * B.b : ℕ) : ℤ)))
      ((-1 : f.range) ^ i.val * (Nat.choose (B.b + 1) i.val : f.range)) _ _ ?_ ?_
      (rel_cochainMap _ _ (hP w i.val i.isLt)) (fun q y' y h => h) q y' y hy
    · rw [map_mul, map_pow, map_neg, map_one, map_qz₂ φR _ (hunit w), map_natCast]
    · simp
  · refine rel_lin (cochainMapOfHom D (ψM w i.val)) (cochainMapOfHom D (ψP w (B.b + 1))) (cochainMapOfHom D (mOfOp D opA w i.val))
      (cochainMapOfHom D (pOf D opA w (B.b + 1)))
      ((-1 : f.range) ^ i.val * ringZPow ((Ideal.absNorm w.1.asIdeal : ℕ) : f.range)
        ((i.val * (i.val + 1) / 2 : ℕ) : ℤ))
      (Nat.choose B.b i.val : f.range) _ _ ?_ ?_
      (rel_cochainMap _ _ (fun y' y h => by
        rw [mOfOp, dif_pos i.isLt]
        exact bcR (Sum.inr (Sum.inr (Sum.inr (w, i)))) y' y h))
      (rel_cochainMap _ _ (hP w _ hb1)) q y' y hy
    · rw [map_mul, map_pow, map_neg, map_one, map_qz₂ φR _ (hunit w), map_natCast]
    · simp
  · exact rel_cochainMap (ψT t.1 t.2) (opA (Sum.inl t)) (fun y' y h => bcR (Sum.inl t) y' y h) q y' y hy
end rel
end ArtinGaloisProofs.FiniteModelCoefficientChange.OperatorChainMatrices



namespace ArtinGaloisProofs.FiniteModelCoefficientChange.OperatorChainMatrices
open ArtinGalois.Fam
open DworkFamily.St (Ql)
set_option maxHeartbeats 800000 in
theorem operatorsOverQuotient_of_opHyp (hOps : OpsIn2) {B : Base} {D : Datum B} {c : Coef B} (W0 : BasicWeightData D) {n : ℕ} (f : LevelWeightDiamondAlgebra D c n →+* Ql B.p) (hyp226 : D.Neat)
    (hle : ∀ a : f.range, ‖(a : Ql B.p)‖ ≤ 1) (hunit : ∀ a : f.range, ‖(a : Ql B.p)‖ = 1 → IsUnit a)
    (hneb : ∃ c0, ∀ cc ≥ c0, 1 ≤ cc ∧ ∀ u ∈ LevelSubgroup D n cc, ∀ v ∈ LevelSubgroup D n cc,
      invNebentypusAtWeightPoint f (u * v) = invNebentypusAtWeightPoint f u * invNebentypusAtWeightPoint f v) (I : ℕ → Ideal f.range)
    (hI : ∀ (m : ℕ) (a : f.range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m)
    (hunif : ∃ c1 : ℕ, ∀ m cc, c1 ≤ cc → OpHyp D c W0 n (aG f I m) cc) : OperatorsOverQuotient W0 n f := by
  unfold OperatorsOverQuotient
  intro πU hπ
  obtain ⟨c1, hc1⟩ := ArtinGaloisProofs.FiniteModelCoefficientChange.NaturalHomotopyEquivalence.naturalModelEquivalence_of_invNebentypus_mul W0 f hyp226 hle hunit hneb πU hπ
  obtain ⟨c2, hc2⟩ := ArtinGaloisProofs.FiniteModelCoefficientChange.OperatorBaseChange.levelZeroOperatorProperty_of_opHyp hOps W0 f hunit I hI hunif πU hπ
  refine ⟨max c1 c2, fun cc hcc => ?_⟩
  letI := algG f
  obtain ⟨rkZ, dZ, hdd, hbd, aA, bA, ⟨hab⟩, ⟨hba⟩, natR⟩ := hc1 cc (le_of_max_le_left hcc)
  obtain ⟨hunit, opA, hcomm, bcR⟩ := hc2 cc (le_of_max_le_right hcc)
  let PA := PsiOf (fun w j => opA (Sum.inl (w, j))) (fun w => opA (Sum.inr (Sum.inl w))) (pOf D opA) (mOfOp D opA)
  let M : (InvertibleOperatorIndex D n ⊕ NilpotentOperatorIndex D n) ⊕ (PlaceOutsideLevel D n × Fin D.N) → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) f.range :=
    fun x => mOf (aA ≫ PA x ≫ bA)
  refine ⟨rkZ, dZ, hdd, fun j => M (Sum.inl (Sum.inl j)), fun k => M (Sum.inl (Sum.inr k)), fun t => M (Sum.inr t),
    fun j => isCM_mOf _, fun k => isCM_mOf _, fun t => isCM_mOf _, hbd, ?_, ?_⟩
  · intro x y
    have e : ∀ z, Sum.elim (Sum.elim (fun j => M (Sum.inl (Sum.inl j))) (fun k => M (Sum.inl (Sum.inr k))))
        (fun t => M (Sum.inr t)) z = M z := by
      rintro ((j | k) | t) <;> rfl
    simp only [e]
    have H : Homotopy ((aA ≫ PA y ≫ bA) ≫ (aA ≫ PA x ≫ bA)) ((aA ≫ PA x ≫ bA) ≫ (aA ≫ PA y ≫ bA)) :=
      (kH aA bA hba (PA y) (PA x)).trans ((Homotopy.ofEq (by rw [psi_comm opA hcomm y x])).trans
        (kH aA bA hba (PA x) (PA y)).symm)
    have h := chainHomotopic_mOf _ _ H
    have e1 : mOf ((aA ≫ PA y ≫ bA) ≫ (aA ≫ PA x ≫ bA)) = fun i => M x i * M y i :=
      funext fun i => mOf_comp _ _ i
    have e2 : mOf ((aA ≫ PA x ≫ bA) ≫ (aA ≫ PA y ≫ bA)) = fun i => M y i * M x i :=
      funext fun i => mOf_comp _ _ i
    rw [e1, e2] at h
    exact h
  · intro R _ _ φR hφ ε hε mact hmact ψT ψU ψP ψM hok
    obtain ⟨a, b, ⟨hab'⟩, ⟨hba'⟩, nat⟩ := natR R φR hφ ε hε
    have bc := bcR R φR hφ ε hε mact hmact ψT ψU ψP ψM hok
    have key : ∀ x, a ≫ PsiOf ψT ψU ψP ψM x ≫ b = BaseChangedMatrixComplexHom dZ hdd φR (M x) (isCM_mOf _) := fun x =>
      mOf_nat φR (aA ≫ PA x ≫ bA) (a ≫ PsiOf ψT ψU ψP ψM x ≫ b)
        (nat (PA x) (PsiOf ψT ψU ψP ψM x) (fun q y' y h => rel_psi opA hunit ψT ψU ψP ψM bc x q y' y h))
    refine ⟨b, bij_of a b hab' hba', fun j i => ?_, fun k i => ?_, fun t => ⟨?_⟩⟩
    · exact ((homotopyConj a b hba' (PsiOf ψT ψU ψP ψM (Sum.inl (Sum.inl j)))).homologyMap_eq i).trans
        (by rw [key (Sum.inl (Sum.inl j))])
    · exact ((homotopyConj a b hba' (PsiOf ψT ψU ψP ψM (Sum.inl (Sum.inr k)))).homologyMap_eq i).trans
        (by rw [key (Sum.inl (Sum.inr k))])
    · exact (homotopyConj a b hba' (PsiOf ψT ψU ψP ψM (Sum.inr t))).trans (Homotopy.ofEq (by rw [key (Sum.inr t)]))

end ArtinGaloisProofs.FiniteModelCoefficientChange.OperatorChainMatrices

set_option autoImplicit false
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FiniteModelCoefficientChange.OperatorCoefficientCommute
open ArtinGalois.Fam
open DworkFamily.St (Ql)

section tr
variable {K : Type} [CommRing K] {rk : ℕ → ℕ} {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) K}
  {dd : ∀ i, d (i + 1) * d i = 0} {X : CochainComplex (ModuleCat K) ℕ}

def eqv (G : X ⟶ toCC rk d dd) (i : ℕ) (hb : Function.Bijective (HomologicalComplex.homologyMap G i).hom) :
    MatrixComplexCohomology d i ≃ₗ[K] X.homology i :=
  (ArtinGaloisProofs.FiniteModelGluing.hmE (dd := dd) i).trans (LinearEquiv.ofBijective _ hb).symm

theorem eqv_nat (G : X ⟶ toCC rk d dd) (i : ℕ) (hb : Function.Bijective (HomologicalComplex.homologyMap G i).hom)
    (m : X ⟶ X) (F : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) K) (hF : IsCM d d F) (h : toCC rk d dd ⟶ toCC rk d dd)
    (hFe : ∀ i (x : Fin (rk i) → K), (h.f i).hom x = F i *ᵥ x)
    (hc : HomologicalComplex.homologyMap (m ≫ G) i = HomologicalComplex.homologyMap (G ≫ h) i) (z : MatrixComplexCohomology d i) :
    eqv G i hb (cohomologyMapOfChainMap hF i z) = (HomologicalComplex.homologyMap m i).hom (eqv G i hb z) := by
  apply (LinearEquiv.ofBijective _ hb).injective
  have h1 := congrArg (fun q => q.hom ((LinearEquiv.ofBijective _ hb).symm (ArtinGaloisProofs.FiniteModelGluing.hmE (dd := dd) i z))) hc
  simp only [HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at h1
  simp only [eqv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rw [LinearEquiv.ofBijective_apply, h1]
  have h2 : (HomologicalComplex.homologyMap G i).hom ((LinearEquiv.ofBijective _ hb).symm
      (ArtinGaloisProofs.FiniteModelGluing.hmE (dd := dd) i z)) = ArtinGaloisProofs.FiniteModelGluing.hmE (dd := dd) i z :=
    (LinearEquiv.ofBijective _ hb).apply_symm_apply _
  rw [h2, ArtinGaloisProofs.FiniteModelGluing.hmE_nat h F hF hFe]
end tr

end ArtinGaloisProofs.FiniteModelCoefficientChange.OperatorCoefficientCommute



set_option autoImplicit false
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FiniteModelCoefficientChange.OperatorCoefficientCommute
open ArtinGalois.Fam
open DworkFamily.St (Ql)

theorem ZH_f_apply {R A : Type} [CommRing R] [CommRing A] {rkZ : ℕ → ℕ}
    (dZ : ∀ i, Matrix (Fin (rkZ (i + 1))) (Fin (rkZ i)) A) (hdd : ∀ i, dZ (i + 1) * dZ i = 0) (φ : A →+* R)
    (t : ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) A) (ht : IsCM dZ dZ t) (i : ℕ) (x : Fin (rkZ i) → R) :
    ((BaseChangedMatrixComplexHom dZ hdd φ t ht).f i).hom x = (t i).map φ *ᵥ x := by
  simp [BaseChangedMatrixComplexHom, toCCHom]
  rfl

theorem homologyMap_smul₃ {K : Type} [CommRing K] {X Y : CochainComplex (ModuleCat K) ℕ} (a : K) (φ : X ⟶ Y) (i : ℕ) :
    HomologicalComplex.homologyMap (a • φ) i = a • HomologicalComplex.homologyMap φ i := by
  have h : (HomologicalComplex.shortComplexFunctor (ModuleCat K) (ComplexShape.up ℕ) i).map (a • φ) =
      a • (HomologicalComplex.shortComplexFunctor (ModuleCat K) (ComplexShape.up ℕ) i).map φ := by
    ext <;> rfl
  unfold HomologicalComplex.homologyMap
  rw [h]
  exact ShortComplex.homologyMap_smul _ _

set_option maxHeartbeats 800000 in
theorem operatorsOverRange_of_opHyp (hOps : OpsIn2) {B : Base} {D : Datum B} {c : Coef B} (W0 : BasicWeightData D) {n : ℕ} (f : LevelWeightDiamondAlgebra D c n →+* Ql B.p) (hyp226 : D.Neat)
    (hle : ∀ a : f.range, ‖(a : Ql B.p)‖ ≤ 1) (hunit : ∀ a : f.range, ‖(a : Ql B.p)‖ = 1 → IsUnit a)
    (hneb : ∃ c0, ∀ cc ≥ c0, 1 ≤ cc ∧ ∀ u ∈ LevelSubgroup D n cc, ∀ v ∈ LevelSubgroup D n cc,
      invNebentypusAtWeightPoint f (u * v) = invNebentypusAtWeightPoint f u * invNebentypusAtWeightPoint f v) (I : ℕ → Ideal f.range)
    (hI : ∀ (m : ℕ) (a : f.range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m)
    (hunif : ∃ c1 : ℕ, ∀ m cc, c1 ≤ cc → OpHyp D c W0 n (aG f I m) cc)
    (hOc : ∀ o : c.O, f (algebraMap c.O (LevelWeightDiamondAlgebra D c n) o) = algebraMap c.O (Ql B.p) o) : OperatorsOverRange W0 n f := by
  unfold OperatorsOverRange
  intro πU hπU
  obtain ⟨c1, hc1⟩ := ArtinGaloisProofs.FiniteModelCoefficientChange.OperatorChainMatrices.operatorsOverQuotient_of_opHyp hOps W0 f hyp226 hle hunit hneb I hI hunif πU hπU
  refine ⟨c1, fun cc hcc o => ?_⟩
  obtain ⟨rkZ, dZ, hdd, uZ, nZ, tZ, huZ, hnZ, htZ, hb, hh, hR⟩ := hc1 cc hcc
  refine ⟨rkZ, dZ, hdd, uZ, nZ, tZ, huZ, hnZ, htZ, hb, hh, hR, ?_⟩
  have hO : ∀ o : c.O, f.range.subtype (f.rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c n) o)) =
      algebraMap c.O (Ql B.p) o := fun o => hOc o
  have hneb : ∀ u, Units.map f.range.subtype.toMonoidHom
      (Units.map f.rangeRestrict.toMonoidHom (inverseNebentypusUnit D c n u)) = invNebentypusAtWeightPoint f u := fun u => Units.ext rfl
  obtain ⟨G, hbij, hU, hNo, hT⟩ := hR (Ql B.p) f.range.subtype hO (fun u => invNebentypusAtWeightPoint f u) hneb (monoidActionAtWeightPoint W0 f)
    (fun x => rfl) o.T o.U o.P o.M ⟨o.hT, o.hU, o.hP, o.hM⟩
  refine ⟨fun i => eqv G i (hbij i), fun i => ⟨fun j z => ?_, fun k z => ?_, fun w j z => ?_⟩⟩
  · beta_reduce
    refine (eqv_nat G i (hbij i) (UOperatorOverRing o.U o.P j) _ ((huZ j).map f.range.subtype)
      (BaseChangedMatrixComplexHom dZ hdd f.range.subtype (uZ j) (huZ j)) (ZH_f_apply _ _ _ _ _) (hU j i) z).trans ?_
    cases j <;> rfl
  · beta_reduce
    refine (eqv_nat G i (hbij i) (NOperatorOverRing o.P o.M k) _ ((hnZ k).map f.range.subtype)
      (BaseChangedMatrixComplexHom dZ hdd f.range.subtype (nZ k) (hnZ k)) (ZH_f_apply _ _ _ _ _) (hNo k i) z).trans ?_
    clear hR hh hU hT hNo hO hneb hb hI hc1
    rcases k with ⟨w, j⟩ | ⟨w, j⟩
    · simp only [NOperatorOverRing, TopNilpotentOperatorFamily, twistedCohomologyEnd, HomologicalComplex.homologyMap_sub, homologyMap_smul₃, HomologicalComplex.homologyMap_id,
        ModuleCat.hom_sub, ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply, Module.End.one_apply]
      rfl
    · simp only [NOperatorOverRing, TopNilpotentOperatorFamily, twistedCohomologyEnd, HomologicalComplex.homologyMap_sub, homologyMap_smul₃,
        ModuleCat.hom_sub, ModuleCat.hom_smul, LinearMap.sub_apply, LinearMap.smul_apply]
      rfl
  · beta_reduce
    refine (eqv_nat G i (hbij i) (cochainMapOfHom D (o.T w j)) _ ((htZ (w, j)).map f.range.subtype)
      (BaseChangedMatrixComplexHom dZ hdd f.range.subtype (tZ (w, j)) (htZ (w, j))) (ZH_f_apply _ _ _ _ _)
      ((hT (w, j)).some.homologyMap_eq i) z).trans ?_
    rfl

end ArtinGaloisProofs.FiniteModelCoefficientChange.OperatorCoefficientCommute
